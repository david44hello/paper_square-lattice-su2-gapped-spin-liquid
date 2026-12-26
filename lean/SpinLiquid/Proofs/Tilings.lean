-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Model

/-! # Combinatorics of the tilings: tiles, bundles and slots -/

@[expose] public section
namespace SpinLiquid

-- Some hypotheses of the statements below are not needed in the proofs.
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {N M : ℕ}

/-! ### Steps on the torus -/

theorem tiling_right_zero (x : Torus N M) : right x 0 = x := by simp [right]

theorem tiling_right_right (x : Torus N M) (i j : ℕ) : right (right x i) j = right x (i + j) := by
  simp [right, add_assoc]

theorem tiling_right_left (x : Torus N M) (i : ℕ) : right (left x i) i = x := by
  simp [right, left]

theorem tiling_left_right (x : Torus N M) (i : ℕ) : left (right x i) i = x := by
  simp [right, left]

theorem tiling_left_right_of_le (x : Torus N M) {i j : ℕ} (h : j ≤ i) :
    left (right x i) j = right x (i - j) := by
  simp only [left, right, Nat.cast_sub h, add_sub_assoc]

theorem tiling_right_left_of_le (x : Torus N M) {i j : ℕ} (h : j ≤ i) :
    right (left x i) j = left x (i - j) := by
  simp only [left, right, Nat.cast_sub h]
  congr 1
  abel

theorem tiling_up_down (x : Torus N M) : up (down x) = x := by simp [up, down]
theorem tiling_down_up (x : Torus N M) : down (up x) = x := by simp [up, down]
theorem tiling_up_right (x : Torus N M) (i : ℕ) : up (right x i) = right (up x) i := rfl
theorem tiling_down_right (x : Torus N M) (i : ℕ) : down (right x i) = right (down x) i := rfl
theorem tiling_down_left (x : Torus N M) (i : ℕ) : down (left x i) = left (down x) i := rfl

/-! ### The two properties of a tiling -/

theorem tiling_zero {T : Cfg (Torus N M)} (hT : Tiling T) {x : Torus N M} (hx : T x = 1) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j < 70) : T (right x j) = 0 := (hT x.2).1 x.1 hx j h1 h2

theorem tiling_one {T : Cfg (Torus N M)} (hT : Tiling T) (x : Torus N M) :
    ∃ j ≤ 70, T (right x j) = 1 := (hT x.2).2 x.1

/-- The search to the left always ends at a start. -/
theorem tiling_back_spec {T : Cfg (Torus N M)} (hT : Tiling T) (x : Torus N M) :
    T (left x (back T x)) = 1 ∧ ∀ j < back T x, T (left x j) = 0 := by
  obtain ⟨j, hj, h1⟩ := tiling_one hT (left x 70)
  rw [tiling_right_left_of_le x hj] at h1
  unfold back
  cases h : (List.range 71).find? (fun j => decide (T (left x j) = 1)) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd h1 (by simpa using h (70 - j) (by simp; omega))
  | some i =>
    rw [List.find?_range_eq_some] at h
    refine ⟨by simpa using h.1, fun k hk => ?_⟩
    have := h.2.2 k (by simpa using hk)
    have h3 : T (left x k) ≠ 1 := by simpa using this
    omega

theorem tiling_start_spec {T : Cfg (Torus N M)} (hT : Tiling T) (x : Torus N M) :
    T (start T x) = 1 := (tiling_back_spec hT x).1

theorem tiling_right_start (T : Cfg (Torus N M)) (x : Torus N M) :
    right (start T x) (back T x) = x := tiling_right_left _ _

theorem tiling_tlen_bounds (T : Cfg (Torus N M)) (x : Torus N M) :
    70 ≤ tlen T x ∧ tlen T x ≤ 71 := by unfold tlen; split_ifs <;> omega

theorem tiling_tlen_spec {T : Cfg (Torus N M)} (hT : Tiling T) {x : Torus N M}
    (hx : T x = 1) : T (right x (tlen T x)) = 1 ∧ ∀ i, 0 < i → i < tlen T x → T (right x i) = 0 := by
  unfold tlen
  split_ifs with h
  · exact ⟨h, fun i h1 h2 => tiling_zero hT hx h1 h2⟩
  · have h0 : T (right x 70) = 0 := by omega
    constructor
    · obtain ⟨j, hj, h1⟩ := tiling_one hT (right x 1)
      rw [tiling_right_right] at h1
      rcases Nat.lt_or_ge (1 + j) 70 with h2 | h2
      · rw [tiling_zero hT hx (by omega) h2] at h1
        exact absurd h1 (by decide)
      · obtain h3 | h3 : 1 + j = 70 ∨ 1 + j = 71 := by omega
        · rw [h3] at h1; exact absurd h1 h
        · rwa [h3] at h1
    · intro i h1 h2
      obtain h3 | rfl : i < 70 ∨ i = 70 := by omega
      · exact tiling_zero hT hx h1 h3
      · exact h0

/-- Positions inside a tile are found by the search to the left. -/
theorem tiling_back_eq {T : Cfg (Torus N M)} (hT : Tiling T) {x : Torus N M} (hx : T x = 1)
    {i : ℕ} (hi : i < tlen T x) : back T (right x i) = i ∧ start T (right x i) = x := by
  have key : back T (right x i) = i := by
    obtain ⟨h1, h2⟩ := tiling_back_spec hT (right x i)
    rcases Nat.lt_trichotomy (back T (right x i)) i with h | h | h
    · rw [tiling_left_right_of_le x h.le, (tiling_tlen_spec hT hx).2 _ (by omega) (by omega)] at h1
      exact absurd h1 (by decide)
    · exact h
    · have := h2 i h
      rw [tiling_left_right, hx] at this
      exact absurd this (by decide)
  exact ⟨key, by rw [start, key, tiling_left_right]⟩

theorem tiling_back_lt {T : Cfg (Torus N M)} (hT : Tiling T) (v : Torus N M) :
    back T v < tlen T (start T v) := by
  by_contra h
  obtain ⟨h1, h2⟩ := tiling_tlen_spec hT (tiling_start_spec hT v)
  have hb := tiling_tlen_bounds T (start T v)
  have := (tiling_back_spec hT v).2 (back T v - tlen T (start T v)) (by omega)
  rw [start, tiling_right_left_of_le v (by unfold start at h; omega)] at h1
  unfold start at this
  rw [this] at h1
  exact absurd h1 (by decide)

/-- Two starts in one row at distance less than 70 are equal. -/
theorem tiling_near {T : Cfg (Torus N M)} (hT : Tiling T) {x : Torus N M} {i j : ℕ}
    (hi : T (right x i) = 1) (hj : T (right x j) = 1) (h1 : i < j + 70) (h2 : j < i + 70) :
    i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := tiling_zero hT hi (j := j - i) (by omega) (by omega)
    rw [tiling_right_right, show i + (j - i) = j by omega, hj] at this
    exact absurd this (by decide)
  · exact h
  · have := tiling_zero hT hj (j := i - j) (by omega) (by omega)
    rw [tiling_right_right, show j + (i - j) = i by omega, hi] at this
    exact absurd this (by decide)

/-! ### Active edges and their ends -/

theorem tiling_active_zero (T : Cfg (Torus N M)) (x : Torus N M) :
    Active T (x, 0) ↔ T (right x 1) = 1 := by simp [Active]

theorem tiling_active_one (T : Cfg (Torus N M)) (x : Torus N M) :
    Active T (x, 1) ↔ T x = 1 ∨ T (up x) = 1 := by simp [Active]

theorem tiling_end1_zero (T : Cfg (Torus N M)) (x : Torus N M) :
    end1 T (x, 0) = (start T x, 1) := by simp [end1]

theorem tiling_end1_one (T : Cfg (Torus N M)) (x : Torus N M) :
    end1 T (x, 1) = (start T x, if T x = 1 then 2 else 3) := by simp [end1]

theorem tiling_end2_zero (T : Cfg (Torus N M)) (x : Torus N M) :
    end2 T (x, 0) = (right x 1, 0) := by simp [end2]

theorem tiling_end2_one (T : Cfg (Torus N M)) (x : Torus N M) :
    end2 T (x, 1) = (start T (up x), if T (up x) = 1 then 4 else 5) := by simp [end2]

theorem tiling_start_of_T {T : Cfg (Torus N M)} {x : Torus N M} (h : T x = 1) :
    start T x = x := by
  have h0 : back T x = 0 := by
    have : (List.range 71).find? (fun j => decide (T (left x j) = 1)) = some 0 := by
      rw [List.find?_range_eq_some]
      simp [left, h]
    simp [back, this]
  simp [start, h0, left]

/-- The last site of a tile is the only one whose right neighbor is a start. -/
theorem tiling_last {T : Cfg (Torus N M)} (hT : Tiling T) {x : Torus N M}
    (h : T (right x 1) = 1) : right x 1 = right (start T x) (tlen T (start T x)) := by
  have h1 := tiling_back_lt hT x
  have h2 := tiling_tlen_spec hT (tiling_start_spec hT x)
  have h3 := tiling_right_start T x
  have h4 : right x 1 = right (start T x) (back T x + 1) := by rw [← tiling_right_right, h3]
  rcases Nat.lt_or_ge (back T x + 1) (tlen T (start T x)) with h5 | h5
  · rw [h4, h2.2 _ (by omega) h5] at h
    exact absurd h (by decide)
  · rw [h4, show back T x + 1 = tlen T (start T x) by omega]

theorem tiling_right_one_inj {x y : Torus N M} (h : right x 1 = right y 1) : x = y := by
  rw [← tiling_left_right x 1, h, tiling_left_right]

theorem tiling_up_inj {x y : Torus N M} (h : up x = up y) : x = y := by
  rw [← tiling_down_up x, h, tiling_down_up]

/-- Inside a tile there is at most one start of a neighboring row. -/
theorem tiling_inner {T : Cfg (Torus N M)} (hT : Tiling T) {x y : Torus N M}
    (hx : T x ≠ 1) (hy : T y ≠ 1) (h : start T x = start T y)
    (f : Torus N M → Torus N M) (hf : ∀ z i, f (right z i) = right (f z) i)
    (hx' : T (f x) = 1) (hy' : T (f y) = 1) : x = y := by
  have h1 := tiling_back_lt hT x
  have h2 := tiling_back_lt hT y
  have h3 := tiling_right_start T x
  have h4 := tiling_right_start T y
  have h5 := tiling_tlen_bounds T (start T x)
  have h6 : back T x ≠ 0 := by
    intro h0
    rw [h0, tiling_right_zero] at h3
    exact hx (h3 ▸ tiling_start_spec hT x)
  have h7 : back T y ≠ 0 := by
    intro h0
    rw [h0, tiling_right_zero] at h4
    exact hy (h4 ▸ tiling_start_spec hT y)
  rw [← h] at h2 h4
  rw [← h3, hf] at hx'
  rw [← h4, hf] at hy'
  have := tiling_near hT hx' hy' (by omega) (by omega)
  rw [← h3, ← h4, this]

variable [NeZero N] [NeZero M]

theorem back_le (T : Cfg (Torus N M)) (x : Torus N M) : back T x ≤ 70 := by
  unfold back
  cases h : (List.range 71).find? (fun j => decide (T (left x j) = 1)) with
  | none => simp
  | some i =>
    have := List.mem_of_find?_eq_some h
    simp only [List.mem_range] at this
    simp only [Option.getD_some]
    omega

theorem back_spec (hN : 1000 ≤ N) {T : Cfg (Torus N M)} (hT : Tiling T) (x : Torus N M) :
    T (left x (back T x)) = 1 ∧ ∀ j < back T x, T (left x j) = 0 := tiling_back_spec hT x

theorem back_eq_zero {T : Cfg (Torus N M)} {x : Torus N M} (h : T x = 1) : back T x = 0 := by
  have : (List.range 71).find? (fun j => decide (T (left x j) = 1)) = some 0 := by
    rw [List.find?_range_eq_some]
    simp [left, h]
  simp [back, this]

theorem T_start (hN : 1000 ≤ N) {T : Cfg (Torus N M)} (hT : Tiling T) (x : Torus N M) :
    T (start T x) = 1 := tiling_start_spec hT x

theorem start_of_T {T : Cfg (Torus N M)} {x : Torus N M} (h : T x = 1) : start T x = x :=
  tiling_start_of_T h

/-- The next start after `x` is at distance `tlen T x`. -/
theorem tlen_spec (hN : 1000 ≤ N) {T : Cfg (Torus N M)} (hT : Tiling T) {x : Torus N M}
    (hx : T x = 1) : T (right x (tlen T x)) = 1 ∧ ∀ i, 0 < i → i < tlen T x → T (right x i) = 0 :=
  tiling_tlen_spec hT hx

/-- Each site lies in exactly one tile, at exactly one position. -/
theorem site_unique (hN : 1000 ≤ N) {T : Cfg (Torus N M)} (hT : Tiling T) (v : Torus N M) :
    (T (start T v) = 1 ∧ back T v < tlen T (start T v) ∧ right (start T v) (back T v) = v) ∧
    ∀ x i, T x = 1 → i < tlen T x → right x i = v → x = start T v ∧ i = back T v := by
  refine ⟨⟨tiling_start_spec hT v, tiling_back_lt hT v, tiling_right_start T v⟩, ?_⟩
  rintro x i hx hi rfl
  exact ⟨(tiling_back_eq hT hx hi).2.symm, (tiling_back_eq hT hx hi).1.symm⟩

/-- The ends of active edges are slots of tiles, and each slot belongs to at most one edge end. -/
theorem ends_spec (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T) :
    (∀ e, Active T e → T (end1 T e).1 = 1 ∧ T (end2 T e).1 = 1) ∧
    (∀ e e', Active T e → Active T e' → end1 T e = end1 T e' → e = e') ∧
    (∀ e e', Active T e → Active T e' → end2 T e = end2 T e' → e = e') ∧
    ∀ e e', Active T e → Active T e' → end1 T e ≠ end2 T e' := by
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, k⟩ h
    rcases two k with rfl | rfl
    · rw [tiling_active_zero] at h
      rw [tiling_end1_zero, tiling_end2_zero]
      exact ⟨tiling_start_spec hT x, h⟩
    · rw [tiling_end1_one, tiling_end2_one]
      exact ⟨tiling_start_spec hT x, tiling_start_spec hT _⟩
  · rintro ⟨x, k⟩ ⟨y, l⟩ h h' he
    rcases two k with rfl | rfl <;> rcases two l with rfl | rfl
    · rw [tiling_active_zero] at h h'
      rw [tiling_end1_zero, tiling_end1_zero] at he
      have h1 := tiling_last hT h
      rw [show start T x = start T y from (Prod.ext_iff.1 he).1, ← tiling_last hT h'] at h1
      rw [tiling_right_one_inj h1]
    · rw [tiling_end1_zero, tiling_end1_one] at he
      have := (Prod.ext_iff.1 he).2
      split_ifs at this <;> simp at this
    · rw [tiling_end1_zero, tiling_end1_one] at he
      have := (Prod.ext_iff.1 he).2
      split_ifs at this <;> simp at this
    · rw [tiling_active_one] at h h'
      rw [tiling_end1_one, tiling_end1_one] at he
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      dsimp only at h1 h2
      split_ifs at h2 with h3 h4 h4
      · rw [tiling_start_of_T h3, tiling_start_of_T h4] at h1
        rw [h1]
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · rw [tiling_inner hT h3 h4 h1 up tiling_up_right (h.resolve_left h3) (h'.resolve_left h4)]
  · rintro ⟨x, k⟩ ⟨y, l⟩ h h' he
    rcases two k with rfl | rfl <;> rcases two l with rfl | rfl
    · rw [tiling_end2_zero, tiling_end2_zero] at he
      rw [tiling_right_one_inj (Prod.ext_iff.1 he).1]
    · rw [tiling_end2_zero, tiling_end2_one] at he
      have := (Prod.ext_iff.1 he).2
      split_ifs at this <;> simp at this
    · rw [tiling_end2_zero, tiling_end2_one] at he
      have := (Prod.ext_iff.1 he).2
      split_ifs at this <;> simp at this
    · rw [tiling_active_one] at h h'
      rw [tiling_end2_one, tiling_end2_one] at he
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      dsimp only at h1 h2
      split_ifs at h2 with h3 h4 h4
      · rw [tiling_start_of_T h3, tiling_start_of_T h4] at h1
        rw [tiling_up_inj h1]
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · have h5 := tiling_inner hT h3 h4 h1 down tiling_down_right
          (by rw [tiling_down_up]; exact h.resolve_right h3)
          (by rw [tiling_down_up]; exact h'.resolve_right h4)
        rw [tiling_up_inj h5]
  · rintro ⟨x, k⟩ ⟨y, l⟩ h h' he
    rcases two k with rfl | rfl <;> rcases two l with rfl | rfl
    · rw [tiling_end1_zero, tiling_end2_zero] at he
      simp at he
    · rw [tiling_end1_zero, tiling_end2_one] at he
      have := (Prod.ext_iff.1 he).2
      split_ifs at this <;> simp at this
    · rw [tiling_end1_one, tiling_end2_zero] at he
      have := (Prod.ext_iff.1 he).2
      split_ifs at this <;> simp at this
    · rw [tiling_end1_one, tiling_end2_one] at he
      have := (Prod.ext_iff.1 he).2
      split_ifs at this <;> simp at this

/-- Tag sites and value sites of slots of tiles are pairwise different. -/
theorem sites_injective (hN : 1000 ≤ N) {T : Cfg (Torus N M)} (hT : Tiling T) :
    (∀ p q : Torus N M × Fin 6, T p.1 = 1 → T q.1 = 1 → valSite p = valSite q → p = q) ∧
    (∀ p q : Torus N M × Fin 6, T p.1 = 1 → T q.1 = 1 → tagSite p = tagSite q → p = q) ∧
    ∀ p q : Torus N M × Fin 6, T p.1 = 1 → T q.1 = 1 → tagSite p ≠ valSite q := by
  have key : ∀ (x y : Torus N M) (i j : ℕ), T x = 1 → T y = 1 → i < 70 → j < 70 →
      right x i = right y j → x = y ∧ i = j := by
    intro x y i j hx hy hi hj h
    have h1 := tiling_back_eq hT hx (i := i) (by have := tiling_tlen_bounds T x; omega)
    have h2 := tiling_back_eq hT hy (i := j) (by have := tiling_tlen_bounds T y; omega)
    rw [h] at h1
    exact ⟨h1.2.symm.trans h2.2, h1.1.symm.trans h2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, i⟩ ⟨y, j⟩ hx hy h
    obtain ⟨h1, h2⟩ := key x y _ _ hx hy (by omega) (by omega) h
    exact Prod.ext h1 (Fin.ext (by dsimp only at h2 ⊢; omega))
  · rintro ⟨x, i⟩ ⟨y, j⟩ hx hy h
    obtain ⟨h1, h2⟩ := key x y _ _ hx hy (by omega) (by omega) h
    exact Prod.ext h1 (Fin.ext (by dsimp only at h2 ⊢; omega))
  · rintro ⟨x, i⟩ ⟨y, j⟩ hx hy h
    obtain ⟨h1, h2⟩ := key x y _ _ hx hy (by omega) (by omega) h
    omega

/-! ### Sums along a bundle -/

theorem tiling_two (a : Fin 2) : a + a = 0 := by revert a; decide

theorem tiling_sum_Icc (f : ℕ → Fin 2) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 n 1]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem tiling_ite_congr {p q : Prop} {ip : Decidable p} {iq : Decidable q} {a b : Fin 2}
    (h : p ↔ q) (hab : a = b) : (if p then a else 0) = if q then b else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp), hab]
  · rw [ite_eq_right hp, ite_eq_right fun hq => hp (h.2 hq)]

/-- The tail of a bundle, computed one step to the right. -/
theorem tiling_tail_step {T : Cfg (Torus N M)} (hT : Tiling T) (z : Cfg (Edge N M))
    (x : Torus N M) : bundleTail T z x = if Active T (right x 1, 1) then 0 else
      z (right x 1, 1) + bundleTail T z (right x 1) := by
  classical
  split_ifs with h
  · unfold bundleTail
    refine Finset.sum_eq_zero fun i hi => ite_eq_right fun h1 => ?_
    rw [Finset.mem_Icc] at hi
    exact h1 1 (Finset.mem_Icc.2 ⟨le_rfl, hi.1⟩) h
  · obtain ⟨F, hF⟩ : ∃ F : ℕ → Fin 2, F = fun i =>
        if ∀ j ∈ Finset.Icc 1 i, ¬ Active T (right x j, 1) then z (right x i, 1) else 0 := ⟨_, rfl⟩
    have e1 : bundleTail T z x = ∑ i ∈ Finset.Icc 1 70, F i := by
      rw [hF]
      exact Finset.sum_congr rfl fun i _ => tiling_ite_congr Iff.rfl rfl
    have e2 : bundleTail T z (right x 1) = ∑ i ∈ Finset.Icc 1 70, F (i + 1) := by
      rw [hF]
      refine Finset.sum_congr rfl fun i _ => tiling_ite_congr ?_ (by
        rw [tiling_right_right, add_comm])
      constructor
      · intro h2 j hj
        rw [Finset.mem_Icc] at hj
        rcases Nat.eq_or_lt_of_le hj.1 with rfl | h3
        · exact h
        · have := h2 (j - 1) (Finset.mem_Icc.2 (by omega))
          rwa [tiling_right_right, show 1 + (j - 1) = j by omega] at this
      · intro h2 j hj
        rw [Finset.mem_Icc] at hj
        rw [tiling_right_right]
        exact h2 _ (Finset.mem_Icc.2 (by omega))
    have h2 : F (70 + 1) = 0 := by
      obtain ⟨j, hj, h3⟩ := tiling_one hT (right x 1)
      rw [tiling_right_right] at h3
      rw [hF]
      exact ite_eq_right fun h4 => h4 (1 + j) (Finset.mem_Icc.2 (by omega))
        ((tiling_active_one T _).2 (Or.inl h3))
    have h3 : F (0 + 1) = z (right x 1, 1) := by
      rw [hF]
      refine ite_eq_left fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rwa [show j = 1 by omega]
    have a1 := Finset.sum_range_succ (fun i => F (i + 1)) 70
    have a2 := Finset.sum_range_succ' (fun i => F (i + 1)) 70
    rw [h2, add_zero] at a1
    rw [h3, a1] at a2
    rw [e1, e2, tiling_sum_Icc, tiling_sum_Icc fun i => F (i + 1), a2, add_comm]

/-- The sum modulo two over the vertical edges from `x` to the end of its bundle. -/
noncomputable def tilingSuffix (T : Cfg (Torus N M)) (z : Cfg (Edge N M)) (x : Torus N M) : Fin 2 :=
  z (x, 1) + bundleTail T z x

theorem tiling_coarse_not {T : Cfg (Torus N M)} (z : Cfg (Edge N M)) {e : Edge N M}
    (h : ¬ Active T e) : coarse T z e = 0 := by simp [coarse, h]

theorem tiling_coarse_zero {T : Cfg (Torus N M)} (z : Cfg (Edge N M)) {x : Torus N M}
    (h : Active T (x, 0)) : coarse T z (x, 0) = z (x, 0) := by simp [coarse, h]

theorem tiling_coarse_one {T : Cfg (Torus N M)} (z : Cfg (Edge N M)) {x : Torus N M}
    (h : Active T (x, 1)) : coarse T z (x, 1) = tilingSuffix T z x := by
  simp [coarse, h, tilingSuffix]

theorem tiling_suffix_step {T : Cfg (Torus N M)} (hT : Tiling T) (z : Cfg (Edge N M))
    (x : Torus N M) : tilingSuffix T z x = z (x, 1) +
      if Active T (right x 1, 1) then 0 else tilingSuffix T z (right x 1) := by
  rw [tilingSuffix, tiling_tail_step hT]; rfl

/-- A vertical bit is the difference of two sums over ends of bundles. -/
theorem tiling_vert {T : Cfg (Torus N M)} (hT : Tiling T) (z : Cfg (Edge N M)) (x : Torus N M) :
    z (x, 1) = tilingSuffix T z x + tilingSuffix T z (right x 1) + coarse T z (right x 1, 1) := by
  have h1 := tiling_suffix_step hT z x
  split_ifs at h1 with h
  · rw [tiling_coarse_one z h, h1, add_assoc, tiling_two]
    simp
  · rw [tiling_coarse_not z h, h1, add_assoc (z (x, 1)), tiling_two]
    simp

theorem tiling_sum_vert {T : Cfg (Torus N M)} (hT : Tiling T) (z : Cfg (Edge N M))
    (y : Torus N M) (n : ℕ) : ∑ i ∈ Finset.range n, z (right y i, 1) =
      tilingSuffix T z y + coarse T z (y, 1) + tilingSuffix T z (right y n) +
        coarse T z (right y n, 1) + ∑ i ∈ Finset.range n, coarse T z (right y i, 1) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, tiling_right_zero]
    generalize tilingSuffix T z y = a, coarse T z (y, 1) = b
    revert a b; decide
  | succ n ih =>
    have h := tiling_vert hT z (right y n)
    rw [tiling_right_right] at h
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, h]
    grind

/-- Between two active edges the sum of all vertical bits is the sum of the coarse bits. -/
theorem tiling_sum_coarse {T : Cfg (Torus N M)} (hT : Tiling T) (z : Cfg (Edge N M))
    {y : Torus N M} {n : ℕ} (h0 : Active T (y, 1)) (hn : Active T (right y n, 1)) :
    ∑ i ∈ Finset.range n, z (right y i, 1) = ∑ i ∈ Finset.range n, coarse T z (right y i, 1) := by
  rw [tiling_sum_vert hT, tiling_coarse_one z h0, tiling_coarse_one z hn, tiling_two, zero_add,
    tiling_two, zero_add]

theorem tiling_sum_inc (z : Cfg (Edge N M)) (x : Torus N M) (n : ℕ) :
    ∑ i ∈ Finset.range n, inc z (right x i) = z (left x 1, 0) + z (left (right x n) 1, 0) +
      ∑ i ∈ Finset.range n, z (right x i, 1) + ∑ i ∈ Finset.range n, z (down (right x i), 1) := by
  induction n with
  | zero => simp [tiling_right_zero, tiling_two]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      tiling_left_right_of_le x (Nat.le_add_left 1 n), Nat.add_sub_cancel, inc]
    grind

/-! ### Occupied slots -/

theorem tiling_occ_edge (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    (a : Cfg (Edge N M)) {e : Edge N M} (he : Active T e) {x : Torus N M} {j : Fin 6}
    (h : end1 T e = (x, j) ∨ end2 T e = (x, j)) : occ T a x j = a e := by
  classical
  obtain ⟨-, u1, u2, u3⟩ := ends_spec hN hM hT
  have u : ∀ e', Active T e' → (end1 T e' = (x, j) ∨ end2 T e' = (x, j)) → e' = e := by
    rintro e' he' (h' | h') <;> rcases h with h | h
    · exact u1 _ _ he' he (h'.trans h.symm)
    · exact absurd (h'.trans h.symm) (u3 _ _ he' he)
    · exact absurd (h.trans h'.symm) (u3 _ _ he he')
    · exact u2 _ _ he' he (h'.trans h.symm)
  unfold occ
  by_cases h1 : a e = 1
  · rw [h1]
    exact ite_eq_left ⟨e, he, h1, h⟩
  · rw [show a e = 0 by omega]
    refine ite_eq_right ?_
    rintro ⟨e', he', h2, h3⟩
    exact h1 (u e' he' h3 ▸ h2)

theorem tiling_occ_none {T : Cfg (Torus N M)} (a : Cfg (Edge N M)) {x : Torus N M} {j : Fin 6}
    (h : ∀ e, Active T e → end1 T e ≠ (x, j) ∧ end2 T e ≠ (x, j)) : occ T a x j = 0 := by
  refine ite_eq_right ?_
  rintro ⟨e, he, -, h1 | h1⟩
  · exact (h e he).1 h1
  · exact (h e he).2 h1

/-- Slot 3 belongs to the start of the upper row inside the tile, if there is one. -/
theorem tiling_occ_three (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    {a : Cfg (Edge N M)} (ha : ∀ e, ¬ Active T e → a e = 0) {x : Torus N M} (hx : T x = 1) :
    occ T a x 3 = ∑ i ∈ Finset.Ico 1 (tlen T x), a (right x i, 1) := by
  have hb := tiling_tlen_bounds T x
  by_cases h : ∃ i, 1 ≤ i ∧ i < tlen T x ∧ T (up (right x i)) = 1
  · obtain ⟨i, h1, h2, h3⟩ := h
    have h0 := (tiling_tlen_spec hT hx).2 i (by omega) h2
    rw [tiling_occ_edge hN hM hT a (e := (right x i, 1)) ((tiling_active_one T _).2 (Or.inr h3))
      (Or.inl (by rw [tiling_end1_one, (tiling_back_eq hT hx h2).2, ite_eq_right (by rw [h0]; decide)]))]
    refine (Finset.sum_eq_single_of_mem (f := fun i => a (right x i, 1)) i
      (Finset.mem_Ico.2 ⟨h1, h2⟩) fun k hk hki => ha _ ?_).symm
    rw [Finset.mem_Ico] at hk
    rw [tiling_active_one, (tiling_tlen_spec hT hx).2 k (by omega) hk.2]
    rintro (h4 | h4)
    · exact absurd h4 (by decide)
    · exact hki (tiling_near hT (x := up x) h4 h3 (by omega) (by omega))
  · rw [tiling_occ_none, Finset.sum_eq_zero]
    · intro i hi
      rw [Finset.mem_Ico] at hi
      refine ha _ ?_
      rw [tiling_active_one, (tiling_tlen_spec hT hx).2 i (by omega) hi.2]
      rintro (h4 | h4)
      · exact absurd h4 (by decide)
      · exact h ⟨i, hi.1, hi.2, h4⟩
    · rintro ⟨y, k⟩ he
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · rw [tiling_end1_zero, tiling_end2_zero]
        simp
      · rw [tiling_end1_one, tiling_end2_one]
        constructor
        · split_ifs with h1
          · simp
          · intro h2
            have h3 : start T y = x := (Prod.ext_iff.1 h2).1
            have h4 := tiling_right_start T y
            have h5 := tiling_back_lt hT y
            rw [h3] at h4 h5
            refine h ⟨back T y, ?_, h5, ?_⟩
            · by_contra h6
              rw [show back T y = 0 by omega, tiling_right_zero] at h4
              exact h1 (h4 ▸ hx)
            · rw [h4]
              exact ((tiling_active_one T y).1 he).resolve_left h1
        · split_ifs <;> simp

/-- Slot 5 belongs to the start of the lower row inside the tile, if there is one. -/
theorem tiling_occ_five (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    {a : Cfg (Edge N M)} (ha : ∀ e, ¬ Active T e → a e = 0) {x : Torus N M} (hx : T x = 1) :
    occ T a x 5 = ∑ i ∈ Finset.Ico 1 (tlen T x), a (down (right x i), 1) := by
  have hb := tiling_tlen_bounds T x
  by_cases h : ∃ i, 1 ≤ i ∧ i < tlen T x ∧ T (down (right x i)) = 1
  · obtain ⟨i, h1, h2, h3⟩ := h
    have h0 := (tiling_tlen_spec hT hx).2 i (by omega) h2
    rw [tiling_occ_edge hN hM hT a (e := (down (right x i), 1))
      ((tiling_active_one T _).2 (Or.inl h3)) (Or.inr (by
        rw [tiling_end2_one, tiling_up_down, (tiling_back_eq hT hx h2).2,
          ite_eq_right (by rw [h0]; decide)]))]
    refine (Finset.sum_eq_single_of_mem (f := fun i => a (down (right x i), 1)) i
      (Finset.mem_Ico.2 ⟨h1, h2⟩) fun k hk hki => ha _ ?_).symm
    rw [Finset.mem_Ico] at hk
    rw [tiling_active_one, tiling_up_down, (tiling_tlen_spec hT hx).2 k (by omega) hk.2]
    rintro (h4 | h4)
    · exact hki (tiling_near hT (x := down x) h4 h3 (by omega) (by omega))
    · exact absurd h4 (by decide)
  · rw [tiling_occ_none, Finset.sum_eq_zero]
    · intro i hi
      rw [Finset.mem_Ico] at hi
      refine ha _ ?_
      rw [tiling_active_one, tiling_up_down, (tiling_tlen_spec hT hx).2 i (by omega) hi.2]
      rintro (h4 | h4)
      · exact h ⟨i, hi.1, hi.2, h4⟩
      · exact absurd h4 (by decide)
    · rintro ⟨y, k⟩ he
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · rw [tiling_end1_zero, tiling_end2_zero]
        simp
      · rw [tiling_end1_one, tiling_end2_one]
        constructor
        · split_ifs <;> simp
        · split_ifs with h1
          · simp
          · intro h2
            have h3 : start T (up y) = x := (Prod.ext_iff.1 h2).1
            have h4 := tiling_right_start T (up y)
            have h5 := tiling_back_lt hT (up y)
            rw [h3] at h4 h5
            refine h ⟨back T (up y), ?_, h5, ?_⟩
            · by_contra h6
              rw [show back T (up y) = 0 by omega, tiling_right_zero] at h4
              exact h1 (h4 ▸ hx)
            · rw [h4, tiling_down_up]
              exact ((tiling_active_one T y).1 he).resolve_right h1

/-- The number of occupied slots of a tile has the parity of its length. -/
theorem occ_parity (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    {z : Cfg (Edge N M)} (hz : Legal z) {x : Torus N M} (hx : T x = 1) :
    ((∑ j, ((occ T (coarse T z) x j : Fin 2) : ℕ)) + tlen T x) % 2 = 0 := by
  have hb := tiling_tlen_bounds T x
  have hn := (tiling_tlen_spec hT hx).1
  have ha : ∀ e, ¬ Active T e → coarse T z e = 0 := fun e he => tiling_coarse_not z he
  have o0 : occ T (coarse T z) x 0 = z (left x 1, 0) := by
    have h : Active T (left x 1, 0) := by rwa [tiling_active_zero, tiling_right_left]
    rw [tiling_occ_edge hN hM hT _ h (Or.inr (by rw [tiling_end2_zero, tiling_right_left])),
      tiling_coarse_zero z h]
  have o1 : occ T (coarse T z) x 1 = z (left (right x (tlen T x)) 1, 0) := by
    have h : Active T (left (right x (tlen T x)) 1, 0) := by
      rwa [tiling_active_zero, tiling_right_left]
    rw [tiling_occ_edge hN hM hT _ h (Or.inl (by
      rw [tiling_end1_zero, tiling_left_right_of_le x (by omega),
        (tiling_back_eq hT hx (by omega)).2])), tiling_coarse_zero z h]
  have o2 : occ T (coarse T z) x 2 = coarse T z (right x 0, 1) := by
    rw [tiling_right_zero]
    exact tiling_occ_edge hN hM hT _ ((tiling_active_one T x).2 (Or.inl hx))
      (Or.inl (by rw [tiling_end1_one, tiling_start_of_T hx, ite_eq_left hx]))
  have o4 : occ T (coarse T z) x 4 = coarse T z (down (right x 0), 1) := by
    rw [tiling_right_zero]
    exact tiling_occ_edge hN hM hT _
      ((tiling_active_one T _).2 (Or.inr (by rwa [tiling_up_down])))
      (Or.inr (by rw [tiling_end2_one, tiling_up_down, tiling_start_of_T hx, ite_eq_left hx]))
  have o3 := tiling_occ_three hN hM hT ha hx
  have o5 := tiling_occ_five hN hM hT ha hx
  have v1 := tiling_sum_coarse hT z (y := x) (n := tlen T x)
    ((tiling_active_one T _).2 (Or.inl hx)) ((tiling_active_one T _).2 (Or.inl hn))
  have v2 : ∑ i ∈ Finset.range (tlen T x), z (down (right x i), 1) =
      ∑ i ∈ Finset.range (tlen T x), coarse T z (down (right x i), 1) :=
    tiling_sum_coarse hT z (y := down x) (n := tlen T x)
      ((tiling_active_one T _).2 (Or.inr (by rwa [tiling_up_down])))
      ((tiling_active_one T _).2 (Or.inr (by rwa [← tiling_down_right, tiling_up_down])))
  have s := tiling_sum_inc z x (tlen T x)
  rw [Finset.sum_congr rfl fun i _ => hz (right x i), Finset.sum_const, Finset.card_range, v1, v2,
    Finset.sum_range_eq_add_Ico _ (by omega), Finset.sum_range_eq_add_Ico _ (by omega),
    ← o0, ← o1, ← o2, ← o3, ← o4, ← o5] at s
  rw [Fin.sum_univ_six]
  generalize occ T (coarse T z) x 0 = c0, occ T (coarse T z) x 1 = c1,
    occ T (coarse T z) x 2 = c2, occ T (coarse T z) x 3 = c3,
    occ T (coarse T z) x 4 = c4, occ T (coarse T z) x 5 = c5 at s ⊢
  obtain h | h : tlen T x = 70 ∨ tlen T x = 71 := by omega
  · rw [h, show 70 • (1 : Fin 2) = 0 from rfl] at s
    rw [h]
    revert c0 c1 c2 c3 c4 c5
    decide
  · rw [h, show 71 • (1 : Fin 2) = 1 from rfl] at s
    rw [h]
    revert c0 c1 c2 c3 c4 c5
    decide

/-! ### Chains with the same coarse chain -/

/-- Two legal chains with the same coarse chain differ by a sum of faces. -/
theorem tiling_diff {T : Cfg (Torus N M)} (hT : Tiling T) {z z' : Cfg (Edge N M)} (hz : Legal z)
    (hz' : Legal z') (h : coarse T z = coarse T z') {q : Torus N M → Fin 2}
    (hq : ∀ x, q x = tilingSuffix T z x + tilingSuffix T z' x) :
    (∀ x, Active T (x, 1) → q x = 0) ∧ (∀ x, z' (x, 1) = z (x, 1) + q x + q (right x 1)) ∧
    ∀ x, z' (x, 0) = z (x, 0) + q (right x 1) + q (down (right x 1)) := by
  have h0 : ∀ x, Active T (x, 1) → q x = 0 := by
    intro x hx
    rw [hq, ← tiling_coarse_one z hx, ← tiling_coarse_one z' hx, h, tiling_two]
  have h1 : ∀ x, z' (x, 1) = z (x, 1) + q x + q (right x 1) := by
    intro x
    have a1 := tiling_vert hT z x
    have a2 := tiling_vert hT z' x
    rw [h] at a1
    rw [hq, hq]
    grind
  refine ⟨h0, h1, ?_⟩
  -- the defect of the claim is the same at all sites of a row, and zero at a cut
  obtain ⟨g, hg⟩ : ∃ g : Torus N M → Fin 2, ∀ x, g x =
      z' (x, 0) + z (x, 0) + q (right x 1) + q (down (right x 1)) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ x, g (right x 1) = g x := by
    intro x
    have a1 := (hz (right x 1)).trans (hz' (right x 1)).symm
    unfold inc at a1
    rw [tiling_left_right, h1 (right x 1), h1 (down (right x 1)), ← tiling_down_right] at a1
    rw [hg, hg]
    grind
  have g2 : ∀ x i, g (right x i) = g x := by
    intro x i
    induction i with
    | zero => rw [tiling_right_zero]
    | succ i ih => rw [← tiling_right_right, g1, ih]
  intro x
  obtain ⟨j, -, hj⟩ := tiling_one hT (right x 1)
  rw [tiling_right_right, add_comm, ← tiling_right_right] at hj
  have a1 := hg (right x j)
  have a2 : Active T (right x j, 0) := (tiling_active_zero T _).2 hj
  rw [g2, h0 _ ((tiling_active_one T _).2 (Or.inl hj)),
    h0 (down (right (right x j) 1)) ((tiling_active_one T _).2 (Or.inr (by rwa [tiling_up_down]))),
    ← tiling_coarse_zero z a2, ← tiling_coarse_zero z' a2, h, tiling_two, hg] at a1
  grind

/-- A coarse chain determines the sector of each of its legal lifts. -/
theorem wind_of_coarse (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    {z z' : Cfg (Edge N M)} (hz : Legal z) (hz' : Legal z') (h : coarse T z = coarse T z') :
    wind z = wind z' := by
  obtain ⟨q, hq⟩ : ∃ q : Torus N M → Fin 2, ∀ x, q x = tilingSuffix T z x + tilingSuffix T z' x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨-, h1, h2⟩ := tiling_diff hT hz hz' h hq
  refine Prod.ext ?_ ?_
  · have h3 : ∑ y : ZMod M, q (down (right ((0 : ZMod N), y) 1)) =
        ∑ y : ZMod M, q (right ((0 : ZMod N), y) 1) :=
      Equiv.sum_comp (Equiv.subRight (1 : ZMod M)) fun y => q (right ((0 : ZMod N), y) 1)
    simp only [wind, h2, Finset.sum_add_distrib, h3, add_assoc, tiling_two, add_zero]
  · have h3 : ∑ x : ZMod N, q (right (x, (0 : ZMod M)) 1) = ∑ x : ZMod N, q (x, (0 : ZMod M)) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun x => q (x, (0 : ZMod M))]
      simp [right]
    simp only [wind, h1, Finset.sum_add_distrib, h3, add_assoc, tiling_two, add_zero]

/-- Add to `z` the faces to the left of and below the sites where `q` is one. -/
def tilingShift (z : Cfg (Edge N M)) (q : Torus N M → Fin 2) : Cfg (Edge N M) := fun e =>
  if e.2 = 0 then z e + q (right e.1 1) + q (down (right e.1 1)) else z e + q e.1 + q (right e.1 1)

theorem tiling_shift_zero (z : Cfg (Edge N M)) (q : Torus N M → Fin 2) (x : Torus N M) :
    tilingShift z q (x, 0) = z (x, 0) + q (right x 1) + q (down (right x 1)) := rfl

theorem tiling_shift_one (z : Cfg (Edge N M)) (q : Torus N M → Fin 2) (x : Torus N M) :
    tilingShift z q (x, 1) = z (x, 1) + q x + q (right x 1) := rfl

theorem tiling_shift_legal {z : Cfg (Edge N M)} (hz : Legal z) (q : Torus N M → Fin 2) :
    Legal (tilingShift z q) := by
  intro x
  have h := hz x
  unfold inc at h ⊢
  rw [tiling_shift_zero, tiling_shift_zero, tiling_shift_one, tiling_shift_one, tiling_right_left,
    ← tiling_down_right]
  grind

theorem tiling_shift_suffix {T : Cfg (Torus N M)} (hT : Tiling T) (z : Cfg (Edge N M))
    {q : Torus N M → Fin 2} (hq : ∀ x, Active T (x, 1) → q x = 0) (x : Torus N M) :
    tilingSuffix T (tilingShift z q) x = tilingSuffix T z x + q x := by
  have key : ∀ (n : ℕ) (x : Torus N M), Active T (right x (n + 1), 1) →
      tilingSuffix T (tilingShift z q) x = tilingSuffix T z x + q x := by
    intro n
    induction n with
    | zero =>
      intro x h
      rw [zero_add] at h
      rw [tiling_suffix_step hT _ x, tiling_suffix_step hT z x, ite_eq_left h, ite_eq_left h,
        tiling_shift_one, hq _ h]
      simp
    | succ n ih =>
      intro x h
      rw [tiling_suffix_step hT _ x, tiling_suffix_step hT z x, tiling_shift_one]
      split_ifs with h1
      · rw [hq _ h1]
        simp
      · rw [ih (right x 1) (by rwa [tiling_right_right, add_comm 1])]
        grind
  obtain ⟨j, -, hj⟩ := tiling_one hT (right x 1)
  rw [tiling_right_right, add_comm] at hj
  exact key j x ((tiling_active_one T _).2 (Or.inl hj))

theorem tiling_shift_coarse {T : Cfg (Torus N M)} (hT : Tiling T) (z : Cfg (Edge N M))
    {q : Torus N M → Fin 2} (hq : ∀ x, Active T (x, 1) → q x = 0) :
    coarse T (tilingShift z q) = coarse T z := by
  funext ⟨x, k⟩
  by_cases h : Active T (x, k)
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · have h1 := (tiling_active_zero T x).1 h
      rw [tiling_coarse_zero _ h, tiling_coarse_zero _ h, tiling_shift_zero,
        hq _ ((tiling_active_one T _).2 (Or.inl h1)),
        hq (down (right x 1)) ((tiling_active_one T _).2 (Or.inr (by rwa [tiling_up_down])))]
      simp
    · rw [tiling_coarse_one _ h, tiling_coarse_one _ h, tiling_shift_suffix hT z hq, hq _ h,
        add_zero]
  · rw [tiling_coarse_not _ h, tiling_coarse_not _ h]

open Classical in
/-- Legal lifts of a coarse chain are free choices on the sites without an active edge. -/
noncomputable def tilingFiberEquiv {T : Cfg (Torus N M)} (hT : Tiling T) {z : Cfg (Edge N M)}
    (hz : Legal z) : {z' : Cfg (Edge N M) // Legal z' ∧ coarse T z' = coarse T z} ≃
      ({x : Torus N M // ¬ Active T (x, 1)} → Fin 2) where
  toFun z' := fun x => tilingSuffix T z x + tilingSuffix T z' x
  invFun f := ⟨tilingShift z fun x => if h : Active T (x, 1) then 0 else f ⟨x, h⟩,
    tiling_shift_legal hz _, tiling_shift_coarse hT z fun x hx => dite_eq_left hx⟩
  left_inv := by
    rintro ⟨z', h1, h2⟩
    obtain ⟨a0, a1, a2⟩ := tiling_diff hT hz h1 h2.symm (q := fun x => _) fun _ => rfl
    refine Subtype.ext ?_
    have hq : (fun x => if h : Active T (x, 1) then 0 else
        tilingSuffix T z x + tilingSuffix T z' x) =
        fun x => tilingSuffix T z x + tilingSuffix T z' x := by
      funext x
      split_ifs with h
      · exact (a0 x h).symm
      · rfl
    change tilingShift z (fun x => if h : Active T (x, 1) then 0 else
        tilingSuffix T z x + tilingSuffix T z' x) = z'
    rw [hq]
    funext ⟨x, k⟩
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact (a2 x).symm
    · exact (a1 x).symm
  right_inv := by
    intro f
    funext x
    obtain ⟨q, hq⟩ : ∃ q : Torus N M → Fin 2,
        q = fun x => if h : Active T (x, 1) then 0 else f ⟨x, h⟩ := ⟨_, rfl⟩
    have h1 : ∀ y, Active T (y, 1) → q y = 0 := fun y hy => by rw [hq]; exact dite_eq_left hy
    have h2 : q x = f x := by rw [hq]; exact dite_eq_right x.2
    have h3 : tilingSuffix T z x + tilingSuffix T (tilingShift z q) x = f x := by
      rw [tiling_shift_suffix hT z h1, h2, ← add_assoc, tiling_two, zero_add]
    rw [hq] at h3
    exact h3

/-- All fibers have `2 ^ freeCount T` elements. -/
theorem card_fiber (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    {z : Cfg (Edge N M)} (hz : Legal z) :
    Nat.card {z' : Cfg (Edge N M) // Legal z' ∧ coarse T z' = coarse T z} = 2 ^ freeCount T := by
  classical
  rw [Nat.card_congr (tilingFiberEquiv hT hz), Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold freeCount
  congr

end SpinLiquid
