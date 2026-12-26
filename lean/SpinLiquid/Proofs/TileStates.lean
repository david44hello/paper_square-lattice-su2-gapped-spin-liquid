-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.LinAlg
public import SpinLiquid.Proofs.CircuitLocal
public import SpinLiquid.Proofs.Tilings
public import SpinLiquid.Proofs.States

/-! # The tile states are orthonormal

A tile state is a product of a marker on the first 40 spins, six tags on four spins each, and
singlets or fixed values on the remaining 6 or 7 spins. So all inner products factorize.
-/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
variable {N M : ℕ} [NeZero N] [NeZero M]

/-! ### Sums over words factorize -/

/-- A sum over words of length `a + b` of a function of the first `a` letters times a function of
the last `b` letters. -/
theorem tileSum_split {a b : ℕ} (A B : (ℕ → Fin 2) → ℝ)
    (hA : ∀ r r', (∀ i < a, r i = r' i) → A r = A r') :
    ∑ s : Cfg (Fin (a + b)), A (rd s) * B (fun i => rd s (a + i)) =
      (∑ u : Cfg (Fin a), A (rd u)) * ∑ v : Cfg (Fin b), B (rd v) := by
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (Fin.appendEquiv a b) _ _ fun p => ?_
  obtain ⟨u, v⟩ := p
  have h1 : A (rd (Fin.appendEquiv a b (u, v))) = A (rd u) := by
    refine hA _ _ fun i hi => ?_
    have h2 : i < a + b := by omega
    simp only [rd, h2, hi, dite_true]
    exact Fin.append_left u v ⟨i, hi⟩
  have h3 : (fun i => rd (Fin.appendEquiv a b (u, v)) (a + i)) = rd v := by
    funext i
    by_cases hi : i < b
    · have h2 : a + i < a + b := by omega
      simp only [rd, h2, hi, dite_true]
      exact Fin.append_right u v ⟨i, hi⟩
    · have h2 : ¬ a + i < a + b := by omega
      simp only [rd, h2, hi, dite_false]
  rw [h1, h3]

/-- A sum over `m` successive blocks of four letters. -/
theorem tileSum_blocks {m : ℕ} (f : Fin m → (ℕ → Fin 2) → ℝ)
    (hf : ∀ j r r', (∀ i < 4, r i = r' i) → f j r = f j r') :
    ∑ u : Cfg (Fin (4 * m)), ∏ j : Fin m, f j (fun k => rd u (4 * j + k)) =
      ∏ j, ∑ v : Cfg (Fin 4), f j (rd v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := tileSum_split (a := 4 * m) (b := 4)
      (fun r => ∏ j : Fin m, f j.castSucc (fun k => r (4 * j + k))) (f (Fin.last m)) (by
        intro r r' h
        refine Finset.prod_congr rfl fun j _ => hf _ _ _ fun i hi => h _ ?_
        have := j.2
        omega)
    rw [Fin.prod_univ_castSucc, ← ih (fun j => f j.castSucc) (fun j => hf _), ← h]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fin.prod_univ_castSucc]
    rfl

/-! ### The marker -/

theorem tileMarkerRaw_congr {r r' : ℕ → Fin 2} (h : ∀ i < 40, r i = r' i) :
    markerRaw r = markerRaw r' := by
  have h1 : ∀ i : Fin 18, r (evenPos i) = r' (evenPos i) := fun i => h _ (by
    have := i.2
    unfold evenPos; omega)
  have h2 : ∀ i : Fin 18, r (oddPos i) = r' (oddPos i) := fun i => h _ (by
    have := i.2
    unfold oddPos; split_ifs <;> omega)
  unfold markerRaw
  simp only [h1, h2, h 0 (by omega), h 2 (by omega), h 5 (by omega), h 9 (by omega)]

theorem tileMarker_congr {r r' : ℕ → Fin 2} (h : ∀ i < 40, r i = r' i) :
    marker r = marker r' := by
  unfold marker; rw [tileMarkerRaw_congr h]

/-- A word on which the marker does not vanish. -/
def tileWord : Cfg (Fin 40) := fun i =>
  if (i : ℕ) = 0 ∨ (i : ℕ) = 5 ∨ (4 ≤ (i : ℕ) ∧ (i : ℕ) % 2 = 0) then 0 else 1

theorem tileMarkerRaw_word : markerRaw (rd tileWord) = (Nat.factorial 18 : ℝ) := by
  have h1 : ∀ i : Fin 18, rd tileWord (evenPos i) = 0 := by decide
  have h2 : ∀ i : Fin 18, rd tileWord (oddPos i) = 1 := by decide
  have h3 : rd tileWord 0 = 0 := by decide
  have h4 : rd tileWord 2 = 1 := by decide
  have h5 : rd tileWord 5 = 0 := by decide
  have h6 : rd tileWord 9 = 1 := by decide
  have h7 : eps 0 1 = 1 := by simp [eps]
  unfold markerRaw
  simp only [h1, h2, h3, h4, h5, h6, h7, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul]

/-- A sum of squares with a nonzero term is positive. -/
theorem tileSum_sq_pos {ι : Type*} [Fintype ι] (f : ι → ℝ) {w : ι} (h : f w ≠ 0) :
    0 < ∑ s, f s ^ 2 :=
  Finset.sum_pos' (fun s _ => sq_nonneg (f s)) ⟨w, Finset.mem_univ w, by positivity⟩

theorem tileMarkerRaw_word_ne : markerRaw (rd tileWord) ≠ 0 := by
  rw [tileMarkerRaw_word]
  exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)

/-- The normalizing sum of the marker is positive. -/
theorem tileMarkerRaw_pos : 0 < ∑ s : Cfg (Fin 40), markerRaw (rd s) ^ 2 :=
  tileSum_sq_pos (fun s : Cfg (Fin 40) => markerRaw (rd s)) tileMarkerRaw_word_ne

/-- The marker is a unit vector. -/
theorem tileMarker_norm : ∑ s : Cfg (Fin 40), marker (rd s) ^ 2 = 1 := by
  have h := tileMarkerRaw_pos
  simp only [marker, div_pow, Real.sq_sqrt h.le]
  rw [← Finset.sum_div, div_self h.ne']

/-! ### The tags -/

/-- The alternating tensor with integer values. -/
def tileEps (a b : Fin 2) : ℤ := if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

theorem tileEps_cast (a b : Fin 2) : eps a b = (tileEps a b : ℝ) := by
  unfold eps tileEps; split_ifs <;> simp

/-- The tags without their normalization. -/
def tileTag (o : Fin 2) (v : Cfg (Fin 4)) : ℤ :=
  if o = 0 then tileEps (v 0) (v 1) * tileEps (v 2) (v 3)
  else tileEps (v 0) (v 2) * tileEps (v 1) (v 3) + tileEps (v 0) (v 3) * tileEps (v 1) (v 2)

theorem tileTag_zero (v : Cfg (Fin 4)) : tag 0 (rd v) = (tileTag 0 v : ℝ) / 2 := by
  simp only [tag, tileTag, ite_true, tileEps_cast]
  push_cast
  rfl

theorem tileTag_one (v : Cfg (Fin 4)) : tag 1 (rd v) = (tileTag 1 v : ℝ) / Real.sqrt 12 := by
  have h : ¬ (1 : Fin 2) = 0 := by decide
  simp only [tag, tileTag, h, ite_false, tileEps_cast]
  push_cast
  rfl

theorem tileTag_sum (o o' : Fin 2) : ∑ v, tileTag o v * tileTag o' v =
    if o = o' then (if o = 0 then 4 else 12) else 0 := by
  revert o o'; decide

/-- The two tags are orthonormal. -/
theorem tileTag_orthonormal (o o' : Fin 2) :
    ∑ v : Cfg (Fin 4), tag o (rd v) * tag o' (rd v) = if o = o' then 1 else 0 := by
  have h12 : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
  have hs : ∀ (c : ℝ) (o o' : Fin 2), ∑ v : Cfg (Fin 4), (tileTag o v * tileTag o' v : ℝ) / c =
      ((if o = o' then (if o = 0 then 4 else 12) else 0 : ℤ) : ℝ) / c := by
    intro c o o'
    rw [← tileTag_sum, ← Finset.sum_div]
    push_cast
    rfl
  obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
  all_goals obtain rfl | rfl : o' = 0 ∨ o' = 1 := by omega
  all_goals simp only [tileTag_zero, tileTag_one, div_mul_div_comm, hs, h12]
  all_goals norm_num

theorem tileTag_congr (o : Fin 2) {r r' : ℕ → Fin 2} (h : ∀ i < 4, r i = r' i) :
    tag o r = tag o r' := by
  unfold tag
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

/-! ### Singlet pairs with prescribed values on the other sites -/

/-- Singlets on the pairs of a list, and prescribed letters off the list: a unit vector. -/
theorem tilePairs_norm {W : Type*} [Fintype W] [DecidableEq W] : ∀ l : List W, l.Nodup →
    l.length % 2 = 0 → ∀ x : Cfg W,
      ∑ v : Cfg W, (if ∀ i, i ∉ l → v i = x i then pairs (l.map v) ^ 2 else 0) = 1
  | [], _, _, x => by
    rw [Finset.sum_eq_single x]
    · simp [pairs]
    · intro v _ hv
      rw [ite_eq_right]
      exact fun h => hv (funext fun i => h i (by simp))
    · intro h; exact absurd (Finset.mem_univ _) h
  | [_], _, h, _ => by simp at h
  | a :: b :: l, hn, he, x => by
    have he' : l.length % 2 = 0 := by simp only [List.length_cons] at he; omega
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨⟨hab, hal⟩, hbl, hl⟩ := hn
    have key : ∀ v : Cfg W,
        (if ∀ i, i ∉ a :: b :: l → v i = x i then pairs ((a :: b :: l).map v) ^ 2 else 0) =
        ∑ p : Fin 2, ∑ q : Fin 2, eps p q ^ 2 / 2 *
          (if ∀ i, i ∉ l → v i = Function.update (Function.update x a p) b q i then
            pairs (l.map v) ^ 2 else 0) := by
      intro v
      rw [Finset.sum_eq_single (v a), Finset.sum_eq_single (v b)]
      · have hc : (∀ i, i ∉ a :: b :: l → v i = x i) ↔
            ∀ i, i ∉ l → v i = Function.update (Function.update x a (v a)) b (v b) i := by
          constructor
          · intro h i hi
            by_cases hib : i = b
            · subst hib; simp
            by_cases hia : i = a
            · subst hia; simp [hib]
            rw [Function.update_of_ne hib, Function.update_of_ne hia]
            exact h i (by simp [hi, hia, hib])
          · intro h i hi
            simp only [List.mem_cons, not_or] at hi
            have := h i hi.2.2
            rwa [Function.update_of_ne hi.2.1, Function.update_of_ne hi.1] at this
        by_cases h : ∀ i, i ∉ a :: b :: l → v i = x i
        · rw [ite_eq_left h, ite_eq_left (hc.1 h)]
          simp only [List.map_cons, pairs, mul_pow, div_pow]
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        · rw [ite_eq_right h, ite_eq_right fun h' => h (hc.2 h'), mul_zero]
      · intro q _ hq
        rw [ite_eq_right, mul_zero]
        intro h
        have := h b hbl
        rw [Function.update_self] at this
        exact hq this.symm
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro p _ hp
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [ite_eq_right, mul_zero]
        intro h
        have := h a hal
        rw [Function.update_of_ne hab, Function.update_self] at this
        exact hp this.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [key]
    rw [Finset.sum_comm]
    have h1 : ∀ p : Fin 2, ∑ v : Cfg W, ∑ q : Fin 2, eps p q ^ 2 / 2 *
          (if ∀ i, i ∉ l → v i = Function.update (Function.update x a p) b q i then
            pairs (l.map v) ^ 2 else 0) = ∑ q : Fin 2, eps p q ^ 2 / 2 := by
      intro p
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.mul_sum, tilePairs_norm l hl he', mul_one]
    simp only [h1]
    simp only [Fin.sum_univ_two, eps]
    norm_num

/-! ### The last sites of a tile -/

/-- The empty sites among the last `m` sites. -/
def tileEmpty (m : ℕ) (S : Cfg (Fin 6)) : List (Fin m) :=
  (List.finRange m).filter fun j => ∀ h : (j : ℕ) < 6, S ⟨j, h⟩ = 0

open Classical in
/-- The factor of a tile state on its last sites. -/
noncomputable def tileEnd (n : ℕ) (S x : Cfg (Fin 6)) (r : ℕ → Fin 2) : ℝ :=
  if ∀ j : Fin 6, S j = 1 → r j = x j then pairs ((emptyPos n S).map fun i => r (i - 64)) else 0

theorem tileEmpty_map {m : ℕ} (hm : m = 6 ∨ m = 7) (S : Cfg (Fin 6)) (v : Cfg (Fin m)) :
    ((emptyPos (64 + m) S).map fun i => rd v (i - 64)) = (tileEmpty m S).map v := by
  have h : List.range m = (List.finRange m).map Fin.val := by
    obtain rfl | rfl := hm <;> rfl
  unfold emptyPos tileEmpty
  rw [Nat.add_sub_cancel_left, h, List.filter_map, List.map_map, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [rd]

theorem tileEmpty_even {m : ℕ} (hm : m = 6 ∨ m = 7) (S : Cfg (Fin 6))
    (h : ((∑ j, ((S j : Fin 2) : ℕ)) + (64 + m)) % 2 = 0) : (tileEmpty m S).length % 2 = 0 := by
  obtain rfl | rfl := hm
  · revert S; decide +kernel
  · revert S; decide +kernel

theorem tileEnd_norm {m : ℕ} (hm : m = 6 ∨ m = 7) (S x : Cfg (Fin 6))
    (h : ((∑ j, ((S j : Fin 2) : ℕ)) + (64 + m)) % 2 = 0) :
    ∑ v : Cfg (Fin m), tileEnd (64 + m) S x (rd v) ^ 2 = 1 := by
  rw [← tilePairs_norm (tileEmpty m S) ((List.nodup_finRange m).filter _) (tileEmpty_even hm S h)
    fun i => if h : (i : ℕ) < 6 then x ⟨i, h⟩ else 0]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hc : (∀ j : Fin 6, S j = 1 → rd v j = x j) ↔ ∀ i : Fin m, i ∉ tileEmpty m S →
      v i = if h : (i : ℕ) < 6 then x ⟨i, h⟩ else 0 := by
    constructor
    · intro h i hi
      simp only [tileEmpty, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        not_forall] at hi
      obtain ⟨h6, hS⟩ := hi
      have := h ⟨i, h6⟩ (by omega)
      simpa [rd, h6] using this
    · intro h j hj
      have hjm : (j : ℕ) < m := by have := j.2; omega
      have := h ⟨j, hjm⟩ (by
        simp only [tileEmpty, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          not_forall]
        exact ⟨j.2, by simp [hj]⟩)
      simpa [rd, hjm] using this
  unfold tileEnd
  rw [tileEmpty_map hm]
  by_cases h : ∀ j : Fin 6, S j = 1 → rd v j = x j
  · rw [ite_eq_left h, ite_eq_left (hc.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hc.2 h')]; simp

/-! ### The three theorems -/

/-- The real amplitude of `tileIn` as a product of three factors. -/
theorem tileIn_eq (n : ℕ) (p : SlotData n) (s : Cfg (Fin n)) : tileIn n p s =
    ((marker (rd s) * ((∏ j : Fin 6, tag (p.1.1 j) fun k => rd s (40 + (4 * j + k))) *
      tileEnd n p.1.1 p.1.2 fun i => rd s (64 + i)) : ℝ) : ℂ) := by
  have h : ((emptyPos n p.1.1).map fun i => rd s (64 + (i - 64))) =
      (emptyPos n p.1.1).map (rd s) := by
    refine List.map_congr_left fun i hi => ?_
    simp only [emptyPos, List.mem_map] at hi
    obtain ⟨j, _, rfl⟩ := hi
    rw [Nat.add_sub_cancel_left]
  unfold tileIn tileEnd tileAmp
  rw [h]
  simp only [add_assoc]
  split_ifs
  · rw [mul_assoc]
  · simp

theorem tileIn_factor {m : ℕ} (p q : SlotData (40 + (4 * 6 + m))) :
    star (tileIn _ p) ⬝ᵥ tileIn _ q =
      (((∏ j, if p.1.1 j = q.1.1 j then 1 else 0) * ∑ v : Cfg (Fin m),
        tileEnd (40 + (4 * 6 + m)) p.1.1 p.1.2 (rd v) *
          tileEnd (40 + (4 * 6 + m)) q.1.1 q.1.2 (rd v) : ℝ) : ℂ) := by
  have h1 := tileSum_split (a := 40) (b := 4 * 6 + m) (fun r => marker r ^ 2)
    (fun r => (∏ j : Fin 6, tag (p.1.1 j) (fun k => r (4 * j + k)) *
      tag (q.1.1 j) (fun k => r (4 * j + k))) *
      (tileEnd (40 + (4 * 6 + m)) p.1.1 p.1.2 (fun i => r (4 * 6 + i)) *
        tileEnd (40 + (4 * 6 + m)) q.1.1 q.1.2 (fun i => r (4 * 6 + i))))
    (fun r r' h => by rw [tileMarker_congr h])
  have h2 := tileSum_split (a := 4 * 6) (b := m)
    (fun r => ∏ j : Fin 6, tag (p.1.1 j) (fun k => r (4 * j + k)) *
      tag (q.1.1 j) (fun k => r (4 * j + k)))
    (fun r => tileEnd (40 + (4 * 6 + m)) p.1.1 p.1.2 r * tileEnd (40 + (4 * 6 + m)) q.1.1 q.1.2 r)
    (by
      intro r r' h
      refine Finset.prod_congr rfl fun j _ => ?_
      have := j.2
      rw [tileTag_congr (p.1.1 j) fun i hi => h (4 * j + i) (by omega),
        tileTag_congr (q.1.1 j) fun i hi => h (4 * j + i) (by omega)])
  have h3 := tileSum_blocks (fun (j : Fin 6) r => tag (p.1.1 j) r * tag (q.1.1 j) r)
    (fun j r r' h => by rw [tileTag_congr _ h, tileTag_congr _ h])
  simp only [tileTag_orthonormal] at h3
  rw [h3] at h2
  rw [h2, tileMarker_norm, one_mul] at h1
  rw [← h1, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.star_apply, tileIn_eq, tileIn_eq, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  congr 1
  rw [Finset.prod_mul_distrib]
  have h64 : ∀ i, 40 + (4 * 6 + i) = 64 + i := fun i => by omega
  simp only [h64]
  ring

theorem tileIn_orthonormal {n : ℕ} (hn : n = 70 ∨ n = 71) [DecidableEq (SlotData n)] (p q : SlotData n) :
    star (tileIn n p) ⬝ᵥ tileIn n q = if p = q then 1 else 0 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, (m = 6 ∨ m = 7) ∧ n = 40 + (4 * 6 + m) := by
    obtain rfl | rfl := hn
    · exact ⟨6, Or.inl rfl, rfl⟩
    · exact ⟨7, Or.inr rfl, rfl⟩
  rw [tileIn_factor]
  by_cases hS : p.1.1 = q.1.1
  · have h1 : (∏ j, if p.1.1 j = q.1.1 j then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun j _ => ite_eq_left (congrFun hS j)
    rw [h1, one_mul]
    by_cases hx : p.1.2 = q.1.2
    · have hpq : p = q := Subtype.ext (Prod.ext hS hx)
      subst hpq
      have h64 : 40 + (4 * 6 + m) = 64 + m := by omega
      have h2 := tileEnd_norm hm p.1.1 p.1.2 (by rw [← h64]; exact p.2.1)
      rw [← h64] at h2
      simp only [← sq]
      simp [h2]
    · have hpq : p ≠ q := fun h => hx (by rw [h])
      rw [ite_eq_right hpq, Finset.sum_eq_zero, Complex.ofReal_zero]
      intro v _
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
      have hj1 : p.1.1 j = 1 := by
        by_contra h
        have h0 : p.1.1 j = 0 := by omega
        exact hj ((p.2.2 j h0).trans (q.2.2 j (by rw [← hS]; exact h0)).symm)
      unfold tileEnd
      by_cases h : ∀ j : Fin 6, p.1.1 j = 1 → rd v j = p.1.2 j
      · rw [ite_eq_right (c := ∀ j : Fin 6, q.1.1 j = 1 → rd v j = q.1.2 j), mul_zero]
        intro h'
        exact hj ((h j hj1).symm.trans (h' j (by rw [← hS]; exact hj1)))
      · rw [ite_eq_right h, zero_mul]
  · have hpq : p ≠ q := fun h => hS (by rw [h])
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hS
    rw [ite_eq_right hpq, Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), zero_mul,
      Complex.ofReal_zero]

theorem tileCode_tag {n : ℕ} (hn : 64 ≤ n) (S x : Cfg (Fin 6)) (j : Fin 6) :
    codeWord n S x ⟨40 + 4 * j, by omega⟩ = S j := by
  have h : ∃ i : Fin 6, 40 + 4 * (j : ℕ) = 40 + 4 * i := ⟨j, rfl⟩
  have h2 := h.choose_spec
  unfold codeWord
  rw [dite_eq_left h]
  exact congrArg S (Fin.ext (by omega))

theorem tileCode_val {n : ℕ} (hn : 70 ≤ n) (S x : Cfg (Fin 6)) (j : Fin 6) :
    codeWord n S x ⟨64 + j, by omega⟩ = x j := by
  have h0 : ¬ ∃ i : Fin 6, 64 + (j : ℕ) = 40 + 4 * i := by rintro ⟨i, hi⟩; omega
  have h : ∃ i : Fin 6, 64 + (j : ℕ) = 64 + i := ⟨j, rfl⟩
  have h2 := h.choose_spec
  unfold codeWord
  rw [dite_eq_right h0, dite_eq_left h]
  exact congrArg x (Fin.ext (by omega))

theorem tileCode_low {n : ℕ} (S x : Cfg (Fin 6)) (i : ℕ) (hi : i < 40) :
    rd (codeWord n S x) i = 0 := by
  unfold rd codeWord
  split_ifs with h h1 h2
  · obtain ⟨j, hj⟩ := h1; simp only at hj; omega
  · obtain ⟨j, hj⟩ := h2; simp only at hj; omega
  · rfl
  · rfl

theorem tileOut_orthonormal {n : ℕ} (hn : n = 70 ∨ n = 71) [DecidableEq (SlotData n)] (p q : SlotData n) :
    star (tileOut n p) ⬝ᵥ tileOut n q = if p = q then 1 else 0 := by
  have hc : codeWord n p.1.1 p.1.2 = codeWord n q.1.1 q.1.2 ↔ p = q := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    refine Subtype.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · rw [← tileCode_tag (n := n) (by omega) p.1.1 p.1.2 j, h, tileCode_tag (by omega)]
    · rw [← tileCode_val (n := n) (by omega) p.1.1 p.1.2 j, h, tileCode_val (by omega)]
  unfold tileOut
  rw [dotProduct_single, mul_one, Pi.star_apply, Pi.single_apply]
  by_cases h : p = q
  · rw [ite_eq_left h, ite_eq_left (hc.2 h).symm, star_one]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hc.1 h'.symm), star_zero]

theorem tileIn_tileOut {n : ℕ} (hn : n = 70 ∨ n = 71) (p q : SlotData n) :
    star (tileIn n p) ⬝ᵥ tileOut n q = 0 := by
  have h : marker (rd (codeWord n q.1.1 q.1.2)) = 0 := by
    unfold marker markerRaw
    rw [tileCode_low _ _ 0 (by omega), tileCode_low _ _ 2 (by omega)]
    simp [eps]
  unfold tileOut
  rw [dotProduct_single, mul_one, Pi.star_apply, tileIn_eq, h, zero_mul, Complex.ofReal_zero,
    star_zero]

end SpinLiquid
