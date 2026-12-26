-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.LinAlg
public import SpinLiquid.Proofs.CircuitLocal
public import SpinLiquid.Proofs.Tilings
public import SpinLiquid.Proofs.States
public import SpinLiquid.Proofs.TileStates

/-! # The marker: shifted markers are orthogonal, and stage 0 records the start bits -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
variable {N M : ℕ} [NeZero N] [NeZero M]

/-- The marker is a unit vector. -/
theorem marker_norm : ∑ s : Cfg (Fin 40), marker (rd s) ^ 2 = 1 := tileMarker_norm

/-! ### The gate that tests the marker is a reflection -/

/-- The sign between two bits: `1` if they agree and `-1` if not. -/
def markerSign (a b : Fin 2) : ℝ := if a = b then 1 else -1

theorem markerSign_comm (a b : Fin 2) : markerSign a b = markerSign b a := by
  unfold markerSign; simp only [eq_comm]

theorem markerSign_sum (a b : Fin 2) :
    ∑ c : Fin 2, markerSign a c * markerSign c b = 2 * markerSign a b := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals simp [markerSign, Fin.sum_univ_two]
  all_goals norm_num

/-- The entries of the marker gate. -/
theorem markerGate_apply (s t : Cfg (Fin 40 ⊕ Unit)) : markerGate s t = (if s = t then 1 else 0) -
    ((marker (rd (s ∘ Sum.inl)) * marker (rd (t ∘ Sum.inl)) *
      markerSign (s (Sum.inr ())) (t (Sum.inr ())) : ℝ) : ℂ) := rfl

/-- A sum over the 40 spins and the bit. -/
theorem markerSum_split (G : Cfg (Fin 40) → Fin 2 → ℂ) :
    ∑ v : Cfg (Fin 40 ⊕ Unit), G (v ∘ Sum.inl) (v (Sum.inr ())) = ∑ b, ∑ w, G w b := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ((Equiv.sumArrowEquivProdArrow (Fin 40) Unit (Fin 2)).trans
    ((Equiv.refl _).prodCongr (Equiv.funUnique Unit (Fin 2)))) _ _ fun v => rfl

theorem markerGate_conjTranspose : markerGateᴴ = markerGate := by
  ext s t
  rw [Matrix.conjTranspose_apply, markerGate_apply, markerGate_apply, star_sub]
  congr 1
  · by_cases h : s = t
    · rw [ite_eq_left h, ite_eq_left h.symm, star_one]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, star_zero]
  · rw [Complex.star_def, Complex.conj_ofReal, markerSign_comm, mul_comm (marker (rd (t ∘ _)))]

theorem markerGate_mul_self : markerGate * markerGate = 1 := by
  let V : Op (Fin 40 ⊕ Unit) := fun s t => ((marker (rd (s ∘ Sum.inl)) *
    marker (rd (t ∘ Sum.inl)) * markerSign (s (Sum.inr ())) (t (Sum.inr ())) : ℝ) : ℂ)
  have hV : markerGate = 1 - V := by
    ext s t
    rw [markerGate_apply, Matrix.sub_apply, Matrix.one_apply]
  have hVV : V * V = V + V := by
    ext s t
    have h := markerSum_split fun w b => ((marker (rd (s ∘ Sum.inl)) * marker (rd w) *
      markerSign (s (Sum.inr ())) b : ℝ) : ℂ) * ((marker (rd w) * marker (rd (t ∘ Sum.inl)) *
      markerSign b (t (Sum.inr ())) : ℝ) : ℂ)
    rw [Matrix.mul_apply, Matrix.add_apply]
    refine h.trans ?_
    have h1 : ∀ b : Fin 2, ∑ w : Cfg (Fin 40), ((marker (rd (s ∘ Sum.inl)) * marker (rd w) *
        markerSign (s (Sum.inr ())) b : ℝ) : ℂ) * ((marker (rd w) * marker (rd (t ∘ Sum.inl)) *
        markerSign b (t (Sum.inr ())) : ℝ) : ℂ) =
        ((marker (rd (s ∘ Sum.inl)) * marker (rd (t ∘ Sum.inl)) *
          (markerSign (s (Sum.inr ())) b * markerSign b (t (Sum.inr ()))) : ℝ) : ℂ) := by
      intro b
      have h2 : marker (rd (s ∘ Sum.inl)) * marker (rd (t ∘ Sum.inl)) *
          (markerSign (s (Sum.inr ())) b * markerSign b (t (Sum.inr ()))) =
          ∑ w : Cfg (Fin 40), marker (rd (s ∘ Sum.inl)) * marker (rd (t ∘ Sum.inl)) *
          (markerSign (s (Sum.inr ())) b * markerSign b (t (Sum.inr ()))) * marker (rd w) ^ 2 := by
        rw [← Finset.mul_sum, marker_norm, mul_one]
      rw [h2, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by ring)
    rw [Finset.sum_congr rfl fun b _ => h1 b, ← Complex.ofReal_sum, ← Finset.mul_sum,
      markerSign_sum]
    change _ = ((_ : ℝ) : ℂ) + ((_ : ℝ) : ℂ)
    rw [← Complex.ofReal_add]
    exact congrArg Complex.ofReal (by ring)
  rw [hV, sub_mul, mul_sub, mul_sub, hVV, one_mul, mul_one, one_mul]
  abel

/-! ### Exchanging two spins of a marker -/

/-- Even positions of the symmetric block. -/
theorem marker_even {n : ℕ} (h1 : 4 ≤ n) (h2 : n ≤ 38) (h3 : n % 2 = 0) :
    ∃ i : Fin 18, evenPos i = n :=
  ⟨⟨(n - 4) / 2, by omega⟩, by unfold evenPos; dsimp only; omega⟩

/-- Odd positions of the symmetric block. -/
theorem marker_odd {n : ℕ} (h : n = 1 ∨ n = 3 ∨ n = 7 ∨ (11 ≤ n ∧ n ≤ 39 ∧ n % 2 = 1)) :
    ∃ i : Fin 18, oddPos i = n := by
  obtain rfl | rfl | rfl | ⟨h1, h2, h3⟩ := h
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · refine ⟨⟨(n - 5) / 2, by omega⟩, ?_⟩
    unfold oddPos
    dsimp only
    split_ifs <;> omega

theorem marker_evenPos_bounds (i : Fin 18) :
    4 ≤ evenPos i ∧ evenPos i ≤ 38 ∧ evenPos i % 2 = 0 := by
  have := i.2
  unfold evenPos; omega

theorem marker_oddPos_bounds (i : Fin 18) : oddPos i ≤ 39 ∧ oddPos i % 2 = 1 ∧
    oddPos i ≠ 5 ∧ oddPos i ≠ 9 := by
  have := i.2
  unfold oddPos; split_ifs <;> omega

theorem marker_evenPos_inj : Function.Injective evenPos := by
  intro i j h
  unfold evenPos at h
  exact Fin.ext (by omega)

theorem marker_oddPos_inj : Function.Injective oddPos := by
  intro i j h
  unfold oddPos at h
  refine Fin.ext ?_
  split_ifs at h <;> omega

theorem marker_eps_symm (a b : Fin 2) : eps a b = - eps b a := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals simp [eps]

/-- A relation for the marker before normalization passes to the marker. -/
theorem marker_of_raw {r r' : ℕ → Fin 2} {c : ℝ} (h : markerRaw r' = c * markerRaw r) :
    marker r' = c * marker r := by
  unfold marker; rw [h, mul_div_assoc]

theorem marker_swap_zero_two (r : ℕ → Fin 2) :
    marker (r ∘ Equiv.swap 0 2) = (-1) * marker r := by
  refine marker_of_raw ?_
  have h1 : ∀ i, Equiv.swap 0 2 (evenPos i) = evenPos i := fun i => by
    have := marker_evenPos_bounds i
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h2 : ∀ i, Equiv.swap 0 2 (oddPos i) = oddPos i := fun i => by
    have := marker_oddPos_bounds i
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h3 : Equiv.swap 0 2 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h4 : Equiv.swap 0 2 9 = 9 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  simp only [markerRaw, Function.comp_apply, h1, h2, h3, h4, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  rw [marker_eps_symm (r 2)]
  ring

theorem marker_swap_five_nine (r : ℕ → Fin 2) :
    marker (r ∘ Equiv.swap 5 9) = (-1) * marker r := by
  refine marker_of_raw ?_
  have h1 : ∀ i, Equiv.swap 5 9 (evenPos i) = evenPos i := fun i => by
    have := marker_evenPos_bounds i
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h2 : ∀ i, Equiv.swap 5 9 (oddPos i) = oddPos i := fun i => by
    have := marker_oddPos_bounds i
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h3 : Equiv.swap 5 9 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h4 : Equiv.swap 5 9 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  simp only [markerRaw, Function.comp_apply, h1, h2, h3, h4, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  rw [marker_eps_symm (r 9)]
  ring

/-- The marker is symmetric in the even positions of the block. -/
theorem marker_swap_even (i j : Fin 18) (r : ℕ → Fin 2) :
    marker (r ∘ Equiv.swap (evenPos i) (evenPos j)) = 1 * marker r := by
  refine marker_of_raw ?_
  have hi := marker_evenPos_bounds i
  have hj := marker_evenPos_bounds j
  have h1 : ∀ k, Equiv.swap (evenPos i) (evenPos j) (evenPos k) = evenPos (Equiv.swap i j k) :=
    fun k => (marker_evenPos_inj.map_swap i j k).symm
  have h2 : ∀ k, Equiv.swap (evenPos i) (evenPos j) (oddPos k) = oddPos k := fun k => by
    have := marker_oddPos_bounds k
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h3 : ∀ n, n = 0 ∨ n = 2 ∨ n = 5 ∨ n = 9 →
      Equiv.swap (evenPos i) (evenPos j) n = n := fun n hn =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  simp only [markerRaw, Function.comp_apply, h1, h2, h3 0 (by omega), h3 2 (by omega),
    h3 5 (by omega), h3 9 (by omega), one_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _ fun p => rfl

/-- The marker is symmetric in the odd positions of the block. -/
theorem marker_swap_odd (i j : Fin 18) (r : ℕ → Fin 2) :
    marker (r ∘ Equiv.swap (oddPos i) (oddPos j)) = 1 * marker r := by
  refine marker_of_raw ?_
  have hi := marker_oddPos_bounds i
  have hj := marker_oddPos_bounds j
  have h1 : ∀ k, Equiv.swap (oddPos i) (oddPos j) (oddPos k) = oddPos (Equiv.swap i j k) :=
    fun k => (marker_oddPos_inj.map_swap i j k).symm
  have h2 : ∀ k, Equiv.swap (oddPos i) (oddPos j) (evenPos k) = evenPos k := fun k => by
    have := marker_evenPos_bounds k
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h3 : ∀ n, n = 0 ∨ n = 2 ∨ n = 5 ∨ n = 9 →
      Equiv.swap (oddPos i) (oddPos j) n = n := fun n hn =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  simp only [markerRaw, Function.comp_apply, h1, h2, h3 0 (by omega), h3 2 (by omega),
    h3 5 (by omega), h3 9 (by omega), one_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun p => ?_
  refine Fintype.prod_equiv (Equiv.swap i j) _ _ fun k => ?_
  simp

/-- Shifted markers: for each distance from 1 to 37 there are two spins such that their exchange
changes the sign of one marker and fixes the other one. -/
theorem marker_shift {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 37) : ∃ α β : ℕ,
    (t + α < 40 ∧ t + β < 40) ∧ (∀ r, marker (r ∘ Equiv.swap α β) = (-1) * marker r) ∧
      ∀ r, marker (r ∘ Equiv.swap (t + α) (t + β)) = 1 * marker r := by
  have he : ∀ m n : ℕ, (4 ≤ m ∧ m ≤ 38 ∧ m % 2 = 0) → (4 ≤ n ∧ n ≤ 38 ∧ n % 2 = 0) →
      ∀ r, marker (r ∘ Equiv.swap m n) = 1 * marker r := by
    rintro m n ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ r
    obtain ⟨i, rfl⟩ := marker_even a1 a2 a3
    obtain ⟨j, rfl⟩ := marker_even b1 b2 b3
    exact marker_swap_even i j r
  have ho : ∀ m n : ℕ, (m = 1 ∨ m = 3 ∨ m = 7 ∨ (11 ≤ m ∧ m ≤ 39 ∧ m % 2 = 1)) →
      (n = 1 ∨ n = 3 ∨ n = 7 ∨ (11 ≤ n ∧ n ≤ 39 ∧ n % 2 = 1)) →
      ∀ r, marker (r ∘ Equiv.swap m n) = 1 * marker r := by
    intro m n a b r
    obtain ⟨i, rfl⟩ := marker_odd a
    obtain ⟨j, rfl⟩ := marker_odd b
    exact marker_swap_odd i j r
  by_cases h : t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9
  · refine ⟨5, 9, by omega, marker_swap_five_nine, ?_⟩
    by_cases hp : t % 2 = 0
    · exact ho _ _ (by omega) (by omega)
    · exact he _ _ (by omega) (by omega)
  · refine ⟨0, 2, by omega, marker_swap_zero_two, ?_⟩
    by_cases hp : t % 2 = 0
    · exact he _ _ (by omega) (by omega)
    · exact ho _ _ (by omega) (by omega)

/-! ### The marker factor of a coded state -/

omit [NeZero N] [NeZero M] in
theorem marker_right_inj (x : Torus N M) {i j : ℕ} (hi : i < N) (hj : j < N)
    (h : right x i = right x j) : i = j := by
  have h1 : ((i : ℕ) : ZMod N) = j := add_left_cancel (congrArg Prod.fst h)
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1

/-- The factors of a tile state after the marker do not depend on the first 40 spins. -/
theorem marker_tail_congr {n : ℕ} (hn : 64 ≤ n) (S : Cfg (Fin 6)) {r r' : ℕ → Fin 2}
    (h : ∀ i, 40 ≤ i → i < n → r i = r' i) :
    (∏ j : Fin 6, tag (S j) fun k => r (40 + 4 * j + k)) * pairs ((emptyPos n S).map r) =
      (∏ j : Fin 6, tag (S j) fun k => r' (40 + 4 * j + k)) * pairs ((emptyPos n S).map r') := by
  have h1 : (emptyPos n S).map r = (emptyPos n S).map r' := by
    refine List.map_congr_left fun i hi => ?_
    simp only [emptyPos, List.mem_map, List.mem_filter, List.mem_range] at hi
    obtain ⟨j, ⟨hj, _⟩, rfl⟩ := hi
    exact h _ (by omega) (by omega)
  rw [h1]
  congr 1
  refine Finset.prod_congr rfl fun j _ => tileTag_congr _ fun k hk => ?_
  have := j.2
  exact h _ (by omega) (by omega)

/-- A coded state is the marker of a tile times a factor that does not depend on the marker
spins of this tile. -/
theorem marker_factor (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    (a : Cfg (Edge N M)) {x : Torus N M} (hx : T x = 1) : ∃ R : Cfg (Torus N M) → ℝ,
      (∀ s s', (∀ v, (∀ k < 40, v ≠ right x k) → s v = s' v) → R s = R s') ∧
      ∀ s, tileState T a s = ((marker (fun i => s (right x i)) * R s : ℝ) : ℂ) := by
  classical
  refine ⟨fun s => ((∏ j : Fin 6, tag (occ T a x j) fun k => s (right x (40 + 4 * j + k))) *
      pairs ((emptyPos (tlen T x) (occ T a x)).map fun i => s (right x i))) *
      (∏ y ∈ Finset.univ.erase x,
        if T y = 1 then tileAmp (tlen T y) (occ T a y) fun i => s (right y i) else 1) *
      ∏ e : Edge N M, if Active T e ∧ a e = 1 then
        eps (s (valSite (end1 T e))) (s (valSite (end2 T e))) / Real.sqrt 2 else 1, ?_, ?_⟩
  · intro s s' h
    have key : ∀ y i, T y = 1 → i < tlen T y → (y ≠ x ∨ 40 ≤ i) →
        s (right y i) = s' (right y i) := by
      intro y i hy hi hne
      refine h _ fun k hk he => ?_
      have hb := (tiling_tlen_bounds T x).1
      have h1 := (site_unique hN hT (right y i)).2 y i hy hi rfl
      have h2 := (site_unique hN hT (right y i)).2 x k hx (by omega) he.symm
      obtain hne | hne := hne
      · exact hne (h1.1.trans h2.1.symm)
      · have := h1.2.trans h2.2.symm
        omega
    have hval : ∀ p : Torus N M × Fin 6, T p.1 = 1 → s (valSite p) = s' (valSite p) := by
      intro p hp
      have hb := (tiling_tlen_bounds T p.1).1
      have := p.2.2
      exact key _ _ hp (by omega) (Or.inr (by omega))
    dsimp only
    congr 1
    · congr 1
      · exact marker_tail_congr (r := fun i => s (right x i)) (r' := fun i => s' (right x i))
          (by have := (tiling_tlen_bounds T x).1; omega) _ fun i h1 h2 => key x i hx h2 (Or.inr h1)
      · refine Finset.prod_congr rfl fun y hy => ?_
        by_cases hTy : T y = 1
        · rw [ite_eq_left hTy, ite_eq_left hTy]
          have hb := (tiling_tlen_bounds T y).1
          have hs : ∀ i < tlen T y, s (right y i) = s' (right y i) := fun i hi =>
            key y i hTy hi (Or.inl (Finset.ne_of_mem_erase hy))
          unfold tileAmp
          rw [mul_assoc, mul_assoc, tileMarker_congr (r := fun i => s (right y i))
            (r' := fun i => s' (right y i)) fun i hi => hs i (by omega)]
          congr 1
          exact marker_tail_congr (r := fun i => s (right y i)) (r' := fun i => s' (right y i))
            (by omega) _ fun i _ h2 => hs i h2
        · rw [ite_eq_right hTy, ite_eq_right hTy]
    · refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : Active T e ∧ a e = 1
      · have hends := (ends_spec hN hM hT).1 e he.1
        rw [ite_eq_left he, ite_eq_left he, hval _ hends.1, hval _ hends.2]
      · rw [ite_eq_right he, ite_eq_right he]
  · intro s
    unfold tileState
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), ite_eq_left hx]
    unfold tileAmp
    ring

/-! ### Testing the marker at a site -/

/-- The 40 spins that are tested at `x`. -/
def markerSites (x : Torus N M) : Fin 40 → Torus N M := fun i => right x i

omit [NeZero N] [NeZero M] in
theorem markerSites_inj (hN : 1000 ≤ N) (x : Torus N M) :
    Function.Injective (markerSites x) := fun i j h =>
  Fin.ext (marker_right_inj x (by omega) (by omega) h)

/-- Overlap of the marker at `x` with a coded state, where the spins off the marker are `σ`. -/
noncomputable def markerOverlap (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) (x : Torus N M)
    (σ : Cfg (Torus N M)) : ℂ :=
  ∑ w : Cfg (Fin 40), (marker (rd w) : ℂ) * tileState T a (glue (markerSites x) σ w)

/-- At a start the marker is there. -/
theorem marker_present (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    (a : Cfg (Edge N M)) {x : Torus N M} (hx : T x = 1) (σ : Cfg (Torus N M)) :
    (marker (rd (σ ∘ markerSites x)) : ℂ) * markerOverlap T a x σ = tileState T a σ := by
  obtain ⟨R, hR, hS⟩ := marker_factor hN hM hT a hx
  have hinj := markerSites_inj hN x
  have hm : ∀ s : Cfg (Torus N M),
      marker (fun i => s (right x i)) = marker (rd (s ∘ markerSites x)) := by
    intro s
    refine tileMarker_congr fun i hi => ?_
    simp only [rd, hi, dite_true]
    rfl
  have h1 : ∀ w : Cfg (Fin 40), (marker (rd w) : ℂ) * tileState T a (glue (markerSites x) σ w) =
      ((marker (rd w) ^ 2 * R σ : ℝ) : ℂ) := by
    intro w
    rw [hS, hm, glue_comp hinj, hR (glue (markerSites x) σ w) σ, ← Complex.ofReal_mul]
    · congr 1
      ring
    · intro v hv
      refine glue_of_notMem _ _ ?_
      rintro ⟨i, rfl⟩
      exact hv i i.2 rfl
  unfold markerOverlap
  rw [Finset.sum_congr rfl fun w _ => h1 w, ← Complex.ofReal_sum, ← Finset.sum_mul, marker_norm,
    one_mul, hS, hm, Complex.ofReal_mul]

theorem marker_rd_swap {α β : ℕ} (hα : α < 40) (hβ : β < 40) (w : Cfg (Fin 40)) :
    rd (w ∘ Equiv.swap (⟨α, hα⟩ : Fin 40) ⟨β, hβ⟩) = rd w ∘ Equiv.swap α β := by
  funext n
  by_cases hn : n < 40
  · have h1 : Equiv.swap α β n = (Equiv.swap (⟨α, hα⟩ : Fin 40) ⟨β, hβ⟩ ⟨n, hn⟩ : Fin 40) :=
      (Fin.val_injective.map_swap (⟨α, hα⟩ : Fin 40) ⟨β, hβ⟩ ⟨n, hn⟩).symm
    simp only [Function.comp_apply, h1]
    simp only [rd, hn, Fin.is_lt, dite_true, Function.comp_apply, Fin.eta]
  · have h1 : Equiv.swap α β n = n := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    simp only [Function.comp_apply, h1]
    simp only [rd, hn, dite_false]

/-- If the exchange of two sites changes the sign of exactly one of the tested marker and the
marker of a tile, then the overlap is zero. -/
theorem marker_kill (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    (a : Cfg (Edge N M)) {x p : Torus N M} (hp : T p = 1) {α β α' β' : ℕ} (hα : α < 40)
    (hβ : β < 40) (hα' : α' < 40) (hβ' : β' < 40) (h1 : right p α = right x α')
    (h2 : right p β = right x β') {c c' : ℝ}
    (hc : ∀ r, marker (r ∘ Equiv.swap α β) = c * marker r)
    (hc' : ∀ r, marker (r ∘ Equiv.swap α' β') = c' * marker r) (hcc : c' * c = -1)
    (σ : Cfg (Torus N M)) : markerOverlap T a x σ = 0 := by
  obtain ⟨R, hR, hS⟩ := marker_factor hN hM hT a hp
  have hinj := markerSites_inj hN x
  -- the exchange on the tested spins is the exchange of two sites of the torus
  have hg : ∀ w : Cfg (Fin 40),
      glue (markerSites x) σ (w ∘ Equiv.swap (⟨α', hα'⟩ : Fin 40) ⟨β', hβ'⟩) =
        glue (markerSites x) σ w ∘ Equiv.swap (right p α) (right p β) := by
    intro w
    funext v
    have e1 : right p α = markerSites x ⟨α', hα'⟩ := h1
    have e2 : right p β = markerSites x ⟨β', hβ'⟩ := h2
    rw [Function.comp_apply, e1, e2]
    by_cases hv : v ∈ Set.range (markerSites x)
    · obtain ⟨k, rfl⟩ := hv
      rw [glue_apply hinj, ← hinj.map_swap, glue_apply hinj]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hv ⟨_, h.symm⟩) (fun h => hv ⟨_, h.symm⟩),
        glue_of_notMem _ _ hv, glue_of_notMem _ _ hv]
  -- the coded state gets the sign of the marker of its tile
  have hs : ∀ s : Cfg (Torus N M),
      tileState T a (s ∘ Equiv.swap (right p α) (right p β)) = (c : ℂ) * tileState T a s := by
    intro s
    have e1 : marker (fun i => (s ∘ Equiv.swap (right p α) (right p β)) (right p i)) =
        c * marker (fun i => s (right p i)) := by
      rw [← hc]
      refine tileMarker_congr fun i hi => ?_
      simp only [Function.comp_apply]
      congr 1
      by_cases hiα : i = α
      · rw [hiα, Equiv.swap_apply_left, Equiv.swap_apply_left]
      by_cases hiβ : i = β
      · rw [hiβ, Equiv.swap_apply_right, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne hiα hiβ, Equiv.swap_apply_of_ne_of_ne
        (fun h => hiα (marker_right_inj p (by omega) (by omega) h))
        (fun h => hiβ (marker_right_inj p (by omega) (by omega) h))]
    have e2 : R (s ∘ Equiv.swap (right p α) (right p β)) = R s := by
      refine hR _ _ fun v hv => ?_
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (hv α hα) (hv β hβ)]
    rw [hS, hS, e1, e2, ← Complex.ofReal_mul, mul_assoc]
  have h3 : markerOverlap T a x σ = -markerOverlap T a x σ := by
    unfold markerOverlap
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv
      ((Equiv.swap (⟨α', hα'⟩ : Fin 40) ⟨β', hβ'⟩).arrowCongr (Equiv.refl (Fin 2))) _ _ fun w => ?_
    have e : (Equiv.swap (⟨α', hα'⟩ : Fin 40) ⟨β', hβ'⟩).arrowCongr (Equiv.refl (Fin 2)) w =
        w ∘ Equiv.swap (⟨α', hα'⟩ : Fin 40) ⟨β', hβ'⟩ := by
      funext k
      simp [Equiv.arrowCongr]
    have hcc' : (c' : ℂ) * c = -1 := by
      rw [← Complex.ofReal_mul, hcc]; simp
    rw [e, hg, hs, marker_rd_swap, hc', Complex.ofReal_mul]
    linear_combination ((marker (rd w) : ℂ) * tileState T a (glue (markerSites x) σ w)) * hcc'
  exact self_eq_neg.mp h3

/-- At a site that is not a start the marker is not there. -/
theorem marker_absent (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    (a : Cfg (Edge N M)) {x : Torus N M} (hx : T x ≠ 1) (σ : Cfg (Torus N M)) :
    markerOverlap T a x σ = 0 := by
  have hstart := tiling_start_spec hT x
  have hpos : right (start T x) (back T x) = x := tiling_right_start T x
  have hlt := tiling_back_lt hT x
  have hlen := (tiling_tlen_bounds T (start T x)).2
  have ht : 1 ≤ back T x := by
    by_contra h
    have h0 : back T x = 0 := by omega
    rw [h0, tiling_right_zero] at hpos
    exact hx (hpos ▸ hstart)
  by_cases h37 : back T x ≤ 37
  · -- compare with the marker of the tile that contains `x`
    obtain ⟨α, β, ⟨h1, h2⟩, h3, h4⟩ := marker_shift ht h37
    refine marker_kill hN hM hT a hstart h1 h2 (by omega) (by omega) ?_ ?_ h4 h3 (by norm_num) σ
    · rw [← tiling_right_right, hpos]
    · rw [← tiling_right_right, hpos]
  · -- compare with the marker of the next tile
    obtain ⟨d, hd⟩ : ∃ d, tlen T (start T x) = back T x + d := ⟨_, by
      rw [Nat.add_sub_cancel' hlt.le]⟩
    have hnext : T (right x d) = 1 := by
      have h := (tiling_tlen_spec hT hstart).1
      rwa [hd, ← tiling_right_right, hpos] at h
    obtain ⟨α, β, ⟨h1, h2⟩, h3, h4⟩ := marker_shift (t := d) (by omega) (by omega)
    exact marker_kill hN hM hT a hnext (by omega) (by omega) h1 h2 (tiling_right_right _ _ _)
      (tiling_right_right _ _ _) h3 h4 (by norm_num) σ

/-! ### The gates of stage 0 -/

/-- The registers of the gate at `x`. -/
def markerRegs (x : Torus N M) : Fin 40 ⊕ Unit → Reg N M :=
  Sum.elim (fun i : Fin 40 => (right x i, 0)) fun _ => (x, 1)

omit [NeZero N] [NeZero M] in
theorem markerRegs_inj (hN : 1000 ≤ N) (x : Torus N M) : Function.Injective (markerRegs x) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (markerSites_inj hN x (congrArg Prod.fst h))
  · exact absurd (congrArg Prod.snd h) (by simp [markerRegs])
  · exact absurd (congrArg Prod.snd h) (by simp [markerRegs])
  · rfl

omit [NeZero N] [NeZero M] in
theorem marker_spinBits_glue (hN : 1000 ≤ N) (x : Torus N M) (s : Cfg (Reg N M))
    (v : Cfg (Fin 40 ⊕ Unit)) : spinBits (glue (markerRegs x) s v) =
      glue (markerSites x) (spinBits s) (v ∘ Sum.inl) := by
  funext y
  by_cases hy : y ∈ Set.range (markerSites x)
  · obtain ⟨i, rfl⟩ := hy
    rw [glue_apply (markerSites_inj hN x)]
    exact glue_apply (markerRegs_inj hN x) s v (Sum.inl i)
  · rw [glue_of_notMem _ _ hy]
    refine glue_of_notMem _ _ ?_
    rintro ⟨i | i, hi⟩
    · exact hy ⟨i, congrArg Prod.fst hi⟩
    · exact absurd (congrArg Prod.snd hi) (by simp [markerRegs])

omit [NeZero N] [NeZero M] in
theorem marker_startBits_glue (hN : 1000 ≤ N) (x : Torus N M) (s : Cfg (Reg N M))
    (v : Cfg (Fin 40 ⊕ Unit)) : startBits (glue (markerRegs x) s v) x = v (Sum.inr ()) ∧
      ∀ y, y ≠ x → startBits (glue (markerRegs x) s v) y = startBits s y := by
  refine ⟨glue_apply (markerRegs_inj hN x) s v (Sum.inr ()), fun y hy => ?_⟩
  refine glue_of_notMem _ _ ?_
  rintro ⟨i | i, hi⟩
  · exact absurd (congrArg Prod.snd hi) (by simp [markerRegs])
  · exact hy (congrArg Prod.fst hi).symm

omit [NeZero N] [NeZero M] in
theorem marker_edgeBits_glue (x : Torus N M) (s : Cfg (Reg N M)) (v : Cfg (Fin 40 ⊕ Unit)) :
    edgeBits (glue (markerRegs x) s v) = edgeBits s := by
  funext e
  refine glue_of_notMem _ _ ?_
  rintro ⟨i | i, hi⟩
  all_goals
    have h := congrArg Prod.snd hi
    simp only [markerRegs, Sum.elim_inl, Sum.elim_inr] at h
    split_ifs at h <;> exact absurd h (by decide)

open Classical in
/-- The state after the gates at the sites of `D`: their start bits are recorded. -/
noncomputable def markerState (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) (D : Finset (Torus N M)) :
    Vec (Reg N M) := fun s =>
  if startBits s = (fun y => if y ∈ D then T y else 0) ∧ edgeBits s = 0 then
    tileState T a (spinBits s) else 0

/-- All bits except the start bit at `x` have the values after the gates at the sites of `D`. -/
def markerRest (T : Cfg (Torus N M)) (D : Finset (Torus N M)) (x : Torus N M)
    (s : Cfg (Reg N M)) : Prop :=
  (∀ y, y ≠ x → startBits s y = if y ∈ D then T y else 0) ∧ edgeBits s = 0

open Classical in
/-- The start bit at `x` stands apart. -/
theorem markerState_eq (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) (D : Finset (Torus N M))
    (x : Torus N M) (s : Cfg (Reg N M)) : markerState T a D s =
      if startBits s x = (if x ∈ D then T x else 0) ∧ markerRest T D x s then
        tileState T a (spinBits s) else 0 := by
  unfold markerState
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨congrFun h1 x, fun y _ => congrFun h1 y, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨funext fun y => ?_, h3⟩
    by_cases hy : y = x
    · subst hy; exact h1
    · exact h2 y hy

/-- One gate of stage 0 records one start bit. -/
theorem marker_gate (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    (a : Cfg (Edge N M)) (D : Finset (Torus N M)) (x : Torus N M) (hxD : x ∉ D) :
    gate 0 x *ᵥ markerState T a D = markerState T a (insert x D) := by
  classical
  have hinj := markerRegs_inj hN x
  funext s
  change (push (markerRegs x) markerGate *ᵥ markerState T a D) s = _
  have hrest : markerRest T (insert x D) x s ↔ markerRest T D x s := by
    unfold markerRest
    refine and_congr_left fun _ => forall_congr' fun y => forall_congr' fun hy => ?_
    simp only [Finset.mem_insert, hy, false_or]
  have hglue : ∀ v, markerState T a D (glue (markerRegs x) s v) =
      if v (Sum.inr ()) = 0 ∧ markerRest T D x s then
        tileState T a (glue (markerSites x) (spinBits s) (v ∘ Sum.inl)) else 0 := by
    intro v
    obtain ⟨h1, h2⟩ := marker_startBits_glue hN x s v
    rw [markerState_eq T a D x, marker_spinBits_glue hN, h1, ite_eq_right hxD]
    refine if_congr (and_congr_right fun _ => ?_) rfl rfl
    unfold markerRest
    rw [marker_edgeBits_glue]
    exact and_congr_left fun _ => forall_congr' fun y => forall_congr' fun hy => by rw [h2 y hy]
  have hfirst : ∑ v, (if s ∘ markerRegs x = v then (1 : ℂ) else 0) *
      markerState T a D (glue (markerRegs x) s v) = markerState T a D s := by
    rw [Finset.sum_eq_single (s ∘ markerRegs x)]
    · rw [ite_eq_left rfl, one_mul, glue_self hinj]
    · intro v _ hv
      rw [ite_eq_right fun h => hv h.symm, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsecond : ∑ v : Cfg (Fin 40 ⊕ Unit), ((marker (rd ((s ∘ markerRegs x) ∘ Sum.inl)) *
      marker (rd (v ∘ Sum.inl)) *
      markerSign ((s ∘ markerRegs x) (Sum.inr ())) (v (Sum.inr ())) : ℝ) : ℂ) *
      markerState T a D (glue (markerRegs x) s v) =
      if markerRest T D x s then (markerSign (startBits s x) 0 : ℂ) *
        ((marker (rd (spinBits s ∘ markerSites x)) : ℂ) * markerOverlap T a x (spinBits s))
        else 0 := by
    simp only [hglue]
    rw [markerSum_split fun w b => ((marker (rd ((s ∘ markerRegs x) ∘ Sum.inl)) *
      marker (rd w) * markerSign ((s ∘ markerRegs x) (Sum.inr ())) b : ℝ) : ℂ) *
      if b = 0 ∧ markerRest T D x s then
        tileState T a (glue (markerSites x) (spinBits s) w) else 0]
    have h10 : ¬ (1 : Fin 2) = 0 := by decide
    rw [Fin.sum_univ_two]
    simp only [h10, false_and, ite_false, mul_zero, Finset.sum_const_zero, add_zero, true_and]
    by_cases hE : markerRest T D x s
    · simp only [hE, ite_true]
      unfold markerOverlap
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have e1 : (s ∘ markerRegs x) ∘ Sum.inl = spinBits s ∘ markerSites x := rfl
      have e2 : (s ∘ markerRegs x) (Sum.inr ()) = startBits s x := rfl
      rw [e1, e2]
      push_cast
      ring
    · simp only [hE, ite_false, mul_zero, Finset.sum_const_zero]
  rw [push_mulVec hinj]
  simp only [markerGate_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hfirst, hsecond, markerState_eq T a D x, markerState_eq T a (insert x D) x,
    ite_eq_right hxD, ite_eq_left (Finset.mem_insert_self x D)]
  simp only [hrest]
  by_cases hE : markerRest T D x s
  · simp only [hE, and_true, ite_true]
    by_cases hx : T x = 1
    · rw [marker_present hN hM hT a hx, hx]
      obtain h | h : startBits s x = 0 ∨ startBits s x = 1 := by omega
      · simp [h, markerSign]
      · simp [h, markerSign]
    · have hx0 : T x = 0 := by omega
      rw [marker_absent hN hM hT a hx, hx0, mul_zero, mul_zero, sub_zero]
  · simp only [hE, and_false, ite_false, sub_zero]

/-- Stage 0 records the start bits of every coded state, in every order of the gates. -/
theorem stage0 (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    (a : Cfg (Edge N M)) {K : ℕ} (c : Torus N M → Fin K) :
    stageOp (gate 0) c *ᵥ st0 T a = st1 T a := by
  have h := stageOp_mulVec (gate 0) c (markerState T a) fun D x hx =>
    marker_gate hN hM hT a D x hx
  have h0 : markerState T a ∅ = st0 T a := by
    funext s
    simp only [markerState, st0, Finset.notMem_empty, ite_false]
    rfl
  have h1 : markerState T a Finset.univ = st1 T a := by
    funext s
    simp only [markerState, st1, Finset.mem_univ, ite_true]
  rwa [h0, h1] at h

end SpinLiquid
