-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Marker
public import SpinLiquid.Proofs.Tiles
public import SpinLiquid.Proofs.Edges
public import SpinLiquid.Proofs.Lifts

/-! # The decoder maps the four ground states to the reference states -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
variable {N M : ℕ} [NeZero N] [NeZero M]

theorem circuit_eq {K : ℕ} (c : Torus N M → Fin K) :
    circuit gate c = stageOp (gate 6) c * (stageOp (gate 5) c * (stageOp (gate 4) c *
      (stageOp (gate 3) c * (stageOp (gate 2) c * (stageOp (gate 1) c * stageOp (gate 0) c))))) := by
  have h : (List.finRange 7).reverse = [6, 5, 4, 3, 2, 1, 0] := by decide
  rw [circuit, h]
  simp

theorem circuit_st0 (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    {z : Cfg (Edge N M)} (hz : Legal z) {K : ℕ} (c : Torus N M → Fin K) :
    circuit gate c *ᵥ st0 T (coarse T z) = st4 T (coarse T z) := by
  rw [circuit_eq]
  simp only [← Matrix.mulVec_mulVec]
  rw [stage0 hN hM hT, stage1 hN hM hT hz, stage23 hN hM hT hz, stage456 hN hM hT hz]

theorem adjoin_tileState (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) :
    adjoin (Torus N M) *ᵥ tileState T a = st0 T a := by
  classical
  funext s
  rw [adjoin_mulVec, st0]
  by_cases h : ∀ x i, i ≠ 0 → s (x, i) = 0
  · rw [ite_eq_left h, ite_eq_left]
    · rfl
    · refine ⟨funext fun x => h x 1 (by decide), funext fun e => ?_⟩
      exact h e.1 _ (by split_ifs <;> decide)
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨h1, h2⟩
    refine h fun x i hi => ?_
    have h3 := congrFun h1 x
    have h4 := congrFun h2 (x, 0)
    have h5 := congrFun h2 (x, 1)
    simp only [startBits, edgeBits, Pi.zero_apply] at h3 h4 h5
    fin_cases i
    · exact absurd rfl hi
    · exact h3
    · simpa using h4
    · simpa using h5

theorem rowProduct_eq_zero {T : Cfg (Torus N M)} (hT : ¬ Tiling T) :
    ∏ y, rowVec N 70 (fun x => T (x, y)) = 0 := by
  unfold Tiling at hT
  push Not at hT
  obtain ⟨y, hy⟩ := hT
  refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
  rw [rowVec, wordAmp, ite_eq_right hy]
  simp

theorem mem_sector {h : Fin 2 × Fin 2} {z : Cfg (Edge N M)} :
    z ∈ sector N M h ↔ Legal z ∧ wind z = h := by
  classical
  simp [sector]

/-- The number of chains of a sector that lie over the coarse chain of `e`. -/
theorem sum_st4 (hN : 1000 ≤ N) (hM : 1000 ≤ M) {s : Cfg (Reg N M)} (hT : Tiling (startBits s))
    (h : Fin 2 × Fin 2) :
    ∑ z ∈ sector N M h, st4 (startBits s) (coarse (startBits s) z) s =
      if edgeBits s ∈ sector N M h ∧ spinBits s = 0 then
        ((2 ^ freeCount (startBits s) * (Real.sqrt 2)⁻¹ ^ freeCount (startBits s) : ℝ) : ℂ) else 0 := by
  classical
  set T := startBits s
  set e := edgeBits s
  by_cases hs : spinBits s = 0
  swap
  · rw [ite_eq_right fun hc => hs hc.2]
    exact Finset.sum_eq_zero fun z _ => by rw [st4, ite_eq_right fun hc => hs hc.2.2]
  by_cases he : e ∈ sector N M h
  · obtain ⟨hl, hw⟩ := mem_sector.mp he
    rw [ite_eq_left ⟨he, hs⟩]
    have h1 : ∀ z ∈ sector N M h, st4 T (coarse T z) s =
        if coarse T z = coarse T e then (((Real.sqrt 2)⁻¹ ^ freeCount T : ℝ) : ℂ) else 0 := by
      intro z _
      rw [st4]
      exact if_congr ⟨fun hc => hc.2.1.2.symm, fun hc => ⟨rfl, ⟨hl, hc.symm⟩, hs⟩⟩ rfl rfl
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : ((sector N M h).filter fun z => coarse T z = coarse T e).card = 2 ^ freeCount T := by
      rw [← card_fiber hN hM hT hl, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sector]
      refine ⟨fun hc => ⟨hc.1.1, hc.2⟩, fun hc => ⟨⟨hc.1, ?_⟩, hc.2⟩⟩
      rw [← hw]
      exact wind_of_coarse hN hM hT hc.1 hl hc.2
    rw [h2]
    push_cast
    ring
  · rw [ite_eq_right fun hc => he hc.1]
    refine Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := mem_sector.mp hz
    rw [st4, ite_eq_right]
    rintro ⟨-, ⟨hl, hc⟩, -⟩
    exact he (mem_sector.mpr ⟨hl, (wind_of_coarse hN hM hT hl hz1 hc).trans hz2⟩)

/-- The decoder maps the four physical states to the reference states, for every schedule. -/
theorem decoder_psi (hN : 1000 ≤ N) (hM : 1000 ≤ M) (h : Fin 2 × Fin 2) {K : ℕ}
    (c : Torus N M → Fin K) :
    circuit gate c *ᵥ (adjoin (Torus N M) *ᵥ psi N M h) = phi N M h := by
  classical
  funext s
  have h1 : circuit gate c *ᵥ (adjoin (Torus N M) *ᵥ psi N M h) =
      ∑ T : Cfg (Torus N M), (∏ y, rowVec N 70 fun x => T (x, y)) •
        (((Real.sqrt (sector N M h).card)⁻¹ * (Real.sqrt 2)⁻¹ ^ freeCount T : ℝ) : ℂ) •
          ∑ z ∈ sector N M h, st4 T (coarse T z) := by
    rw [psi, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : Tiling T
    · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_sum, Matrix.mulVec_sum]
      congr 2
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [adjoin_tileState, circuit_st0 hN hM hT (mem_sector.mp hz).1]
    · rw [rowProduct_eq_zero hT, zero_smul, zero_smul, Matrix.mulVec_zero, Matrix.mulVec_zero]
  rw [h1, Finset.sum_apply, Finset.sum_eq_single (startBits s)]
  · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [phi]
    by_cases hT : Tiling (startBits s)
    swap
    · have := rowProduct_eq_zero hT
      simp only [startBits] at this ⊢
      rw [this]; ring
    rw [sum_st4 hN hM hT]
    have h2 : (∀ x, s (x, 0) = 0) ↔ spinBits s = 0 := ⟨fun hc => funext hc, fun hc x => congrFun hc x⟩
    have h3 : ((Real.sqrt 2)⁻¹ ^ freeCount (startBits s) *
        (2 ^ freeCount (startBits s) * (Real.sqrt 2)⁻¹ ^ freeCount (startBits s)) : ℝ) = 1 := by
      have h4 : (Real.sqrt 2)⁻¹ * (2 * (Real.sqrt 2)⁻¹) = 1 := by
        have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        have h5 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp
        linarith
      rw [← mul_pow, ← mul_pow, h4, one_pow]
    rw [mul_assoc]
    congr 1
    rw [fineVec]
    by_cases he : edgeBits s ∈ sector N M h
    · by_cases hs : spinBits s = 0
      · rw [ite_eq_left ⟨he, hs⟩, ite_eq_left he, ite_eq_left (h2.mpr hs), mul_one, ← Complex.ofReal_mul,
          mul_assoc, h3, mul_one]
      · rw [ite_eq_right fun hc => hs hc.2, ite_eq_right fun hc => hs (h2.mp hc), mul_zero, mul_zero]
    · rw [ite_eq_right fun hc => he hc.1, ite_eq_right he, mul_zero, zero_mul]
  · intro T _ hT
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun z _ => by rw [st4, ite_eq_right fun hc => hT hc.1.symm], mul_zero,
      mul_zero]
  · intro hc; exact absurd (Finset.mem_univ _) hc

end SpinLiquid
