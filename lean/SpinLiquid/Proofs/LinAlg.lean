-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Model

/-! # Projections, positive matrices, and the exchange gate -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Sum of rank-one projections of an orthonormal family. -/
theorem sum_projection {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → n → ℂ}
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) :
    (∑ i, Matrix.vecMulVec (v i) (star (v i))).IsHermitian ∧
    (∑ i, Matrix.vecMulVec (v i) (star (v i))) * (∑ i, Matrix.vecMulVec (v i) (star (v i))) =
      ∑ i, Matrix.vecMulVec (v i) (star (v i)) ∧
    ∀ x, (∑ i, Matrix.vecMulVec (v i) (star (v i))) *ᵥ x = x ↔ x ∈ Submodule.span ℂ (Set.range v) := by
  have hmul : ∀ x : n → ℂ, (∑ i, Matrix.vecMulVec (v i) (star (v i))) *ᵥ x =
      ∑ i, (star (v i) ⬝ᵥ x) • v i := by
    intro x
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.vecMulVec_mulVec]
    ext k; simp [mul_comm]
  have hfix : ∀ j, (∑ i, Matrix.vecMulVec (v i) (star (v i))) *ᵥ v j = v j := by
    intro j
    rw [hmul, Finset.sum_eq_single j]
    · rw [hv, ite_eq_left rfl, one_smul]
    · intro i _ hi
      rw [hv, ite_eq_right hi, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hspan : ∀ x, x ∈ Submodule.span ℂ (Set.range v) →
      (∑ i, Matrix.vecMulVec (v i) (star (v i))) *ᵥ x = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hfix j
    | zero => exact Matrix.mulVec_zero _
    | add x y _ _ hx hy => rw [Matrix.mulVec_add, hx, hy]
    | smul a x _ hx => rw [Matrix.mulVec_smul, hx]
  have hmem : ∀ x : n → ℂ, (∑ i, Matrix.vecMulVec (v i) (star (v i))) *ᵥ x ∈
      Submodule.span ℂ (Set.range v) := by
    intro x
    rw [hmul]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨?_, ?_, fun x => ⟨fun h => h ▸ hmem x, hspan x⟩⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_vecMulVec, star_star]
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec]
    exact hspan _ (hmem _)

/-- Every subspace has its orthogonal projection matrix. -/
theorem exists_projection (E : Submodule ℂ (n → ℂ)) :
    ∃ P : Matrix n n ℂ, P.IsHermitian ∧ P * P = P ∧ ∀ v, P *ᵥ v = v ↔ v ∈ E := by
  let e := WithLp.linearEquiv 2 ℂ (n → ℂ)
  let F : Submodule ℂ (EuclideanSpace ℂ n) := E.comap e.toLinearMap
  let b := stdOrthonormalBasis ℂ F
  let v : Fin (Module.finrank ℂ F) → n → ℂ := fun i => e (b i : EuclideanSpace ℂ n)
  have hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [← h, Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  obtain ⟨h1, h2, h3⟩ := sum_projection hv
  refine ⟨_, h1, h2, fun x => (h3 x).trans ?_⟩
  have hs : Submodule.span ℂ (Set.range v) = E := by
    have h := b.toBasis.span_eq
    have h' := congrArg (Submodule.map (e.toLinearMap ∘ₗ F.subtype)) h
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_comp,
      Submodule.range_subtype] at h'
    have h4 : Submodule.map e.toLinearMap F = E :=
      Submodule.map_comap_eq_of_surjective e.surjective E
    rw [h4] at h'
    rw [← h']
    congr 2
  rw [hs]

/-- A Hermitian projection is positive. -/
theorem projection_posSemidef {P : Matrix n n ℂ} (h : P.IsHermitian) (h2 : P * P = P) :
    P.PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [h.eq, h2] at this

theorem one_sub_projection {P : Matrix n n ℂ} (h : P.IsHermitian) (h2 : P * P = P) :
    (1 - P).IsHermitian ∧ (1 - P) * (1 - P) = 1 - P := by
  refine ⟨Matrix.isHermitian_one.sub h, ?_⟩
  rw [sub_mul, mul_sub, mul_sub, h2]
  simp

/-- Two matrices with the same action on vectors are equal. -/
theorem ext_mulVec {m : Type*} {A B : Matrix m n ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext_of_mulVec_single fun _ => h _

/-- A positive contraction is dominated by each projection whose range contains its range. -/
theorem contraction_le_projection {C h : Matrix n n ℂ} (hC : C.PosSemidef)
    (hC1 : (1 - C).PosSemidef) (hh : h.IsHermitian) (hh2 : h * h = h)
    (hran : ∀ v, h *ᵥ (C *ᵥ v) = C *ᵥ v) : (h - C).PosSemidef := by
  have h1 : h * C = C := ext_mulVec fun v => by rw [← Matrix.mulVec_mulVec, hran]
  have h2 : C * h = C := by
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, hh.eq, hC.1.eq] at this
  have h3 : h - C = hᴴ * (1 - C) * h := by
    rw [hh.eq, mul_sub, mul_one, h1, sub_mul, hh2, h2]
  rw [h3]
  exact hC1.conjTranspose_mul_mul_same h

/-- The compression of a projection by an isometry is a positive contraction. -/
theorem compress_projection {m : Type*} [Fintype m] [DecidableEq m] {D : Matrix m n ℂ}
    (hD : Dᴴ * D = 1) {g : Matrix m m ℂ} (hg : g.IsHermitian) (hg2 : g * g = g) :
    (Dᴴ * g * D).PosSemidef ∧ (1 - Dᴴ * g * D).PosSemidef := by
  refine ⟨(projection_posSemidef hg hg2).conjTranspose_mul_mul_same D, ?_⟩
  obtain ⟨h1, h2⟩ := one_sub_projection hg hg2
  have h3 : 1 - Dᴴ * g * D = Dᴴ * (1 - g) * D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hD]
  rw [h3]
  exact (projection_posSemidef h1 h2).conjTranspose_mul_mul_same D

/-- If `0 ≤ C` and `⟨v, C v⟩ = 0` then `C v = 0`. -/
theorem PosSemidef.mulVec_eq_zero {C : Matrix n n ℂ} (hC : C.PosSemidef) {v : n → ℂ}
    (h : star v ⬝ᵥ (C *ᵥ v) = 0) : C *ᵥ v = 0 :=
  hC.dotProduct_mulVec_zero_iff.mp h

theorem norm_sq_projection {P : Matrix n n ℂ} (h : P.IsHermitian) (h2 : P * P = P) (v : n → ℂ) :
    star v ⬝ᵥ (P *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
  rw [Matrix.star_mulVec, h.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h2]

/-- A quadratic form bound `H ≥ g (1 - P)` with `H P = 0` controls the zero space and the spectrum. -/
theorem gap_of_bound {H P : Matrix n n ℂ} {g : ℝ} (hg : 0 < g) (hH : H.IsHermitian)
    (hP : P.IsHermitian) (hP2 : P * P = P) (hHP : H * P = 0)
    (hb : (H - (g : ℂ) • (1 - P)).PosSemidef) :
    (∀ v, H *ᵥ v = 0 ↔ P *ᵥ v = v) ∧ ∀ r ∈ spectrum ℝ H, r = 0 ∨ g ≤ r := by
  obtain ⟨hQ, hQ2⟩ := one_sub_projection hP hP2
  have hform : ∀ v : n → ℂ, 0 ≤ star v ⬝ᵥ (H *ᵥ v) - (g : ℂ) * (star v ⬝ᵥ ((1 - P) *ᵥ v)) := by
    intro v
    have := hb.dotProduct_mulVec_nonneg v
    rwa [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at this
  have hPH : P * H = 0 := by
    have := congrArg Matrix.conjTranspose hHP
    rwa [Matrix.conjTranspose_mul, hP.eq, hH.eq, Matrix.conjTranspose_zero] at this
  constructor
  · intro v
    constructor
    · intro hv
      have h1 := hform v
      rw [hv, dotProduct_zero, zero_sub, neg_nonneg, norm_sq_projection hQ hQ2] at h1
      have h2 : (0 : ℂ) ≤ star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) := dotProduct_star_self_nonneg _
      have h3 : star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) = 0 := by
        have hg' : (0 : ℂ) < (g : ℂ) := by exact_mod_cast hg
        have h4 := le_antisymm h1 (mul_nonneg hg'.le h2)
        exact (mul_eq_zero.mp h4).resolve_left hg'.ne'
      have h5 := dotProduct_star_self_eq_zero.mp h3
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h5
      exact h5.symm
    · intro hv
      rw [← hv, Matrix.mulVec_mulVec, hHP, Matrix.zero_mulVec]
  · intro r hr
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    refine Or.inr ?_
    rw [hH.spectrum_real_eq_range_eigenvalues] at hr
    obtain ⟨i, rfl⟩ := hr
    set v : n → ℂ := ⇑(hH.eigenvectorBasis i) with hvdef
    have hv : H *ᵥ v = (hH.eigenvalues i : ℂ) • v := by
      have := hH.mulVec_eigenvectorBasis i
      rw [this]; ext k; simp [v]
    have hv0 : v ≠ 0 := by
      intro h0
      apply hH.eigenvectorBasis.toBasis.ne_zero i
      ext k
      simpa [v] using congrFun h0 k
    have hPv : P *ᵥ v = 0 := by
      have h1 : P *ᵥ (H *ᵥ v) = 0 := by rw [Matrix.mulVec_mulVec, hPH, Matrix.zero_mulVec]
      rw [hv, Matrix.mulVec_smul] at h1
      exact (smul_eq_zero.mp h1).resolve_left (by exact_mod_cast hr0)
    have h1 := hform v
    rw [hv, dotProduct_smul, Matrix.sub_mulVec, Matrix.one_mulVec, hPv, sub_zero, smul_eq_mul,
      ← sub_mul] at h1
    have h2 : (0 : ℂ) < star v ⬝ᵥ v := by
      refine lt_of_le_of_ne (dotProduct_star_self_nonneg v) fun h => hv0 ?_
      exact dotProduct_star_self_eq_zero.mp h.symm
    have h3 : (0 : ℂ) ≤ (hH.eigenvalues i : ℂ) - g := le_of_mul_le_mul_right (by simpa using h1) h2
    have h4 : (0 : ℝ) ≤ hH.eigenvalues i - g := by exact_mod_cast h3
    linarith

/-- For commuting projections `∑ g ≥ 1 - ∏ (1 - g)`, and the product is a projection that
commutes with everything that commutes with the `g i`. -/
theorem commuting_gap_aux {ι : Type*} [DecidableEq ι] {g : ι → Matrix n n ℂ}
    (hg : ∀ i, (g i).IsHermitian) (hg2 : ∀ i, g i * g i = g i) (hc : ∀ i j, g i * g j = g j * g i)
    (s : Finset ι) : ∃ R : Matrix n n ℂ, R.IsHermitian ∧ R * R = R ∧ (∀ i ∈ s, g i * R = 0) ∧
      (∀ A : Matrix n n ℂ, (∀ i ∈ s, A * g i = g i * A) → A * R = R * A) ∧
      (∑ i ∈ s, g i - (1 - R)).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Matrix.isHermitian_one, by simp, by simp, by simp, by simpa using Matrix.PosSemidef.zero⟩
  | insert i s hi ih =>
    obtain ⟨R, hR, hR2, hz, hcR, hpos⟩ := ih
    have hiR : g i * R = R * g i := hcR (g i) fun j _ => hc i j
    obtain ⟨hQ, hQ2⟩ := one_sub_projection (hg i) (hg2 i)
    obtain ⟨hS, hS2⟩ := one_sub_projection hR hR2
    have hQR : (1 - g i) * R = R * (1 - g i) := by rw [sub_mul, mul_sub, hiR, one_mul, mul_one]
    refine ⟨(1 - g i) * R, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hR.eq, hQ.eq, hQR]
    · calc (1 - g i) * R * ((1 - g i) * R) = (1 - g i) * (R * (1 - g i)) * R := by simp only [mul_assoc]
        _ = ((1 - g i) * (1 - g i)) * (R * R) := by rw [← hQR]; simp only [mul_assoc]
        _ = (1 - g i) * R := by rw [hQ2, hR2]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [← mul_assoc, mul_sub, mul_one, hg2, sub_self, zero_mul]
      · rw [← mul_assoc, mul_sub, mul_one, hc j i, sub_mul, mul_assoc, hz j hj, mul_zero, sub_zero]
    · intro A hA
      have h1 := hcR A fun j hj => hA j (Finset.mem_insert_of_mem hj)
      have h2 := hA i (Finset.mem_insert_self _ _)
      calc A * ((1 - g i) * R) = (A * (1 - g i)) * R := by rw [mul_assoc]
        _ = ((1 - g i) * A) * R := by congr 1; rw [mul_sub, sub_mul, h2, mul_one, one_mul]
        _ = (1 - g i) * R * A := by rw [mul_assoc, h1, mul_assoc]
    · have hprod : (g i * (1 - R)).PosSemidef := by
        have h1 : g i * (1 - R) = (1 - R) * g i := by rw [mul_sub, sub_mul, hiR, one_mul, mul_one]
        have h2 : (g i * (1 - R)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hS.eq, (hg i).eq, h1]
        refine projection_posSemidef h2 ?_
        calc g i * (1 - R) * (g i * (1 - R)) = g i * ((1 - R) * g i) * (1 - R) := by simp only [mul_assoc]
          _ = (g i * g i) * ((1 - R) * (1 - R)) := by rw [← h1]; simp only [mul_assoc]
          _ = _ := by rw [hg2, hS2]
      have h3 : ∑ j ∈ insert i s, g j - (1 - (1 - g i) * R) =
          (∑ j ∈ s, g j - (1 - R)) + g i * (1 - R) := by
        rw [Finset.sum_insert hi, sub_mul, mul_sub, one_mul, mul_one]; abel
      rw [h3]
      exact hpos.add hprod

/-- Commuting projections: the sum is at least one minus the projection on the common kernel.
Here `Q` is any projection such that each vector killed by all `g i` is fixed by `Q`. -/
theorem commuting_gap {ι : Type*} [Fintype ι] {g : ι → Matrix n n ℂ}
    (hg : ∀ i, (g i).IsHermitian) (hg2 : ∀ i, g i * g i = g i) (hc : ∀ i j, g i * g j = g j * g i)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (hker : ∀ v, (∀ i, g i *ᵥ v = 0) → Q *ᵥ v = v) : (∑ i, g i - (1 - Q)).PosSemidef := by
  classical
  obtain ⟨R, hR, hR2, hz, -, hpos⟩ := commuting_gap_aux hg hg2 hc Finset.univ
  have hle : (Q - R).PosSemidef := by
    refine contraction_le_projection (projection_posSemidef hR hR2) ?_ hQ hQ2 fun v => ?_
    · obtain ⟨h1, h2⟩ := one_sub_projection hR hR2
      exact projection_posSemidef h1 h2
    · refine hker _ fun i => ?_
      rw [Matrix.mulVec_mulVec, hz i (Finset.mem_univ _), Matrix.zero_mulVec]
  have h3 : ∑ i, g i - (1 - Q) = (∑ i, g i - (1 - R)) + (Q - R) := by abel
  rw [h3]
  exact hpos.add hle

section swap
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] {v w : ι → Vec X}

theorem swapGate_mulVec (v w : ι → Vec X) (x : Vec X) :
    swapGate v w *ᵥ x = x - ∑ i, (star (v i - w i) ⬝ᵥ x) • (v i - w i) := by
  rw [swapGate, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.vecMulVec_mulVec]
  ext k; simp [mul_comm]

theorem swapGate_conjTranspose : (swapGate v w)ᴴ = swapGate v w := by
  rw [swapGate, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_vecMulVec, star_star]

theorem swapGate_apply_left (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hvw : ∀ i j, star (v i) ⬝ᵥ w j = 0) (i : ι) : swapGate v w *ᵥ v i = w i := by
  have hwv : ∀ i j, star (w i) ⬝ᵥ v j = 0 := fun i j => by
    have := congrArg star (hvw j i)
    rwa [star_zero, Matrix.star_dotProduct, star_star, ] at this
  rw [swapGate_mulVec, Finset.sum_eq_single i]
  · rw [star_sub, sub_dotProduct, hv, ite_eq_left rfl, hwv, sub_zero, one_smul, sub_sub_cancel]
  · intro j _ hj
    rw [star_sub, sub_dotProduct, hv, ite_eq_right hj, hwv, sub_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem swapGate_apply_orth {x : Vec X} (hv : ∀ i, star (v i) ⬝ᵥ x = 0)
    (hw : ∀ i, star (w i) ⬝ᵥ x = 0) : swapGate v w *ᵥ x = x := by
  rw [swapGate_mulVec, Finset.sum_eq_zero, sub_zero]
  intro i _
  rw [star_sub, sub_dotProduct, hv, hw, sub_zero, zero_smul]

theorem swapGate_mul_self (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hw : ∀ i j, star (w i) ⬝ᵥ w j = if i = j then 1 else 0) (hvw : ∀ i j, star (v i) ⬝ᵥ w j = 0) :
    swapGate v w * swapGate v w = 1 := by
  have hwv : ∀ i j, star (w i) ⬝ᵥ v j = 0 := fun i j => by
    have := congrArg star (hvw j i)
    rwa [star_zero, Matrix.star_dotProduct, star_star] at this
  have hd : ∀ i j, star (v i - w i) ⬝ᵥ (v j - w j) = if i = j then 2 else 0 := fun i j => by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hv, hw, hvw, hwv]
    split_ifs <;> norm_num
  refine ext_mulVec fun x => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, swapGate_mulVec v w (swapGate v w *ᵥ x),
    swapGate_mulVec v w x]
  have h1 : ∀ i, star (v i - w i) ⬝ᵥ (x - ∑ j, (star (v j - w j) ⬝ᵥ x) • (v j - w j)) =
      -(star (v i - w i) ⬝ᵥ x) := fun i => by
    rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single i]
    · rw [dotProduct_smul, hd, ite_eq_left rfl, smul_eq_mul]; ring
    · intro j _ hj
      rw [dotProduct_smul, hd, ite_eq_right (Ne.symm hj), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [h1, neg_smul, Finset.sum_neg_distrib]
  abel
end swap

end SpinLiquid
