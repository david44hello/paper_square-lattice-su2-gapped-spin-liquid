-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Deform
public import SpinLiquid.Proofs.RowGap

/-! # From the row Hamiltonians to one-site penalties -/

@[expose] public section
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator ContDiff
namespace SpinLiquid
set_option linter.unusedSectionVars false

/-- The reference Hamiltonian. -/
noncomputable def refHam (w : ℕ) (K : ℕ) : Family K := fun N M _ _ _ =>
  ∑ k, ∑ x : Torus N M, refTerm (rowPen w) k x

/-- The reference Hamiltonian with one-site penalties on the start bits. -/
noncomputable def plainHam (K : ℕ) : Family K := fun N M _ _ _ =>
  ∑ x : Torus N M, (onePenalty ((x, 1) : Reg N M) + vertexTerm x + faceTerm x + resetTerm x)

/-! ### A Hamiltonian with one zero vector and a gap -/

/-- `r` is a normalized zero vector of `B`, and `B` is at least `g` off `r`. -/
structure RowsGap {W : Type*} [Fintype W] [DecidableEq W] (g : ℝ) (B : Op W) (r : Vec W) : Prop where
  unit : star r ⬝ᵥ r = 1
  kill : B *ᵥ r = 0
  bound : (B - (g : ℂ) • (1 - Matrix.vecMulVec r (star r))).PosSemidef

section gap
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem rows_compl_kill {u : Vec W} (h : star u ⬝ᵥ u = 1) :
    (1 - Matrix.vecMulVec u (star u)) *ᵥ u = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, h]
  simp

/-- The projection off a unit vector. -/
theorem rows_compl_gap {u : Vec W} (h : star u ⬝ᵥ u = 1) :
    RowsGap 1 (1 - Matrix.vecMulVec u (star u)) u := by
  refine ⟨h, rows_compl_kill h, ?_⟩
  rw [Complex.ofReal_one, one_smul, sub_self]
  exact Matrix.PosSemidef.zero

theorem RowsGap.mono {g g' : ℝ} {B : Op W} {r : Vec W} (h : RowsGap g B r) (hg : g' ≤ g) :
    RowsGap g' B r := by
  refine ⟨h.unit, h.kill, ?_⟩
  obtain ⟨h1, h2⟩ := unit_projection h.unit
  obtain ⟨h3, h4⟩ := one_sub_projection h1 h2
  have h5 := h.bound.add ((projection_posSemidef h3 h4).smul
    (show (0 : ℂ) ≤ ((g - g' : ℝ) : ℂ) by exact_mod_cast sub_nonneg.mpr hg))
  convert h5 using 1
  push_cast
  module

end gap

/-! ### Products of states on disjoint sets of sites -/

section product
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {W : Type*} [Fintype W] [DecidableEq W]

/-- The sites of the part `i`. -/
def rowsPart (e : (Σ i, X i) ≃ W) (i : ι) (x : X i) : W := e ⟨i, x⟩

/-- The product of the states `u i` on the parts of `W`. -/
noncomputable def rowsProd (e : (Σ i, X i) ≃ W) (u : ∀ i, Vec (X i)) : Vec W := fun s =>
  ∏ i, u i (s ∘ rowsPart e i)

theorem rowsPart_injective (e : (Σ i, X i) ≃ W) (i : ι) : Function.Injective (rowsPart e i) := by
  intro x y h
  have h1 := e.injective h
  simpa using h1

theorem rowsPart_disjoint (e : (Σ i, X i) ≃ W) {i j : ι} (h : i ≠ j) :
    Disjoint (Set.range (rowsPart e i)) (Set.range (rowsPart e j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact h (congrArg Sigma.fst (e.injective hy)).symm

theorem rowsPart_glue (e : (Σ i, X i) ≃ W) {i j : ι} (h : j ≠ i) (s : Cfg W) (r : Cfg (X i)) :
    glue (rowsPart e i) s r ∘ rowsPart e j = s ∘ rowsPart e j := by
  funext x
  exact glue_of_notMem _ _ fun hc => Set.disjoint_left.mp (rowsPart_disjoint e h.symm) hc ⟨x, rfl⟩

/-- Configurations as families of configurations of the parts. -/
def rowsCut (e : (Σ i, X i) ≃ W) : Cfg W ≃ ∀ i, Cfg (X i) where
  toFun s i := s ∘ rowsPart e i
  invFun w y := w (e.symm y).1 (e.symm y).2
  left_inv s := funext fun y => congrArg s (e.apply_symm_apply y)
  right_inv w := funext fun i => funext fun x =>
    congrArg (fun p : Σ i, X i => w p.1 p.2) (e.symm_apply_apply ⟨i, x⟩)

theorem rowsProd_unit (e : (Σ i, X i) ≃ W) {u : ∀ i, Vec (X i)} (hu : ∀ i, star (u i) ⬝ᵥ u i = 1) :
    star (rowsProd e u) ⬝ᵥ rowsProd e u = 1 := by
  simp only [dotProduct, Pi.star_apply]
  have h1 : ∀ s : Cfg W, star (rowsProd e u s) * rowsProd e u s =
      ∏ i, star (u i (rowsCut e s i)) * u i (rowsCut e s i) := by
    intro s
    rw [rowsProd, star_prod, ← Finset.prod_mul_distrib]
    rfl
  simp only [h1]
  rw [Equiv.sum_comp (rowsCut e) fun w => ∏ i, star (u i (w i)) * u i (w i),
    ← Fintype.prod_sum fun i (r : Cfg (X i)) => star (u i r) * u i r]
  exact Finset.prod_eq_one fun i _ => hu i

/-- A vector that is fixed by the projections of all parts is fixed by the projection on the
product state. -/
theorem rowsProd_fix (e : (Σ i, X i) ≃ W) {u : ∀ i, Vec (X i)} (hu : ∀ i, star (u i) ⬝ᵥ u i = 1)
    {v : Vec W} (h : ∀ i, push (rowsPart e i) (Matrix.vecMulVec (u i) (star (u i))) *ᵥ v = v) :
    Matrix.vecMulVec (rowsProd e u) (star (rowsProd e u)) *ᵥ v = v := by
  classical
  -- exchanging one part
  have h1 : ∀ i (s : Cfg W) (r : Cfg (X i)),
      v s * u i r = v (glue (rowsPart e i) s r) * u i (s ∘ rowsPart e i) := by
    intro i s r
    have h2 := congrFun (h i) s
    have h3 := congrFun (h i) (glue (rowsPart e i) s r)
    rw [push_mulVec (rowsPart_injective e i)] at h2 h3
    rw [glue_comp (rowsPart_injective e i)] at h3
    simp only [glue_glue (rowsPart_injective e i), Matrix.vecMulVec_apply, mul_assoc] at h2 h3
    rw [← Finset.mul_sum] at h2 h3
    rw [← h2, ← h3]; ring
  -- exchanging all parts
  have h4 : ∀ (S : Finset ι) (s t : Cfg W), (∀ w, (∀ i ∈ S, ∀ x, w ≠ rowsPart e i x) → s w = t w) →
      v s * ∏ i ∈ S, u i (t ∘ rowsPart e i) = v t * ∏ i ∈ S, u i (s ∘ rowsPart e i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro s t hst
      have : s = t := funext fun r => hst r fun _ hy => absurd hy (Finset.notMem_empty _)
      rw [this]
    | insert i S hi ih =>
      intro s t hst
      let q := glue (rowsPart e i) s (t ∘ rowsPart e i)
      have hq : ∀ j ∈ S, q ∘ rowsPart e j = s ∘ rowsPart e j := fun j hj =>
        rowsPart_glue e (by rintro rfl; exact hi hj) _ _
      have h5 := ih q t fun w hw => by
        by_cases hr : w ∈ Set.range (rowsPart e i)
        · obtain ⟨x, rfl⟩ := hr
          exact glue_apply (rowsPart_injective e i) _ _ _
        · rw [show q w = s w from glue_of_notMem _ _ hr]
          refine hst w fun j hj x => ?_
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact fun hc => hr ⟨x, hc.symm⟩
          · exact hw j hj x
      have h6 := h1 i s (t ∘ rowsPart e i)
      rw [Finset.prod_insert hi, Finset.prod_insert hi, ← mul_assoc, h6]
      have h7 : ∏ j ∈ S, u j (q ∘ rowsPart e j) = ∏ j ∈ S, u j (s ∘ rowsPart e j) :=
        Finset.prod_congr rfl fun j hj => by rw [hq j hj]
      rw [h7] at h5
      calc v q * u i (s ∘ rowsPart e i) * ∏ j ∈ S, u j (t ∘ rowsPart e j)
          = (v q * ∏ j ∈ S, u j (t ∘ rowsPart e j)) * u i (s ∘ rowsPart e i) := by ring
        _ = _ := by rw [h5]; ring
  funext s
  have h8 : ∀ t : Cfg W, Matrix.vecMulVec (rowsProd e u) (star (rowsProd e u)) s t * v t =
      v s * (star (rowsProd e u t) * rowsProd e u t) := by
    intro t
    have h9 := h4 Finset.univ s t fun w hw => by
      obtain ⟨⟨i, x⟩, rfl⟩ := e.surjective w
      exact absurd rfl (hw i (Finset.mem_univ _) x)
    rw [Matrix.vecMulVec_apply, Pi.star_apply]
    calc rowsProd e u s * star (rowsProd e u t) * v t
        = star (rowsProd e u t) * (v t * rowsProd e u s) := by ring
      _ = star (rowsProd e u t) * (v s * rowsProd e u t) := by
          congr 1
          exact h9.symm
      _ = _ := by ring
  rw [Matrix.mulVec, dotProduct]
  simp only [h8]
  rw [← Finset.mul_sum]
  have h11 := rowsProd_unit e hu
  simp only [dotProduct, Pi.star_apply] at h11
  rw [h11, mul_one]

/-- Gapped Hamiltonians on the parts add up to a gapped Hamiltonian. -/
theorem rowsProd_gap (e : (Σ i, X i) ≃ W) {u : ∀ i, Vec (X i)} {B : ∀ i, Op (X i)} {g : ℝ}
    (hg : 0 ≤ g) (h : ∀ i, RowsGap g (B i) (u i)) :
    RowsGap g (∑ i, push (rowsPart e i) (B i)) (rowsProd e u) := by
  have hf := rowsPart_injective e
  have hu := fun i => (h i).unit
  refine ⟨rowsProd_unit e hu, ?_, ?_⟩
  · rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i _ => (push_mulVec_eq_zero (hf i) _ _).mpr fun s => ?_
    have h1 : (fun r => rowsProd e u (glue (rowsPart e i) s r)) =
        (∏ j ∈ Finset.univ.erase i, u j (s ∘ rowsPart e j)) • u i := by
      funext r
      rw [rowsProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), glue_comp (hf i),
        Finset.prod_congr rfl fun j hj => by rw [rowsPart_glue e (Finset.ne_of_mem_erase hj)],
        mul_comm]
      rfl
    rw [h1, Matrix.mulVec_smul, (h i).kill, smul_zero]
  · obtain ⟨hU, hU2⟩ := unit_projection (rowsProd_unit e hu)
    let P : ι → Op W := fun i => push (rowsPart e i) (Matrix.vecMulVec (u i) (star (u i)))
    have hP : ∀ i, (P i).IsHermitian ∧ P i * P i = P i := fun i =>
      push_projection (hf i) (unit_projection (hu i))
    have h1 := commuting_gap (g := fun i => 1 - P i)
      (fun i => (one_sub_projection (hP i).1 (hP i).2).1)
      (fun i => (one_sub_projection (hP i).1 (hP i).2).2) (fun i j => by
        have h6 : P i * P j = P j * P i := by
          by_cases hij : i = j
          · rw [hij]
          · exact push_commute (hf _) (hf _) (rowsPart_disjoint e hij) _ _
        simp only [sub_mul, mul_sub, one_mul, mul_one, h6]
        abel) hU hU2 (fun v hv => rowsProd_fix e hu fun i => by
          have := hv i
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
          exact this.symm)
    have h2 : (∑ i, (push (rowsPart e i) (B i) - (g : ℂ) • (1 - P i))).PosSemidef := by
      refine Matrix.posSemidef_sum _ fun i _ => ?_
      have h4 := push_posSemidef (hf i) (h i).bound
      rwa [push_sub, push_smul, push_sub, push_one (hf i)] at h4
    have h8 := h2.add (h1.smul (show (0 : ℂ) ≤ (g : ℂ) by exact_mod_cast hg))
    convert h8 using 1
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
    module

end product

/-! ### Rows together with the vertex, face and reset terms -/

/-- Two estimates off two commuting projections give one estimate off their product. -/
theorem rows_join {n : Type*} [Fintype n] [DecidableEq n] {A B Q₁ Q₂ : Matrix n n ℂ} {g : ℝ}
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (h₁ : Q₁.IsHermitian ∧ Q₁ * Q₁ = Q₁)
    (h₂ : Q₂.IsHermitian ∧ Q₂ * Q₂ = Q₂) (hc : Q₁ * Q₂ = Q₂ * Q₁)
    (hA : (A - (g : ℂ) • (1 - Q₁)).PosSemidef) (hB : (B - (1 - Q₂)).PosSemidef) :
    (A + B - (g : ℂ) • (1 - Q₁ * Q₂)).PosSemidef := by
  obtain ⟨hS₁, hS₁'⟩ := one_sub_projection h₁.1 h₁.2
  obtain ⟨hS₂, hS₂'⟩ := one_sub_projection h₂.1 h₂.2
  have hcross : ((1 - Q₁) * (1 - Q₂)).PosSemidef := by
    have hc' : (1 - Q₁) * (1 - Q₂) = (1 - Q₂) * (1 - Q₁) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hc]
      abel
    refine projection_posSemidef ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hS₁.eq, hS₂.eq, hc']
    · calc (1 - Q₁) * (1 - Q₂) * ((1 - Q₁) * (1 - Q₂))
          = (1 - Q₁) * ((1 - Q₂) * (1 - Q₁)) * (1 - Q₂) := by simp only [mul_assoc]
        _ = ((1 - Q₁) * (1 - Q₁)) * ((1 - Q₂) * (1 - Q₂)) := by rw [← hc']; simp only [mul_assoc]
        _ = _ := by rw [hS₁', hS₂']
  have hfinal := ((hA.add hB).add ((projection_posSemidef hS₂ hS₂').smul
    (show (0 : ℂ) ≤ ((1 - g : ℝ) : ℂ) by exact_mod_cast sub_nonneg.mpr hg1))).add (hcross.smul
      (show (0 : ℂ) ≤ (g : ℂ) by exact_mod_cast hg))
  convert hfinal using 1
  have hc1 : ((1 - g : ℝ) : ℂ) = 1 - (g : ℂ) := by push_cast; ring
  rw [hc1, sub_smul, one_smul]
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  module

/-- Four orthonormal zero vectors and a quadratic form bound give `FourGap`. -/
theorem rows_fourGap_of {W : Type*} [Fintype W] [DecidableEq W] {g : ℝ} {H : Op W}
    {v : Fin 2 × Fin 2 → Vec W} (hv : ∀ p q, star (v p) ⬝ᵥ v q = if p = q then 1 else 0)
    (hk : ∀ p, H *ᵥ v p = 0)
    (hb : (H - (g : ℂ) • (1 - ∑ p, Matrix.vecMulVec (v p) (star (v p)))).PosSemidef) :
    FourGap g H (∑ p, Matrix.vecMulVec (v p) (star (v p))) := by
  obtain ⟨h1, h2, h3⟩ := sum_projection hv
  refine ⟨h1, h2, ?_, ?_, hb⟩
  · have h4 : LinearMap.range (∑ p, Matrix.vecMulVec (v p) (star (v p))).mulVecLin =
        Submodule.span ℂ (Set.range v) := by
      ext x
      rw [LinearMap.mem_range]
      constructor
      · rintro ⟨y, rfl⟩
        refine (h3 _).mp ?_
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h2]
      · exact fun hx => ⟨x, by rw [Matrix.mulVecLin_apply]; exact (h3 x).mpr hx⟩
    rw [h4, finrank_span_eq_card (linearIndependent_of_orthonormal hv)]
    simp
  · rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Matrix.mul_vecMulVec, hk, Matrix.zero_vecMulVec]

section torus
variable {N M : ℕ} [NeZero N] [NeZero M]

/-- The torus as the union of its rows. -/
def rowsTorus (N M : ℕ) : (Σ _ : ZMod M, ZMod N) ≃ Torus N M :=
  (Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)

/-- A state of the start bits, times a fine state with reset spins. -/
noncomputable def rowsPhi (U : Vec (Torus N M)) (p : Fin 2 × Fin 2) : Vec (Reg N M) := fun s =>
  U (s ∘ emb1) * restVec p (s ∘ emb3)

/-- The projection on the product of the row states `r` and on the four fine states. -/
noncomputable def rowsP (M : ℕ) [NeZero M] (r : Vec (ZMod N)) : Op (Reg N M) :=
  ∑ p, Matrix.vecMulVec (rowsPhi (rowsProd (rowsTorus N M) fun _ => r) p)
    (star (rowsPhi (rowsProd (rowsTorus N M) fun _ => r) p))

theorem rowsPhi_orthonormal (hN : 3 ≤ N) (hM : 3 ≤ M) (h2 : Even (N * M)) {U : Vec (Torus N M)}
    (hU : star U ⬝ᵥ U = 1) (p q : Fin 2 × Fin 2) :
    star (rowsPhi U p) ⬝ᵥ rowsPhi U q = if p = q then 1 else 0 := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp splitReg.symm, Fintype.sum_prod_type]
  have e : ∀ T w p, rowsPhi U p (splitReg.symm (T, w)) = U T * restVec p w := by
    intro T w p
    have h1 := splitReg.apply_symm_apply (T, w)
    have h3 : (splitReg.symm (T, w)) ∘ emb1 = T := (Prod.ext_iff.mp h1).1
    have h4 : (splitReg.symm (T, w)) ∘ emb3 = w := (Prod.ext_iff.mp h1).2
    rw [rowsPhi, h3, h4]
  simp only [Pi.star_apply, e, star_mul']
  have e2 : ∀ T w, star (U T) * star (restVec p w) * (U T * restVec q w) =
      (star (U T) * U T) * (star (restVec (N := N) (M := M) p w) * restVec q w) :=
    fun T w => by ring
  simp only [e2, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have h6 := restVec_orthonormal hN hM h2 p q
  simp only [dotProduct, Pi.star_apply] at hU h6
  rw [hU, h6, one_mul]

theorem rowsPhi_proj (U : Vec (Torus N M)) :
    push emb1 (Matrix.vecMulVec U (star U)) * restProj N M =
      ∑ p, Matrix.vecMulVec (rowsPhi U p) (star (rowsPhi U p)) := by
  classical
  ext s t
  rw [restProj, push_mul_push_of_disjoint emb1_injective emb_disjoint, ite_eq_left]
  · rw [Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, rowsPhi, star_mul']
    ring
  · intro r h1 h2
    exact ((emb_cover r).resolve_left h1 |> h2).elim

theorem rowsPhi_add_face (hN : 3 ≤ N) (hM : 3 ≤ M) (U : Vec (Torus N M)) (x : Torus N M)
    (p : Fin 2 × Fin 2) (s : Cfg (Reg N M)) : rowsPhi U p (s + faceCfg x) = rowsPhi U p s := by
  classical
  have h1 : edgeBits (s + faceCfg x) ∈ sector N M p ↔ edgeBits s ∈ sector N M p := by
    rw [mem_sector_iff, mem_sector_iff, edgeBits_add, wind_add_face hN hM]
    refine and_congr_left fun _ => forall_congr' fun y => ?_
    rw [inc_add, inc_faceCfg hN hM, add_zero]
  have h2 : (s + faceCfg x) ∘ emb1 = s ∘ emb1 := funext fun y => by
    change s (y, 1) + faceCfg x (y, 1) = s (y, 1)
    rw [faceCfg_start, add_zero]
  have h3 : ∀ y, ((s + faceCfg x) ∘ emb3) (y, 0) = (s ∘ emb3) (y, 0) := fun y => by
    change s (y, 0) + faceCfg x (y, 0) = s (y, 0)
    rw [faceCfg_spin, add_zero]
  simp only [rowsPhi, h2, restVec, edge3_emb3, fineVec, h1, h3]

theorem rowsPhi_rest_kill (hN : 3 ≤ N) (hM : 3 ≤ M) (U : Vec (Torus N M))
    (i : Torus N M ⊕ Torus N M ⊕ Torus N M) (p : Fin 2 × Fin 2) :
    restTerm i *ᵥ rowsPhi U p = 0 := by
  classical
  rcases i with x | x | x
  · refine diagPen_mulVec_eq_zero.mpr fun s hs => ?_
    by_contra hc
    have h3 : edgeBits s ∈ sector N M p := by
      by_contra hc'
      exact hc (by rw [rowsPhi, restVec, edge3_emb3, fineVec, ite_eq_right hc', zero_mul, mul_zero])
    have h4 := (mem_sector_iff.mp h3).1 x
    rw [hs] at h4
    exact absurd h4 (by decide)
  · change faceTerm x *ᵥ rowsPhi U p = 0
    funext s
    rw [faceTerm_eq, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      Pi.sub_apply, addOp_mulVec, rowsPhi_add_face hN hM, sub_self, smul_zero]
    rfl
  · refine diagPen_mulVec_eq_zero.mpr fun s hs => ?_
    rw [rowsPhi, restVec, ite_eq_right, mul_zero, mul_zero]
    intro hc
    have h1 : s (x, 0) = 0 := hc x
    rw [h1] at hs
    exact absurd hs (by decide)

/-- Rows with a gapped Hamiltonian `B`, together with the vertex, face and reset terms: the
projection on the zero space depends only on the zero vector of `B`. -/
theorem rows_fourGap (hN : 3 ≤ N) (hM : 3 ≤ M) (h2 : Even (N * M)) {B : Op (ZMod N)}
    {r : Vec (ZMod N)} {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) (h : RowsGap g B r) :
    FourGap g (∑ y : ZMod M, push (embRow y) B + ∑ i, restTerm i) (rowsP M r) := by
  classical
  have h3 := rowsProd_gap (rowsTorus N M) (u := fun _ => r) (B := fun _ => B) hg fun _ => h
  set U := rowsProd (rowsTorus N M) fun _ => r with hU
  have h4 : ∑ y : ZMod M, push (embRow y) B =
      push (emb1 : Torus N M → Reg N M) (∑ y, push (rowsPart (rowsTorus N M) y) B) := by
    rw [push_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [push_push (rowsPart_injective _ y) emb1_injective]
    rfl
  have hrest := sum_projection (restVec_orthonormal hN hM h2)
  have hQ₁ := push_projection (emb1_injective (N := N) (M := M)) (unit_projection h3.unit)
  have hQ₂ : (restProj N M).IsHermitian ∧ restProj N M * restProj N M = restProj N M :=
    push_projection emb3_injective ⟨hrest.1, hrest.2.1⟩
  change FourGap g _ (∑ p, Matrix.vecMulVec (rowsPhi U p) (star (rowsPhi U p)))
  refine rows_fourGap_of (rowsPhi_orthonormal hN hM h2 h3.unit) (fun p => ?_) ?_
  · rw [Matrix.add_mulVec, Matrix.sum_mulVec _ restTerm,
      Finset.sum_eq_zero fun i _ => rowsPhi_rest_kill hN hM U i p, add_zero, h4,
      push_mulVec_eq_zero emb1_injective]
    intro s
    have h5 : (fun v => rowsPhi U p (glue emb1 s v)) = restVec p (s ∘ emb3) • U := by
      funext v
      have h6 : glue emb1 s v ∘ emb3 = s ∘ emb3 := funext fun q =>
        glue_of_notMem _ _ fun hc => Set.disjoint_left.mp emb_disjoint hc ⟨q, rfl⟩
      rw [rowsPhi, glue_comp emb1_injective, h6, mul_comm]
      rfl
    rw [h5, Matrix.mulVec_smul, h3.kill, smul_zero]
  · rw [← rowsPhi_proj, h4]
    refine rows_join hg hg1 hQ₁ hQ₂ (push_commute emb1_injective emb3_injective emb_disjoint _ _) ?_ ?_
    · have h5 := push_posSemidef (emb1_injective (N := N) (M := M)) h3.bound
      rwa [push_sub, push_smul, push_sub, push_one emb1_injective] at h5
    · exact commuting_gap (fun i => (restTerm_projection i).1) (fun i => (restTerm_projection i).2)
        (restTerm_comm hN hM) hQ₂.1 hQ₂.2 fun v hv => restProj_fix hN hM h2 hv

end torus

/-! ### Hamiltonians on a ring of blocks -/

/-- A ring Hamiltonian with one term for each pair of neighboring blocks. The term depends on the
lengths of the two blocks. -/
noncomputable def rowsRing (b n : ℕ) [NeZero n] (h : ∀ m m', Op (Fin (m + m'))) : Op (ZMod n) :=
  ∑ i ∈ Finset.range (n / b),
    ringTerm (h (blockLen b n i) (blockLen b n ((i + 1) % (n / b)))) ((i * b : ℕ) : ZMod n)

/-- An operator on the first one of two blocks. -/
noncomputable def rowsOne (A : ∀ m, Op (Fin m)) (m m' : ℕ) : Op (Fin (m + m')) :=
  push (Fin.castAdd m') (A m)

/-- The penalty for a pair of long blocks, zero for short blocks. -/
noncomputable def rowsPair (b : ℕ) (A : Fin 71 → Fin 71 → ℝ) (m m' : ℕ) : Op (Fin (m + m')) :=
  if b ≤ m ∧ b ≤ m' then pairPen m m' A else 0

theorem rowsRing_pair (b n : ℕ) [NeZero n] (A : Fin 71 → Fin 71 → ℝ) :
    rowsRing b n (rowsPair b A) = ringPairs b n A := by
  unfold rowsRing ringPairs
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rowsPair, ite_eq_left ⟨blockLen_ge b n _, blockLen_ge b n _⟩]

theorem rowsRing_one {b n : ℕ} [NeZero n] [NeZero (n / b)] (hq : 4 ≤ n / b)
    (A : ∀ m, Op (Fin m)) : rowsRing b n (rowsOne A) =
      ∑ i : ZMod (n / b), push (rowsPart (ringSites b n) i) (A (blockLen b n i.val)) := by
  unfold rowsRing
  rw [← blockRing_sum (q := n / b) fun i => ringTerm (rowsOne A (blockLen b n i)
    (blockLen b n ((i + 1) % (n / b)))) ((i * b : ℕ) : ZMod n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← blockRing_val_succ hq, rowsOne, ringTerm]
  change push (pairSite b n i) _ = _
  rw [push_push (Fin.castAdd_injective _ _) (pairSite_injective hq i)]
  congr 1
  funext j
  exact pairSite_fst i j

/-- The product over all blocks of states that depend only on the length of the block. -/
noncomputable def rowsState (b n : ℕ) [NeZero n] [NeZero (n / b)] (u : ∀ m, Vec (Fin m)) :
    Vec (ZMod n) := rowsProd (ringSites b n) fun i => u (blockLen b n i.val)

/-- The projections off unit vectors in the blocks have gap one. -/
theorem rowsRing_one_gap {b n : ℕ} [NeZero n] [NeZero (n / b)] (hq : 4 ≤ n / b)
    {u : ∀ m, Vec (Fin m)} (hu : ∀ m, b ≤ m → star (u m) ⬝ᵥ u m = 1) :
    RowsGap 1 (rowsRing b n (rowsOne fun m => 1 - Matrix.vecMulVec (u m) (star (u m))))
      (rowsState b n u) := by
  rw [rowsRing_one hq]
  exact rowsProd_gap _ zero_le_one fun i => rows_compl_gap (hu _ (blockLen_ge b n _))

/-! ### Normalized zero vectors -/

theorem RowsGap.of_ray {W : Type*} [Fintype W] [DecidableEq W] {g : ℝ} {B : Op W} {J r : Vec W}
    {c : ℂ} (hr : star r ⬝ᵥ r = 1) (hJ : J = c • r) (hJ0 : J ≠ 0) (hk : B *ᵥ J = 0)
    (hb : (B - (g : ℂ) • (1 - (star J ⬝ᵥ J)⁻¹ • Matrix.vecMulVec J (star J))).PosSemidef) :
    RowsGap g B r := by
  have hc : c ≠ 0 := by rintro rfl; exact hJ0 (by rw [hJ, zero_smul])
  have h1 : star J ⬝ᵥ J = star c * c := by
    rw [hJ, star_smul, smul_dotProduct, dotProduct_smul, hr, smul_eq_mul, smul_eq_mul, mul_one]
  have h2 : (star J ⬝ᵥ J)⁻¹ • Matrix.vecMulVec J (star J) = Matrix.vecMulVec r (star r) := by
    have hc' : star c ≠ 0 := star_ne_zero.mpr hc
    ext s t
    rw [h1, hJ, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, star_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  refine ⟨hr, ?_, by rwa [h2] at hb⟩
  rw [hJ, Matrix.mulVec_smul] at hk
  exact (smul_eq_zero.mp hk).resolve_left hc

/-- Each vector that is not zero is a multiple of a unit vector. -/
theorem rows_exists_unit {W : Type*} [Fintype W] [DecidableEq W] {J : Vec W} (hJ : J ≠ 0) :
    ∃ (r : Vec W) (c : ℂ), star r ⬝ᵥ r = 1 ∧ J = c • r := by
  have h1 : star J ⬝ᵥ J = ((∑ s, ‖J s‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hJ
  have h2 : 0 < ∑ s, ‖J s‖ ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨s, Finset.mem_univ _, by have := norm_pos_iff.mpr hs; positivity⟩
  have h3 : ((Real.sqrt (∑ s, ‖J s‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2).ne'
  refine ⟨((Real.sqrt (∑ s, ‖J s‖ ^ 2) : ℝ) : ℂ)⁻¹ • J,
    ((Real.sqrt (∑ s, ‖J s‖ ^ 2) : ℝ) : ℂ), ?_, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul, star_inv₀,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt h2.le, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h2.ne')]
  · rw [smul_smul, mul_inv_cancel₀ h3, one_smul]

theorem rows_pairs_gap {b n : ℕ} [NeZero n] (hb : GoodBlock b) (hn : 4 * b ≤ n)
    {A : Fin 71 → Fin 71 → ℝ} (hA : IsBondAmp A) {r : Vec (ZMod n)} {c : ℂ}
    (hr : star r ⬝ᵥ r = 1) (hJ : ringJoin b n A = c • r) : RowsGap (49 / 50) (ringPairs b n A) r := by
  obtain ⟨h1, h2, h3⟩ := ringPairs_gap hb hn hA
  exact RowsGap.of_ray hr hJ h1 h2 h3

/-! ### The window penalties and the pair penalties -/

theorem rows_window_gap {b w n : ℕ} [NeZero n] (hb : GoodBlock b) (hw : 4 * b ≤ w) (hn : w + 200 ≤ n)
    (hr : star (rowVec n 70) ⬝ᵥ rowVec n 70 = 1) :
    RowsGap (49 / 50) (∑ x, ringTerm (rowPen w) x) (rowVec n 70) ∧
      RowsGap (49 / 50) (ringPairs b n rowAmp) (rowVec n 70) := by
  have hb5 := hb.1
  have hn4 : 4 * b ≤ n := by omega
  have h0 := Real.sqrt_pos.mpr (gapRow_pos hb hn4)
  have h1 : RowsGap (49 / 50) (ringPairs b n rowAmp) (rowVec n 70) := by
    refine rows_pairs_gap hb hn4 rowAmp_isBondAmp
      (c := ((Real.sqrt (∑ s : Cfg (ZMod n), wordAmp 70 s ^ 2) : ℝ) : ℂ)) hr ?_
    rw [ringJoin_rowAmp hb hn4]
    funext s
    rw [Pi.smul_apply, rowVec, smul_eq_mul, ← Complex.ofReal_mul, mul_div_cancel₀ _ h0.ne']
  refine ⟨⟨hr, ?_, ?_⟩, h1⟩
  · rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun x _ => gapRow_zero (by omega) hn x
  · have h2 := (ringPairs_le hb hw (by omega : w ≤ n)).add h1.bound
    rwa [sub_add_sub_cancel] at h2

/-! ### The path of bond amplitudes -/

/-- The amplitude with both labels equal to zero. -/
noncomputable def rowsPin (a b : Fin 71) : ℝ := if a = 0 ∧ b = 0 then 1 else 0

theorem rowsPin_isBondAmp : IsBondAmp rowsPin := by
  refine ⟨fun a b => ?_, ?_⟩
  · unfold rowsPin; split_ifs <;> norm_num
  · rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
    · simp [rowsPin]
    · intro b _ hb; simp [rowsPin, hb]
    · simp
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [rowsPin, ha]
    · simp

/-- The path from the amplitude of the row state to the amplitude with labels zero. -/
noncomputable def rowsAmp (t : ℝ) (a b : Fin 71) : ℝ :=
  ((1 - Real.smoothTransition t) * rowAmp a b + Real.smoothTransition t * rowsPin a b) /
    Real.sqrt ((1 - Real.smoothTransition t) ^ 2 + Real.smoothTransition t ^ 2)

theorem rowsAmp_pos (t : ℝ) :
    0 < (1 - Real.smoothTransition t) ^ 2 + Real.smoothTransition t ^ 2 := by
  nlinarith [sq_nonneg (1 - 2 * Real.smoothTransition t)]

theorem rowsAmp_isBondAmp (t : ℝ) : IsBondAmp (rowsAmp t) := by
  have h0 := rowsAmp_pos t
  have h1 := Real.smoothTransition.nonneg t
  have h2 := Real.smoothTransition.le_one t
  refine ⟨fun a b => ?_, ?_⟩
  · have h3 := rowAmp_isBondAmp.nonneg a b
    have h4 := rowsPin_isBondAmp.nonneg a b
    have h5 : 0 ≤ 1 - Real.smoothTransition t := by linarith
    unfold rowsAmp
    positivity
  · have h3 : ∀ a b, rowsAmp t a b ^ 2 = ((1 - Real.smoothTransition t) ^ 2 * rowAmp a b ^ 2 +
        Real.smoothTransition t ^ 2 * rowsPin a b ^ 2) /
          ((1 - Real.smoothTransition t) ^ 2 + Real.smoothTransition t ^ 2) := by
      intro a b
      have h4 : rowAmp a b * rowsPin a b = 0 := by
        by_cases h : a = 0 ∧ b = 0
        · obtain ⟨rfl, rfl⟩ := h
          simp [rowAmp]
        · rw [rowsPin, ite_eq_right h, mul_zero]
      rw [rowsAmp, div_pow, Real.sq_sqrt h0.le]
      congr 1
      linear_combination 2 * (1 - Real.smoothTransition t) * Real.smoothTransition t * h4
    simp only [h3, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      rowAmp_isBondAmp.norm, rowsPin_isBondAmp.norm, mul_one]
    exact div_self h0.ne'

theorem rowsAmp_zero : rowsAmp 0 = rowAmp := by
  funext a b
  simp [rowsAmp, Real.smoothTransition.zero]

theorem rowsAmp_one : rowsAmp 1 = rowsPin := by
  funext a b
  simp [rowsAmp, Real.smoothTransition.one]

theorem rowsAmp_smooth (a b : Fin 71) : ContDiff ℝ ∞ fun t => rowsAmp t a b := by
  have h1 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold rowsAmp
  refine ContDiff.div (by fun_prop) (ContDiff.sqrt (by fun_prop) fun t => (rowsAmp_pos t).ne')
    fun t => (Real.sqrt_pos.mpr (rowsAmp_pos t)).ne'

theorem rows_join_smooth (m m' : ℕ) (a b : Fin 71) (v : Cfg (Fin (m + m'))) :
    ContDiff ℝ ∞ fun t => joinVec m m' (rowsAmp t) a b v := by
  simp only [joinVec_eq, pairWt]
  by_cases h : leadLab (pairFst v) = a ∧ trailLab (pairSnd v) = b
  · simp only [h, and_self, ite_true]
    exact contDiff_const.mul (rowsAmp_smooth _ _)
  · simp only [h, ite_false]
    exact contDiff_const

theorem rowsPair_isHermitian (b : ℕ) (A : Fin 71 → Fin 71 → ℝ) (m m' : ℕ) :
    (rowsPair b A m m').IsHermitian := by
  unfold rowsPair
  split_ifs
  · ext v v'
    rw [Matrix.conjTranspose_apply, pairPen, pairPen, Complex.star_def, Complex.conj_ofReal]
    simp only [eq_comm (a := v'), mul_comm (joinVec m m' A _ _ v')]
  · exact Matrix.isHermitian_zero

theorem rowsPair_smooth {b : ℕ} (hb : GoodBlock b) (m m' : ℕ) (v v' : Cfg (Fin (m + m'))) :
    ContDiff ℝ ∞ fun t => rowsPair b (rowsAmp t) m m' v v' := by
  by_cases h : b ≤ m ∧ b ≤ m'
  · simp only [rowsPair, h, and_self, ite_true, pairPen]
    refine Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (ContDiff.sum fun a _ =>
      ContDiff.sum fun c _ => ContDiff.div
        ((rows_join_smooth _ _ _ _ _).mul (rows_join_smooth _ _ _ _ _))
        (ContDiff.sum fun u _ => (rows_join_smooth _ _ _ _ _).pow 2) fun t => ?_))
    exact (joinVec_norm_pos hb h.1 h.2 (rowsAmp_isBondAmp t) a c).ne'
  · simp only [rowsPair, h, ite_false]
    exact contDiff_const

/-! ### The states of single blocks -/

/-- The class vector of a block with labels zero, before normalization. -/
noncomputable def rowsClass {m : ℕ} (x : Cfg (Fin m)) : ℝ :=
  if leadLab x = 0 ∧ trailLab x = 0 then blockWt x else 0

/-- The normalized class vector of a block with labels zero. -/
noncomputable def rowsBlock (m : ℕ) : Vec (Fin m) := fun x =>
  ((rowsClass x / Real.sqrt (∑ v : Cfg (Fin m), rowsClass v ^ 2) : ℝ) : ℂ)

theorem rowsClass_pos {b m : ℕ} (hb : GoodBlock b) (hm : b ≤ m) :
    0 < ∑ v : Cfg (Fin m), rowsClass v ^ 2 := by
  have h1 := hb.2 m hm 0 0
  have h2 : ∀ v : Cfg (Fin m), rowsClass v ^ 2 =
      if leadLab v = 0 ∧ trailLab v = 0 then blockWt v ^ 2 else 0 := by
    intro v; unfold rowsClass; split_ifs <;> simp
  simp only [h2]
  rw [abs_le] at h1
  linarith [h1.1]

/-- The path from the class vector to the all-zero word. -/
noncomputable def rowsTurn (t : ℝ) (m : ℕ) : Vec (Fin m) :=
  ((Real.cos (t * (Real.pi / 2)) : ℝ) : ℂ) • rowsBlock m +
    ((Real.sin (t * (Real.pi / 2)) : ℝ) : ℂ) • Pi.single 0 1

theorem rowsBlock_unit {b m : ℕ} (hb : GoodBlock b) (hm : b ≤ m) :
    star (rowsBlock m) ⬝ᵥ rowsBlock m = 1 := by
  have h1 := rowsClass_pos hb hm
  have h2 : ∀ v, star (rowsBlock m) v * rowsBlock m v =
      ((rowsClass v ^ 2 / ∑ v : Cfg (Fin m), rowsClass v ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [Pi.star_apply, rowsBlock, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      div_mul_div_comm, Real.mul_self_sqrt h1.le, pow_two]
  rw [dotProduct]
  simp only [h2]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, div_self h1.ne', Complex.ofReal_one]

theorem rowsBlock_zero {m : ℕ} (hm : 71 ≤ m) : rowsBlock m 0 = 0 := by
  have h1 : ¬ WinLegal (0 : Cfg (Fin m)) := by
    intro h
    obtain ⟨j, -, -, hj⟩ := h.2 0 (by omega)
    exact absurd hj (by simp)
  have h2 : rowsClass (0 : Cfg (Fin m)) = 0 := by
    unfold rowsClass; rw [blockWt_illegal h1, ite_self]
  rw [rowsBlock, h2, zero_div, Complex.ofReal_zero]

theorem rowsTurn_unit {b m : ℕ} (hb : GoodBlock b) (hm : b ≤ m) (t : ℝ) :
    star (rowsTurn t m) ⬝ᵥ rowsTurn t m = 1 := by
  have h1 := rowsBlock_unit hb hm
  have h2 := rowsBlock_zero (m := m) (by have := hb.1; omega)
  have h3 : star (rowsBlock m) ⬝ᵥ (Pi.single 0 1 : Vec (Fin m)) = 0 := by
    rw [dotProduct_single_one, Pi.star_apply, h2, star_zero]
  have h4 : star (Pi.single 0 1 : Vec (Fin m)) ⬝ᵥ rowsBlock m = 0 := by
    have := congrArg star h3
    rwa [Matrix.star_dotProduct, star_star, star_zero] at this
  have h5 : star (Pi.single 0 1 : Vec (Fin m)) ⬝ᵥ (Pi.single 0 1 : Vec (Fin m)) = 1 := by simp
  rw [rowsTurn, star_add, star_smul, star_smul, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul, h1, h3, h4, h5, Complex.star_def, Complex.conj_ofReal,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← pow_two, ← pow_two,
    Real.cos_sq_add_sin_sq, Complex.ofReal_one]

theorem rowsTurn_zero : rowsTurn 0 = rowsBlock := by
  funext m; simp [rowsTurn]

theorem rowsTurn_one : rowsTurn 1 = fun _ => Pi.single 0 1 := by
  funext m; simp [rowsTurn]

theorem rowsTurn_smooth (m : ℕ) (x : Cfg (Fin m)) : ContDiff ℝ ∞ fun t => rowsTurn t m x := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => t * (Real.pi / 2) := by fun_prop
  simp only [rowsTurn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp h1)).mul contDiff_const).add
    ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp h1)).mul contDiff_const)

/-- With labels zero the joined state is a multiple of the product of the class vectors. -/
theorem rows_join_pin {b n : ℕ} [NeZero n] [NeZero (n / b)] (hb : GoodBlock b) (hq : 4 ≤ n / b) :
    ∃ c : ℂ, ringJoin b n rowsPin = c • rowsState b n rowsBlock := by
  let S : ZMod (n / b) → ℝ := fun i =>
    Real.sqrt (∑ v : Cfg (Fin (blockLen b n i.val)), rowsClass v ^ 2)
  have hS : ∀ i, S i ≠ 0 := fun i => (Real.sqrt_pos.mpr (rowsClass_pos hb (blockLen_ge b n _))).ne'
  refine ⟨((∏ i, S i : ℝ) : ℂ), funext fun s => ?_⟩
  rw [← ringBond_ring hq hb rowsPin_isBondAmp, Pi.smul_apply, smul_eq_mul, rowsState, rowsProd]
  change ((∏ i : ZMod (n / b), (blockWt (ringCut b n s i) *
    rowsPin (trailLab (ringCut b n s i)) (leadLab (ringCut b n s (i + 1)))) : ℝ) : ℂ) =
    _ * ∏ i : ZMod (n / b), ((rowsClass (ringCut b n s i) / S i : ℝ) : ℂ)
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  congr 1
  have h1 : ∀ i : ZMod (n / b), S i * (rowsClass (ringCut b n s i) / S i) =
      (blockWt (ringCut b n s i) * if trailLab (ringCut b n s i) = 0 then 1 else 0) *
        if leadLab (ringCut b n s i) = 0 then 1 else 0 := by
    intro i
    rw [mul_div_cancel₀ _ (hS i), rowsClass]
    by_cases h2 : leadLab (ringCut b n s i) = 0 <;> by_cases h3 : trailLab (ringCut b n s i) = 0 <;>
      simp [h2, h3]
  have h2 : ∀ i : ZMod (n / b), blockWt (ringCut b n s i) *
      rowsPin (trailLab (ringCut b n s i)) (leadLab (ringCut b n s (i + 1))) =
      (blockWt (ringCut b n s i) * if trailLab (ringCut b n s i) = 0 then 1 else 0) *
        if leadLab (ringCut b n s (i + 1)) = 0 then 1 else 0 := by
    intro i
    rw [rowsPin]
    by_cases h2 : leadLab (ringCut b n s (i + 1)) = 0 <;>
      by_cases h3 : trailLab (ringCut b n s i) = 0 <;> simp [h2, h3]
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_congr rfl fun i _ => h2 i]
  exact Finset.prod_mul_distrib.trans ((congrArg _ (Equiv.prod_comp (Equiv.addRight (1 : ZMod (n / b)))
    fun i => if leadLab (ringCut b n s i) = 0 then (1 : ℝ) else 0)).trans Finset.prod_mul_distrib.symm)

/-- The product of the all-zero words is the all-zero word. -/
theorem rowsState_zero {b n : ℕ} [NeZero n] [NeZero (n / b)] :
    rowsState b n (fun _ => Pi.single 0 1) = Pi.single 0 1 := by
  classical
  funext s
  rw [rowsState, rowsProd]
  by_cases hs : s = 0
  · subst hs
    rw [Pi.single_eq_same]
    exact Finset.prod_eq_one fun i _ => Pi.single_eq_same (M := fun _ => ℂ) _ _
  · rw [Pi.single_eq_of_ne hs]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hs
    obtain ⟨⟨i, j⟩, rfl⟩ := (ringSites b n).surjective x
    refine Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne (fun h => hx ?_) _)
    exact congrFun h j

/-- The one-site penalties have the all-zero word as their only zero vector, with gap one. -/
theorem rows_plain_gap (n : ℕ) [NeZero n] :
    RowsGap 1 (∑ x : ZMod n, onePenalty x) (Pi.single 0 1) := by
  have hr : star (Pi.single 0 1 : Vec (ZMod n)) ⬝ᵥ (Pi.single 0 1 : Vec (ZMod n)) = 1 := by simp
  have hp : ∀ (x : ZMod n) (v : Vec (ZMod n)), onePenalty x *ᵥ v = 0 ↔ ∀ s, s x = 1 → v s = 0 := by
    intro x v
    constructor
    · intro h s hs
      have h1 := congrFun h s
      rwa [onePenalty, Matrix.mulVec_diagonal, ite_eq_left hs, one_mul] at h1
    · intro h
      funext s
      rw [onePenalty, Matrix.mulVec_diagonal]
      by_cases hs : s x = 1
      · rw [h s hs, mul_zero]; rfl
      · rw [ite_eq_right hs, zero_mul]; rfl
  refine ⟨hr, ?_, ?_⟩
  · rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun x _ => (hp x _).mpr fun s hs => Pi.single_eq_of_ne ?_ _
    rintro rfl
    exact absurd hs (by simp)
  · obtain ⟨h1, h2⟩ := unit_projection hr
    rw [Complex.ofReal_one, one_smul]
    refine commuting_gap (fun x => ?_) (fun x => ?_) (fun x y => ?_) h1 h2 fun v hv => ?_
    · rw [onePenalty, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      congr 1; funext s; by_cases h : s x = 1 <;> simp [h]
    · rw [onePenalty, Matrix.diagonal_mul_diagonal]
      congr 1; funext s; by_cases h : s x = 1 <;> simp [h]
    · rw [onePenalty, onePenalty, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext s; exact mul_comm _ _
    · have h3 : ∀ s, s ≠ 0 → v s = 0 := fun s hs => by
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hs
        exact (hp x v).mp (hv x) s (Fin.eq_one_of_ne_zero _ hx)
      funext s
      rw [Matrix.vecMulVec_mulVec]
      by_cases hs : s = 0
      · subst hs; simp
      · rw [h3 s hs]; simp [hs]

/-! ### Reading the blocks from the labels -/

/-- The first sites of the blocks of a ring. -/
def rowsStart (b : ℕ) {n : ℕ} (x : ZMod n) : Prop := ∃ i < n / b, x.val = i * b

section start
variable {b n : ℕ} [NeZero n] [NeZero (n / b)]

theorem rowsStart_val (hb : 0 < b) {i : ℕ} (hi : i < n / b) : ((i * b : ℕ) : ZMod n).val = i * b := by
  have h1 := blockRing_le_n (b := b) (n := n) hi
  have h2 := blockLen_ge b n i
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- The next block starts at the end of a block, also around the ring. -/
theorem rowsStart_next (i : ℕ) (hi : i < n / b) : ((i * b : ℕ) : ZMod n) + (blockLen b n i : ZMod n) =
    (((i + 1) % (n / b) * b : ℕ) : ZMod n) := by
  rw [← Nat.cast_add, blockRing_end]
  split_ifs with h
  · rw [h, Nat.mod_self]; simp
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- No block starts inside of a block. -/
theorem rowsStart_between {i j : ℕ} (hi : i < n / b) (hj0 : 0 < j) (hj : j < blockLen b n i) :
    ¬ rowsStart b (((i * b : ℕ) : ZMod n) + (j : ZMod n)) := by
  rintro ⟨k, hk, hv⟩
  have h1 := blockRing_le_n (b := b) (n := n) hi
  rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
  rcases lt_trichotomy k i with h2 | h2 | h2
  · have h3 := blockRing_le (b := b) (n := n) h2 hi
    omega
  · subst h2; omega
  · have h3 := blockRing_le (b := b) (n := n) h2 hk
    omega

end start

section rule
variable {K R : ℕ}

/-- The box site `k` steps to the right of the center. -/
def rowsSpot (R k : ℕ) : Box R :=
  ⟨(((min k R : ℕ) : ℤ), 0), by rw [circuit_mem_box]; simp only; omega⟩

/-- A block starts `k` steps to the right of the center. -/
def rowsMark (q : Box R → Label K) (k : ℕ) : Prop := (q (rowsSpot R k)).2.1 = 1

/-- The first mark after `a`. -/
noncomputable def rowsNext (q : Box R → Label K) (a : ℕ) : ℕ := sInf {j | a < j ∧ rowsMark q j}

theorem rowsNext_eq {q : Box R → Label K} {a e : ℕ} (h : a < e) (he : rowsMark q e)
    (hb : ∀ j, a < j → j < e → ¬ rowsMark q j) : rowsNext q a = e :=
  IsLeast.csInf_eq ⟨⟨h, he⟩, fun j hj => not_lt.mp fun h3 => hb j hj.1 h3 hj.2⟩

open Classical in
/-- The rule for a term on two neighboring blocks: it sits at the first site of the first block,
and the lengths of both blocks are read from the labels. -/
noncomputable def rowsRule (R : ℕ) (h : ∀ m m', Op (Fin (m + m'))) (q : Box R → Label K) :
    Op (Box R × Fin 4) :=
  if rowsMark q 0 then
    push (fun k : Fin (rowsNext q 0 + (rowsNext q (rowsNext q 0) - rowsNext q 0)) =>
      (rowsSpot R k, (1 : Fin 4))) (h _ _)
  else 0

theorem rowsRule_isHermitian {h : ∀ m m', Op (Fin (m + m'))} (hh : ∀ m m', (h m m').IsHermitian)
    (q : Box R → Label K) : (rowsRule R h q).IsHermitian := by
  unfold rowsRule
  split_ifs
  · exact push_isHermitian _ (hh _ _)
  · exact Matrix.isHermitian_zero

theorem rowsRule_smooth {h : ℝ → ∀ m m', Op (Fin (m + m'))}
    (hs : ∀ m m' v v', ContDiff ℝ ∞ fun t => h t m m' v v') (q : Box R → Label K)
    (s s' : Cfg (Box R × Fin 4)) : ContDiff ℝ ∞ fun t => rowsRule R (h t) q s s' := by
  by_cases h1 : rowsMark q 0
  · simp only [rowsRule, h1, ite_true, push]
    split_ifs
    · exact hs _ _ _ _
    · exact contDiff_const
  · simp only [rowsRule, h1, ite_false]
    exact contDiff_const

variable {N M b n₀ : ℕ} [NeZero N] [NeZero M] {l : Torus N M → Label K}

theorem rowsMark_iff (hl : GoodLabel K b n₀ l) (x : ZMod N) (y : ZMod M) {k : ℕ} (hk : k ≤ R) :
    rowsMark (fun z : Box R => l (toTorus (x, y) z)) k ↔ rowsStart b (x + (k : ZMod N)) := by
  have h1 : toTorus ((x, y) : Torus N M) (rowsSpot R k : Plane) = (x + (k : ZMod N), y) := by
    simp [toTorus, rowsSpot, min_eq_left hk]
  rw [rowsMark, h1]
  exact hl.blocks _

/-- At the first site of a block the rule gives the term of this block and of the next one. -/
theorem rowsRule_start (hb : 0 < b) (hq : 4 ≤ N / b) (hR : 4 * b ≤ R) (hN : 2 * R + 1 ≤ N)
    (hM : 2 * R + 1 ≤ M) (hl : GoodLabel K b n₀ l) (h : ∀ m m', Op (Fin (m + m'))) (y : ZMod M)
    {i : ℕ} (hi : i < N / b) :
    push (spot R (((i * b : ℕ) : ZMod N), y)) (rowsRule R h fun z => l (toTorus (((i * b : ℕ) : ZMod N), y) z)) =
      push (embRow y) (ringTerm (h (blockLen b N i) (blockLen b N ((i + 1) % (N / b))))
        ((i * b : ℕ) : ZMod N)) := by
  have : NeZero (N / b) := ⟨by omega⟩
  have hi' : (i + 1) % (N / b) < N / b := Nat.mod_lt _ (by omega)
  have hlen := gapLen_le (n := N) (i := i) (j := (i + 1) % (N / b)) hb
  have hge := blockLen_ge b N i
  have hge' := blockLen_ge b N ((i + 1) % (N / b))
  have hnext := rowsStart_next (b := b) (n := N) i hi
  have hbet := fun j h1 h2 => rowsStart_between (b := b) (n := N) (j := j) hi h1 h2
  have hbet' := fun j h1 h2 => rowsStart_between (b := b) (n := N) (j := j) hi' h1 h2
  have hst : rowsStart b ((i * b : ℕ) : ZMod N) := ⟨i, hi, rowsStart_val hb hi⟩
  have hst' : rowsStart b (((i + 1) % (N / b) * b : ℕ) : ZMod N) := ⟨_, hi', rowsStart_val hb hi'⟩
  have hnext' := rowsStart_next (b := b) (n := N) _ hi'
  have hst'' : rowsStart b ((((i + 1) % (N / b) + 1) % (N / b) * b : ℕ) : ZMod N) :=
    ⟨_, Nat.mod_lt _ (by omega), rowsStart_val hb (Nat.mod_lt _ (by omega))⟩
  have hmark := fun k (hk : k ≤ R) => rowsMark_iff (R := R) hl ((i * b : ℕ) : ZMod N) y hk
  generalize hx : ((i * b : ℕ) : ZMod N) = x at *
  generalize blockLen b N i = m at *
  generalize blockLen b N ((i + 1) % (N / b)) = m' at *
  generalize hqq : (fun z : Box R => l (toTorus (x, y) z)) = q at *
  have h0 : rowsMark q 0 := (hmark 0 (by omega)).mpr (by rwa [Nat.cast_zero, add_zero])
  have h1 : rowsNext q 0 = m := by
    refine rowsNext_eq (by omega) ((hmark m (by omega)).mpr (hnext ▸ hst')) fun j hj hj' hc => ?_
    exact hbet j hj hj' ((hmark j (by omega)).mp hc)
  have h2 : rowsNext q m = m + m' := by
    refine rowsNext_eq (by omega) ((hmark _ (by omega)).mpr ?_) fun j hj hj' hc => ?_
    · rw [Nat.cast_add, ← add_assoc, hnext, hnext']
      exact hst''
    · have h3 := (hmark j (by omega)).mp hc
      rw [show j = m + (j - m) by omega, Nat.cast_add, ← add_assoc, hnext] at h3
      exact hbet' (j - m) (by omega) (by omega) h3
  have key : ∀ a d, a = m → d = m' → push (spot R (x, y))
      (push (fun k : Fin (a + d) => (rowsSpot R k, (1 : Fin 4))) (h a d)) =
      push (embRow y) (ringTerm (h m m') x) := by
    rintro _ _ rfl rfl
    rw [ringTerm, push_push (ringEmb_injective (by omega) x) (embRow_injective y),
      push_push ?_ (deform_spot_injective hN hM _)]
    · congr 1
      funext k
      have hk : (k : ℕ) ≤ R := by have := k.2; omega
      have hk' : ((min (k : ℕ) R : ℕ) : ℤ) = ((k : ℕ) : ℤ) := by rw [min_eq_left hk]
      simp only [Function.comp_apply, spot, rowsSpot, toTorus, embRow, hk', Int.cast_natCast,
        Int.cast_zero, add_zero]
    · intro k k' hkk
      have h3 := congrArg (fun p : Box R × Fin 4 => p.1.1.1) hkk
      simp only [rowsSpot] at h3
      have := k.2
      have := k'.2
      exact Fin.ext (by omega)
  rw [rowsRule, ite_eq_left h0]
  exact key _ _ h1 (by rw [h1, h2, Nat.add_sub_cancel_left])

/-- The rule gives the ring Hamiltonians in all rows. -/
theorem rowsRule_sum (hb : 0 < b) (hq : 4 ≤ N / b) (hR : 4 * b ≤ R) (hN : 2 * R + 1 ≤ N)
    (hM : 2 * R + 1 ≤ M) (hl : GoodLabel K b n₀ l) (h : ∀ m m', Op (Fin (m + m'))) :
    ∑ x : Torus N M, push (spot R x) (rowsRule R h fun z => l (toTorus x z)) =
      ∑ y : ZMod M, push (embRow y) (rowsRing b N h) := by
  have : NeZero (N / b) := ⟨by omega⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [rowsRing, push_sum]
  symm
  refine Finset.sum_of_injOn (fun i => ((i * b : ℕ) : ZMod N)) ?_ (fun _ _ => Finset.mem_univ _)
    (fun x _ hx => ?_) fun i hi => (rowsRule_start hb hq hR hN hM hl h y (Finset.mem_range.mp hi)).symm
  · intro i hi j hj hij
    have h1 := congrArg ZMod.val hij
    simp only at h1
    rw [rowsStart_val hb (Finset.mem_range.mp hi), rowsStart_val hb (Finset.mem_range.mp hj)] at h1
    exact Nat.eq_of_mul_eq_mul_right hb h1
  · have h1 : ¬ rowsMark (fun z : Box R => l (toTorus (x, y) z)) 0 := by
      rw [rowsMark_iff hl x y (Nat.zero_le _), Nat.cast_zero, add_zero]
      rintro ⟨i, hi, hv⟩
      exact hx ⟨i, by simpa using hi, by simp only; rw [← hv, ZMod.natCast_zmod_val]⟩
    rw [rowsRule, ite_eq_right h1, push_zero]

end rule

/-! ### Families of Hamiltonians that differ only in the rows -/

/-- Ring Hamiltonians `B` in all rows, together with the vertex, face and reset terms. -/
noncomputable def rowsFam (K : ℕ) (B : ∀ n [NeZero n], Op (ZMod n)) : Family K := fun N M _ _ _ =>
  ∑ y : ZMod M, push (embRow y) (B N) + ∑ i, restTerm i

/-- The vertex, face and reset terms are fixed local terms. -/
theorem rows_rest_local : ∃ (ρ n₁ : ℕ) (G : Op (Box ρ × Fin 4)), G.IsHermitian ∧
    ∀ (N M : ℕ) [NeZero N] [NeZero M], n₁ ≤ N → n₁ ≤ M →
      ∑ i : Torus N M ⊕ Torus N M ⊕ Torus N M, restTerm i = ∑ x, push (spot ρ x) G := by
  obtain ⟨hh, hh2, -⟩ := rowPen_spec 0
  obtain ⟨ρ, g, hg, n₁, href⟩ := refTerm_eq_push (rowPen 0) hh hh2
  refine ⟨ρ, n₁, g 1 + (g 2 + g 3), (hg 1).1.add ((hg 2).1.add (hg 3).1), fun N M _ _ hN hM => ?_⟩
  simp only [push_add, Finset.sum_add_distrib]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => href N M hN hM 1 x
  congr 1
  · exact Finset.sum_congr rfl fun x _ => href N M hN hM 2 x
  · exact Finset.sum_congr rfl fun x _ => href N M hN hM 3 x

/-- One rule for all Hamiltonians with block terms in the rows. -/
theorem rows_local_rule {b : ℕ} (hb : 0 < b) (K : ℕ) :
    ∃ (R n₀ : ℕ) (G : Op (Box R × Fin 4)), G.IsHermitian ∧
      ∀ (N M : ℕ) [NeZero N] [NeZero M] (l : Torus N M → Label K), GoodLabel K b n₀ l →
        ∀ h : ∀ m m', Op (Fin (m + m')), rowsFam K (fun n _ => rowsRing b n h) N M l =
          ∑ x, push (spot R x) (rowsRule R h (fun z => l (toTorus x z)) + G) := by
  obtain ⟨ρ, n₁, G, hG, hrest⟩ := rows_rest_local
  have hR : ρ ≤ max (4 * b) ρ := le_max_right _ _
  refine ⟨max (4 * b) ρ, max n₁ (2 * max (4 * b) ρ + 1), push (deformIncl hR) G,
    push_isHermitian _ hG, fun N M _ _ l hl h => ?_⟩
  have hN : 2 * max (4 * b) ρ + 1 ≤ N := (le_max_right _ _).trans hl.large_fst
  have hM : 2 * max (4 * b) ρ + 1 ≤ M := (le_max_right _ _).trans hl.large_snd
  have hq : 4 ≤ N / b := (Nat.le_div_iff_mul_le hb).2 (by have := le_max_left (4 * b) ρ; omega)
  simp only [push_add, Finset.sum_add_distrib]
  rw [rowsRule_sum hb hq (le_max_left _ _) hN hM hl h, rowsFam,
    hrest N M ((le_max_left _ _).trans hl.large_fst) ((le_max_left _ _).trans hl.large_snd)]
  congr 1
  exact Finset.sum_congr rfl fun x _ => (deform_push_incl hR hN hM x G).symm

theorem rows_blocks_localSum {b : ℕ} (hb : 0 < b) (K : ℕ) {h : ∀ m m', Op (Fin (m + m'))}
    (hh : ∀ m m', (h m m').IsHermitian) : LocalSum b (rowsFam K fun n _ => rowsRing b n h) := by
  obtain ⟨R, n₀, G, hG, hr⟩ := rows_local_rule hb K
  exact ⟨R, n₀, fun q => rowsRule R h q + G, fun q => (rowsRule_isHermitian hh q).add hG,
    fun N M _ _ l hl => hr N M l hl h⟩

/-- A matrix with smooth entries is smooth. -/
theorem rows_contDiff {X : Type*} [Fintype X] [DecidableEq X] {f : ℝ → Op X}
    (h : ∀ s t, ContDiff ℝ ∞ fun τ => f τ s t) : ContDiff ℝ ∞ f := by
  have h1 : f = fun τ => ∑ s, ∑ t, (LinearMap.toContinuousLinearMap
      ((LinearMap.toSpanSingleton ℂ (Op X) (Matrix.single s t 1)).restrictScalars ℝ)) (f τ s t) := by
    funext τ
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f τ)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    simp
  rw [h1]
  exact ContDiff.sum fun s _ => ContDiff.sum fun t _ => (ContinuousLinearMap.contDiff _).comp (h s t)

/-- Block terms that are smooth in time and gapped on each long ring give a path. -/
theorem rows_connected_smooth {b : ℕ} (hb : 0 < b) (K : ℕ) {h : ℝ → ∀ m m', Op (Fin (m + m'))}
    (hh : ∀ t m m', (h t m m').IsHermitian) (hs : ∀ m m' v v', ContDiff ℝ ∞ fun t => h t m m' v v')
    {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {n₁ : ℕ} (hgap : ∀ (n : ℕ) [NeZero n], n₁ ≤ n →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ r, RowsGap g (rowsRing b n (h t)) r) :
    Connected b (rowsFam K fun n _ => rowsRing b n (h 0)) (rowsFam K fun n _ => rowsRing b n (h 1)) := by
  obtain ⟨R, n₀, G, hG, hr⟩ := rows_local_rule hb K
  refine connected_of_smooth (F := fun t => rowsFam K fun n _ => rowsRing b n (h t)) (R := R)
    (n₀ := max n₀ (max n₁ 3)) (rule := fun q t => rowsRule R (h t) q + G)
    (fun q t => (rowsRule_isHermitian (hh t) q).add hG)
    (fun q => (rows_contDiff (rowsRule_smooth hs q)).add contDiff_const) hg
    fun N M _ _ l hl t ht => ⟨hr N M l (deform_goodLabel_mono hl (le_max_left _ _)) (h t), ?_⟩
  have h1 := hl.large_fst
  have h2 := hl.large_snd
  obtain ⟨r, hr⟩ := hgap N (by omega) t ht
  exact ⟨_, rows_fourGap (by omega) (by omega) hl.even_area hg.le hg1 hr⟩

/-- Two ring Hamiltonians with the same zero vector are connected by the straight path. -/
theorem rows_connected_common {b K : ℕ} {B₀ B₁ : ∀ n [NeZero n], Op (ZMod n)} {H₀ H₁ : Family K}
    (h₀ : LocalSum b H₀) (h₁ : LocalSum b H₁) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {n₁ : ℕ}
    (he : ∀ (N M : ℕ) [NeZero N] [NeZero M] (l : Torus N M → Label K), n₁ ≤ N →
      H₀ N M l = rowsFam K B₀ N M l ∧ H₁ N M l = rowsFam K B₁ N M l)
    (hgap : ∀ (n : ℕ) [NeZero n], n₁ ≤ n → ∃ r, RowsGap g (B₀ n) r ∧ RowsGap g (B₁ n) r) :
    Connected b H₀ H₁ := by
  refine connected_of_common_kernel h₀ h₁ hg (n₀ := max n₁ 3) fun N M _ _ l hl => ?_
  have h1 := hl.large_fst
  have h2 := hl.large_snd
  obtain ⟨r, hr₀, hr₁⟩ := hgap N (by omega)
  obtain ⟨h3, h4⟩ := he N M l (by omega)
  rw [h3, h4]
  exact ⟨_, rows_fourGap (by omega) (by omega) hl.even_area hg.le hg1 hr₀,
    rows_fourGap (by omega) (by omega) hl.even_area hg.le hg1 hr₁⟩

/-! ### The two ends of the path -/

theorem rows_penalty_push {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    (f : X → W) (x : X) : push f (onePenalty x) = onePenalty (f x) := by
  funext s t
  by_cases h : ∀ w, w ∉ Set.range f → s w = t w
  · rw [push_of_agree _ h]
    by_cases hst : s = t
    · subst hst; simp [onePenalty]
    · have h1 : s ∘ f ≠ t ∘ f := fun hc => hst (funext fun w => by
        by_cases hw : w ∈ Set.range f
        · obtain ⟨y, rfl⟩ := hw; exact congrFun hc y
        · exact h w hw)
      rw [onePenalty, onePenalty, Matrix.diagonal_apply_ne _ h1, Matrix.diagonal_apply_ne _ hst]
  · push Not at h
    obtain ⟨w, hw, hne⟩ := h
    rw [push_of_not_agree _ ⟨w, hw, hne⟩, onePenalty, Matrix.diagonal_apply_ne]
    rintro rfl; exact hne rfl

theorem rows_plain_split (K : ℕ) {N M : ℕ} [NeZero N] [NeZero M] (l : Torus N M → Label K) :
    plainHam K N M l = ∑ x : Torus N M, onePenalty ((x, 1) : Reg N M) + ∑ i, restTerm i := by
  rw [plainHam, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [restTerm, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, add_assoc]

theorem rows_plain_eq (K : ℕ) {N M : ℕ} [NeZero N] [NeZero M] (l : Torus N M → Label K) :
    plainHam K N M l = rowsFam K (fun n _ => ∑ x : ZMod n, onePenalty x) N M l := by
  rw [rows_plain_split, rowsFam, Fintype.sum_prod_type, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [push_sum]
  exact Finset.sum_congr rfl fun x _ => (rows_penalty_push (embRow y) x).symm

theorem rows_plain_localSum (b K : ℕ) : LocalSum b (plainHam K) := by
  obtain ⟨ρ, n₁, G, hG, hrest⟩ := rows_rest_local
  let o : Box ρ := ⟨0, by rw [circuit_mem_box]; simp⟩
  refine ⟨ρ, n₁, fun _ => onePenalty (o, 1) + G, fun _ => Matrix.IsHermitian.add ?_ hG,
    fun N M _ _ l hl => ?_⟩
  · rw [onePenalty, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; funext s; by_cases h : s (o, 1) = 1 <;> simp [h]
  · simp only [push_add, Finset.sum_add_distrib]
    rw [rows_plain_split, hrest N M hl.large_fst hl.large_snd]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [rows_penalty_push]
    congr 1
    simp [spot, o, toTorus]

theorem rows_ref_eq (K : ℕ) {w N M : ℕ} [NeZero N] [NeZero M] (hw : w ≤ N) (l : Torus N M → Label K) :
    refHam w K N M l = rowsFam K (fun n _ => ∑ x : ZMod n, ringTerm (rowPen w) x) N M l := by
  have h1 : refHam w K N M l = ∑ x : Torus N M, rowTerm (rowPen w) x + ∑ i, restTerm i := by
    rw [refHam, Fin.sum_univ_four, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [refTerm, restTerm, Sum.elim_inl, Sum.elim_inr]
    abel
  rw [h1, rowsFam, Fintype.sum_prod_type, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [push_sum]
  exact Finset.sum_congr rfl fun x _ => rowTerm_eq _ hw x y

theorem rows_ref_localSum (b w K : ℕ) : LocalSum b (refHam w K) := by
  obtain ⟨hh, hh2, -⟩ := rowPen_spec w
  obtain ⟨ρ, g, hg, n₁, href⟩ := refTerm_eq_push (rowPen w) hh hh2
  refine ⟨ρ, n₁, fun _ => ∑ k, g k, fun _ => ?_, fun N M _ _ l hl => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => (hg k).1
  · simp only [push_sum]
    rw [refHam, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ =>
      href N M hl.large_fst hl.large_snd k x

/-! ### The path of block projections -/

/-- The projections off the states `rowsTurn t` of the blocks. -/
noncomputable def rowsOff (t : ℝ) : ∀ m m', Op (Fin (m + m')) :=
  rowsOne fun m => 1 - Matrix.vecMulVec (rowsTurn t m) (star (rowsTurn t m))

theorem rowsOff_isHermitian (t : ℝ) (m m' : ℕ) : (rowsOff t m m').IsHermitian := by
  refine push_isHermitian _ (Matrix.isHermitian_one.sub ?_)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_star]

theorem rowsOff_smooth (m m' : ℕ) (v v' : Cfg (Fin (m + m'))) :
    ContDiff ℝ ∞ fun t => rowsOff t m m' v v' := by
  simp only [rowsOff, rowsOne, push]
  split_ifs
  · simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def]
    exact contDiff_const.sub ((rowsTurn_smooth _ _).mul
      (Complex.conjCLE.contDiff.comp (rowsTurn_smooth _ _)))
  · exact contDiff_const

theorem rowsOff_gap {b n : ℕ} [NeZero n] [NeZero (n / b)] (hb : GoodBlock b) (hq : 4 ≤ n / b) (t : ℝ) :
    RowsGap (49 / 50) (rowsRing b n (rowsOff t)) (rowsState b n (rowsTurn t)) :=
  (rowsRing_one_gap hq fun _ hm => rowsTurn_unit hb hm t).mono (by norm_num)

/-- Rows with any gapped Hamiltonian `B`, together with the vertex, face and reset terms. -/
theorem fourGap_rows {N M : ℕ} [NeZero N] [NeZero M] (hN : 1000 ≤ N) (hM : 1000 ≤ M)
    (h2 : Even (N * M)) {B : Op (ZMod N)} {r : Vec (ZMod N)} {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hr : star r ⬝ᵥ r = 1) (hBr : B *ᵥ r = 0)
    (hB : (B - (g : ℂ) • (1 - Matrix.vecMulVec r (star r))).PosSemidef) :
    ∃ P, FourGap g (∑ y : ZMod M, push (embRow y) B + ∑ i, restTerm i) P :=
  ⟨_, rows_fourGap (by omega) (by omega) h2 hg.le hg1 ⟨hr, hBr, hB⟩⟩

/-- The rows of the reference Hamiltonian can be deformed to one-site penalties on the start bits. -/
theorem connected_rows {b₀ w : ℕ} (hb : GoodBlock b₀) (hw : 4 * b₀ ≤ w) (K : ℕ) :
    Connected b₀ (refHam w K) (plainHam K) := by
  have hb5 := hb.1
  have hb0 : 0 < b₀ := by omega
  have hg : (0 : ℝ) < 49 / 50 := by norm_num
  have hg1 : (49 / 50 : ℝ) ≤ 1 := by norm_num
  have hdiv : ∀ n, 4 * b₀ ≤ n → 4 ≤ n / b₀ := fun n hn => (Nat.le_div_iff_mul_le hb0).2 hn
  obtain ⟨n₁, hnorm⟩ := rowVec_norm
  -- from the window penalties to the pair penalties
  have h1 : Connected b₀ (refHam w K)
      (rowsFam K fun n _ => rowsRing b₀ n (rowsPair b₀ (rowsAmp 0))) := by
    refine rows_connected_common (rows_ref_localSum b₀ w K)
      (rows_blocks_localSum hb0 K (rowsPair_isHermitian _ _)) hg hg1 (n₁ := max n₁ (w + 200))
      (B₀ := fun n _ => ∑ x : ZMod n, ringTerm (rowPen w) x)
      (B₁ := fun n _ => rowsRing b₀ n (rowsPair b₀ (rowsAmp 0)))
      (fun N M _ _ l hN => ⟨rows_ref_eq K (by omega) l, rfl⟩) fun n _ hn => ⟨rowVec n 70, ?_⟩
    rw [rowsRing_pair, rowsAmp_zero]
    exact rows_window_gap hb hw (by omega) (hnorm n (by omega))
  -- change the amplitude of the bonds
  have h2 := rows_connected_smooth hb0 K (h := fun t => rowsPair b₀ (rowsAmp t))
    (fun t => rowsPair_isHermitian _ _) (rowsPair_smooth hb) hg hg1 (n₁ := 4 * b₀)
    fun n _ hn t _ => by
      obtain ⟨r, c, hr, hc⟩ := rows_exists_unit (ringPairs_gap hb hn (rowsAmp_isBondAmp t)).1
      rw [rowsRing_pair]
      exact ⟨r, rows_pairs_gap hb hn (rowsAmp_isBondAmp t) hr hc⟩
  -- from the pair penalties to projections in the blocks
  have h3 : Connected b₀ (rowsFam K fun n _ => rowsRing b₀ n (rowsPair b₀ (rowsAmp 1)))
      (rowsFam K fun n _ => rowsRing b₀ n (rowsOff 0)) := by
    refine rows_connected_common (rows_blocks_localSum hb0 K (rowsPair_isHermitian _ _))
      (rows_blocks_localSum hb0 K (rowsOff_isHermitian 0)) hg hg1 (n₁ := 4 * b₀)
      (B₀ := fun n _ => rowsRing b₀ n (rowsPair b₀ (rowsAmp 1)))
      (B₁ := fun n _ => rowsRing b₀ n (rowsOff 0))
      (fun N M _ _ l hN => ⟨rfl, rfl⟩) fun n _ hn => ?_
    have hq := hdiv n hn
    have : NeZero (n / b₀) := ⟨by omega⟩
    have h4 := rowsOff_gap hb hq 0
    obtain ⟨c, hc⟩ := rows_join_pin hb hq
    refine ⟨_, ?_, h4⟩
    rw [rowsRing_pair, rowsAmp_one]
    exact rows_pairs_gap hb hn rowsPin_isBondAmp h4.unit (by rw [rowsTurn_zero]; exact hc)
  -- turn the block states to the all-zero word
  have h4 := rows_connected_smooth hb0 K (h := rowsOff) rowsOff_isHermitian rowsOff_smooth hg hg1
    (n₁ := 4 * b₀) fun n _ hn t _ => by
      have hq := hdiv n hn
      have : NeZero (n / b₀) := ⟨by omega⟩
      exact ⟨_, rowsOff_gap hb hq t⟩
  -- from the projections in the blocks to the one-site penalties
  have h5 : Connected b₀ (rowsFam K fun n _ => rowsRing b₀ n (rowsOff 1)) (plainHam K) := by
    refine rows_connected_common (rows_blocks_localSum hb0 K (rowsOff_isHermitian 1))
      (rows_plain_localSum b₀ K) hg hg1 (n₁ := 4 * b₀)
      (B₀ := fun n _ => rowsRing b₀ n (rowsOff 1)) (B₁ := fun n _ => ∑ x : ZMod n, onePenalty x)
      (fun N M _ _ l hN => ⟨rfl, rows_plain_eq K l⟩) fun n _ hn => ?_
    have hq := hdiv n hn
    have : NeZero (n / b₀) := ⟨by omega⟩
    have h6 := rowsOff_gap hb hq 1
    rw [rowsTurn_one, rowsState_zero] at h6
    exact ⟨_, h6, (rows_plain_gap n).mono hg1⟩
  exact (((h1.trans h2).trans h3).trans h4).trans h5

end SpinLiquid
