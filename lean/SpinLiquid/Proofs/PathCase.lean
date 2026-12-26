-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Conjugate
public import SpinLiquid.Proofs.PathRows
public import SpinLiquid.Proofs.PathFlip

/-! # Item 3 of the theorem -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

/-! ### Estimates with projections -/

/-- Four orthonormal zero vectors and a quadratic form bound give `FourGap`. -/
theorem case_fourGap {W : Type*} [Fintype W] [DecidableEq W] {g : ℝ} {H : Op W}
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

/-- Two estimates off two commuting projections give one estimate off their product. -/
theorem case_join {n : Type*} [Fintype n] [DecidableEq n] {A B Q₁ Q₂ : Matrix n n ℂ} {g : ℝ}
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (h₁ : Q₁.IsHermitian ∧ Q₁ * Q₁ = Q₁)
    (h₂ : Q₂.IsHermitian ∧ Q₂ * Q₂ = Q₂) (hc : Q₁ * Q₂ = Q₂ * Q₁)
    (hA : (A - (g : ℂ) • (1 - Q₁)).PosSemidef) (hB : (B - (1 - Q₂)).PosSemidef) :
    (A + B - (g : ℂ) • (1 - Q₁ * Q₂)).PosSemidef := by
  obtain ⟨hS₁, hS₁'⟩ := one_sub_projection h₁.1 h₁.2
  obtain ⟨hS₂, hS₂'⟩ := one_sub_projection h₂.1 h₂.2
  have hcross : ((1 - Q₁) * (1 - Q₂)).PosSemidef := by
    have hc : (1 - Q₁) * (1 - Q₂) = (1 - Q₂) * (1 - Q₁) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hc]
      abel
    refine projection_posSemidef ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hS₁.eq, hS₂.eq, hc]
    · calc (1 - Q₁) * (1 - Q₂) * ((1 - Q₁) * (1 - Q₂))
          = (1 - Q₁) * ((1 - Q₂) * (1 - Q₁)) * (1 - Q₂) := by simp only [mul_assoc]
        _ = ((1 - Q₁) * (1 - Q₁)) * ((1 - Q₂) * (1 - Q₂)) := by
            rw [← hc]; simp only [mul_assoc]
        _ = _ := by rw [hS₁', hS₂']
  have hfinal := ((hA.add hB).add ((projection_posSemidef hS₂ hS₂').smul
    (show (0 : ℂ) ≤ ((1 - g : ℝ) : ℂ) by exact_mod_cast sub_nonneg.mpr hg1))).add (hcross.smul
      (show (0 : ℂ) ≤ (g : ℂ) by exact_mod_cast hg))
  convert hfinal using 1
  have hc1 : ((1 - g : ℝ) : ℂ) = 1 - (g : ℂ) := by push_cast; ring
  rw [hc1, sub_smul, one_smul]
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  module

/-! ### Clean auxiliary bits -/

section clean
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem case_clean_projection : (adjoin V * (adjoin V)ᴴ).IsHermitian ∧
    adjoin V * (adjoin V)ᴴ * (adjoin V * (adjoin V)ᴴ) = adjoin V * (adjoin V)ᴴ := by
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (adjoin V)ᴴ, adjoin_isometry, Matrix.one_mul]

/-- A vector without penalties on the registers 1, 2, 3 has clean auxiliary bits. -/
theorem case_clean_fix {v : Vec (V × Fin 4)}
    (h : ∀ p : V × Fin 3, onePenalty ((p.1, p.2.succ) : V × Fin 4) *ᵥ v = 0) :
    (adjoin V * (adjoin V)ᴴ) *ᵥ v = v := by
  have h1 : ∀ t : Cfg V, ((adjoin V)ᴴ *ᵥ v) t = v (lift4 t) := by
    intro t
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, adjoin_apply]
    rw [Finset.sum_eq_single (lift4 t)]
    · simp
    · intro s _ hs; simp [hs]
    · simp
  funext s
  rw [← Matrix.mulVec_mulVec, adjoin_mulVec, h1]
  by_cases hs : ∀ x i, i ≠ 0 → s (x, i) = 0
  · rw [ite_eq_left hs]
    congr 1
    funext p
    by_cases hp : p.2 = 0
    · rw [lift4, ite_eq_left hp, ← hp]
    · rw [lift4, ite_eq_right hp, hs p.1 p.2 hp]
  · rw [ite_eq_right hs]
    push Not at hs
    obtain ⟨x, i, hi, hx⟩ := hs
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    exact ((penalty_mulVec _ _).mp (h (x, j)) s (Fin.eq_one_of_ne_zero _ hx)).symm

theorem case_clean_kill (v : Vec V) (x : V) {i : Fin 4} (hi : i ≠ 0) :
    onePenalty ((x, i) : V × Fin 4) *ᵥ (adjoin V *ᵥ v) = 0 := by
  refine (penalty_mulVec _ _).mpr fun s hs => ?_
  rw [adjoin_mulVec, ite_eq_right]
  intro hc
  rw [hc x i hi] at hs
  exact absurd hs (by decide)

theorem case_adjoin_dot (v w : Vec V) : star (adjoin V *ᵥ v) ⬝ᵥ (adjoin V *ᵥ w) = star v ⬝ᵥ w := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, adjoin_isometry,
    Matrix.one_mulVec]

end clean

/-! ### The two Hamiltonians with a common kernel -/

theorem case_supp (t : Fin 4 → LocalTerm) : ∃ R₀ : ℕ, ∀ k, ∀ z ∈ (t k).supp, z ∈ Box R₀ := by
  let S : Finset Plane := Finset.univ.biUnion fun k => (t k).supp
  refine ⟨∑ z ∈ S, (z.1.natAbs + z.2.natAbs), fun k z hz => ?_⟩
  have hzS : z ∈ S := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hz⟩
  have h1 : z.1.natAbs + z.2.natAbs ≤ ∑ z ∈ S, (z.1.natAbs + z.2.natAbs) :=
    Finset.single_le_sum (f := fun z : Plane => z.1.natAbs + z.2.natAbs) (fun _ _ => Nat.zero_le _) hzS
  rw [circuit_mem_box]
  omega

theorem case_sum_three {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), f i = ∑ i : Fin 3, f i.succ := by
  rw [Fin.sum_univ_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← add_assoc]
  rfl

variable {w K n₀ b₀ : ℕ} {t : Fin 4 → LocalTerm}

theorem ParentData.case_localSum (hP : ParentData w t K n₀) :
    LocalSum (K := K) b₀ fun N M _ _ _ => stabilized (List.ofFn t) N M := by
  obtain ⟨R, hR⟩ := case_supp t
  let e : ∀ k, (t k).supp → Box R × Fin 4 := fun k z => (⟨z.1, hR k z.1 z.2⟩, 0)
  have he : ∀ k, Function.Injective (e k) := fun k a b h => by
    have h1 := congrArg (fun p : Box R × Fin 4 => p.1.1) h
    exact Subtype.ext h1
  let o : Box R := ⟨0, by rw [circuit_mem_box]; simp⟩
  refine ⟨R, n₀ + 2 * R + 1, fun _ => ∑ k, push (e k) (t k).op +
    ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), onePenalty (o, i), fun q => ?_, ?_⟩
  · refine Matrix.IsHermitian.add ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun k _ => push_isHermitian _ (hP.symmetric k).selfAdjoint
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => (penalty_projection _).1
  · intro N M _ _ l hl
    have h1 := hl.large_fst
    have h2 := hl.large_snd
    have hspot : ∀ x : Torus N M, Function.Injective (spot R x) := by
      intro x a b h
      have h3 := toTorus_injOn R (by omega) (by omega) x (Prod.ext_iff.mp h).1
      exact Prod.ext h3 (Prod.ext_iff.mp h).2
    have hinj : Function.Injective fun v : Torus N M => ((v, 0) : Reg N M) := fun a b h =>
      (Prod.ext_iff.mp h).1
    simp only [push_add, push_sum]
    rw [Finset.sum_add_distrib, stabilized, torusHam_ofFn, push_sum]
    congr 1
    · rw [Finset.sum_comm (s := (Finset.univ : Finset (Torus N M)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [push_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [LocalTerm.onTorus, push_push (hP.fits N M (by omega) (by omega) k x) hinj,
        push_push (he k) (hspot x)]
      rfl
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      rw [penalty_push]
      congr 1
      simp [spot, o, toTorus]

theorem ParentData.case_stab_fourGap (hP : ParentData w t K n₀) {N M : ℕ} [NeZero N] [NeZero M]
    (hN : n₀ ≤ N) (hM : n₀ ≤ M) (h2 : Even (N * M)) :
    FourGap (49 / 50) (stabilized (List.ofFn t) N M)
      (∑ p, Matrix.vecMulVec (adjoin (Torus N M) *ᵥ psi N M p) (star (adjoin (Torus N M) *ᵥ psi N M p))) := by
  have horth := hP.psi_orthonormal hN hM h2
  have hinj : Function.Injective fun v : Torus N M => ((v, 0) : Reg N M) := fun a b h =>
    (Prod.ext_iff.mp h).1
  have hpr := sum_projection horth
  refine case_fourGap (fun p q => by rw [case_adjoin_dot]; exact horth p q) (fun p => ?_) ?_
  · rw [stabilized, Matrix.add_mulVec, Matrix.mulVec_mulVec, push_spin_adjoin, ← Matrix.mulVec_mulVec,
      hP.ham_psi hN hM h2, Matrix.mulVec_zero, zero_add, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i hi => case_clean_kill _ _ ?_
    rintro rfl
    exact absurd hi (by decide)
  · have hpen : (∑ x : Torus N M, ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), onePenalty ((x, i) : Sites4 N M) -
        (1 - adjoin (Torus N M) * (adjoin (Torus N M))ᴴ)).PosSemidef := by
      have h3 := commuting_gap (g := fun p : Torus N M × Fin 3 => onePenalty ((p.1, p.2.succ) : Sites4 N M))
        (fun p => (penalty_projection _).1) (fun p => (penalty_projection _).2)
        (fun p q => penalty_comm _ _) (case_clean_projection (V := Torus N M)).1
        case_clean_projection.2 fun v hv => case_clean_fix hv
      rw [Fintype.sum_prod_type] at h3
      simp only [case_sum_three]
      exact h3
    have hH := push_posSemidef hinj (hP.bound hN hM h2)
    rw [push_sub, push_smul, push_sub, push_one hinj] at hH
    have hprod : push (fun v : Torus N M => ((v, 0) : Reg N M)) (psiProj N M) *
        (adjoin (Torus N M) * (adjoin (Torus N M))ᴴ) =
        ∑ p, Matrix.vecMulVec (adjoin (Torus N M) *ᵥ psi N M p) (star (adjoin (Torus N M) *ᵥ psi N M p)) := by
      rw [← Matrix.mul_assoc, push_spin_adjoin, psiProj, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    have hQ₁ := push_projection hinj ⟨hpr.1, hpr.2.1⟩
    have hQ₂ := case_clean_projection (V := Torus N M)
    have hcomm : push (fun v : Torus N M => ((v, 0) : Reg N M)) (psiProj N M) *
        (adjoin (Torus N M) * (adjoin (Torus N M))ᴴ) = adjoin (Torus N M) * (adjoin (Torus N M))ᴴ *
          push (fun v : Torus N M => ((v, 0) : Reg N M)) (psiProj N M) := by
      have h4 := (sum_projection (v := fun p => adjoin (Torus N M) *ᵥ psi N M p)
        fun p q => by rw [case_adjoin_dot]; exact horth p q).1
      rw [← hprod, Matrix.IsHermitian, Matrix.conjTranspose_mul, hQ₂.1.eq] at h4
      rw [← h4]
      congr 1
      exact hQ₁.1.eq
    rw [← hprod]
    exact case_join (by norm_num) (by norm_num) hQ₁ hQ₂ hcomm hH hpen

/-- The reference Hamiltonian is a sum of fixed local terms. -/
theorem case_ref_localSum : LocalSum b₀ (refHam w K) := by
  obtain ⟨hh, hh2, -⟩ := rowPen_spec w
  obtain ⟨ρ, g, hg, n₁, href⟩ := refTerm_eq_push (rowPen w) hh hh2
  refine ⟨ρ, n₁, fun _ => ∑ k, g k, fun _ => ?_, fun N M _ _ l hl => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => (hg k).1
  · simp only [push_sum]
    rw [refHam, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ =>
      href N M hl.large_fst hl.large_snd k x

/-- The conjugated reference Hamiltonian is a sum of local terms given by the coloring. -/
theorem case_conj_localSum {u : Fin 7 → Op (Box 80 × Fin 4)} (hu : ∀ k, (u k)ᴴ = u k ∧ u k * u k = 1) :
    LocalSum b₀ (fun N M _ _ l => (planeCircuit u fun x => (l x).1)ᴴ * refHam w K N M l *
      planeCircuit u fun x => (l x).1) := by
  obtain ⟨hh, hh2, -⟩ := rowPen_spec w
  obtain ⟨ρ, g, hg, n₁, href⟩ := refTerm_eq_push (rowPen w) hh hh2
  obtain ⟨R, n₂, loc, _, hloc⟩ := planeCircuit_conj K 80 ρ u
    fun k => by rw [(hu k).1]; exact ⟨(hu k).2, (hu k).2⟩
  let B : (Box R → Label K) → Op (Box R × Fin 4) := fun q => ∑ k, loc (fun z => (q z).1) (g k)
  refine ⟨R, n₁ + n₂, fun q => (1 / 2 : ℂ) • (B q + (B q)ᴴ), fun q => ?_, fun N M _ _ l hl => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    simp
  · have h1 := hl.large_fst
    have h2 := hl.large_snd
    have h3 : ∀ x : Torus N M, push (spot R x) (B fun z => l (toTorus x z)) =
        (planeCircuit u fun x => (l x).1)ᴴ * (∑ k, refTerm (rowPen w) k x) *
          planeCircuit u fun x => (l x).1 := by
      intro x
      rw [Matrix.mul_sum, Matrix.sum_mul]
      simp only [B, push_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [href N M (by omega) (by omega) k x]
      exact ((hloc N M (by omega) (by omega) _ hl.coloring x (g k)).1).symm
    have h4 : ∀ x : Torus N M, (∑ k, refTerm (rowPen w) k x).IsHermitian := by
      intro x
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [href N M (by omega) (by omega) k x]
      exact push_isHermitian _ (hg k).1
    have h5 : ∀ x : Torus N M, push (spot R x) ((1 / 2 : ℂ) • ((B fun z => l (toTorus x z)) +
        (B fun z => l (toTorus x z))ᴴ)) = push (spot R x) (B fun z => l (toTorus x z)) := by
      intro x
      have h6 : (push (spot R x) (B fun z => l (toTorus x z)))ᴴ =
          push (spot R x) (B fun z => l (toTorus x z)) := by
        rw [h3 x, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (h4 x).eq, Matrix.mul_assoc]
      rw [push_smul, push_add, push_conjTranspose, h6, ← two_smul ℂ, smul_smul]
      norm_num
    simp only [h5, h3]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, refHam, Finset.sum_comm]

/-- The estimate for the conjugated reference Hamiltonian, with the four decoded states. -/
theorem ParentData.case_conj_fourGap (hP : ParentData w t K n₀) {N M : ℕ} [NeZero N] [NeZero M]
    (hN : n₀ ≤ N) (hM : n₀ ≤ M) (h2 : Even (N * M)) (l : Torus N M → Label K) (c : Torus N M → Fin K) :
    FourGap (49 / 50) ((circuit gate c)ᴴ * refHam w K N M l * circuit gate c)
      (∑ p, Matrix.vecMulVec (adjoin (Torus N M) *ᵥ psi N M p) (star (adjoin (Torus N M) *ᵥ psi N M p))) := by
  have hl := hP.large
  obtain ⟨-, hk, hb⟩ := hP.reference N M hN hM h2
  have horth := hP.psi_orthonormal hN hM h2
  have hU := circuit_unitary (N := N) (M := M) (by omega) (by omega) c
  have hdec := fun p => decoder_psi (N := N) (M := M) (by omega) (by omega) p c
  have hback : ∀ p, (circuit gate c)ᴴ *ᵥ phi N M p = adjoin (Torus N M) *ᵥ psi N M p := fun p => by
    rw [← hdec p, Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec]
  refine case_fourGap (fun p q => by rw [case_adjoin_dot]; exact horth p q) (fun p => ?_) ?_
  · rw [← Matrix.mulVec_mulVec, hdec, ← Matrix.mulVec_mulVec, refHam, Matrix.sum_mulVec,
      Finset.sum_eq_zero, Matrix.mulVec_zero]
    intro k _
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun x _ => hk k x p
  · have h3 := hb.conjTranspose_mul_mul_same (circuit gate c)
    have h4 : (circuit gate c)ᴴ * (∑ p, Matrix.vecMulVec (phi N M p) (star (phi N M p))) * circuit gate c =
        ∑ p, Matrix.vecMulVec (adjoin (Torus N M) *ᵥ psi N M p) (star (adjoin (Torus N M) *ᵥ psi N M p)) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← hback p, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, hU.1, h4] at h3
    exact h3

theorem ParentData.path (hP : ParentData w t K n₀)
    (hb : GoodBlock b₀) (hw : 4 * b₀ ≤ w) : PathToToricCode (List.ofFn t) := by
  have hl := hP.large
  obtain ⟨u, hu, hgate⟩ := gate_eq_push
  have h1 : Connected (K := K) b₀ (fun N M _ _ _ => stabilized (List.ofFn t) N M)
      (fun N M _ _ l => (planeCircuit u fun x => (l x).1)ᴴ * refHam w K N M l *
        planeCircuit u fun x => (l x).1) :=
    connected_of_common_kernel hP.case_localSum (case_conj_localSum hu) (g := 49 / 50) (by norm_num)
      (n₀ := n₀) fun N M _ _ l hgl => by
        have h3 := hgl.large_fst
        have h4 := hgl.large_snd
        refine ⟨_, hP.case_stab_fourGap h3 h4 hgl.even_area, ?_⟩
        rw [← circuit_eq_plane (hgate N M (by omega) (by omega))]
        exact hP.case_conj_fourGap h3 h4 hgl.even_area l _
  have h2 : Connected b₀ (fun N M _ _ l => (planeCircuit u fun x => (l x).1)ᴴ * refHam w K N M l *
        planeCircuit u fun x => (l x).1) (refHam w K) :=
    connected_circuit u hu case_ref_localSum (g := 49 / 50) (by norm_num) (n₀ := n₀)
      fun N M _ _ l hgl => by
        obtain ⟨h5, h6, h7⟩ := hP.reference N M hgl.large_fst hgl.large_snd hgl.even_area
        refine ⟨_, case_fourGap h5 (fun p => ?_) h7⟩
        rw [refHam, Matrix.sum_mulVec]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Matrix.sum_mulVec]
        exact Finset.sum_eq_zero fun x _ => h6 k x p
  exact pathToToricCode_of_connected (lt_of_lt_of_le (by norm_num) hb.1) ⟨n₀, hP.colorable⟩ hP.extend
    ((h1.trans h2).trans ((connected_rows hb hw K).trans (connected_flip K b₀)))

end SpinLiquid
