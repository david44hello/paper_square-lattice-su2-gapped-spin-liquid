-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.PlaneGround

/-! # The gap inequality for the quadratic form of the bulk Hamiltonian -/

@[expose] public section
open scoped Matrix ComplexOrder InnerProductSpace
namespace SpinLiquid

theorem form_incl_injective {X Y : Finset Plane} (h : X ⊆ Y) : Function.Injective (incl h) :=
  fun a b hab => Subtype.ext (congrArg (fun p : Y => (p : Plane)) hab)

theorem form_shift_injective (X : Finset Plane) (a : Plane) : Function.Injective
    fun x : X => (⟨x + a, Finset.mem_map_of_mem _ x.2⟩ : shiftSet X a) := fun x y h =>
  Subtype.ext (add_right_cancel (congrArg (fun p : shiftSet X a => (p : Plane)) h))

theorem form_radius (S : Finset Plane) : ∃ R : ℕ, ∀ z ∈ S, z ∈ Box R := by
  refine ⟨∑ z ∈ S, (z.1.natAbs + z.2.natAbs), fun z hz => ?_⟩
  have h1 : z.1.natAbs + z.2.natAbs ≤ ∑ z ∈ S, (z.1.natAbs + z.2.natAbs) :=
    Finset.single_le_sum (f := fun z : Plane => z.1.natAbs + z.2.natAbs) (fun _ _ => Nat.zero_le _) hz
  rw [circuit_mem_box]
  omega

/-! ### The commutator as an operator on one finite region -/

/-- `X` and all translates of the terms that meet it. -/
def formRegion (t : Fin 4 → LocalTerm) (X : Finset Plane) : Finset Plane :=
  X ∪ Finset.univ.biUnion fun k => (anchors (t k) X).biUnion fun a => shiftSet (t k).supp a

theorem formRegion_left (t : Fin 4 → LocalTerm) (X : Finset Plane) : X ⊆ formRegion t X :=
  Finset.subset_union_left

theorem formRegion_term {t : Fin 4 → LocalTerm} {X : Finset Plane} {k : Fin 4} {a : Plane}
    (ha : a ∈ anchors (t k) X) : shiftSet (t k).supp a ⊆ formRegion t X := by
  intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨a, ha, hz⟩⟩)

/-- The operator `A` on the large region. -/
noncomputable def formOp (t : Fin 4 → LocalTerm) {X : Finset Plane} (A : Op X) : Op (formRegion t X) :=
  push (incl (formRegion_left t X)) A

open Classical in
/-- A translated term on the large region. -/
noncomputable def formTerm (t : Fin 4 → LocalTerm) (X : Finset Plane) (k : Fin 4) (a : Plane) :
    Op (formRegion t X) :=
  if h : shiftSet (t k).supp a ⊆ formRegion t X then push (incl h) (shiftOp a (t k).op) else 0

/-- The commutator with the Hamiltonian. -/
noncomputable def formComm (t : Fin 4 → LocalTerm) {X : Finset Plane} (A : Op X) : Op (formRegion t X) :=
  ∑ k, ∑ a ∈ anchors (t k) X, (formTerm t X k a * formOp t A - formOp t A * formTerm t X k a)

section rep
variable {f : PlaneState} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (r : CyclicRep f E)

theorem form_sum_apply {ι : Type*} (s : Finset ι) (T : ι → E →L[ℂ] E) (v : E) :
    (∑ i ∈ s, T i) v = ∑ i ∈ s, T i v := map_sum (ContinuousLinearMap.apply ℂ E v) T s

theorem form_commVec (t : Fin 4 → LocalTerm) {X : Finset Plane} (A : Op X) :
    commVec (List.ofFn t) r X A = r.act _ (formComm t A) r.vac := by
  rw [commVec, List.map_ofFn, List.sum_ofFn, formComm, map_sum, form_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, form_sum_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 : r.act _ (formTerm t X k a) = r.act _ (shiftOp a (t k).op) := by
    rw [formTerm, dite_eq_left (formRegion_term ha), r.compat]
  have h2 : r.act _ (formOp t A) = r.act X A := r.compat _ _ _ _
  rw [map_sub, map_mul, map_mul, h1, h2]
  rfl

theorem form_inner {Y : Finset Plane} (A B : Op Y) :
    ⟪r.act Y A r.vac, r.act Y B r.vac⟫_ℂ = f.ev Y (Aᴴ * B) := by
  rw [← r.ev_eq, map_mul, ← Matrix.star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

end rep

/-! ### The inequality on a torus -/

section torus
variable {N M : ℕ} [NeZero N] [NeZero M]

/-- The position of a region on the torus. -/
def formPos (N M : ℕ) (Y : Finset Plane) : Y → Torus N M := fun z => toTorus 0 (z : Plane)

/-- The expectation of a local operator in a torus ground state. -/
noncomputable def formVal (N M : ℕ) [NeZero N] [NeZero M] {Y : Finset Plane} (B : Op Y) : ℂ :=
  star (psi N M 0) ⬝ᵥ (push (formPos N M Y) B *ᵥ psi N M 0)

omit [NeZero N] [NeZero M] in
theorem formPos_injective {R : ℕ} {Y : Finset Plane} (hY : ∀ z ∈ Y, z ∈ Box R) (hN : 2 * R + 1 ≤ N)
    (hM : 2 * R + 1 ≤ M) : Function.Injective (formPos N M Y) := by
  intro a b h
  have h1 := @toTorus_injOn R N M hN hM 0 ⟨a, hY a a.2⟩ ⟨b, hY b b.2⟩ h
  exact Subtype.ext (congrArg (fun p : Box R => (p : Plane)) h1)

/-- The ground state projection sees a local operator as a number. -/
theorem form_scalar {terms : List LocalTerm} (hT : TorusLiquid terms N M) {P : Op (Torus N M)}
    (hP : IsZeroProjection (torusHam terms N M) P) {R : ℕ} {Y : Finset Plane} (hY : ∀ z ∈ Y, z ∈ Box R)
    (hN : 2 * (2 * R + 1) ≤ N) (hM : 2 * (2 * R + 1) ≤ M) (B : Op Y) :
    ∃ c : ℂ, P * push (formPos N M Y) B * P = c • P := by
  obtain ⟨P', hP', h⟩ := hT.indistinguishable
  have hPP : P' = P := projection_unique hP'.selfAdjoint hP'.idempotent hP.selfAdjoint hP.idempotent
    fun v => (hP'.range v).trans (hP.range v).symm
  subst hPP
  have hb : ∀ y : Y, (-(R : ℤ) ≤ y.1.1 ∧ y.1.1 ≤ R) ∧ (-(R : ℤ) ≤ y.1.2 ∧ y.1.2 ≤ R) :=
    fun y => circuit_mem_box.mp (hY y y.2)
  let φ : Y → Fin (2 * R + 1) × Fin (2 * R + 1) := fun y =>
    (⟨(y.1.1 + R).toNat, by have := hb y; omega⟩, ⟨(y.1.2 + R).toNat, by have := hb y; omega⟩)
  have hφ : Function.Injective φ := by
    intro a b hab
    have h1 := congrArg (fun p : Fin (2 * R + 1) × Fin (2 * R + 1) => (p.1 : ℕ)) hab
    have h2 := congrArg (fun p : Fin (2 * R + 1) × Fin (2 * R + 1) => (p.2 : ℕ)) hab
    have ha := hb a
    have hb' := hb b
    simp only [φ] at h1 h2
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  let x₀ : Torus N M := toTorus 0 (-(R : ℤ), -(R : ℤ))
  have hbox : Function.Injective (boxAt x₀ (2 * R + 1) (2 * R + 1)) := by
    intro p q hpq
    have h1 := toTorus_inj_of_lt hpq
      (by have := p.1.2; have := q.1.2; rw [abs_lt]; constructor <;> simp only <;> omega)
      (by have := p.2.2; have := q.2.2; rw [abs_lt]; constructor <;> simp only <;> omega)
    have h2 := Prod.ext_iff.mp h1
    simp only [Nat.cast_inj] at h2
    exact Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)
  obtain ⟨c, hc⟩ := h (2 * R + 1) (2 * R + 1) hN hM x₀ (push φ B)
  refine ⟨c, ?_⟩
  rw [push_push hφ hbox] at hc
  have h3 : boxAt x₀ (2 * R + 1) (2 * R + 1) ∘ φ = formPos N M Y := by
    funext y
    have := hb y
    change toTorus (toTorus 0 _) _ = _
    rw [circuit_toTorus_add, formPos]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only [φ, Prod.fst_add, Prod.snd_add] <;> omega
  rwa [h3] at hc

/-- On the torus the commutator is the sum over the anchors. -/
theorem form_torus_comm {t : Fin 4 → LocalTerm} {X : Finset Plane} (A : Op X) {R : ℕ}
    (hY : ∀ z ∈ formRegion t X, z ∈ Box R) (hanc : ∀ k, ∀ z ∈ anchors (t k) X, z ∈ Box R)
    (hfit : ∀ k (x : Torus N M), Function.Injective fun z : (t k).supp => toTorus x (z : Plane))
    (hN : 2 * R + 1 ≤ N) (hM : 2 * R + 1 ≤ M) :
    torusHam (List.ofFn t) N M * push (formPos N M _) (formOp t A) -
      push (formPos N M _) (formOp t A) * torusHam (List.ofFn t) N M =
        push (formPos N M _) (formComm t A) := by
  classical
  have he := formPos_injective (N := N) (M := M) hY hN hM
  rw [torusHam_ofFn, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, formComm, push_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, push_sum]
  have hinj : Set.InjOn (fun a : Plane => (toTorus 0 a : Torus N M)) (anchors (t k) X) := by
    intro a ha b hb h
    have h1 := @toTorus_injOn R N M hN hM 0 ⟨a, hanc k a ha⟩ ⟨b, hanc k b hb⟩ h
    exact congrArg (fun p : Box R => (p : Plane)) h1
  have hA : push (formPos N M _) (formOp t A) = push (formPos N M X) A := by
    rw [formOp, push_push (form_incl_injective _) he]
    rfl
  rw [← Finset.sum_subset (Finset.subset_univ ((anchors (t k) X).image fun a => (toTorus 0 a : Torus N M))),
    Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have h1 : (t k).onTorus (toTorus 0 a : Torus N M) = push (formPos N M _) (formTerm t X k a) := by
      rw [formTerm, dite_eq_left (formRegion_term ha), push_push (form_incl_injective _) he, shiftOp,
        push_push (form_shift_injective _ _) (he.comp (form_incl_injective _)), LocalTerm.onTorus]
      congr 1
      funext z
      change toTorus (toTorus 0 a) z.1 = toTorus 0 (z.1 + a)
      rw [circuit_toTorus_add, add_comm]
    rw [push_sub, push_mul he, push_mul he, h1]
  · intro x _ hx
    rw [hA, sub_eq_zero, LocalTerm.onTorus]
    refine push_commute (hfit k x) ?_ ?_ _ _
    · intro a b h
      exact form_incl_injective (formRegion_left t X) (he h)
    · rw [Set.disjoint_left]
      rintro _ ⟨z, rfl⟩ ⟨y, hy⟩
      refine hx (Finset.mem_image.mpr ⟨y.1 - z.1, Finset.mem_image.mpr
        ⟨(y.1, z.1), Finset.mem_product.mpr ⟨y.2, z.2⟩, rfl⟩, ?_⟩)
      have h1 : toTorus (toTorus x z.1) (-z.1) = x := by
        rw [circuit_toTorus_add, add_neg_cancel]; simp [toTorus]
      have h2 : toTorus x z.1 = toTorus 0 y.1 := hy.symm
      rw [← h1, h2, circuit_toTorus_add, sub_eq_add_neg]

theorem form_torus {w K n₀ : ℕ} {t : Fin 4 → LocalTerm} (hP : ParentData w t K n₀) (X : Finset Plane)
    (A : Op X) : ∃ n₁ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₁ ≤ N → n₁ ≤ M → Even (N * M) →
      49 / 50 * ((formVal N M ((formOp t A)ᴴ * formOp t A)).re - ‖formVal N M (formOp t A)‖ ^ 2) ≤
        (formVal N M ((formOp t A)ᴴ * formComm t A)).re := by
  obtain ⟨n₁, hn₁⟩ := hP.torus
  obtain ⟨R, hR⟩ := form_radius (formRegion t X ∪ Finset.univ.biUnion fun k => anchors (t k) X)
  have hY : ∀ z ∈ formRegion t X, z ∈ Box R := fun z hz => hR z (Finset.mem_union_left _ hz)
  have hanc : ∀ k, ∀ z ∈ anchors (t k) X, z ∈ Box R := fun k z hz =>
    hR z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hz⟩))
  refine ⟨n₀ + n₁ + 2 * (2 * R + 1), fun N M _ _ hN hM h2 => ?_⟩
  have he := formPos_injective (N := N) (M := M) hY (by omega) (by omega)
  obtain ⟨-, hproj, -⟩ := hP.spectral (N := N) (M := M) (by omega) (by omega) h2
  obtain ⟨c, hc⟩ := form_scalar (hn₁ N M (by omega) (by omega) h2) hproj hY (by omega) (by omega)
    (formOp t A)
  have hcomm := form_torus_comm (N := N) (M := M) A hY hanc
    (hP.fits N M (by omega) (by omega)) (by omega) (by omega)
  have hψ := hP.ham_psi (N := N) (M := M) (by omega) (by omega) h2 0
  have hnorm := hP.psi_orthonormal (N := N) (M := M) (by omega) (by omega) h2 0 0
  rw [ite_eq_left rfl] at hnorm
  have hPψ : psiProj N M *ᵥ psi N M 0 = psi N M 0 := (hproj.range _).mpr (by
    rw [zeroSpace, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hψ)
  simp only [formVal]
  generalize hψ' : psi N M 0 = ψ at *
  have hdot : ∀ B : Op (formRegion t X), star ψ ⬝ᵥ (push (formPos N M _) ((formOp t A)ᴴ * B) *ᵥ ψ) =
      star (push (formPos N M _) (formOp t A) *ᵥ ψ) ⬝ᵥ (push (formPos N M _) B *ᵥ ψ) := fun B => by
    rw [push_mul he, push_conjTranspose, ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec]
  rw [hdot, hdot, ← hcomm, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hψ,
    Matrix.mulVec_zero, sub_zero]
  generalize push (formPos N M (formRegion t X)) (formOp t A) = B at *
  have h3 : psiProj N M *ᵥ (B *ᵥ ψ) = c • ψ := by
    conv_lhs => rw [← hPψ]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc, Matrix.smul_mulVec, hPψ]
  have h4 : star ψ ⬝ᵥ (B *ᵥ ψ) = c := by
    have h5 : star ψ ⬝ᵥ (psiProj N M *ᵥ (B *ᵥ ψ)) = star ψ ⬝ᵥ (B *ᵥ ψ) := by
      rw [Matrix.dotProduct_mulVec, ← hproj.selfAdjoint.eq, ← Matrix.star_mulVec, hPψ]
    rw [← h5, h3, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  have h6 : star (B *ᵥ ψ) ⬝ᵥ (psiProj N M *ᵥ (B *ᵥ ψ)) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    have h7 : star (B *ᵥ ψ) ⬝ᵥ ψ = starRingEnd ℂ c := by
      rw [← h4, starRingEnd_apply, Matrix.star_dotProduct]
    rw [h3, dotProduct_smul, h7, smul_eq_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h8 := (hP.bound (N := N) (M := M) (by omega) (by omega) h2).dotProduct_mulVec_nonneg (B *ᵥ ψ)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_sub, h6] at h8
  have h9 := (Complex.le_def.mp h8).1
  rw [smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re,
    Complex.zero_re] at h9
  rw [h4]
  linarith

end torus

theorem bulk_form {w K n₀ : ℕ} {t : Fin 4 → LocalTerm} (hP : ParentData w t K n₀) {f : PlaneState}
    (hff : FrustrationFree (List.ofFn t) f)
    (hlim : ∀ (X : Finset Plane) (A : Op X), ∀ ε > 0, ∃ n₁ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M],
        n₁ ≤ N → n₁ ≤ M → Even (N * M) → ∀ (x : Torus N M) (p : Fin 2 × Fin 2),
          ‖star (psi N M p) ⬝ᵥ (push (fun z : X => toTorus x (z : Plane)) A *ᵥ psi N M p) -
            f.ev X A‖ ≤ ε)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (r : CyclicRep f E)
    (X : Finset Plane) (A : Op X) :
    49 / 50 * (‖r.act X A r.vac‖ ^ 2 - ‖⟪r.vac, r.act X A r.vac⟫_ℂ‖ ^ 2) ≤
      (⟪r.act X A r.vac, commVec (List.ofFn t) r X A⟫_ℂ).re := by
  have hA : r.act X A = r.act _ (formOp t A) := (r.compat _ _ _ _).symm
  have h1 : ‖r.act X A r.vac‖ ^ 2 = (f.ev _ ((formOp t A)ᴴ * formOp t A)).re := by
    rw [← form_inner r, ← hA, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1, form_commVec, hA, form_inner, r.ev_eq]
  have hsize : ∀ n : ℕ, NeZero (2 * n + 2) := fun n => ⟨by omega⟩
  have hten : ∀ B : Op (formRegion t X), Filter.Tendsto
      (fun n : ℕ => formVal (2 * n + 2) (2 * n + 2) B) Filter.atTop (nhds (f.ev _ B)) := by
    intro B
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₁, hn₁⟩ := hlim _ B (ε / 2) (half_pos hε)
    refine ⟨n₁, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    exact hn₁ (2 * n + 2) (2 * n + 2) (by omega) (by omega) ⟨(n + 1) * (2 * n + 2), by ring⟩ 0 0
  obtain ⟨n₁, hn₁⟩ := form_torus hP X A
  refine le_of_tendsto_of_tendsto
    (((Complex.continuous_re.tendsto _).comp (hten ((formOp t A)ᴴ * formOp t A))).sub
      ((hten (formOp t A)).norm.pow 2) |>.const_mul (49 / 50))
    ((Complex.continuous_re.tendsto _).comp (hten ((formOp t A)ᴴ * formComm t A))) ?_
  filter_upwards [Filter.eventually_ge_atTop n₁] with n hn
  exact hn₁ (2 * n + 2) (2 * n + 2) (by omega) (by omega) ⟨(n + 1) * (2 * n + 2), by ring⟩

end SpinLiquid
