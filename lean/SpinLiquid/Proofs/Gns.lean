-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Plane
public import SpinLiquid.Proofs.PlaneGround

/-! # Every state of the local operators has a cyclic representation

Local operators are realized as kernels on the configurations of the whole plane. On this vector
space the state defines a semi-definite inner product. The Hilbert space is its completion, and the
operators of each region act by multiplication from the left. -/

@[expose] public section
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator
namespace SpinLiquid

/-! ### Local operators as kernels -/

/-- The kernel of a local operator. -/
noncomputable def gnsKer (X : Finset Plane) (A : Op X) : Op Plane := push (Subtype.val : X → Plane) A

theorem gnsKer_incl {X Y : Finset Plane} (h : X ⊆ Y) (A : Op X) :
    gnsKer Y (push (incl h) A) = gnsKer X A := by
  rw [gnsKer, push_push (sym_incl_injective h) Subtype.val_injective]
  rfl

theorem gnsKer_injective (X : Finset Plane) : Function.Injective (gnsKer X) :=
  push_injective Subtype.val_injective

theorem gns_incl_self {X : Finset Plane} (h : X ⊆ X) (A : Op X) : push (incl h) A = A :=
  gnsKer_injective X (gnsKer_incl h A)

theorem gns_incl_incl {X Y Z : Finset Plane} (h : X ⊆ Y) (h' : Y ⊆ Z) (A : Op X) :
    push (incl h') (push (incl h) A) = push (incl (h.trans h')) A := by
  rw [push_push (sym_incl_injective h) (sym_incl_injective h')]
  rfl

/-- All kernels of local operators. -/
def gnsLocal : Submodule ℂ (Op Plane) where
  carrier := {F | ∃ (X : Finset Plane) (A : Op X), gnsKer X A = F}
  zero_mem' := ⟨∅, 0, push_zero _⟩
  add_mem' := by
    rintro _ _ ⟨X, A, rfl⟩ ⟨Y, B, rfl⟩
    refine ⟨X ∪ Y, push (incl Finset.subset_union_left) A + push (incl Finset.subset_union_right) B, ?_⟩
    rw [gnsKer, push_add]
    exact congrArg₂ (· + ·) (gnsKer_incl _ A) (gnsKer_incl _ B)
  smul_mem' := by
    rintro c _ ⟨X, A, rfl⟩
    exact ⟨X, c • A, push_smul _ _ _⟩

/-- The space of local operators with the inner product of the state `f`. -/
def GnsSpace (_ : PlaneState) : Type := gnsLocal

section space
variable {f : PlaneState}

noncomputable instance : AddCommGroup (GnsSpace f) := inferInstanceAs (AddCommGroup gnsLocal)
noncomputable instance : Module ℂ (GnsSpace f) := inferInstanceAs (Module ℂ gnsLocal)

/-- A local operator as a vector. -/
noncomputable def gnsVec (f : PlaneState) (X : Finset Plane) (A : Op X) : GnsSpace f :=
  (⟨gnsKer X A, X, A, rfl⟩ : gnsLocal)

theorem gnsVec_eq {X Y : Finset Plane} {A : Op X} {B : Op Y} :
    gnsVec f X A = gnsVec f Y B ↔ gnsKer X A = gnsKer Y B := Subtype.ext_iff

theorem gnsVec_add {X : Finset Plane} (A B : Op X) :
    gnsVec f X (A + B) = gnsVec f X A + gnsVec f X B := Subtype.ext (push_add _ _ _)

theorem gnsVec_smul {X : Finset Plane} (c : ℂ) (A : Op X) :
    gnsVec f X (c • A) = c • gnsVec f X A := Subtype.ext (push_smul _ _ _)

theorem gnsVec_incl {X Y : Finset Plane} (h : X ⊆ Y) (A : Op X) :
    gnsVec f Y (push (incl h) A) = gnsVec f X A := gnsVec_eq.mpr (gnsKer_incl h A)

theorem gnsVec_injective {X : Finset Plane} {A B : Op X} (h : gnsVec f X A = gnsVec f X B) : A = B :=
  gnsKer_injective X (gnsVec_eq.mp h)

theorem gns_exists (X : Finset Plane) (v : GnsSpace f) : ∃ (Z : Finset Plane) (_ : X ⊆ Z) (A : Op Z),
    v = gnsVec f Z A := by
  obtain ⟨F, Y, A, rfl⟩ := v
  exact ⟨X ∪ Y, Finset.subset_union_left, push (incl Finset.subset_union_right) A, (gnsVec_incl _ A).symm⟩

theorem gns_exists₂ (X : Finset Plane) (v w : GnsSpace f) : ∃ (Z : Finset Plane) (_ : X ⊆ Z)
    (A B : Op Z), v = gnsVec f Z A ∧ w = gnsVec f Z B := by
  obtain ⟨Y, hY, A, rfl⟩ := gns_exists X v
  obtain ⟨Z, hZ, B, rfl⟩ := gns_exists Y w
  exact ⟨Z, hY.trans hZ, push (incl hZ) A, B, (gnsVec_incl hZ A).symm, rfl⟩

theorem gns_exists₃ (v w u : GnsSpace f) : ∃ (Z : Finset Plane) (A B C : Op Z),
    v = gnsVec f Z A ∧ w = gnsVec f Z B ∧ u = gnsVec f Z C := by
  obtain ⟨Y, -, A, B, rfl, rfl⟩ := gns_exists₂ ∅ v w
  obtain ⟨Z, hZ, C, rfl⟩ := gns_exists Y u
  exact ⟨Z, push (incl hZ) A, push (incl hZ) B, C, (gnsVec_incl hZ A).symm, (gnsVec_incl hZ B).symm, rfl⟩

/-! ### The inner product -/

/-- The region of a vector. -/
noncomputable def gnsReg (v : GnsSpace f) : Finset Plane := (gns_exists ∅ v).choose
/-- The operator of a vector. -/
noncomputable def gnsOp (v : GnsSpace f) : Op (gnsReg v) := (gns_exists ∅ v).choose_spec.choose_spec.choose
theorem gnsOp_spec (v : GnsSpace f) : gnsVec f (gnsReg v) (gnsOp v) = v :=
  (gns_exists ∅ v).choose_spec.choose_spec.choose_spec.symm

/-- The inner product `f (Aᴴ B)`. -/
noncomputable def gnsForm (v w : GnsSpace f) : ℂ :=
  f.ev (gnsReg v ∪ gnsReg w) ((push (incl Finset.subset_union_left) (gnsOp v))ᴴ *
    push (incl Finset.subset_union_right) (gnsOp w))

theorem gnsForm_eq {Z : Finset Plane} (A B : Op Z) :
    gnsForm (gnsVec f Z A) (gnsVec f Z B) = f.ev Z (Aᴴ * B) := by
  generalize hv : gnsVec f Z A = v
  generalize hw : gnsVec f Z B = w
  let U := gnsReg v ∪ gnsReg w
  have hU : U ⊆ U ∪ Z := Finset.subset_union_left
  have hZ : Z ⊆ U ∪ Z := Finset.subset_union_right
  rw [gnsForm, ← f.compat U (U ∪ Z) hU, ← f.compat Z (U ∪ Z) hZ, push_mul (sym_incl_injective _),
    push_mul (sym_incl_injective _), push_conjTranspose, push_conjTranspose, gns_incl_incl, gns_incl_incl]
  have h1 : push (incl (Finset.subset_union_left.trans hU)) (gnsOp v) = push (incl hZ) A :=
    gnsVec_injective (f := f) (by rw [gnsVec_incl, gnsVec_incl, gnsOp_spec, hv])
  have h2 : push (incl (Finset.subset_union_right.trans hU)) (gnsOp w) = push (incl hZ) B :=
    gnsVec_injective (f := f) (by rw [gnsVec_incl, gnsVec_incl, gnsOp_spec, hw])
  rw [h1, h2]

/-- The semi-definite inner product of the state. -/
noncomputable abbrev gnsCore (f : PlaneState) : PreInnerProductSpace.Core ℂ (GnsSpace f) where
  inner := gnsForm
  conj_inner_symm v w := by
    obtain ⟨Z, -, A, B, rfl, rfl⟩ := gns_exists₂ ∅ v w
    rw [gnsForm_eq, gnsForm_eq, ← ground_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  re_inner_nonneg v := by
    obtain ⟨Z, -, A, rfl⟩ := gns_exists ∅ v
    rw [gnsForm_eq]
    exact (Complex.le_def.mp (f.pos Z _ (Matrix.posSemidef_conjTranspose_mul_self A))).1
  add_left v w u := by
    obtain ⟨Z, A, B, C, rfl, rfl, rfl⟩ := gns_exists₃ v w u
    rw [← gnsVec_add, gnsForm_eq, gnsForm_eq, gnsForm_eq, Matrix.conjTranspose_add, add_mul, map_add]
  smul_left v w c := by
    obtain ⟨Z, -, A, B, rfl, rfl⟩ := gns_exists₂ ∅ v w
    rw [← gnsVec_smul, gnsForm_eq, gnsForm_eq, Matrix.conjTranspose_smul, smul_mul_assoc, map_smul]
    rfl

noncomputable instance : SeminormedAddCommGroup (GnsSpace f) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := gnsCore f)
noncomputable instance : InnerProductSpace ℂ (GnsSpace f) := InnerProductSpace.ofCore (gnsCore f)

theorem gns_inner {Z : Finset Plane} (A B : Op Z) :
    ⟪gnsVec f Z A, gnsVec f Z B⟫_ℂ = f.ev Z (Aᴴ * B) := gnsForm_eq A B

theorem gns_norm_sq {Z : Finset Plane} (A : Op Z) : ‖gnsVec f Z A‖ ^ 2 = (f.ev Z (Aᴴ * A)).re := by
  rw [← gns_inner, inner_self_eq_norm_sq_to_K]
  norm_cast

/-! ### Multiplication from the left -/

/-- Multiplication by a local operator. -/
noncomputable def gnsMul (X : Finset Plane) (A : Op X) (v : GnsSpace f) : GnsSpace f :=
  gnsVec f (X ∪ gnsReg v) (push (incl Finset.subset_union_left) A *
    push (incl Finset.subset_union_right) (gnsOp v))

theorem gnsMul_eq {X Z : Finset Plane} (h : X ⊆ Z) (A : Op X) (B : Op Z) :
    gnsMul X A (gnsVec f Z B) = gnsVec f Z (push (incl h) A * B) := by
  generalize hv : gnsVec f Z B = v
  let U := X ∪ gnsReg v
  have hU : U ⊆ U ∪ Z := Finset.subset_union_left
  have hZ : Z ⊆ U ∪ Z := Finset.subset_union_right
  rw [gnsMul, ← gnsVec_incl hU, ← gnsVec_incl hZ, push_mul (sym_incl_injective _),
    push_mul (sym_incl_injective _), gns_incl_incl, gns_incl_incl, gns_incl_incl]
  have h1 : push (incl (Finset.subset_union_right.trans hU)) (gnsOp v) = push (incl hZ) B :=
    gnsVec_injective (f := f) (by rw [gnsVec_incl, gnsVec_incl, gnsOp_spec, hv])
  rw [h1]

open scoped MatrixOrder in
theorem gns_bound {X : Type*} [Fintype X] [DecidableEq X] (A : Op X) :
    (((‖A‖ ^ 2 : ℝ) : ℂ) • (1 : Op X) - Aᴴ * A).PosSemidef := by
  have h1 := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := A)
  rw [Matrix.le_iff] at h1
  convert h1 using 2
  rw [Algebra.algebraMap_eq_smul_one]
  ext i j
  simp [Matrix.smul_apply]

theorem gnsMul_norm (X : Finset Plane) (A : Op X) (v : GnsSpace f) : ‖gnsMul X A v‖ ≤ ‖A‖ * ‖v‖ := by
  obtain ⟨Z, h, B, rfl⟩ := gns_exists X v
  rw [gnsMul_eq h, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, gns_norm_sq, gns_norm_sq]
  have h1 := (push_posSemidef (sym_incl_injective h) (gns_bound A)).conjTranspose_mul_mul_same B
  rw [push_sub, push_smul, push_one (sym_incl_injective h), push_mul (sym_incl_injective h),
    push_conjTranspose, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one] at h1
  have h2 := (Complex.le_def.mp (f.pos Z _ h1)).1
  rw [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.zero_re,
    sub_nonneg] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]

/-- Multiplication by a local operator, as a bounded operator. -/
noncomputable def gnsMulL (f : PlaneState) (X : Finset Plane) (A : Op X) : GnsSpace f →L[ℂ] GnsSpace f :=
  LinearMap.mkContinuous
    { toFun := gnsMul X A
      map_add' := fun v w => by
        obtain ⟨Z, h, B, C, rfl, rfl⟩ := gns_exists₂ X v w
        rw [← gnsVec_add, gnsMul_eq h, gnsMul_eq h, gnsMul_eq h, mul_add, gnsVec_add]
      map_smul' := fun c v => by
        obtain ⟨Z, h, B, rfl⟩ := gns_exists X v
        rw [← gnsVec_smul, gnsMul_eq h, gnsMul_eq h, mul_smul_comm, gnsVec_smul]; rfl }
    ‖A‖ (gnsMul_norm X A)

theorem gnsMulL_vec {X Z : Finset Plane} (h : X ⊆ Z) (A : Op X) (B : Op Z) :
    gnsMulL f X A (gnsVec f Z B) = gnsVec f Z (push (incl h) A * B) := gnsMul_eq h A B

/-- Two bounded operators on the completion agree if they agree on the local vectors. -/
theorem gns_ext {S T : UniformSpace.Completion (GnsSpace f) →L[ℂ] UniformSpace.Completion (GnsSpace f)}
    (h : ∀ v : GnsSpace f, S v = T v) : S = T :=
  ContinuousLinearMap.ext fun x => by
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq S.continuous T.continuous
    | ih v => exact h v

theorem gns_completion (T : GnsSpace f →L[ℂ] GnsSpace f) (v : GnsSpace f) :
    T.completion (v : UniformSpace.Completion (GnsSpace f)) = ((T v : GnsSpace f) : UniformSpace.Completion _) :=
  ContinuousLinearMap.completion_apply_coe T v

/-- The operators of a region act on the Hilbert space. -/
noncomputable def gnsAct (f : PlaneState) (X : Finset Plane) : Op X →⋆ₐ[ℂ]
    (UniformSpace.Completion (GnsSpace f) →L[ℂ] UniformSpace.Completion (GnsSpace f)) where
  toFun A := (gnsMulL f X A).completion
  map_one' := gns_ext fun v => by
    obtain ⟨Z, h, B, rfl⟩ := gns_exists X v
    rw [gns_completion, gnsMulL_vec h, push_one (sym_incl_injective h), one_mul]; rfl
  map_mul' A A' := gns_ext fun v => by
    obtain ⟨Z, h, B, rfl⟩ := gns_exists X v
    change _ = (gnsMulL f X A).completion ((gnsMulL f X A').completion _)
    rw [gns_completion, gns_completion, gns_completion, gnsMulL_vec h, gnsMulL_vec h, gnsMulL_vec h,
      push_mul (sym_incl_injective h), mul_assoc]
  map_zero' := gns_ext fun v => by
    obtain ⟨Z, h, B, rfl⟩ := gns_exists X v
    rw [gns_completion, gnsMulL_vec h, push_zero, zero_mul]
    have h0 : gnsVec f Z 0 = 0 := Subtype.ext (push_zero _)
    rw [h0]; exact UniformSpace.Completion.coe_zero
  map_add' A A' := gns_ext fun v => by
    obtain ⟨Z, h, B, rfl⟩ := gns_exists X v
    change _ = (gnsMulL f X A).completion _ + (gnsMulL f X A').completion _
    rw [gns_completion, gns_completion, gns_completion, gnsMulL_vec h, gnsMulL_vec h, gnsMulL_vec h,
      push_add, add_mul, gnsVec_add, UniformSpace.Completion.coe_add]
  commutes' c := gns_ext fun v => by
    obtain ⟨Z, h, B, rfl⟩ := gns_exists X v
    rw [gns_completion, gnsMulL_vec h, Algebra.algebraMap_eq_smul_one, push_smul,
      push_one (sym_incl_injective h), smul_mul_assoc, one_mul, gnsVec_smul,
      UniformSpace.Completion.coe_smul, Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' A := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih v w =>
      obtain ⟨Z, h, B, C, rfl, rfl⟩ := gns_exists₂ X v w
      rw [gns_completion, gns_completion, UniformSpace.Completion.inner_coe,
        UniformSpace.Completion.inner_coe, gnsMulL_vec h, gnsMulL_vec h, gns_inner, gns_inner,
        Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, push_conjTranspose,
        Matrix.conjTranspose_conjTranspose, mul_assoc]

theorem gnsAct_vec {X Z : Finset Plane} (h : X ⊆ Z) (A : Op X) (B : Op Z) :
    gnsAct f X A (gnsVec f Z B : UniformSpace.Completion (GnsSpace f)) =
      (gnsVec f Z (push (incl h) A * B) : UniformSpace.Completion (GnsSpace f)) := by
  change (gnsMulL f X A).completion _ = _
  rw [gns_completion, gnsMulL_vec h]

theorem gnsVec_one (X Y : Finset Plane) : gnsVec f X 1 = gnsVec f Y 1 := by
  rw [← gnsVec_incl (Finset.subset_union_left : X ⊆ X ∪ Y), push_one (sym_incl_injective _),
    ← gnsVec_incl (Finset.subset_union_right : Y ⊆ X ∪ Y), push_one (sym_incl_injective _)]

/-- The unit operator as a vector. -/
noncomputable def gnsVac (f : PlaneState) : UniformSpace.Completion (GnsSpace f) := (gnsVec f ∅ 1 : GnsSpace f)

theorem gnsAct_vac (X : Finset Plane) (A : Op X) :
    gnsAct f X A (gnsVac f) = (gnsVec f X A : UniformSpace.Completion (GnsSpace f)) := by
  rw [gnsVac, gnsVec_one ∅ X, gnsAct_vec (Finset.Subset.refl X), gns_incl_self, mul_one]

/-- The cyclic representation of the state. -/
noncomputable def gnsRep (f : PlaneState) : CyclicRep f (UniformSpace.Completion (GnsSpace f)) where
  act := gnsAct f
  compat X Y h A := gns_ext fun v => by
    obtain ⟨Z, hZ, B, rfl⟩ := gns_exists Y v
    rw [gnsAct_vec hZ, gnsAct_vec (h.trans hZ), gns_incl_incl]
  vac := gnsVac f
  ev_eq X A := by
    rw [gnsAct_vac, gnsVac, gnsVec_one ∅ X, UniformSpace.Completion.inner_coe, gns_inner,
      Matrix.conjTranspose_one, one_mul]
  cyclic := by
    refine (UniformSpace.Completion.denseRange_coe (α := GnsSpace f)).mono ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨Z, -, B, rfl⟩ := gns_exists ∅ v
    exact ⟨Z, B, gnsAct_vac Z B⟩

end space

theorem exists_cyclicRep (f : PlaneState) : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E), Nonempty (CyclicRep f E) :=
  ⟨UniformSpace.Completion (GnsSpace f), inferInstance, inferInstance, inferInstance, ⟨gnsRep f⟩⟩

end SpinLiquid
