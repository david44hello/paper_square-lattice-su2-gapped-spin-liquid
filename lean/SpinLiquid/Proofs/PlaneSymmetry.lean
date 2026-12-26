-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Plane
public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.LinAlg

/-! # Consequences of uniqueness: purity, symmetry, minimal energy density -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

theorem sym_incl_injective {X Y : Finset Plane} (h : X ⊆ Y) : Function.Injective (incl h) :=
  fun a b hab => Subtype.ext (congrArg (fun p : Y => (p : Plane)) hab)

theorem sym_shift_injective (X : Finset Plane) (a : Plane) : Function.Injective
    fun x : X => (⟨x + a, Finset.mem_map_of_mem _ x.2⟩ : shiftSet X a) := fun x y h =>
  Subtype.ext (add_right_cancel (congrArg (fun p : shiftSet X a => (p : Plane)) h))

theorem sym_mem_shift {X : Finset Plane} {a z : Plane} : z ∈ shiftSet X a ↔ ∃ x ∈ X, x + a = z := by
  simp [shiftSet]

theorem sym_shift_add (X : Finset Plane) (a b : Plane) :
    shiftSet (shiftSet X b) a ⊆ shiftSet X (b + a) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := sym_mem_shift.mp hz
  obtain ⟨x, hx, rfl⟩ := sym_mem_shift.mp hy
  exact sym_mem_shift.mpr ⟨x, hx, (add_assoc x b a).symm⟩

theorem sym_shift_shift {X : Finset Plane} (a b : Plane) (A : Op X) :
    push (incl (sym_shift_add X a b)) (shiftOp a (shiftOp b A)) = shiftOp (b + a) A := by
  rw [shiftOp, shiftOp, push_push (sym_shift_injective X b) (sym_shift_injective _ a),
    push_push ((sym_shift_injective _ a).comp (sym_shift_injective X b)) (sym_incl_injective _), shiftOp]
  congr 1
  funext x
  exact Subtype.ext (add_assoc (x : Plane) b a)

theorem sym_shift_zero {X : Finset Plane} (A : Op X) (f : PlaneState) :
    f.ev (shiftSet X 0) (shiftOp 0 A) = f.ev X A := by
  have h : X ⊆ shiftSet X 0 := fun x hx => sym_mem_shift.mpr ⟨x, hx, add_zero x⟩
  rw [← f.compat X (shiftSet X 0) h A, shiftOp]
  congr 2
  funext x
  exact Subtype.ext (add_zero (x : Plane))

theorem sym_shift_incl {X Y : Finset Plane} (h : X ⊆ Y) (a : Plane) : shiftSet X a ⊆ shiftSet Y a :=
  Finset.map_subset_map.mpr h

theorem sym_shift_push {X Y : Finset Plane} (h : X ⊆ Y) (a : Plane) (A : Op X) :
    shiftOp a (push (incl h) A) = push (incl (sym_shift_incl h a)) (shiftOp a A) := by
  rw [shiftOp, shiftOp, push_push (sym_incl_injective _) (sym_shift_injective _ _),
    push_push (sym_shift_injective _ _) (sym_incl_injective _)]
  rfl

theorem sym_term_pos {h : LocalTerm} (hh : h.IsSymmetricProjection) (f : PlaneState) (a : Plane) :
    0 ≤ f.ev (shiftSet h.supp a) (shiftOp a h.op) :=
  f.pos _ _ (push_posSemidef (sym_shift_injective _ _) (projection_posSemidef hh.selfAdjoint hh.idempotent))

/-! ### Transformed states -/

/-- The translated state. -/
noncomputable def symShift (f : PlaneState) (a : Plane) : PlaneState where
  ev X :=
    { toFun := fun A => f.ev (shiftSet X a) (shiftOp a A)
      map_add' := fun A B => by rw [shiftOp, push_add, map_add]; rfl
      map_smul' := fun c A => by rw [shiftOp, push_smul, map_smul]; rfl }
  compat X Y h A := by
    change f.ev _ (shiftOp a (push (incl h) A)) = _
    rw [sym_shift_push, f.compat]; rfl
  pos X A hA := f.pos _ _ (push_posSemidef (sym_shift_injective _ _) hA)
  one X := by
    change f.ev _ (shiftOp a 1) = 1
    rw [shiftOp, push_one (sym_shift_injective _ _), f.one]

theorem sym_flipY_mem : flipY ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [flipY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [flipY, Matrix.det_fin_two]

/-- Rotations act on local operators region by region. -/
theorem sym_rot_push {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] {f : X → W}
    (hf : Function.Injective f) (A : Op X) {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    spinRot u * push f A * (spinRot u)ᴴ = push f (spinRot u * A * (spinRot u)ᴴ) := by
  rw [spinRot_mul_push hf A hu, mul_assoc, (spinRot_unitary hu).2, mul_one]

/-- The rotated state. -/
noncomputable def symRot (f : PlaneState) {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : PlaneState where
  ev X :=
    { toFun := fun A => f.ev X (spinRot u * A * (spinRot u)ᴴ)
      map_add' := fun A B => by rw [mul_add, add_mul, map_add]
      map_smul' := fun c A => by rw [mul_smul_comm, smul_mul_assoc, map_smul]; rfl }
  compat X Y h A := by
    change f.ev Y (spinRot u * push (incl h) A * (spinRot u)ᴴ) = _
    rw [sym_rot_push (sym_incl_injective h) A hu, f.compat]; rfl
  pos X A hA := f.pos _ _ (hA.mul_mul_conjTranspose_same _)
  one X := by
    change f.ev X (spinRot u * 1 * (spinRot u)ᴴ) = 1
    rw [mul_one, (spinRot_unitary hu).2, f.one]

theorem sym_conj_push {X W : Type*} (f : X → W) (A : Op X) :
    (push f A).map (starRingEnd ℂ) = push f (A.map (starRingEnd ℂ)) := by
  ext s t
  simp only [Matrix.map_apply, push]
  split_ifs
  · rfl
  · exact map_zero _

theorem sym_conj_pos {X : Type*} [Fintype X] [DecidableEq X] {A : Op X} (hA : A.PosSemidef) :
    (A.map (starRingEnd ℂ)).PosSemidef := by
  have h : A.map (starRingEnd ℂ) = Aᵀ := by
    ext s t
    rw [Matrix.map_apply, Matrix.transpose_apply]
    exact hA.isHermitian.apply t s
  rw [h]
  exact hA.transpose

/-- The time-reversed state. -/
noncomputable def symRev (f : PlaneState) : PlaneState where
  ev X :=
    { toFun := fun A => starRingEnd ℂ (f.ev X (spinRot flipY * A.map (starRingEnd ℂ) * (spinRot flipY)ᴴ))
      map_add' := fun A B => by
        rw [Matrix.map_add _ (map_add _), mul_add, add_mul, map_add, map_add]
      map_smul' := fun c A => by
        have h : (c • A).map (starRingEnd ℂ) = (starRingEnd ℂ c) • A.map (starRingEnd ℂ) := by
          ext s t; simp
        rw [h, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, map_mul, Complex.conj_conj]
        rfl }
  compat X Y h A := by
    change starRingEnd ℂ (f.ev Y (spinRot flipY * (push (incl h) A).map (starRingEnd ℂ) *
      (spinRot flipY)ᴴ)) = _
    rw [sym_conj_push, sym_rot_push (sym_incl_injective h) _ sym_flipY_mem, f.compat]; rfl
  pos X A hA := by
    have h1 := f.pos X _ ((sym_conj_pos hA).mul_mul_conjTranspose_same (spinRot flipY))
    change 0 ≤ starRingEnd ℂ (f.ev X _)
    exact star_nonneg_iff.mpr h1
  one X := by
    change starRingEnd ℂ (f.ev X (spinRot flipY * (1 : Op X).map (starRingEnd ℂ) * (spinRot flipY)ᴴ)) = 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, (spinRot_unitary sym_flipY_mem).2, f.one,
      map_one]

/-- A sum of nonnegative numbers over a list that vanishes. -/
theorem sym_list_sum {α : Type*} {l : List α} {φ : α → ℝ} (h0 : ∀ x ∈ l, 0 ≤ φ x) :
    0 ≤ (l.map φ).sum ∧ ((l.map φ).sum = 0 → ∀ x ∈ l, φ x = 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => h0 x (List.mem_cons_of_mem _ hx)
    have h3 := h0 a List.mem_cons_self
    rw [List.map_cons, List.sum_cons]
    refine ⟨add_nonneg h3 h1, fun h x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · linarith
    · exact h2 (by linarith) x hx

/-- A unique frustration-free state of symmetric projections is pure, has all symmetries of the
terms, and is the only translation-invariant state of minimal energy density. -/
theorem unique_ground_consequences {terms : List LocalTerm}
    (ht : ∀ h ∈ terms, h.IsSymmetricProjection) {f : PlaneState} (hf : FrustrationFree terms f)
    (hu : ∀ f', FrustrationFree terms f' → f' = f) :
    f.IsPure ∧ TranslationInvariant f ∧ RotationInvariant f ∧ TimeReversalInvariant f ∧
      ∀ f', TranslationInvariant f' → energyDensity terms f ≤ energyDensity terms f' ∧
        (energyDensity terms f' = energyDensity terms f → f' = f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g h s hs hs1 hgh
    have key : ∀ T ∈ terms, ∀ a : Plane, g.ev (shiftSet T.supp a) (shiftOp a T.op) = 0 ∧
        h.ev (shiftSet T.supp a) (shiftOp a T.op) = 0 := by
      intro T hT a
      have h1 := sym_term_pos (ht T hT) g a
      have h2 := sym_term_pos (ht T hT) h a
      have h3 := hgh (shiftSet T.supp a) (shiftOp a T.op)
      rw [hf T hT a] at h3
      have hs' : (0 : ℂ) < s := by exact_mod_cast hs
      have hs1' : (0 : ℂ) < 1 - s := by
        have h4 : (0 : ℝ) < 1 - s := by linarith
        exact_mod_cast h4
      have h4 := (add_eq_zero_iff_of_nonneg (mul_nonneg hs'.le h1) (mul_nonneg hs1'.le h2)).mp h3.symm
      exact ⟨(mul_eq_zero.mp h4.1).resolve_left hs'.ne', (mul_eq_zero.mp h4.2).resolve_left hs1'.ne'⟩
    exact ⟨hu g fun T hT a => (key T hT a).1, hu h fun T hT a => (key T hT a).2⟩
  · intro a X A
    have h1 : symShift f a = f := hu _ fun T hT b => by
      change f.ev _ (shiftOp a (shiftOp b T.op)) = 0
      rw [← f.compat _ _ (sym_shift_add T.supp a b), sym_shift_shift]
      exact hf T hT (b + a)
    exact congrArg (fun g : PlaneState => g.ev X A) h1
  · intro u hu' X A
    have h1 : symRot f hu' = f := hu _ fun T hT b => by
      change f.ev _ (spinRot u * shiftOp b T.op * (spinRot u)ᴴ) = 0
      rw [shiftOp, sym_rot_push (sym_shift_injective _ _) _ hu', (ht T hT).rotation u hu', mul_assoc,
        (spinRot_unitary hu').2, mul_one]
      exact hf T hT b
    exact congrArg (fun g : PlaneState => g.ev X A) h1
  · intro X A
    have h1 : symRev f = f := hu _ fun T hT b => by
      change starRingEnd ℂ (f.ev _ (spinRot flipY * (shiftOp b T.op).map (starRingEnd ℂ) *
        (spinRot flipY)ᴴ)) = 0
      rw [shiftOp, sym_conj_push, sym_rot_push (sym_shift_injective _ _) _ sym_flipY_mem,
        (ht T hT).timeReversal, mul_assoc, (spinRot_unitary sym_flipY_mem).2, mul_one]
      have h2 := hf T hT b
      rw [shiftOp] at h2
      rw [h2, map_zero]
    have h2 := congrArg (fun g : PlaneState => starRingEnd ℂ (g.ev X A)) h1
    change starRingEnd ℂ (starRingEnd ℂ _) = _ at h2
    rwa [Complex.conj_conj] at h2
  · intro f' hf'
    have h0 : energyDensity terms f = 0 := by
      rw [energyDensity]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hy
      rw [← sym_shift_zero, hf T hT 0, Complex.zero_re]
    have hpos : ∀ T ∈ terms, 0 ≤ f'.ev T.supp T.op := fun T hT => by
      rw [← sym_shift_zero]; exact sym_term_pos (ht T hT) f' 0
    obtain ⟨h1, h2⟩ := sym_list_sum (l := terms) (φ := fun h => (f'.ev h.supp h.op).re)
      fun T hT => (Complex.le_def.mp (hpos T hT)).1
    rw [h0]
    refine ⟨h1, fun h => hu f' fun T hT a => ?_⟩
    rw [hf' a T.supp T.op]
    exact Complex.ext (h2 h T hT) (Complex.le_def.mp (hpos T hT)).2.symm

end SpinLiquid
