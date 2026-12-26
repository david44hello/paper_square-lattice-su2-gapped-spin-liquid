-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Lattice

/-!
# States of the infinite square lattice, their Hilbert space, and the bulk Hamiltonian

A state is given by its values on the operators of all finite regions. Such a family is the same
thing as a state of the norm closure of the local matrix algebras.
-/

@[expose] public section
open scoped Matrix ComplexOrder InnerProductSpace

namespace SpinLiquid

/-- The inclusion of a region in a larger one. -/
def incl {X Y : Finset Plane} (h : X ⊆ Y) : X → Y := fun x => ⟨x, h x.2⟩

/-- A state on the local operators of the infinite lattice. -/
structure PlaneState where
  /-- expectation values of the operators on each finite region -/
  ev : (X : Finset Plane) → Op X →ₗ[ℂ] ℂ
  compat : ∀ (X Y : Finset Plane) (h : X ⊆ Y) (A : Op X), ev Y (push (incl h) A) = ev X A
  pos : ∀ (X : Finset Plane) (A : Op X), A.PosSemidef → 0 ≤ ev X A
  one : ∀ X : Finset Plane, ev X 1 = 1

/-- The translate of a region. -/
def shiftSet (X : Finset Plane) (a : Plane) : Finset Plane := X.map (addRightEmbedding a)

/-- The translate of an operator. -/
noncomputable def shiftOp {X : Finset Plane} (a : Plane) (A : Op X) : Op (shiftSet X a) :=
  push (fun x : X => (⟨x + a, Finset.mem_map_of_mem _ x.2⟩ : shiftSet X a)) A

/-- Every translate of every term has expectation zero. -/
def FrustrationFree (terms : List LocalTerm) (f : PlaneState) : Prop :=
  ∀ h ∈ terms, ∀ a : Plane, f.ev (shiftSet h.supp a) (shiftOp a h.op) = 0

/-- Invariance under all lattice translations. -/
def TranslationInvariant (f : PlaneState) : Prop :=
  ∀ (a : Plane) (X : Finset Plane) (A : Op X), f.ev (shiftSet X a) (shiftOp a A) = f.ev X A

/-- Invariance under all spin rotations. -/
def RotationInvariant (f : PlaneState) : Prop :=
  ∀ u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∀ (X : Finset Plane) (A : Op X),
    f.ev X (spinRot u * A * (spinRot u)ᴴ) = f.ev X A

/-- Invariance under time reversal. -/
def TimeReversalInvariant (f : PlaneState) : Prop :=
  ∀ (X : Finset Plane) (A : Op X),
    f.ev X (spinRot flipY * A.map (starRingEnd ℂ) * (spinRot flipY)ᴴ) = starRingEnd ℂ (f.ev X A)

/-- The state is no proper convex combination of other states. -/
def PlaneState.IsPure (f : PlaneState) : Prop :=
  ∀ (g h : PlaneState) (s : ℝ), 0 < s → s < 1 →
    (∀ (X : Finset Plane) (A : Op X), f.ev X A = s * g.ev X A + (1 - s) * h.ev X A) → g = f ∧ h = f

/-- The energy per site of a translation-invariant state: the terms anchored at the origin. -/
noncomputable def energyDensity (terms : List LocalTerm) (f : PlaneState) : ℝ :=
  (terms.map fun h => (f.ev h.supp h.op).re).sum

/-- A cyclic representation of the local operators that gives the state `f`. -/
structure CyclicRep (f : PlaneState) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  /-- the action of the operators of each finite region -/
  act : (X : Finset Plane) → Op X →⋆ₐ[ℂ] (E →L[ℂ] E)
  compat : ∀ (X Y : Finset Plane) (h : X ⊆ Y) (A : Op X), act Y (push (incl h) A) = act X A
  /-- the cyclic vector -/
  vac : E
  ev_eq : ∀ (X : Finset Plane) (A : Op X), ⟪vac, act X A vac⟫_ℂ = f.ev X A
  cyclic : Dense {v : E | ∃ (X : Finset Plane) (A : Op X), act X A vac = v}

/-- The translates of `h` that meet the region `X`. -/
def anchors (h : LocalTerm) (X : Finset Plane) : Finset Plane :=
  (X ×ˢ h.supp).image fun p => p.1 - p.2

/-- The vector `[H, A] Ω`. Only finitely many terms contribute to the commutator. -/
noncomputable def commVec (terms : List LocalTerm) {f : PlaneState} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (r : CyclicRep f E)
    (X : Finset Plane) (A : Op X) : E :=
  (terms.map fun h => ∑ a ∈ anchors h X,
    (r.act _ (shiftOp a h.op) (r.act X A r.vac) - r.act X A (r.act _ (shiftOp a h.op) r.vac))).sum

/-- `T` is the operator `A Ω ↦ [H, A] Ω` on the space of all local vectors. -/
def IsGenerator (terms : List LocalTerm) {f : PlaneState} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (r : CyclicRep f E) (T : E →ₗ.[ℂ] E) : Prop :=
  (∀ v, v ∈ T.domain ↔ ∃ (X : Finset Plane) (A : Op X), r.act X A r.vac = v) ∧
  ∀ (X : Finset Plane) (A : Op X) (h : r.act X A r.vac ∈ T.domain),
    T ⟨r.act X A r.vac, h⟩ = commVec terms r X A

/-- The complex number `z` is in the resolvent set of `T`: the operator `T - z` has a bounded
everywhere defined inverse. -/
def InResolventSet {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ.[ℂ] E) (z : ℂ) : Prop :=
  ∃ R : E →L[ℂ] E, (∀ y, ∃ h : R y ∈ T.domain, T ⟨R y, h⟩ - z • R y = y) ∧
    ∀ x : T.domain, R (T x - z • (x : E)) = x

/-- The bulk Hamiltonian is the self-adjoint closure of `A Ω ↦ [H, A] Ω`. Zero is a simple
eigenvalue with eigenvector `Ω`, and the rest of the spectrum is at least `g`. -/
def BulkGap (terms : List LocalTerm) {f : PlaneState} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (r : CyclicRep f E) (g : ℝ) : Prop :=
  ∃ T : E →ₗ.[ℂ] E, IsGenerator terms r T ∧ T.IsClosable ∧ IsSelfAdjoint T.closure ∧
    (∀ x : T.closure.domain, T.closure x = 0 ↔ (x : E) ∈ Submodule.span ℂ {r.vac}) ∧
    ∀ z : ℂ, ¬ InResolventSet T.closure z → z = 0 ∨ ∃ s : ℝ, g ≤ s ∧ z = s

/-- Item 2 of Theorem 1.1. -/
def PlaneLiquid (terms : List LocalTerm) : Prop :=
  ∃ f : PlaneState, FrustrationFree terms f ∧ (∀ f', FrustrationFree terms f' → f' = f) ∧
    f.IsPure ∧ TranslationInvariant f ∧ RotationInvariant f ∧ TimeReversalInvariant f ∧
    (∀ f', TranslationInvariant f' → energyDensity terms f ≤ energyDensity terms f' ∧
      (energyDensity terms f' = energyDensity terms f → f' = f)) ∧
    (∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E),
      Nonempty (CyclicRep f E)) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (r : CyclicRep f E), BulkGap terms r (49 / 50)

end SpinLiquid
