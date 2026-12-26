-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# One spin half per square lattice site: the statement of Theorem 1.1

This file holds every definition that the compared theorem uses, in the order of the library files
`SpinLiquid/Defs/Lattice.lean`, `SpinLiquid/Defs/Plane.lean` and `SpinLiquid/Defs/Path.lean`, and
then the statement of the theorem with an open proof. The proof is in the library `SpinLiquid`.

Every Hilbert space of a finite system is `⨂_{w ∈ W} ℂ²` for a finite set `W`. A vector is a
function on the configurations `W → Fin 2`, an operator is a matrix indexed by configurations.
-/

@[expose] public section

/-! ## Spins on the square torus, and Hamiltonians of finite range -/

section
open scoped Matrix ComplexOrder
namespace SpinLiquid
/-- Configurations (computational basis labels) of two-level systems on the set `W`. -/
abbrev Cfg (W : Type*) := W → Fin 2

/-- Vectors of `⨂_{w ∈ W} ℂ²`. -/
abbrev Vec (W : Type*) := Cfg W → ℂ

/-- Operators on `⨂_{w ∈ W} ℂ²`. -/
abbrev Op (W : Type*) := Matrix (Cfg W) (Cfg W) ℂ

open Classical in
/-- The operator on `W` that acts as `A` on the sites `f x` and as the identity on all other
sites. It is used for injective `f`. -/
noncomputable def push {X W : Type*} (f : X → W) (A : Op X) : Op W :=
  fun s t => if ∀ w, w ∉ Set.range f → s w = t w then A (s ∘ f) (t ∘ f) else 0

/-- The product operator `u ⊗ u ⊗ ⋯ ⊗ u`. For `u ∈ SU(2)` this is the global spin rotation. -/
def spinRot {W : Type*} [Fintype W] (u : Matrix (Fin 2) (Fin 2) ℂ) : Op W :=
  fun s t => ∏ w, u (s w) (t w)

/-- The rotation `iσ_y`. Time reversal is complex conjugation followed by `spinRot flipY`. -/
def flipY : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- The sites of the infinite square lattice. -/
abbrev Plane := ℤ × ℤ

/-- The sites of the `N` by `M` periodic square lattice. -/
abbrev Torus (N M : ℕ) := ZMod N × ZMod M

/-- The site `x + z` of the torus, for a torus site `x` and a plane vector `z`. -/
def toTorus {N M : ℕ} (x : Torus N M) (z : Plane) : Torus N M := (x.1 + (z.1 : ZMod N), x.2 + (z.2 : ZMod M))

/-- An operator on a finite subset of the square lattice. -/
structure LocalTerm where
  /-- the sites on which the operator acts -/
  supp : Finset Plane
  /-- the operator -/
  op : Op supp

/-- An orthogonal projection that commutes with all spin rotations and with time reversal. -/
structure LocalTerm.IsSymmetricProjection (h : LocalTerm) : Prop where
  selfAdjoint : h.op.IsHermitian
  idempotent : h.op * h.op = h.op
  rotation : ∀ u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, spinRot u * h.op = h.op * spinRot u
  timeReversal : spinRot flipY * h.op.map (starRingEnd ℂ) = h.op * spinRot flipY

/-- The translate of a local term that is anchored at the torus site `x`. -/
noncomputable def LocalTerm.onTorus (h : LocalTerm) {N M : ℕ} (x : Torus N M) : Op (Torus N M) :=
  push (fun z : h.supp => toTorus x z) h.op

/-- The sum of all translates of the listed terms on the `N` by `M` torus, with coefficient one. -/
noncomputable def torusHam (terms : List LocalTerm) (N M : ℕ) [NeZero N] [NeZero M] :
    Op (Torus N M) :=
  (terms.map fun h => ∑ x : Torus N M, h.onTorus x).sum

/-- The zero space of an operator. -/
noncomputable def zeroSpace {W : Type*} [Fintype W] [DecidableEq W] (H : Op W) :
    Submodule ℂ (Vec W) := LinearMap.ker H.mulVecLin

/-- `P` is the orthogonal projection onto the zero space of `H`. -/
structure IsZeroProjection {W : Type*} [Fintype W] [DecidableEq W] (H P : Op W) : Prop where
  selfAdjoint : P.IsHermitian
  idempotent : P * P = P
  range : ∀ v : Vec W, P *ᵥ v = v ↔ v ∈ zeroSpace H

/-- Translation of the torus by `a`: the content of the site `v` moves to `v + a`. -/
def translate {N M : ℕ} (a : Torus N M) (v : Vec (Torus N M)) : Vec (Torus N M) :=
  fun s => v fun w => s (w + a)

/-- The vectors of the zero space on which the unit translation in the first direction acts as
`p` and the unit translation in the second direction acts as `q`. For `p = ±1` this is
horizontal momentum `0` or `π`. -/
def momentumSpace {N M : ℕ} [NeZero N] [NeZero M] (H : Op (Torus N M)) (p q : ℂ) :
    Submodule ℂ (Vec (Torus N M)) where
  carrier := {v | v ∈ zeroSpace H ∧ translate (1, 0) v = p • v ∧ translate (0, 1) v = q • v}
  zero_mem' := ⟨Submodule.zero_mem _, (smul_zero p).symm, (smul_zero q).symm⟩
  add_mem' := fun {v w} hv hw => ⟨Submodule.add_mem _ hv.1 hw.1,
    (congrArg₂ (fun a b => a + b) hv.2.1 hw.2.1).trans (smul_add p v w).symm,
    (congrArg₂ (fun a b => a + b) hv.2.2 hw.2.2).trans (smul_add q v w).symm⟩
  smul_mem' := fun c v hv => ⟨Submodule.smul_mem _ c hv.1,
    (congrArg (fun a => c • a) hv.2.1).trans (smul_comm c p v),
    (congrArg (fun a => c • a) hv.2.2).trans (smul_comm c q v)⟩

/-- The sites `x + (i, j)` with `0 ≤ i < a` and `0 ≤ j < b`. -/
def boxAt {N M : ℕ} (x : Torus N M) (a b : ℕ) : Fin a × Fin b → Torus N M :=
  fun p => toTorus x ((p.1 : ℕ), (p.2 : ℕ))

/-- Item 1 of Theorem 1.1, for one torus. -/
structure TorusLiquid (terms : List LocalTerm) (N M : ℕ) [NeZero N] [NeZero M] : Prop where
  /-- the translates of the terms fit on the torus -/
  fits : ∀ h ∈ terms, ∀ x : Torus N M, Function.Injective fun z : h.supp => toTorus x (z : Plane)
  /-- the kernel has dimension four -/
  dim_kernel : Module.finrank ℂ (zeroSpace (torusHam terms N M)) = 4
  /-- it consists of singlets -/
  singlets : ∀ v ∈ zeroSpace (torusHam terms N M),
    ∀ u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, spinRot u *ᵥ v = v
  /-- the Hamiltonian is self-adjoint and its spectrum off the kernel is at least `49/50` -/
  selfAdjoint : (torusHam terms N M).IsHermitian
  gap : ∀ r ∈ spectrum ℝ (torusHam terms N M), r = 0 ∨ (49 / 50 : ℝ) ≤ r
  /-- no operator in a box of at most half the extent distinguishes the kernel vectors -/
  indistinguishable : ∃ P, IsZeroProjection (torusHam terms N M) P ∧
    ∀ a b : ℕ, 2 * a ≤ N → 2 * b ≤ M → ∀ (x : Torus N M) (A : Op (Fin a × Fin b)),
      ∃ c : ℂ, P * push (boxAt x a b) A * P = c • P
  /-- the joint momenta when the second period is odd -/
  momenta_of_odd_snd : Odd M →
    Module.finrank ℂ (momentumSpace (torusHam terms N M) 1 1) = 2 ∧
    Module.finrank ℂ (momentumSpace (torusHam terms N M) (-1) 1) = 2
  /-- the joint momenta when the first period is odd -/
  momenta_of_odd_fst : Odd N →
    Module.finrank ℂ (momentumSpace (torusHam terms N M) 1 1) = 2 ∧
    Module.finrank ℂ (momentumSpace (torusHam terms N M) 1 (-1)) = 2

end SpinLiquid
end

/-! ## States of the infinite lattice, their Hilbert space, and the bulk Hamiltonian -/

section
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
end

/-! ## Uniformly gapped local paths to the toric code -/

section
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator ContDiff
namespace SpinLiquid
/-- The enlarged system. -/
abbrev Sites4 (N M : ℕ) := Torus N M × Fin 4

/-- The penalty `|1⟩⟨1|` on one two-level system. -/
def onePenalty {W : Type*} [Fintype W] [DecidableEq W] (w : W) : Op W :=
  Matrix.diagonal fun s => if s w = 1 then 1 else 0

variable {N M : ℕ} [NeZero N] [NeZero M]

/-- The Hamiltonian on the physical spins, with one-site penalties for the adjoined ones. -/
noncomputable def stabilized (terms : List LocalTerm) (N M : ℕ) [NeZero N] [NeZero M] :
    Op (Sites4 N M) :=
  push (fun x => ((x, 0) : Sites4 N M)) (torusHam terms N M) +
    ∑ x : Torus N M, ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), onePenalty ((x, i) : Sites4 N M)

/-- The four edges at the vertex `x`. -/
def star4 (x : Torus N M) : Finset (Sites4 N M) :=
  {(x, 2), (toTorus x (-1, 0), 2), (x, 3), (toTorus x (0, -1), 3)}
/-- The four edges around the face with lower left corner `x`. -/
def face4 (x : Torus N M) : Finset (Sites4 N M) :=
  {(x, 2), (toTorus x (0, 1), 2), (x, 3), (toTorus x (1, 0), 3)}

/-- `(1 - ∏ Z) / 2` over the edges at a vertex. -/
def starTerm (x : Torus N M) : Op (Sites4 N M) :=
  Matrix.diagonal fun s => if ∑ p ∈ star4 x, s p = 1 then 1 else 0
/-- `(1 - ∏ X) / 2` over the edges of a face. -/
noncomputable def plaquetteTerm (x : Torus N M) : Op (Sites4 N M) := fun s t =>
  ((if s = t then 1 else 0) - if t = fun p => s p + (if p ∈ face4 x then 1 else 0) then 1 else 0) / 2

/-- The toric code on the registers 2 and 3, with one-site penalties on the registers 0 and 1. -/
noncomputable def toricCode (N M : ℕ) [NeZero N] [NeZero M] : Op (Sites4 N M) :=
  ∑ x : Torus N M, (starTerm x + plaquetteTerm x + onePenalty (x, 0) + onePenalty (x, 1))

/-- The registers at the sites `x + z` with `|z| ≤ R`, as images of plane positions. -/
def spot (R : ℕ) (x : Torus N M) :
    (Finset.Icc ((-(R : ℤ), -(R : ℤ)) : Plane) ((R : ℤ), (R : ℤ))) × Fin 4 → Sites4 N M :=
  fun p => (toTorus x p.1, p.2)

/-- A path of sums of local terms on the time interval `[0,1]`: `k` terms at each site, each on a
box of radius `R`, with norms and derivatives at most `C`, smooth on each of `n` pieces, with a
four-dimensional zero space and all other spectrum at least `g`. -/
structure GappedPath (R k n : ℕ) (C g : ℝ) (H₀ H₁ : Op (Sites4 N M))
    (p : Torus N M → Fin k → ℝ → Op (Sites4 N M)) : Prop where
  local_term : ∀ x j, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ A, p x j t = push (spot R x) A
  selfAdjoint : ∀ x j, ∀ t ∈ Set.Icc (0 : ℝ) 1, (p x j t).IsHermitian
  bound : ∀ x j, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p x j t‖ ≤ C
  continuous : ∀ x j, ContinuousOn (p x j) (Set.Icc 0 1)
  smooth : ∀ x j, ∀ i < n, ContDiffOn ℝ ∞ (p x j) (Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n))
  deriv_bound : ∀ x j, ∀ i < n, ∀ t ∈ Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n),
    ‖derivWithin (p x j) (Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)) t‖ ≤ C
  start_eq : ∑ x, ∑ j, p x j 0 = H₀
  end_eq : ∑ x, ∑ j, p x j 1 = H₁
  dim_kernel : ∀ t ∈ Set.Icc (0 : ℝ) 1, Module.finrank ℂ (zeroSpace (∑ x, ∑ j, p x j t)) = 4
  gap : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ spectrum ℝ (∑ x, ∑ j, p x j t), r = 0 ∨ g ≤ r

/-- Item 3 of Theorem 1.1: uniformly gapped paths to the toric code on all large tori of even
area, and one periodic rule for all large tori whose periods are divisible by a fixed number. -/
def PathToToricCode (terms : List LocalTerm) : Prop :=
  ∃ (R k n : ℕ) (C g : ℝ) (n₀ : ℕ), 0 < n ∧ 0 < g ∧
    (∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → Even (N * M) →
      ∃ p, GappedPath R k n C g (stabilized terms N M) (toricCode N M) p) ∧
    ∃ (Q : ℕ) (rule : ZMod Q × ZMod Q → Fin k → ℝ →
        Op ((Finset.Icc ((-(R : ℤ), -(R : ℤ)) : Plane) ((R : ℤ), (R : ℤ))) × Fin 4)), 0 < Q ∧
      ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → Q ∣ N → Q ∣ M → Even (N * M) →
        GappedPath R k n C g (stabilized terms N M) (toricCode N M) fun x j t =>
          push (spot R x) (rule (x.1.cast, x.2.cast) j t)

end SpinLiquid
end

/-! ## The theorem -/

namespace SpinLiquid

/-- **Theorem 1.1.** There is a finite list of orthogonal projections on finite subsets of the
square lattice, with one spin 1/2 at each site, each invariant under spin rotations and time
reversal, such that the sum of all their translates has the following properties.

(1) On all large tori of even area, with `M` rows of `N` sites, the kernel has dimension four and
consists of singlets, the spectrum off the kernel is at least `49/50`, and no operator in a box of
at most half the extent distinguishes the kernel vectors. For odd `M` the joint momenta in the
kernel are `(0, 0)` and `(π, 0)`, for odd `N` they are `(0, 0)` and `(0, π)`, each twice.

(2) On the infinite lattice there is a unique frustration-free state. It is pure, invariant under
translations, spin rotations and time reversal, and the only translation-invariant state of minimal
energy density. It has a cyclic representation. In each one the bulk Hamiltonian, the self-adjoint
closure of `A Ω ↦ [H, A] Ω`, has a simple zero and all other spectrum at least `49/50`.

(3) After three two-level systems are adjoined at each site, with one-site penalties, there are on
all large tori of even area piecewise smooth paths of sums of local terms to the toric code with
one-site penalties, with a four-dimensional kernel and a uniform gap. The range, the number of
terms at each site, their norms and their first derivatives on each piece are bounded uniformly,
and one periodic rule serves all large tori of even area whose periods are divisible by a fixed
number. -/
theorem theorem_1_1 : ∃ terms : List LocalTerm, (∀ h ∈ terms, h.IsSymmetricProjection) ∧
    (∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → Even (N * M) →
      TorusLiquid terms N M) ∧
    PlaneLiquid terms ∧ PathToToricCode terms := by
  sorry

end SpinLiquid
