-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Spins on a finite set of sites, the square torus, and finite-range Hamiltonians

Every Hilbert space here is `⨂_{w ∈ W} ℂ²` for a finite set `W`. A vector is a function on the
configurations `W → Fin 2`, an operator is a matrix indexed by configurations.
-/

@[expose] public section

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
