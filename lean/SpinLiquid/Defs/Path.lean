-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Lattice

/-!
# Uniformly gapped local paths to the toric code

Three clean two-level systems are adjoined at each site. Of the four registers at a site, `0` is
the physical spin, and `2`, `3` become the edges of the toric code that leave the site to the
right and upwards.
-/

@[expose] public section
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
