-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Plane
public import SpinLiquid.Defs.Path
public import SpinLiquid.Proofs.PlaneCase
public import SpinLiquid.Proofs.PathCase

/-! # Theorem 1.1 -/

@[expose] public section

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
  obtain ⟨b₀, w, t, K, n₀, hb, hw, hP, hu⟩ := exists_parentData
  refine ⟨List.ofFn t, fun h hh => ?_, hP.torus, hP.plane hu, hP.path hb hw⟩
  obtain ⟨k, rfl⟩ := (List.mem_ofFn' t h).mp hh
  exact hP.symmetric k

end SpinLiquid
