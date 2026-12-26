-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.RefUnique

/-! # Local uniqueness for the physical spins -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

theorem unique_radius (S : Finset Plane) : ∃ R : ℕ, ∀ z ∈ S, z ∈ Box R := by
  refine ⟨∑ z ∈ S, (z.1.natAbs + z.2.natAbs), fun z hz => ?_⟩
  have h1 : z.1.natAbs + z.2.natAbs ≤ ∑ z ∈ S, (z.1.natAbs + z.2.natAbs) :=
    Finset.single_le_sum (f := fun z : Plane => z.1.natAbs + z.2.natAbs) (fun _ _ => Nat.zero_le _) hz
  rw [circuit_mem_box]
  omega

/-- The trace of a product of two positive matrices is not negative. -/
theorem unique_trace_nonneg {n : Type*} [Fintype n] [DecidableEq n] {D C : Matrix n n ℂ}
    (hD : D.PosSemidef) (hC : C.PosSemidef) : 0 ≤ (D * C).trace := by
  obtain ⟨B, rfl⟩ : ∃ B : Matrix n n ℂ, D = Bᴴ * B := by
    open scoped MatrixOrder in exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  rw [mul_assoc, Matrix.trace_mul_comm]
  exact (hC.mul_mul_conjTranspose_same B).trace_nonneg

/-- Positive operators on a large torus without energy in a large box give, up to a small
relative error, the same expectation to a given local operator. -/
theorem local_unique {w K n₀ : ℕ} {t : Fin 4 → LocalTerm} (hP : ParentData w t K n₀)
    (hw : RowUnique w) (X : Finset Plane) (A : Op X) :
    ∃ a : ℂ, ∀ ε > 0, ∃ m n₁ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₁ ≤ N → n₁ ≤ M →
      Even (N * M) → ∀ (x : Torus N M) (D : Op (Torus N M)), D.PosSemidef →
        (∀ k, ∀ z ∈ Box m, (D * (t k).onTorus (toTorus x z)).trace = 0) →
        ‖(D * push (fun z : X => toTorus x (z : Plane)) A).trace - a * D.trace‖ ≤ ε * ‖D.trace‖ := by
  have hl := hP.large
  obtain ⟨u, hu, hgate⟩ := gate_eq_push
  obtain ⟨hh, hh2, -⟩ := rowPen_spec w
  obtain ⟨ρ', g, hg, n₂, href⟩ := refTerm_eq_push (rowPen w) hh hh2
  obtain ⟨ρ, hρ⟩ := unique_radius X
  obtain ⟨R, n₃, _, loc', hconj⟩ := planeCircuit_conj K 80 ρ u
    fun k => by rw [(hu k).1]; exact ⟨(hu k).2, (hu k).2⟩
  obtain ⟨n₄, hn₄⟩ := hP.extend R
  -- one fixed pattern of the coloring
  let L := 2 * (n₀ + n₄) + 1 + 1
  obtain ⟨c', hc'⟩ := hP.colorable L L (by omega) (by omega) ⟨(n₀ + n₄ + 1) * L, by ring⟩
  let q : Box R → Fin K := fun z => c' (toTorus 0 (z : Plane))
  let e : X → Box ρ × Fin 4 := fun z => (⟨z.1, hρ z.1 z.2⟩, 0)
  have he : Function.Injective e := fun a b h =>
    Subtype.ext (congrArg (fun p : Box ρ × Fin 4 => (p.1 : Plane)) h)
  obtain ⟨a, ha⟩ := ref_unique hw R (loc' q (push e A))
  refine ⟨a, fun ε hε => ?_⟩
  obtain ⟨m, n₅, h⟩ := ha ε hε
  refine ⟨m, n₀ + n₂ + n₃ + n₄ + n₅ + 2 * ρ + 2 * ρ' + 1, fun N M _ _ hN hM h2 x D hD hz => ?_⟩
  obtain ⟨c, hc, hcq⟩ := hn₄ N M L L (by omega) (by omega) (by omega) (by omega) x 0 c' hc'
  have hU := circuit_unitary (N := N) (M := M) (by omega) (by omega) c
  have hW := decode_isometry (N := N) (M := M) (by omega) (by omega) c
  -- expectations in the decoded operator
  have htr : ∀ B : Op (Reg N M), (decode c * D * (decode c)ᴴ * B).trace = (D * pullBack c B).trace := by
    intro B
    rw [Matrix.mul_assoc (decode c * D), Matrix.mul_assoc (decode c), Matrix.trace_mul_comm,
      Matrix.mul_assoc D, pullBack]
  have h1 := h N M (by omega) (by omega) x (decode c * D * (decode c)ᴴ) (hD.mul_mul_conjTranspose_same _)
    fun k z hzm => by
      rw [htr]
      have hinj := place_injective ρ' (N := N) (M := M) (by omega) (by omega) (toTorus x z)
      have hproj : (refTerm (rowPen w) k (toTorus x z)).IsHermitian ∧
          refTerm (rowPen w) k (toTorus x z) * refTerm (rowPen w) k (toTorus x z) =
            refTerm (rowPen w) k (toTorus x z) := by
        rw [href N M (by omega) (by omega)]
        exact ⟨push_isHermitian _ (hg k).1, by rw [← push_mul hinj, (hg k).2]⟩
      have h3 := unique_trace_nonneg hD (compress_projection hW hproj.1 hproj.2).1
      have h4 := unique_trace_nonneg hD (hP.dominates N M (by omega) (by omega) h2 c hc k (toTorus x z))
      rw [Matrix.mul_sub, Matrix.trace_sub, hz k z hzm, zero_sub] at h4
      exact le_antisymm (neg_nonneg.mp h4) h3
  have h3 : (decode c * D * (decode c)ᴴ).trace = D.trace := by
    have h4 := htr 1
    rwa [mul_one, pullBack, Matrix.mul_one, hW, mul_one] at h4
  have hinjs : Function.Injective fun v : Torus N M => ((v, 0) : Reg N M) := fun a b h =>
    (Prod.ext_iff.mp h).1
  have hinjX : Function.Injective fun z : X => toTorus x (z : Plane) := fun a b h =>
    Subtype.ext (congrArg (fun p : Box ρ => (p : Plane))
      (@toTorus_injOn ρ N M (by omega) (by omega) x ⟨a, hρ a a.2⟩ ⟨b, hρ b b.2⟩ h))
  have h5 : pullBack c (push (place R x) (loc' q (push e A))) =
      push (fun z : X => toTorus x (z : Plane)) A := by
    have h6 := (hconj N M (by omega) (by omega) c hc x (push e A)).2
    have h7 : (fun z : Box R => c (toTorus x z)) = q := funext fun z => hcq z z.2
    rw [h7, push_push he (place_injective ρ (by omega) (by omega) x),
      ← circuit_eq_plane (hgate N M (by omega) (by omega)) c] at h6
    have h8 : push (place ρ x ∘ e) A =
        push (fun v : Torus N M => ((v, 0) : Reg N M)) (push (fun z : X => toTorus x (z : Plane)) A) := by
      rw [push_push hinjX hinjs]; rfl
    rw [← h6, h8, pullBack, decode, Matrix.conjTranspose_mul]
    generalize push (fun z : X => toTorus x (z : Plane)) A = T
    calc (adjoin (Torus N M))ᴴ * (circuit gate c)ᴴ * (circuit gate c *
          push (fun v : Torus N M => ((v, 0) : Reg N M)) T * (circuit gate c)ᴴ) *
          (circuit gate c * adjoin (Torus N M))
        = (adjoin (Torus N M))ᴴ * (((circuit gate c)ᴴ * circuit gate c) *
          (push (fun v : Torus N M => ((v, 0) : Reg N M)) T * (((circuit gate c)ᴴ * circuit gate c) *
          adjoin (Torus N M)))) := by simp only [Matrix.mul_assoc]
      _ = T := by
        rw [hU.1, Matrix.one_mul, Matrix.one_mul, push_spin_adjoin, ← Matrix.mul_assoc, adjoin_isometry,
          Matrix.one_mul]
  rwa [htr, h5, h3] at h1

end SpinLiquid
