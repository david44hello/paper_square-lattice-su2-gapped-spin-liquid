-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.RowGap
public import SpinLiquid.Proofs.RowLocal

/-! # The gapped row of fluctuating intervals -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

/-- All large window lengths serve both the gap and the local uniqueness. -/
theorem row_main : ∃ w₀ : ℕ, ∀ w, w₀ ≤ w →
    (∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → star (rowVec n 70) ⬝ᵥ rowVec n 70 = 1 ∧
      (∀ x, ringTerm (rowPen w) x *ᵥ rowVec n 70 = 0) ∧
      ((∑ x, ringTerm (rowPen w) x) -
        ((49 / 50 : ℝ) : ℂ) • (1 - Matrix.vecMulVec (rowVec n 70) (star (rowVec n 70)))).PosSemidef) ∧
    ∀ (k : ℕ) (A : Op (Fin k)), ∃ a : ℂ, ∀ ε > 0, ∃ m n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      ∀ (x : ZMod n) (D : Op (ZMod n)), D.PosSemidef →
        (∀ j : ℤ, |j| ≤ m → (D * ringTerm (rowPen w) (x + (j : ZMod n))).trace = 0) →
        ‖(D * ringTerm A x).trace - a * D.trace‖ ≤ ε * ‖D.trace‖ := by
  obtain ⟨w₁, h₁⟩ := row_gap
  obtain ⟨w₂, h₂⟩ := row_local
  obtain ⟨n₂, hn₂⟩ := rowVec_norm
  refine ⟨max w₁ w₂, fun w hw => ?_⟩
  obtain ⟨n₁, hn₁⟩ := h₁ w ((le_max_left _ _).trans hw)
  refine ⟨⟨max n₁ n₂, fun n _ hn => ?_⟩, h₂ w ((le_max_right _ _).trans hw)⟩
  exact ⟨hn₂ n ((le_max_right _ _).trans hn), hn₁ n ((le_max_left _ _).trans hn)⟩

end SpinLiquid
