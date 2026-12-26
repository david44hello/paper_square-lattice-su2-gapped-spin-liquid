-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.LinAlg

/-! # Windows of legal words, and the penalty on a window -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

/-- A penalty `h` on `w` successive bits, translated to `x` on the ring. -/
noncomputable def ringTerm {n w : ℕ} (h : Op (Fin w)) (x : ZMod n) : Op (ZMod n) :=
  push (fun i : Fin w => x + ((i : ℕ) : ZMod n)) h

/-- A word on an interval in which successive ones have distance 70 or 71 and no 71 successive
positions are free of ones. -/
def WinLegal {w : ℕ} (v : Cfg (Fin w)) : Prop :=
  (∀ i j : Fin w, v i = 1 → (i : ℕ) < j → (j : ℕ) < i + 70 → v j = 0) ∧
  ∀ i : ℕ, i + 70 < w → ∃ j : Fin w, i ≤ j ∧ (j : ℕ) ≤ i + 70 ∧ v j = 1

open Classical in
/-- The number of leading zeros. -/
noncomputable def lead {w : ℕ} (v : Cfg (Fin w)) : ℕ :=
  (Finset.univ.filter fun i : Fin w => ∀ j ≤ i, v j = 0).card
open Classical in
/-- The number of trailing zeros. -/
noncomputable def trail {w : ℕ} (v : Cfg (Fin w)) : ℕ :=
  (Finset.univ.filter fun i : Fin w => ∀ j ≥ i, v j = 0).card

/-- The weight `2^{-(number of ones)/2}`. -/
noncomputable def winWeight {w : ℕ} (v : Cfg (Fin w)) : ℝ :=
  (Real.sqrt 2)⁻¹ ^ (Finset.univ.filter fun i => v i = 1).card

/-- The span of the class sums: weighted sums over the legal words with given numbers of leading
and trailing zeros. -/
def windowSpace (w : ℕ) : Submodule ℂ (Vec (Fin w)) where
  carrier := {f | ∃ g : ℕ → ℕ → ℂ, (∀ v, ¬ WinLegal v → f v = 0) ∧
    ∀ v, WinLegal v → f v = (winWeight v : ℂ) * g (lead v) (trail v)}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro f f' ⟨g, h0, h1⟩ ⟨g', h0', h1'⟩
    exact ⟨g + g', fun v hv => by simp [h0 v hv, h0' v hv],
      fun v hv => by simp [h1 v hv, h1' v hv, mul_add]⟩
  smul_mem' := by
    rintro c f ⟨g, h0, h1⟩
    exact ⟨c • g, fun v hv => by simp [h0 v hv], fun v hv => by simp [h1 v hv]; ring⟩

/-- The projection off the span of the class sums. -/
noncomputable def rowPen (w : ℕ) : Op (Fin w) := 1 - (exists_projection (windowSpace w)).choose

theorem rowPen_spec (w : ℕ) : (rowPen w).IsHermitian ∧ rowPen w * rowPen w = rowPen w ∧
    ∀ f, rowPen w *ᵥ f = 0 ↔ f ∈ windowSpace w := by
  obtain ⟨h1, h2, h3⟩ := (exists_projection (windowSpace w)).choose_spec
  obtain ⟨h4, h5⟩ := one_sub_projection h1 h2
  refine ⟨h4, h5, fun f => ?_⟩
  rw [rowPen, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  exact h3 f

theorem ringEmb_injective {n w : ℕ} [NeZero n] (hw : w ≤ n) (x : ZMod n) :
    Function.Injective fun i : Fin w => x + ((i : ℕ) : ZMod n) := by
  intro i j h
  have h1 : ((i : ℕ) : ZMod n) = ((j : ℕ) : ZMod n) := add_left_cancel h
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le i.2 hw),
    Nat.mod_eq_of_lt (lt_of_lt_of_le j.2 hw)] at h2
  exact Fin.ext h2

/-- A translated window penalty annihilates a vector exactly if all its slices are window vectors. -/
theorem ringTerm_rowPen_eq_zero {n w : ℕ} [NeZero n] (hw : w ≤ n) (x : ZMod n) (f : Vec (ZMod n)) :
    ringTerm (rowPen w) x *ᵥ f = 0 ↔ ∀ s : Cfg (ZMod n),
      (fun v : Cfg (Fin w) => f fun y => if h : ∃ i : Fin w, x + ((i : ℕ) : ZMod n) = y then v h.choose else s y)
        ∈ windowSpace w := by
  rw [ringTerm, push_mulVec_eq_zero (ringEmb_injective hw x)]
  refine forall_congr' fun s => ?_
  rw [(rowPen_spec w).2.2]
  have h : ∀ v : Cfg (Fin w), glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) s v =
      fun y => if h : ∃ i : Fin w, x + ((i : ℕ) : ZMod n) = y then v h.choose else s y := by
    intro v
    funext y
    by_cases hy : ∃ i : Fin w, x + ((i : ℕ) : ZMod n) = y
    · rw [dite_eq_left hy, glue, dite_eq_left hy]
    · rw [dite_eq_right hy, glue, dite_eq_right hy]
  simp only [h]

end SpinLiquid
