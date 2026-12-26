-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Model

/-! # The states between the stages of the decoder -/

@[expose] public section
namespace SpinLiquid
variable {N M : ℕ} [NeZero N] [NeZero M]

/-- The spins of a configuration of the enlarged system. -/
def spinBits (s : Cfg (Reg N M)) : Cfg (Torus N M) := fun x => s (x, 0)

open Classical in
/-- Physical state, clean start bits and edge bits. -/
noncomputable def st0 (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) : Vec (Reg N M) := fun s =>
  if startBits s = 0 ∧ edgeBits s = 0 then tileState T a (spinBits s) else 0

open Classical in
/-- Start bits recorded. -/
noncomputable def st1 (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) : Vec (Reg N M) := fun s =>
  if startBits s = T ∧ edgeBits s = 0 then tileState T a (spinBits s) else 0

/-- The spins of a decoded tiling: occupations at the tag sites, free spins at the value sites of
occupied slots, zero elsewhere. -/
def CodeShape (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) (s : Cfg (Torus N M)) : Prop :=
  (∀ x j, T x = 1 → s (tagSite (x, j)) = occ T a x j) ∧
  (∀ x j, T x = 1 → occ T a x j = 0 → s (valSite (x, j)) = 0) ∧
  ∀ v, (∀ x j, T x = 1 → v ≠ tagSite (x, j) ∧ v ≠ valSite (x, j)) → s v = 0

open Classical in
/-- Tiles decoded. -/
noncomputable def st2 (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) : Vec (Reg N M) := fun s =>
  if startBits s = T ∧ edgeBits s = 0 ∧ CodeShape T a (spinBits s) then
    ((∏ e : Edge N M, if Active T e ∧ a e = 1 then eps (spinBits s (valSite (end1 T e)))
      (spinBits s (valSite (end2 T e))) / Real.sqrt 2 else 1 : ℝ) : ℂ) else 0

open Classical in
/-- Spins reset, coarse chain in the edge bits. -/
noncomputable def st3 (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) : Vec (Reg N M) := fun s =>
  if startBits s = T ∧ edgeBits s = a ∧ spinBits s = 0 then 1 else 0

open Classical in
/-- Uniform superposition of all legal lifts of the coarse chain. -/
noncomputable def st4 (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) : Vec (Reg N M) := fun s =>
  if startBits s = T ∧ (Legal (edgeBits s) ∧ coarse T (edgeBits s) = a) ∧ spinBits s = 0 then
    (((Real.sqrt 2)⁻¹ ^ freeCount T : ℝ) : ℂ) else 0

end SpinLiquid
