-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.PlaneGround
public import SpinLiquid.Proofs.PlaneSymmetry
public import SpinLiquid.Proofs.Gns
public import SpinLiquid.Proofs.BulkForm
public import SpinLiquid.Proofs.BulkOperator

/-! # Item 2 of the theorem -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

theorem ParentData.plane {w K n₀ : ℕ} {t : Fin 4 → LocalTerm} (hP : ParentData w t K n₀)
    (hw : RowUnique w) : PlaneLiquid (List.ofFn t) := by
  have ht : ∀ h ∈ List.ofFn t, h.IsSymmetricProjection := by
    intro h hh
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' t h).mp hh
    exact hP.symmetric k
  obtain ⟨f, hff, hu, hlim⟩ := plane_ground hP hw
  obtain ⟨h1, h2, h3, h4, h5⟩ := unique_ground_consequences ht hff hu
  exact ⟨f, hff, hu, h1, h2, h3, h4, h5, exists_cyclicRep f, fun E _ _ _ r =>
    bulkGap_of_form ht hff r (by norm_num) (bulk_form hP hff hlim r)⟩

end SpinLiquid
