-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Tilings

/-! # Translations permute the four ground states -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

-- Some hypotheses of the statements below are not needed in the proofs.
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {N M : ℕ}

/-! ### Shifted configurations -/

/-- Shift a configuration of the sites: the new value at `w` is the old value at `w + a`. -/
def translationsCfg (a : Torus N M) : Cfg (Torus N M) ≃ Cfg (Torus N M) where
  toFun T := fun w => T (w + a)
  invFun T := fun w => T (w - a)
  left_inv T := by funext w; simp
  right_inv T := by funext w; simp

/-- Shift an edge. -/
def translationsEdgeShift (a : Torus N M) : Edge N M ≃ Edge N M where
  toFun e := (e.1 + a, e.2)
  invFun e := (e.1 - a, e.2)
  left_inv e := by simp
  right_inv e := by simp

/-- Shift a configuration of the edges. -/
def translationsEdge (a : Torus N M) : Cfg (Edge N M) ≃ Cfg (Edge N M) where
  toFun z := fun e => z (e.1 + a, e.2)
  invFun z := fun e => z (e.1 - a, e.2)
  left_inv z := by funext e; simp
  right_inv z := by funext e; simp

theorem translations_cfg_apply (a : Torus N M) (T : Cfg (Torus N M)) (w : Torus N M) :
    translationsCfg a T w = T (w + a) := rfl

theorem translations_edge_apply (a : Torus N M) (z : Cfg (Edge N M)) (e : Edge N M) :
    translationsEdge a z e = z (e.1 + a, e.2) := rfl

/-! ### Steps commute with the shift -/

theorem translations_right (a x : Torus N M) (i : ℕ) : right x i + a = right (x + a) i := by
  ext <;> simp [right, add_right_comm]

theorem translations_left (a x : Torus N M) (i : ℕ) : left x i + a = left (x + a) i := by
  ext <;> simp [left, sub_add_eq_add_sub]

theorem translations_up (a x : Torus N M) : up x + a = up (x + a) := by
  ext <;> simp [up, add_right_comm]

theorem translations_down (a x : Torus N M) : down x + a = down (x + a) := by
  ext <;> simp [down, sub_add_eq_add_sub]

/-! ### Tiles, active edges and bundles -/

theorem translations_back (a : Torus N M) (T : Cfg (Torus N M)) (x : Torus N M) :
    back (translationsCfg a T) x = back T (x + a) := by
  simp only [back, translations_cfg_apply, translations_left]

theorem translations_start (a : Torus N M) (T : Cfg (Torus N M)) (x : Torus N M) :
    start (translationsCfg a T) x + a = start T (x + a) := by
  simp only [start, translations_back, translations_left]

theorem translations_tlen (a : Torus N M) (T : Cfg (Torus N M)) (x : Torus N M) :
    tlen (translationsCfg a T) x = tlen T (x + a) := by
  simp only [tlen, translations_cfg_apply, translations_right]

theorem translations_active (a : Torus N M) (T : Cfg (Torus N M)) (e : Edge N M) :
    Active (translationsCfg a T) e ↔ Active T (e.1 + a, e.2) := by
  simp only [Active, translations_cfg_apply, translations_right, translations_up]

theorem translations_bundleTail (a : Torus N M) (T : Cfg (Torus N M)) (z : Cfg (Edge N M))
    (x : Torus N M) :
    bundleTail (translationsCfg a T) (translationsEdge a z) x = bundleTail T z (x + a) := by
  unfold bundleTail
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (∀ j ∈ Finset.Icc 1 i, ¬ Active (translationsCfg a T) (right x j, 1)) ↔
      ∀ j ∈ Finset.Icc 1 i, ¬ Active T (right (x + a) j, 1) := by
    simp only [translations_active, translations_right]
  by_cases hq : ∀ j ∈ Finset.Icc 1 i, ¬ Active T (right (x + a) j, 1)
  · rw [ite_eq_left hq, ite_eq_left (hp.2 hq), translations_edge_apply, translations_right]
  · rw [ite_eq_right hq, ite_eq_right fun h => hq (hp.1 h)]

theorem translations_coarse (a : Torus N M) (T : Cfg (Torus N M)) (z : Cfg (Edge N M)) :
    coarse (translationsCfg a T) (translationsEdge a z) = translationsEdge a (coarse T z) := by
  funext e
  simp only [coarse, translations_active, translations_edge_apply, translations_bundleTail]

/-! ### Slots -/

theorem translations_end1 (a : Torus N M) (T : Cfg (Torus N M)) (e : Edge N M) :
    end1 T (e.1 + a, e.2) =
      ((end1 (translationsCfg a T) e).1 + a, (end1 (translationsCfg a T) e).2) := by
  unfold end1
  split_ifs <;> simp_all [translations_start, translations_cfg_apply]

theorem translations_end2 (a : Torus N M) (T : Cfg (Torus N M)) (e : Edge N M) :
    end2 T (e.1 + a, e.2) =
      ((end2 (translationsCfg a T) e).1 + a, (end2 (translationsCfg a T) e).2) := by
  unfold end2
  split_ifs <;>
    simp_all [translations_start, translations_cfg_apply, translations_up, translations_right]

theorem translations_valSite (a : Torus N M) (p : Torus N M × Fin 6) :
    valSite p + a = valSite (p.1 + a, p.2) := by
  simp only [valSite, translations_right]

theorem translations_occ (a : Torus N M) (T : Cfg (Torus N M)) (c : Cfg (Edge N M))
    (x : Torus N M) :
    occ (translationsCfg a T) (translationsEdge a c) x = occ T c (x + a) := by
  classical
  funext j
  unfold occ
  refine if_congr ?_ rfl rfl
  rw [← (translationsEdgeShift a).exists_congr_right
    (q := fun e => Active T e ∧ c e = 1 ∧ (end1 T e = (x + a, j) ∨ end2 T e = (x + a, j)))]
  refine exists_congr fun e => ?_
  have h1 : end1 T (translationsEdgeShift a e) = (x + a, j) ↔
      end1 (translationsCfg a T) e = (x, j) := by
    change end1 T (e.1 + a, e.2) = _ ↔ _
    rw [translations_end1, Prod.mk.injEq, add_left_inj, Prod.ext_iff (y := (x, j))]
  have h2 : end2 T (translationsEdgeShift a e) = (x + a, j) ↔
      end2 (translationsCfg a T) e = (x, j) := by
    change end2 T (e.1 + a, e.2) = _ ↔ _
    rw [translations_end2, Prod.mk.injEq, add_left_inj, Prod.ext_iff (y := (x, j))]
  rw [h1, h2, translations_active]
  rfl

/-! ### Words on a ring -/

theorem translations_legalWord {n : ℕ} (L : ℕ) {w : Cfg (ZMod n)} (hw : LegalWord L w)
    (b : ZMod n) : LegalWord L fun x => w (x + b) := by
  refine ⟨fun x hx j h1 h2 => ?_, fun x => ?_⟩
  · have := hw.1 (x + b) hx j h1 h2
    rwa [add_right_comm] at this
  · obtain ⟨j, h1, h2⟩ := hw.2 (x + b)
    exact ⟨j, h1, by rwa [add_right_comm] at h2⟩

theorem translations_legalWord_iff {n : ℕ} (L : ℕ) (w : Cfg (ZMod n)) (b : ZMod n) :
    LegalWord L (fun x => w (x + b)) ↔ LegalWord L w := by
  refine ⟨fun h => ?_, fun h => translations_legalWord L h b⟩
  have := translations_legalWord L h (-b)
  simpa using this

theorem translations_wordAmp {n : ℕ} [NeZero n] (L : ℕ) (w : Cfg (ZMod n)) (b : ZMod n) :
    wordAmp L (fun x => w (x + b)) = wordAmp L w := by
  classical
  have hc : (Finset.univ.filter fun x => w (x + b) = 1).card =
      (Finset.univ.filter fun x => w x = 1).card :=
    Finset.card_equiv (Equiv.addRight b) (by simp)
  unfold wordAmp
  simp only [translations_legalWord_iff]
  split_ifs
  · rw [hc]
  · rfl

theorem translations_rowVec {n : ℕ} [NeZero n] (L : ℕ) (w : Cfg (ZMod n)) (b : ZMod n) :
    rowVec n L (fun x => w (x + b)) = rowVec n L w := by
  simp only [rowVec, translations_wordAmp]

section torus
variable [NeZero N] [NeZero M]

theorem translations_rows (a : Torus N M) (T : Cfg (Torus N M)) :
    ∏ y, rowVec N 70 (fun x => translationsCfg a T (x, y)) =
      ∏ y, rowVec N 70 (fun x => T (x, y)) := by
  refine Fintype.prod_equiv (Equiv.addRight a.2) _ _ fun y => ?_
  exact translations_rowVec 70 (fun x => T (x, y + a.2)) a.1

theorem translations_freeCount (a : Torus N M) (T : Cfg (Torus N M)) :
    freeCount (translationsCfg a T) = freeCount T := by
  classical
  unfold freeCount
  refine Finset.card_equiv (Equiv.addRight a) fun x => ?_
  simp [translations_active]

/-! ### Tile states -/

theorem translations_tileState (a : Torus N M) (T : Cfg (Torus N M)) (c : Cfg (Edge N M))
    (s : Cfg (Torus N M)) :
    tileState (translationsCfg a T) (translationsEdge a c) (translationsCfg a s) =
      tileState T c s := by
  unfold tileState
  congr 2
  · refine Fintype.prod_equiv (Equiv.addRight a) _ _ fun x => ?_
    refine if_congr Iff.rfl ?_ rfl
    simp only [translations_cfg_apply, translations_tlen, translations_occ, translations_right,
      Equiv.coe_addRight]
  · refine Fintype.prod_equiv (translationsEdgeShift a) _ _ fun e => ?_
    change _ = if Active T (e.1 + a, e.2) ∧ c (e.1 + a, e.2) = 1 then
      eps (s (valSite (end1 T (e.1 + a, e.2)))) (s (valSite (end2 T (e.1 + a, e.2)))) /
        Real.sqrt 2 else 1
    simp only [translations_active, translations_edge_apply, translations_cfg_apply,
      translations_valSite, translations_end1, translations_end2]

/-! ### Sectors -/

theorem translations_inc (a : Torus N M) (z : Cfg (Edge N M)) (x : Torus N M) :
    inc (translationsEdge a z) x = inc z (x + a) := by
  simp only [inc, translations_edge_apply, translations_left, translations_down]

theorem translations_legal (a : Torus N M) (z : Cfg (Edge N M)) :
    Legal (translationsEdge a z) ↔ Legal z := by
  unfold Legal
  simp only [translations_inc]
  exact (Equiv.addRight a).forall_congr_right (q := fun x => inc z x = 1)

theorem translations_bits (p q r s : Fin 2) : p + q + r + s = 1 → p = q + (1 + (r + s)) := by
  revert p q r s; decide

theorem translations_bits' (p q r s : Fin 2) : p + q + r + s = 1 → r = s + (1 + (p + q)) := by
  revert p q r s; decide

theorem translations_double (p : Fin 2) : p + p = 0 := by
  revert p; decide

theorem translations_move (p q r : Fin 2) : p + q = r ↔ p = r + q := by
  revert p q r; decide

theorem translations_nsmul_one (n : ℕ) : n • (1 : Fin 2) = Fin.ofNat 2 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul, ih]
    ext
    simp [Fin.val_add, Fin.ofNat]

theorem translations_sum_one (n : ℕ) [NeZero n] : ∑ _y : ZMod n, (1 : Fin 2) = Fin.ofNat 2 n := by
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, translations_nsmul_one]

/-- A function on a ring and its shift by one have the same sum. -/
theorem translations_sum_shift (n : ℕ) [NeZero n] (f : ZMod n → Fin 2) :
    ∑ y, f (y - 1) = ∑ y, f y :=
  Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ => rfl

/-- The incidences along the column `x = 1` compare the crossings of two neighboring seams. -/
theorem translations_wind_fst {z : Cfg (Edge N M)} (hz : Legal z) :
    wind (translationsEdge (1, 0) z) = ((wind z).1 + Fin.ofNat 2 M, (wind z).2) := by
  refine Prod.ext ?_ ?_
  · have key : ∀ y : ZMod M, translationsEdge (1, 0) z (((0 : ZMod N), y), 0) =
        z ((0, y), 0) + (1 + (z ((1, y), 1) + z ((1, y - 1), 1))) := by
      intro y
      have h1 := hz (1, y)
      have h2 : left ((1, y) : Torus N M) 1 = (0, y) := by simp [left]
      have h4 : down ((1, y) : Torus N M) = (1, y - 1) := rfl
      rw [inc, h2, h4] at h1
      have h3 := translations_bits _ _ _ _ h1
      simpa [translations_edge_apply] using h3
    simp only [wind, key, Finset.sum_add_distrib, translations_sum_one,
      translations_sum_shift M fun y => z ((1, y), 1), translations_double, add_zero]
  · change ∑ x : ZMod N, z ((x + 1, 0 + 0), 1) = ∑ x : ZMod N, z ((x, 0), 1)
    rw [add_zero]
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl

/-- The same along the row `y = 1`. -/
theorem translations_wind_snd {z : Cfg (Edge N M)} (hz : Legal z) :
    wind (translationsEdge (0, 1) z) = ((wind z).1, (wind z).2 + Fin.ofNat 2 N) := by
  refine Prod.ext ?_ ?_
  · change ∑ y : ZMod M, z ((0 + 0, y + 1), 0) = ∑ y : ZMod M, z ((0, y), 0)
    rw [add_zero]
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  · have key : ∀ x : ZMod N, translationsEdge (0, 1) z ((x, (0 : ZMod M)), 1) =
        z ((x, 0), 1) + (1 + (z ((x, 1), 0) + z ((x - 1, 1), 0))) := by
      intro x
      have h1 := hz (x, 1)
      have h2 : left ((x, 1) : Torus N M) 1 = (x - 1, 1) := by simp [left]
      have h4 : down ((x, 1) : Torus N M) = (x, 0) := by simp [down]
      rw [inc, h2, h4] at h1
      have h3 := translations_bits' _ _ _ _ h1
      simpa [translations_edge_apply] using h3
    simp only [wind, key, Finset.sum_add_distrib, translations_sum_one,
      translations_sum_shift N fun x => z ((x, 1), 0), translations_double, add_zero]

theorem translations_sector_fst (h : Fin 2 × Fin 2) (z : Cfg (Edge N M)) :
    translationsEdge (1, 0) z ∈ sector N M h ↔ z ∈ sector N M (h.1 + Fin.ofNat 2 M, h.2) := by
  simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and, translations_legal]
  refine and_congr_right fun hz => ?_
  rw [translations_wind_fst hz, Prod.ext_iff, Prod.ext_iff, translations_move]

theorem translations_sector_snd (h : Fin 2 × Fin 2) (z : Cfg (Edge N M)) :
    translationsEdge (0, 1) z ∈ sector N M h ↔ z ∈ sector N M (h.1, h.2 + Fin.ofNat 2 N) := by
  simp only [sector, Finset.mem_filter, Finset.mem_univ, true_and, translations_legal]
  refine and_congr_right fun hz => ?_
  rw [translations_wind_snd hz, Prod.ext_iff, Prod.ext_iff, translations_move]

/-! ### The ground states -/

/-- A shift that carries one sector to another carries the ground states along. -/
theorem translations_psi (a : Torus N M) (h k : Fin 2 × Fin 2)
    (hs : ∀ z, translationsEdge a z ∈ sector N M h ↔ z ∈ sector N M k) :
    translate a (psi N M h) = psi N M k := by
  have hc : (sector N M k).card = (sector N M h).card :=
    Finset.card_equiv (translationsEdge a) fun z => (hs z).symm
  funext s
  change psi N M h (translationsCfg a s) = _
  unfold psi
  rw [Finset.sum_apply, Finset.sum_apply]
  refine (Fintype.sum_equiv (translationsCfg a) _ _ fun T => ?_).symm
  simp only [Pi.smul_apply, Finset.sum_apply]
  rw [translations_rows, translations_freeCount, hc]
  congr 2
  refine Finset.sum_equiv (translationsEdge a) (fun z => (hs z).symm) fun z _ => ?_
  rw [translations_coarse, translations_tileState]

theorem translate_psi_fst (hN : 1000 ≤ N) (hM : 1000 ≤ M) (h : Fin 2 × Fin 2) :
    translate (1, 0) (psi N M h) = psi N M (h.1 + Fin.ofNat 2 M, h.2) :=
  translations_psi _ _ _ (translations_sector_fst h)
theorem translate_psi_snd (hN : 1000 ≤ N) (hM : 1000 ≤ M) (h : Fin 2 × Fin 2) :
    translate (0, 1) (psi N M h) = psi N M (h.1, h.2 + Fin.ofNat 2 N) :=
  translations_psi _ _ _ (translations_sector_snd h)

end torus

end SpinLiquid
