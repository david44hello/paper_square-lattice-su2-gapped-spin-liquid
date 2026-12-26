-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.LinAlg
public import SpinLiquid.Proofs.CircuitLocal
public import SpinLiquid.Proofs.Tilings
public import SpinLiquid.Proofs.States
public import SpinLiquid.Proofs.TileStates

/-! # Stage 1: the tiles are decoded -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
set_option linter.unusedSectionVars false
variable {N M : ℕ} [NeZero N] [NeZero M]

/-! ### One tile: the gate decodes a tile state with free spins in the occupied slots -/

/-- The spins on the `n` sites from `x` on. -/
def stageOneWord (n : ℕ) (x : Torus N M) (s : Cfg (Torus N M)) : Cfg (Fin n) :=
  fun i => s (right x i)

/-- The spins in the occupied slots, and zero for the empty slots. -/
def stageOneVals {n : ℕ} (S : Cfg (Fin 6)) (u : Cfg (Fin n)) : Cfg (Fin 6) :=
  fun j => if S j = 1 then rd u (64 + j) else 0

theorem stageOne_vals_one {n : ℕ} {S : Cfg (Fin 6)} (u : Cfg (Fin n)) {j : Fin 6} (h : S j = 1) :
    stageOneVals S u j = rd u (64 + j) := ite_eq_left h

theorem stageOne_vals_zero {n : ℕ} {S : Cfg (Fin 6)} (u : Cfg (Fin n)) {j : Fin 6} (h : S j = 0) :
    stageOneVals S u j = 0 := ite_eq_right (by rw [h]; decide)

/-- The slot data of a word, for given occupied slots. -/
def stageOneSlot {n : ℕ} {S : Cfg (Fin 6)} (hS : ((∑ j, ((S j : Fin 2) : ℕ)) + n) % 2 = 0)
    (u : Cfg (Fin n)) : SlotData n :=
  ⟨(S, stageOneVals S u), hS, fun _ h => stageOne_vals_zero u h⟩

/-- Slot data that agree with the word in the occupied slots are the slot data of the word. -/
theorem stageOne_slot_unique {n : ℕ} {S : Cfg (Fin 6)}
    (hS : ((∑ j, ((S j : Fin 2) : ℕ)) + n) % 2 = 0) (u : Cfg (Fin n)) (p : SlotData n)
    (h1 : p.1.1 = S) (h2 : ∀ j, S j = 1 → rd u (64 + j) = p.1.2 j) : p = stageOneSlot hS u := by
  refine Subtype.ext (Prod.ext h1 (funext fun j => ?_))
  change p.1.2 j = stageOneVals S u j
  by_cases h : S j = 1
  · rw [stageOne_vals_one u h, h2 j h]
  · have h0 : S j = 0 := by omega
    rw [stageOne_vals_zero u h0, p.2.2 j (by rw [h1, h0])]

/-- The gate on one tile. The factor `g` may read the spins in the occupied slots. -/
theorem stageOne_swap {n : ℕ} (hn : n = 70 ∨ n = 71) {S : Cfg (Fin 6)}
    (hS : ((∑ j, ((S j : Fin 2) : ℕ)) + n) % 2 = 0) (g : Cfg (Fin 6) → ℂ) :
    swapGate (tileIn n) (tileOut n) *ᵥ
        (fun u => ((tileAmp n S (rd u) : ℝ) : ℂ) * g (stageOneVals S u)) =
      fun u => if u = codeWord n S (stageOneVals S u) then g (stageOneVals S u) else 0 := by
  classical
  have h1 : (fun u : Cfg (Fin n) => ((tileAmp n S (rd u) : ℝ) : ℂ) * g (stageOneVals S u)) =
      ∑ p : SlotData n, (if p.1.1 = S then g p.1.2 else 0) • tileIn n p := by
    funext u
    rw [Finset.sum_apply, Finset.sum_eq_single (stageOneSlot hS u)]
    · have e1 : (stageOneSlot hS u).1.1 = S := rfl
      have e2 : (stageOneSlot hS u).1.2 = stageOneVals S u := rfl
      rw [Pi.smul_apply, ite_eq_left e1, smul_eq_mul, mul_comm, e2]
      congr 1
      unfold tileIn
      rw [ite_eq_left]
      · rfl
      · intro j hj
        exact (stageOne_vals_one u hj).symm
    · intro p _ hp
      rw [Pi.smul_apply]
      by_cases h : p.1.1 = S
      · unfold tileIn
        rw [ite_eq_right (c := ∀ j : Fin 6, p.1.1 j = 1 → rd u (64 + j) = p.1.2 j), smul_zero]
        intro h2
        exact hp (stageOne_slot_unique hS u p h (by rw [← h]; exact h2))
      · rw [ite_eq_right h, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∀ p : SlotData n, swapGate (tileIn n) (tileOut n) *ᵥ tileIn n p = tileOut n p :=
    fun p => swapGate_apply_left (tileIn_orthonormal hn) (tileIn_tileOut hn) p
  rw [h1, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, h2]
  funext u
  have h3 : ∀ p : SlotData n, tileOut n p u = if u = codeWord n p.1.1 p.1.2 then 1 else 0 :=
    fun p => by unfold tileOut; rw [Pi.single_apply]
  rw [Finset.sum_apply, Finset.sum_eq_single (stageOneSlot hS u)]
  · have e1 : (stageOneSlot hS u).1.1 = S := rfl
    have e2 : (stageOneSlot hS u).1.2 = stageOneVals S u := rfl
    rw [Pi.smul_apply, h3, ite_eq_left e1, e1, e2, smul_eq_mul]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]
  · intro p _ hp
    rw [Pi.smul_apply, h3]
    by_cases h : p.1.1 = S
    · rw [ite_eq_right (c := u = codeWord n p.1.1 p.1.2), smul_zero]
      intro h4
      refine hp (stageOne_slot_unique hS u p h fun j _ => ?_)
      have hj : 64 + (j : ℕ) < n := by have := j.2; omega
      have h5 : rd u (64 + j) = u ⟨64 + j, hj⟩ := by simp only [rd, hj, dite_true]
      rw [h5, congrFun h4 ⟨64 + j, hj⟩, tileCode_val (by omega)]
    · rw [ite_eq_right h, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A tile state only reads the spins of its tile. -/
theorem stageOne_amp_congr {n : ℕ} (hn : n = 70 ∨ n = 71) (S : Cfg (Fin 6)) {r r' : ℕ → Fin 2}
    (h : ∀ i < n, r i = r' i) : tileAmp n S r = tileAmp n S r' := by
  unfold tileAmp
  rw [tileMarker_congr fun i hi => h i (by omega)]
  congr 2
  · refine Finset.prod_congr rfl fun j _ => tileTag_congr _ fun i hi => h _ ?_
    have := j.2
    omega
  · refine List.map_congr_left fun i hi => h i ?_
    simp only [emptyPos, List.mem_map, List.mem_filter, List.mem_range] at hi
    obtain ⟨j, ⟨hj, _⟩, rfl⟩ := hi
    omega

/-- A plain code word is zero off the tag sites and the value sites. -/
theorem stageOne_code_zero {n : ℕ} (S x : Cfg (Fin 6)) (i : Fin n)
    (h1 : ∀ j : Fin 6, (i : ℕ) ≠ 40 + 4 * j) (h2 : ∀ j : Fin 6, (i : ℕ) ≠ 64 + j) :
    codeWord n S x i = 0 := by
  unfold codeWord
  rw [dite_eq_right (by rintro ⟨j, hj⟩; exact h1 j hj),
    dite_eq_right (by rintro ⟨j, hj⟩; exact h2 j hj)]

/-! ### The states between the gates -/

/-- The factor of one tile. The tiles in `D` are decoded. -/
noncomputable def stageOneFactor (T : Cfg (Torus N M)) (a : Cfg (Edge N M))
    (D : Finset (Torus N M)) (x : Torus N M) (s : Cfg (Torus N M)) : ℝ :=
  if T x = 1 then
    if x ∈ D then
      if stageOneWord (tlen T x) x s = codeWord (tlen T x) (occ T a x)
        (stageOneVals (occ T a x) (stageOneWord (tlen T x) x s)) then 1 else 0
    else tileAmp (tlen T x) (occ T a x) (rd (stageOneWord (tlen T x) x s))
  else 1

/-- The singlets on the occupied edges. -/
noncomputable def stageOneEdges (T : Cfg (Torus N M)) (a : Cfg (Edge N M))
    (s : Cfg (Torus N M)) : ℝ :=
  ∏ e : Edge N M, if Active T e ∧ a e = 1 then
    eps (s (valSite (end1 T e))) (s (valSite (end2 T e))) / Real.sqrt 2 else 1

open Classical in
/-- The state in which the tiles that start in `D` are decoded. -/
noncomputable def stageOneState (T : Cfg (Torus N M)) (a : Cfg (Edge N M))
    (D : Finset (Torus N M)) : Vec (Reg N M) := fun s =>
  if startBits s = T ∧ edgeBits s = 0 then
    (((∏ x, stageOneFactor T a D x (spinBits s)) * stageOneEdges T a (spinBits s) : ℝ) : ℂ) else 0

theorem stageOne_tlen (T : Cfg (Torus N M)) (x : Torus N M) : tlen T x = 70 ∨ tlen T x = 71 := by
  have := tiling_tlen_bounds T x
  omega

/-- No tile decoded. -/
theorem stageOne_empty (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) :
    stageOneState T a ∅ = st1 T a := by
  funext s
  unfold stageOneState st1
  refine if_congr Iff.rfl ?_ rfl
  unfold tileState stageOneEdges
  congr 2
  refine Finset.prod_congr rfl fun x _ => ?_
  unfold stageOneFactor
  refine if_congr Iff.rfl ?_ rfl
  rw [ite_eq_right (Finset.notMem_empty x)]
  refine stageOne_amp_congr (stageOne_tlen T x) _ fun i hi => ?_
  simp only [rd, hi, dite_true, stageOneWord]

/-- The code form of all spins is the code form of every tile. -/
theorem stageOne_shape {T : Cfg (Torus N M)} (hT : Tiling T) (a : Cfg (Edge N M))
    (s : Cfg (Torus N M)) : CodeShape T a s ↔
      ∀ x, T x = 1 → stageOneWord (tlen T x) x s = codeWord (tlen T x) (occ T a x)
        (stageOneVals (occ T a x) (stageOneWord (tlen T x) x s)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩ x hx
    have hb := tiling_tlen_bounds T x
    funext i
    by_cases ht : ∃ j : Fin 6, (i : ℕ) = 40 + 4 * j
    · obtain ⟨j, hj⟩ := ht
      obtain ⟨i, hi⟩ := i
      simp only at hj
      subst hj
      rw [tileCode_tag (by omega), ← h1 x j hx]
      rfl
    by_cases hv : ∃ j : Fin 6, (i : ℕ) = 64 + j
    · obtain ⟨j, hj⟩ := hv
      obtain ⟨i, hi⟩ := i
      simp only at hj
      subst hj
      rw [tileCode_val (by omega)]
      by_cases ho : occ T a x j = 1
      · rw [stageOne_vals_one _ ho]
        simp only [rd, hi, dite_true]
      · have h0 : occ T a x j = 0 := by omega
        rw [stageOne_vals_zero _ h0, ← h2 x j hx h0]
        rfl
    · push Not at ht hv
      rw [stageOne_code_zero _ _ i ht hv]
      refine h3 _ fun y j hy => ?_
      have hy' := tiling_tlen_bounds T y
      have e1 := tiling_back_eq hT hx i.2
      have hj := j.2
      constructor
      · intro h
        have e2 := tiling_back_eq hT hy (i := 40 + 4 * j) (by omega)
        change right x i = right y (40 + 4 * j) at h
        rw [h] at e1
        exact ht j (e1.1.symm.trans e2.1)
      · intro h
        have e2 := tiling_back_eq hT hy (i := 64 + j) (by omega)
        change right x i = right y (64 + j) at h
        rw [h] at e1
        exact hv j (e1.1.symm.trans e2.1)
  · intro h
    refine ⟨fun x j hx => ?_, fun x j hx h0 => ?_, fun v hv => ?_⟩
    · have hb := tiling_tlen_bounds T x
      have hj := j.2
      have := congrFun (h x hx) ⟨40 + 4 * j, by omega⟩
      rw [tileCode_tag (by omega)] at this
      exact this
    · have hb := tiling_tlen_bounds T x
      have hj := j.2
      have := congrFun (h x hx) ⟨64 + j, by omega⟩
      rw [tileCode_val (by omega), stageOne_vals_zero _ h0] at this
      exact this
    · have hs := tiling_start_spec hT v
      have := congrFun (h _ hs) ⟨back T v, tiling_back_lt hT v⟩
      have hr := tiling_right_start T v
      rw [stageOne_code_zero] at this
      · change s (right (start T v) (back T v)) = 0 at this
        rwa [hr] at this
      · intro j hj
        refine (hv (start T v) j hs).1 ?_
        change v = right (start T v) (40 + 4 * j)
        rw [← hj, hr]
      · intro j hj
        refine (hv (start T v) j hs).2 ?_
        change v = right (start T v) (64 + j)
        rw [← hj, hr]

/-- All tiles decoded. -/
theorem stageOne_univ {T : Cfg (Torus N M)} (hT : Tiling T) (a : Cfg (Edge N M)) :
    stageOneState T a Finset.univ = st2 T a := by
  classical
  funext s
  unfold stageOneState st2
  by_cases h : startBits s = T ∧ edgeBits s = 0
  · rw [ite_eq_left h]
    by_cases hc : CodeShape T a (spinBits s)
    · rw [ite_eq_left ⟨h.1, h.2, hc⟩, Finset.prod_eq_one, one_mul]
      · rfl
      · intro x _
        unfold stageOneFactor
        by_cases hx : T x = 1
        · rw [ite_eq_left hx, ite_eq_left (Finset.mem_univ x),
            ite_eq_left ((stageOne_shape hT a _).1 hc x hx)]
        · rw [ite_eq_right hx]
    · rw [ite_eq_right fun h' => hc h'.2.2]
      rw [stageOne_shape hT] at hc
      push Not at hc
      obtain ⟨x, hx, hn⟩ := hc
      rw [Finset.prod_eq_zero (Finset.mem_univ x), zero_mul, Complex.ofReal_zero]
      unfold stageOneFactor
      rw [ite_eq_left hx, ite_eq_left (Finset.mem_univ x), ite_eq_right hn]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]

/-! ### The gate at one site -/

/-- The spin registers of the first `n` sites from `x` on. -/
def stageOneReg (n : ℕ) (x : Torus N M) : Fin n → Reg N M := fun i => (right x i, 0)

theorem stageOne_reg_injective {T : Cfg (Torus N M)} (hT : Tiling T) {x : Torus N M}
    (hx : T x = 1) : Function.Injective (stageOneReg (tlen T x) x) := by
  intro i j h
  have h1 : right x i = right x j := congrArg Prod.fst h
  have e1 := (tiling_back_eq hT hx i.2).1
  have e2 := (tiling_back_eq hT hx j.2).1
  rw [h1, e2] at e1
  exact Fin.ext e1.symm

theorem stageOne_glue_reg (n : ℕ) (x : Torus N M) (s : Cfg (Reg N M)) (v : Cfg (Fin n))
    (w : Torus N M) {k : Fin 4} (hk : k ≠ 0) : glue (stageOneReg n x) s v (w, k) = s (w, k) := by
  refine glue_of_notMem _ _ ?_
  rintro ⟨i, hi⟩
  exact hk (congrArg Prod.snd hi).symm

theorem stageOne_glue_start (n : ℕ) (x : Torus N M) (s : Cfg (Reg N M)) (v : Cfg (Fin n)) :
    startBits (glue (stageOneReg n x) s v) = startBits s :=
  funext fun w => stageOne_glue_reg n x s v w (by decide)

theorem stageOne_glue_edge (n : ℕ) (x : Torus N M) (s : Cfg (Reg N M)) (v : Cfg (Fin n)) :
    edgeBits (glue (stageOneReg n x) s v) = edgeBits s :=
  funext fun e => stageOne_glue_reg n x s v e.1 (by split_ifs <;> decide)

/-- The spins of the tile at `x` are replaced. -/
theorem stageOne_glue_word {T : Cfg (Torus N M)} (hT : Tiling T) {x : Torus N M} (hx : T x = 1)
    (s : Cfg (Reg N M)) (v : Cfg (Fin (tlen T x))) :
    stageOneWord (tlen T x) x (spinBits (glue (stageOneReg (tlen T x) x) s v)) = v :=
  glue_comp (stageOne_reg_injective hT hx) s v

/-- The spins of the other tiles are kept. -/
theorem stageOne_glue_other {T : Cfg (Torus N M)} (hT : Tiling T) {x y : Torus N M} (hx : T x = 1)
    (hy : T y = 1) (hxy : y ≠ x) (s : Cfg (Reg N M)) (v : Cfg (Fin (tlen T x))) {i : ℕ}
    (hi : i < tlen T y) : spinBits (glue (stageOneReg (tlen T x) x) s v) (right y i) =
      spinBits s (right y i) := by
  refine glue_of_notMem _ _ ?_
  rintro ⟨j, hj⟩
  have h1 : right x j = right y i := congrArg Prod.fst hj
  have e1 := (tiling_back_eq hT hx j.2).2
  have e2 := (tiling_back_eq hT hy hi).2
  rw [h1, e2] at e1
  exact hxy e1

/-- The gate at the start of a tile decodes this tile. -/
theorem stageOne_gate_one (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    (a : Cfg (Edge N M)) {x : Torus N M} (hx : T x = 1)
    (hS : ((∑ j, ((occ T a x j : Fin 2) : ℕ)) + tlen T x) % 2 = 0)
    {D : Finset (Torus N M)} (hD : x ∉ D) (s : Cfg (Reg N M)) :
    (push (stageOneReg (tlen T x) x) (swapGate (tileIn (tlen T x)) (tileOut (tlen T x))) *ᵥ
      stageOneState T a D) s = stageOneState T a (insert x D) s := by
  classical
  have hinj := stageOne_reg_injective hT hx
  have hends := (ends_spec hN hM hT).1
  rw [push_mulVec hinj]
  by_cases hs : startBits s = T ∧ edgeBits s = 0
  swap
  · unfold stageOneState
    rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [stageOne_glue_start, stageOne_glue_edge, ite_eq_right hs, mul_zero]
  -- the factor of all other registers, with the values `c` in the slots of this tile
  obtain ⟨rs, hrs⟩ : ∃ rs : Cfg (Fin 6) → Torus N M × Fin 6 → Fin 2,
      ∀ c p, rs c p = if p.1 = x then c p.2 else spinBits s (valSite p) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Cfg (Fin 6) → ℝ, ∀ c, g c =
      (∏ y ∈ Finset.univ.erase x, stageOneFactor T a D y (spinBits s)) *
        ∏ e : Edge N M, if Active T e ∧ a e = 1 then
          eps (rs c (end1 T e)) (rs c (end2 T e)) / Real.sqrt 2 else 1 := ⟨_, fun _ => rfl⟩
  -- a slot of an occupied edge is read correctly
  have hread : ∀ (v : Cfg (Fin (tlen T x))) (p : Torus N M × Fin 6), T p.1 = 1 →
      (p.1 = x → occ T a x p.2 = 1) →
      spinBits (glue (stageOneReg (tlen T x) x) s v) (valSite p) =
        rs (stageOneVals (occ T a x) v) p := by
    rintro v ⟨y, j⟩ hy ho
    have hj := j.2
    have hb := tiling_tlen_bounds T y
    rw [hrs]
    by_cases hyx : y = x
    · subst hyx
      have hi : 64 + (j : ℕ) < tlen T y := by omega
      rw [ite_eq_left rfl, stageOne_vals_one v (ho rfl)]
      have := congrFun (stageOne_glue_word hT hx s v) ⟨64 + j, hi⟩
      simp only [rd, hi, dite_true]
      exact this
    · rw [ite_eq_right hyx]
      exact stageOne_glue_other hT hx hy hyx s v (i := 64 + j)
        (show 64 + (j : ℕ) < tlen T y by omega)
  have hedges : ∀ v : Cfg (Fin (tlen T x)),
      stageOneEdges T a (spinBits (glue (stageOneReg (tlen T x) x) s v)) =
        ∏ e : Edge N M, if Active T e ∧ a e = 1 then
          eps (rs (stageOneVals (occ T a x) v) (end1 T e))
            (rs (stageOneVals (occ T a x) v) (end2 T e)) / Real.sqrt 2 else 1 := by
    intro v
    unfold stageOneEdges
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : Active T e ∧ a e = 1
    · rw [ite_eq_left he, ite_eq_left he, hread v _ (hends e he.1).1, hread v _ (hends e he.1).2]
      · intro h
        rw [tiling_occ_edge hN hM hT a he.1 (Or.inr (Prod.ext h rfl)), he.2]
      · intro h
        rw [tiling_occ_edge hN hM hT a he.1 (Or.inl (Prod.ext h rfl)), he.2]
    · rw [ite_eq_right he, ite_eq_right he]
  -- the other tiles do not change
  have hother : ∀ (v : Cfg (Fin (tlen T x))) (y : Torus N M), y ≠ x →
      stageOneFactor T a D y (spinBits (glue (stageOneReg (tlen T x) x) s v)) =
        stageOneFactor T a D y (spinBits s) := by
    intro v y hy
    unfold stageOneFactor
    by_cases hTy : T y = 1
    · have : stageOneWord (tlen T y) y (spinBits (glue (stageOneReg (tlen T x) x) s v)) =
          stageOneWord (tlen T y) y (spinBits s) :=
        funext fun i => stageOne_glue_other hT hx hTy hy s v i.2
      rw [this]
    · rw [ite_eq_right hTy, ite_eq_right hTy]
  have hinsert : ∀ y, y ≠ x → stageOneFactor T a (insert x D) y (spinBits s) =
      stageOneFactor T a D y (spinBits s) := by
    intro y hy
    have : y ∈ insert x D ↔ y ∈ D := by simp [hy]
    unfold stageOneFactor
    simp only [this]
  have h1 : ∀ v : Cfg (Fin (tlen T x)),
      stageOneState T a D (glue (stageOneReg (tlen T x) x) s v) =
        ((tileAmp (tlen T x) (occ T a x) (rd v) : ℝ) : ℂ) *
          ((g (stageOneVals (occ T a x) v) : ℝ) : ℂ) := by
    intro v
    unfold stageOneState
    rw [stageOne_glue_start, stageOne_glue_edge, ite_eq_left hs, hedges,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      Finset.prod_congr rfl fun y hy => hother v y (Finset.ne_of_mem_erase hy), hg,
      ← Complex.ofReal_mul, mul_assoc]
    congr 2
    unfold stageOneFactor
    rw [ite_eq_left hx, ite_eq_right hD, stageOne_glue_word hT hx]
  simp only [h1]
  have h2 := congrFun (stageOne_swap (stageOne_tlen T x) hS
    fun c => ((g c : ℝ) : ℂ)) (s ∘ stageOneReg (tlen T x) x)
  refine Eq.trans h2 ?_
  have h3 : s ∘ stageOneReg (tlen T x) x = stageOneWord (tlen T x) x (spinBits s) := rfl
  have h4 := hedges (s ∘ stageOneReg (tlen T x) x)
  rw [glue_self hinj] at h4
  unfold stageOneState
  rw [ite_eq_left hs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    Finset.prod_congr rfl fun y hy => hinsert y (Finset.ne_of_mem_erase hy), h4, mul_assoc, ← hg, h3]
  unfold stageOneFactor
  rw [ite_eq_left hx, ite_eq_left (Finset.mem_insert_self x D)]
  split_ifs
  · rw [one_mul]
  · rw [zero_mul, Complex.ofReal_zero]

/-- The gate at `x` decodes the tile that starts at `x`, if there is one. -/
theorem stageOne_gate (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    (a : Cfg (Edge N M))
    (hS : ∀ x, T x = 1 → ((∑ j, ((occ T a x j : Fin 2) : ℕ)) + tlen T x) % 2 = 0)
    (D : Finset (Torus N M)) (x : Torus N M) (hD : x ∉ D) :
    gate 1 x *ᵥ stageOneState T a D = stageOneState T a (insert x D) := by
  classical
  funext s
  by_cases hs : startBits s = T
  · by_cases hx : T x = 1
    · rw [← stageOne_gate_one hN hM hT a hx (hS x hx) hD s]
      subst hs
      have h0 : ¬ s (x, 1) = 0 := by
        change s (x, 1) = 1 at hx
        rw [hx]; decide
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      exact ite_eq_right h0
    · have h0 : s (x, 1) = 0 := by
        have : s (x, 1) = T x := congrFun hs x
        omega
      have h1 : (gate 1 x *ᵥ stageOneState T a D) s = ((1 : Op (Reg N M)) *ᵥ stageOneState T a D) s := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        exact ite_eq_left h0
      rw [h1, Matrix.one_mulVec]
      have hf : ∀ y, stageOneFactor T a (insert x D) y (spinBits s) =
          stageOneFactor T a D y (spinBits s) := by
        intro y
        unfold stageOneFactor
        by_cases hy : T y = 1
        · have hyx : y ≠ x := fun h => hx (h ▸ hy)
          have : y ∈ insert x D ↔ y ∈ D := by simp [hyx]
          simp only [this]
        · rw [ite_eq_right hy, ite_eq_right hy]
      unfold stageOneState
      simp only [hf]
  · have hz : ∀ D' : Finset (Torus N M), ∀ t, startBits t ≠ T → stageOneState T a D' t = 0 :=
      fun D' t ht => ite_eq_right fun h => ht h.1
    rw [hz _ s hs]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : startBits t = T
    · have hst : startBits s ≠ startBits t := fun h => hs (h.trans ht)
      obtain ⟨w, hw⟩ := Function.ne_iff.1 hst
      have hw' : s (w, 1) ≠ t (w, 1) := hw
      rw [show gate 1 x s t = 0 from ?_, zero_mul]
      by_cases h0 : s (x, 1) = 0
      · refine (ite_eq_left h0).trans (Matrix.one_apply_ne ?_)
        rintro rfl
        exact hw' rfl
      · refine (ite_eq_right h0).trans (push_of_not_agree _ ⟨(w, 1), ?_, hw'⟩)
        rintro ⟨i, hi⟩
        have h1 : (0 : Fin 4) = 1 := congrArg Prod.snd hi
        exact absurd h1 (by decide)
    · rw [hz _ t ht, mul_zero]

/-! ### The stage -/

/-- Stage 1 decodes every tile. -/
theorem stage1 (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    {z : Cfg (Edge N M)} (hz : Legal z) {K : ℕ} (c : Torus N M → Fin K) :
    stageOp (gate 1) c *ᵥ st1 T (coarse T z) = st2 T (coarse T z) := by
  rw [← stageOne_empty, ← stageOne_univ hT]
  exact stageOp_mulVec _ c (stageOneState T (coarse T z))
    (stageOne_gate hN hM hT _ fun x hx => occ_parity hN hM hT hz hx)

end SpinLiquid
