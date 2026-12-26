-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.LinAlg
public import SpinLiquid.Proofs.CircuitLocal
public import SpinLiquid.Proofs.Tilings
public import SpinLiquid.Proofs.States

/-! # Stages 2 and 3: the singlets on the coarse edges become edge bits -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
set_option linter.unusedSectionVars false
variable {N M : ℕ} [NeZero N] [NeZero M]

/-! ### The exchange gate on five registers -/

theorem edgeIn_norm : ∀ i j : Unit, star (edgeIn i) ⬝ᵥ edgeIn j = if i = j then 1 else 0 := by
  intro i j
  have h1 : ∀ s : Cfg (Fin 5), star (edgeIn i s) * edgeIn j s =
      ((if s 0 = 1 ∧ s 2 = 1 ∧ s 4 = 0 then (eps (s 1) (s 3)) ^ 2 / 2 else 0 : ℝ) : ℂ) := by
    intro s
    simp only [edgeIn]
    split_ifs
    · have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, h2, sq]
    · simp
  have hc : ∀ x y : Fin 2, (eps x y) ^ 2 = if x ≠ y then 1 else 0 := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [eps]
  have h3 : ∑ s : Cfg (Fin 5), (if s 0 = 1 ∧ s 2 = 1 ∧ s 4 = 0 then (eps (s 1) (s 3)) ^ 2 / 2 else 0 : ℝ) = 1 := by
    have h4 : ∀ s : Cfg (Fin 5), (if s 0 = 1 ∧ s 2 = 1 ∧ s 4 = 0 then (eps (s 1) (s 3)) ^ 2 / 2 else 0 : ℝ) =
        if s 0 = 1 ∧ s 2 = 1 ∧ s 4 = 0 ∧ s 1 ≠ s 3 then 1 / 2 else 0 := by
      intro s
      rw [hc]
      by_cases h5 : s 0 = 1 ∧ s 2 = 1 ∧ s 4 = 0
      · by_cases h6 : s 1 ≠ s 3
        · simp [h5, h6]
        · simp [h5, h6]
      · rw [ite_eq_right h5, ite_eq_right fun h => h5 ⟨h.1, h.2.1, h.2.2.1⟩]
    simp only [h4]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h7 : (Finset.univ.filter fun s : Cfg (Fin 5) => s 0 = 1 ∧ s 2 = 1 ∧ s 4 = 0 ∧ s 1 ≠ s 3).card = 2 := by
      decide
    rw [h7]; norm_num
  simp only [dotProduct, Pi.star_apply, h1]
  rw [← Complex.ofReal_sum, h3]
  simp

theorem edgeOut_apply (i : Unit) (s : Cfg (Fin 5)) :
    edgeOut i s = if s = ![0, 0, 0, 0, 1] then 1 else 0 := by
  rw [edgeOut, Pi.single_apply]

theorem edgeOut_norm : ∀ i j : Unit, star (edgeOut i) ⬝ᵥ edgeOut j = if i = j then 1 else 0 := by
  intro i j
  simp only [dotProduct, Pi.star_apply, edgeOut_apply]
  rw [Finset.sum_eq_single ![0, 0, 0, 0, 1]]
  · simp
  · intro s _ hs
    rw [ite_eq_right hs, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem edgeIn_edgeOut : ∀ i j : Unit, star (edgeIn i) ⬝ᵥ edgeOut j = 0 := by
  intro i j
  simp only [dotProduct, Pi.star_apply, edgeOut_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s = ![0, 0, 0, 0, 1]
  · subst hs; simp [edgeIn]
  · rw [ite_eq_right hs, mul_zero]

theorem edgeSwap_in : swapGate edgeIn edgeOut *ᵥ edgeIn () = edgeOut () :=
  swapGate_apply_left edgeIn_norm edgeIn_edgeOut ()

/-- The gate does not change five clean registers. -/
theorem edgeSwap_zero (v : Cfg (Fin 5)) : swapGate edgeIn edgeOut v 0 = if v = 0 then 1 else 0 := by
  have h1 : swapGate edgeIn edgeOut *ᵥ (Pi.single 0 1 : Vec (Fin 5)) = Pi.single 0 1 := by
    refine swapGate_apply_orth (fun i => ?_) fun i => ?_
    · rw [dotProduct_single, Pi.star_apply]; simp [edgeIn]
    · rw [dotProduct_single, Pi.star_apply, edgeOut_apply, ite_eq_right]
      · simp
      · intro h
        exact absurd (congrFun h 4) (by decide)
  have h2 := congrFun h1 v
  rwa [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] at h2

/-! ### The states between the edge gates -/

section
variable (T : Cfg (Torus N M)) (a : Cfg (Edge N M))

open Classical in
/-- The part of the coarse chain on the edges of `Q`. -/
noncomputable def onPart (Q : Finset (Edge N M)) : Cfg (Edge N M) := fun e => if e ∈ Q then a e else 0
open Classical in
/-- The part of the coarse chain off the edges of `Q`. -/
noncomputable def offPart (Q : Finset (Edge N M)) : Cfg (Edge N M) := fun e => if e ∈ Q then 0 else a e

/-- The factor of one occupied edge. -/
noncomputable def bondFactor (b : Cfg (Edge N M)) (r : Cfg (Torus N M)) (e : Edge N M) : ℝ :=
  if Active T e ∧ b e = 1 then
    eps (r (valSite (end1 T e))) (r (valSite (end2 T e))) / Real.sqrt 2 else 1

open Classical in
/-- The edges of `Q` are decoded, the others are not. -/
noncomputable def stQ (Q : Finset (Edge N M)) : Vec (Reg N M) := fun s =>
  if startBits s = T ∧ edgeBits s = onPart a Q ∧ CodeShape T (offPart a Q) (spinBits s) then
    ((∏ e, bondFactor T (offPart a Q) (spinBits s) e : ℝ) : ℂ) else 0

theorem stQ_empty : stQ T a ∅ = st2 T a := by
  classical
  have h1 : onPart a ∅ = 0 := funext fun e => by simp [onPart]
  have h2 : offPart a ∅ = a := funext fun e => by simp [offPart]
  funext s
  rw [stQ, st2, h1, h2]
  rfl

theorem occ_zero (x : Torus N M) (j : Fin 6) : occ T 0 x j = 0 := by
  classical
  rw [occ, ite_eq_right]
  rintro ⟨e, -, h, -⟩
  exact absurd h (by simp)

theorem codeShape_zero {r : Cfg (Torus N M)} : CodeShape T 0 r ↔ r = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    funext v
    by_cases hv : ∀ x j, T x = 1 → v ≠ tagSite (x, j) ∧ v ≠ valSite (x, j)
    · exact h3 v hv
    · push Not at hv
      obtain ⟨x, j, hx, hv⟩ := hv
      by_cases h4 : v = tagSite (x, j)
      · rw [h4, h1 x j hx, occ_zero]; rfl
      · rw [hv h4, h2 x j hx (occ_zero T x j)]; rfl
  · rintro rfl
    exact ⟨fun x j _ => (occ_zero T x j).symm, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem stQ_univ {Q : Finset (Edge N M)} (hQ : ∀ e, e ∈ Q) : stQ T a Q = st3 T a := by
  classical
  have h1 : onPart a Q = a := funext fun e => by simp [onPart, hQ e]
  have h2 : offPart a Q = 0 := funext fun e => by simp [offPart, hQ e]
  funext s
  rw [stQ, st3, h1, h2]
  refine if_congr (by rw [codeShape_zero]) ?_ rfl
  rw [Finset.prod_eq_one fun e _ => ?_, Complex.ofReal_one]
  rw [bondFactor, ite_eq_right]
  rintro ⟨-, h⟩
  exact absurd h (by simp)

/-- The five registers of the gate at the edge `e`. -/
def fiveRegs (e : Edge N M) : Fin 5 → Reg N M :=
  ![((tagSite (end1 T e), 0) : Reg N M), (valSite (end1 T e), 0),
        (tagSite (end2 T e), 0), (valSite (end2 T e), 0), edgeReg e]
end

theorem edgeReg_ne_spin (e : Edge N M) (x : Torus N M) : edgeReg e ≠ (x, 0) := by
  intro h
  have := (Prod.ext_iff.mp h).2
  simp only [edgeReg] at this
  split_ifs at this <;> exact absurd this (by decide)

theorem edgeReg_ne_start (e : Edge N M) (x : Torus N M) : edgeReg e ≠ (x, 1) := by
  intro h
  have := (Prod.ext_iff.mp h).2
  simp only [edgeReg] at this
  split_ifs at this <;> exact absurd this (by decide)

theorem edgeReg_injective : Function.Injective (edgeReg : Edge N M → Reg N M) := by
  rintro ⟨x, d⟩ ⟨y, d'⟩ h
  have h1 := (Prod.ext_iff.mp h).1
  have h2 := (Prod.ext_iff.mp h).2
  simp only [edgeReg] at h1 h2
  have key : ∀ d d' : Fin 2, (if d = 0 then (2 : Fin 4) else 3) = (if d' = 0 then 2 else 3) → d = d' := by
    decide
  exact Prod.ext h1 (key d d' h2)

theorem edgeBits_eq (s : Cfg (Reg N M)) (e : Edge N M) : edgeBits s e = s (edgeReg e) := rfl

section gate
variable {T : Cfg (Torus N M)} {a : Cfg (Edge N M)}

theorem fiveRegs_injective (hN : 1000 ≤ N) (hM : 1000 ≤ M) (hT : Tiling T) {e : Edge N M}
    (he : Active T e) : Function.Injective (fiveRegs T e) := by
  obtain ⟨h1, -, -, h4⟩ := ends_spec hN hM hT
  obtain ⟨s1, s2, s3⟩ := sites_injective hN hT
  obtain ⟨t1, t2⟩ := h1 e he
  have h5 := h4 e e he he
  have n1 : tagSite (end1 T e) ≠ valSite (end1 T e) := s3 _ _ t1 t1
  have n2 : tagSite (end1 T e) ≠ tagSite (end2 T e) := fun h => h5 (s2 _ _ t1 t2 h)
  have n3 : tagSite (end1 T e) ≠ valSite (end2 T e) := s3 _ _ t1 t2
  have n4 : tagSite (end2 T e) ≠ valSite (end1 T e) := s3 _ _ t2 t1
  have n5 : valSite (end1 T e) ≠ valSite (end2 T e) := fun h => h5 (s1 _ _ t1 t2 h)
  have n6 : tagSite (end2 T e) ≠ valSite (end2 T e) := s3 _ _ t2 t2
  have m1 : ∀ {x y : Torus N M}, x ≠ y → ((x, 0) : Reg N M) ≠ (y, 0) := fun h h' =>
    h (Prod.ext_iff.mp h').1
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd hij (m1 n1)
    | exact absurd hij.symm (m1 n1)
    | exact absurd hij (m1 n2)
    | exact absurd hij.symm (m1 n2)
    | exact absurd hij (m1 n3)
    | exact absurd hij.symm (m1 n3)
    | exact absurd hij (m1 n4)
    | exact absurd hij.symm (m1 n4)
    | exact absurd hij (m1 n5)
    | exact absurd hij.symm (m1 n5)
    | exact absurd hij (m1 n6)
    | exact absurd hij.symm (m1 n6)
    | exact absurd hij (edgeReg_ne_spin _ _)
    | exact absurd hij.symm (edgeReg_ne_spin _ _)

/-- Occupation of the slots at the ends of an edge and elsewhere. -/
theorem occ_ends (hN : 1000 ≤ N) (hM : 1000 ≤ M) (hT : Tiling T) {e : Edge N M} (he : Active T e)
    (b : Cfg (Edge N M)) (p : Torus N M × Fin 6) :
    (p = end1 T e ∨ p = end2 T e → (occ T b p.1 p.2 = 1 ↔ b e = 1)) ∧
    (p ≠ end1 T e → p ≠ end2 T e → ∀ b', (∀ e', e' ≠ e → b' e' = b e') → occ T b' p.1 p.2 = occ T b p.1 p.2) := by
  classical
  obtain ⟨-, h2, h3, h4⟩ := ends_spec hN hM hT
  constructor
  · intro hp
    rw [occ]
    constructor
    · intro h
      split_ifs at h with hc
      · obtain ⟨e', he', hb, hor⟩ := hc
        have : e' = e := by
          rcases hor with hor | hor <;> rcases hp with hp | hp
          · exact h2 e' e he' he (hor.trans hp)
          · exact absurd (hor.trans hp) (h4 e' e he' he)
          · exact absurd (hor.trans hp).symm (h4 e e' he he')
          · exact h3 e' e he' he (hor.trans hp)
        rwa [← this]
      · exact absurd h (by decide)
    · intro hb
      rw [ite_eq_left]
      exact ⟨e, he, hb, hp.imp Eq.symm Eq.symm⟩
  · intro hp1 hp2 b' hb'
    have hiff : (∃ e', Active T e' ∧ b' e' = 1 ∧ (end1 T e' = (p.1, p.2) ∨ end2 T e' = (p.1, p.2))) ↔
        ∃ e', Active T e' ∧ b e' = 1 ∧ (end1 T e' = (p.1, p.2) ∨ end2 T e' = (p.1, p.2)) := by
      refine exists_congr fun e' => ?_
      by_cases hee : e' = e
      · subst hee
        constructor
        · rintro ⟨-, -, h | h⟩
          · exact absurd h.symm hp1
          · exact absurd h.symm hp2
        · rintro ⟨-, -, h | h⟩
          · exact absurd h.symm hp1
          · exact absurd h.symm hp2
      · rw [hb' e' hee]
    by_cases hc : ∃ e', Active T e' ∧ b e' = 1 ∧ (end1 T e' = (p.1, p.2) ∨ end2 T e' = (p.1, p.2))
    · rw [occ, ite_eq_left (hiff.mpr hc), occ, ite_eq_left hc]
    · rw [occ, ite_eq_right fun h => hc (hiff.mp h), occ, ite_eq_right hc]

theorem f2_ne_one {x : Fin 2} (h : ¬ x = 1) : x = 0 := by
  have : ∀ x : Fin 2, ¬ x = 1 → x = 0 := by decide
  exact this x h

/-- What the shape of a state says about the five registers of an edge that is not decoded. -/
theorem stQ_regs (hN : 1000 ≤ N) (hM : 1000 ≤ M) (hT : Tiling T) {e : Edge N M} (he : Active T e)
    {Q : Finset (Edge N M)} {s : Cfg (Reg N M)} (hs : stQ T a Q s ≠ 0) :
    s (edgeReg e) = onPart a Q e ∧
    (offPart a Q e = 1 → s (fiveRegs T e 0) = 1 ∧ s (fiveRegs T e 2) = 1) ∧
    (offPart a Q e = 0 → ∀ i : Fin 5, i ≠ 4 → s (fiveRegs T e i) = 0) := by
  classical
  have hcond : startBits s = T ∧ edgeBits s = onPart a Q ∧ CodeShape T (offPart a Q) (spinBits s) := by
    by_contra hc
    exact hs (by rw [stQ, ite_eq_right hc])
  obtain ⟨-, h2, h3, h4, -⟩ := hcond
  obtain ⟨t1, t2⟩ := (ends_spec hN hM hT).1 e he
  have o1 := (occ_ends hN hM hT he (offPart a Q) (end1 T e)).1 (Or.inl rfl)
  have o2 := (occ_ends hN hM hT he (offPart a Q) (end2 T e)).1 (Or.inr rfl)
  refine ⟨congrFun h2 e, fun hb => ⟨?_, ?_⟩, fun hb i hi => ?_⟩
  · exact (h3 (end1 T e).1 (end1 T e).2 t1).trans (o1.mpr hb)
  · exact (h3 (end2 T e).1 (end2 T e).2 t2).trans (o2.mpr hb)
  · have z1 : occ T (offPart a Q) (end1 T e).1 (end1 T e).2 = 0 :=
      f2_ne_one fun h => absurd (hb.symm.trans (o1.mp h)) (by decide)
    have z2 : occ T (offPart a Q) (end2 T e).1 (end2 T e).2 = 0 :=
      f2_ne_one fun h => absurd (hb.symm.trans (o2.mp h)) (by decide)
    fin_cases i
    · exact (h3 _ _ t1).trans z1
    · exact h4 _ _ t1 z1
    · exact (h3 _ _ t2).trans z2
    · exact h4 _ _ t2 z2
    · exact absurd rfl hi

theorem onPart_insert {e : Edge N M} {Q : Finset (Edge N M)} [DecidableEq (Edge N M)] {e' : Edge N M}
    (h : e' ≠ e) : onPart a (insert e Q) e' = onPart a Q e' ∧ offPart a (insert e Q) e' = offPart a Q e' := by
  classical
  simp [onPart, offPart, Finset.mem_insert, h]

/-- The central comparison: with the slots of `e` in the state "occupied singlet, edge bit zero"
the undecoded state agrees with the decoded one, up to the singlet amplitude. -/
theorem stQ_glue (hN : 1000 ≤ N) (hM : 1000 ≤ M) (hT : Tiling T) {e : Edge N M} (he : Active T e)
    (hae : a e = 1) {Q : Finset (Edge N M)} (heQ : e ∉ Q) [DecidableEq (Edge N M)]
    (s : Cfg (Reg N M)) (v : Cfg (Fin 5)) :
    stQ T a Q (glue (fiveRegs T e) s v) =
      edgeIn () v * stQ T a (insert e Q) (glue (fiveRegs T e) s ![0, 0, 0, 0, 1]) := by
  classical
  have hf := fiveRegs_injective hN hM hT he
  have hoff : offPart a Q e = 1 := by simp [offPart, heQ, hae]
  have hon : onPart a Q e = 0 := by simp [onPart, heQ]
  have hoff' : offPart a (insert e Q) e = 0 := by simp [offPart]
  have hon' : onPart a (insert e Q) e = 1 := by simp [onPart, hae]
  by_cases hv : v 0 = 1 ∧ v 2 = 1 ∧ v 4 = 0
  swap
  · have h1 : stQ T a Q (glue (fiveRegs T e) s v) = 0 := by
      by_contra hne
      obtain ⟨r1, r2, -⟩ := stQ_regs hN hM hT he hne
      have r3 := r2 hoff
      have r4 : glue (fiveRegs T e) s v (fiveRegs T e 4) = 0 := r1.trans hon
      rw [glue_apply hf] at r3 r4
      rw [glue_apply hf] at r3
      exact hv ⟨r3.1, r3.2, r4⟩
    rw [h1, edgeIn, ite_eq_right hv, zero_mul]
  obtain ⟨t1, t2⟩ := (ends_spec hN hM hT).1 e he
  obtain ⟨s1, s2, s3⟩ := sites_injective hN hT
  obtain ⟨e1, e2, e3, e4⟩ := ends_spec hN hM hT
  set u := glue (fiveRegs T e) s v with hu
  set u' := glue (fiveRegs T e) s ![0, 0, 0, 0, 1] with hu'
  have g : ∀ i, u (fiveRegs T e i) = v i := fun i => glue_apply hf _ _ _
  have g' : ∀ i, u' (fiveRegs T e i) = (![0, 0, 0, 0, 1] : Cfg (Fin 5)) i := fun i => glue_apply hf _ _ _
  have hsame : ∀ r, r ∉ Set.range (fiveRegs T e) → u r = u' r := fun r hr => by
    rw [hu, hu', glue_of_notMem _ _ hr, glue_of_notMem _ _ hr]
  have hspin : ∀ x : Torus N M, x ≠ tagSite (end1 T e) → x ≠ valSite (end1 T e) →
      x ≠ tagSite (end2 T e) → x ≠ valSite (end2 T e) → spinBits u x = spinBits u' x := by
    intro x h1 h2 h3 h4
    refine hsame _ ?_
    rintro ⟨i, hi⟩
    fin_cases i
    · exact h1 (Prod.ext_iff.mp hi).1.symm
    · exact h2 (Prod.ext_iff.mp hi).1.symm
    · exact h3 (Prod.ext_iff.mp hi).1.symm
    · exact h4 (Prod.ext_iff.mp hi).1.symm
    · exact edgeReg_ne_spin _ _ hi
  have htag : ∀ p : Torus N M × Fin 6, T p.1 = 1 → p ≠ end1 T e → p ≠ end2 T e →
      spinBits u (tagSite p) = spinBits u' (tagSite p) := fun p hp h1 h2 =>
    hspin _ (fun h => h1 (s2 _ _ hp t1 h)) (s3 _ _ hp t1) (fun h => h2 (s2 _ _ hp t2 h)) (s3 _ _ hp t2)
  have hval : ∀ p : Torus N M × Fin 6, T p.1 = 1 → p ≠ end1 T e → p ≠ end2 T e →
      spinBits u (valSite p) = spinBits u' (valSite p) := fun p hp h1 h2 =>
    hspin _ (fun h => s3 _ _ t1 hp h.symm) (fun h => h1 (s1 _ _ hp t1 h)) (fun h => s3 _ _ t2 hp h.symm)
      (fun h => h2 (s1 _ _ hp t2 h))
  have hstart : startBits u = startBits u' := by
    funext x
    refine hsame _ ?_
    rintro ⟨i, hi⟩
    fin_cases i
    · exact absurd (Prod.ext_iff.mp hi).2 (by decide : ¬ (0 : Fin 4) = 1)
    · exact absurd (Prod.ext_iff.mp hi).2 (by decide : ¬ (0 : Fin 4) = 1)
    · exact absurd (Prod.ext_iff.mp hi).2 (by decide : ¬ (0 : Fin 4) = 1)
    · exact absurd (Prod.ext_iff.mp hi).2 (by decide : ¬ (0 : Fin 4) = 1)
    · exact edgeReg_ne_start _ _ hi
  have hedge : ∀ e', e' ≠ e → edgeBits u e' = edgeBits u' e' := by
    intro e' hne
    refine hsame (edgeReg e') ?_
    rintro ⟨i, hi⟩
    fin_cases i
    · exact edgeReg_ne_spin _ _ hi.symm
    · exact edgeReg_ne_spin _ _ hi.symm
    · exact edgeReg_ne_spin _ _ hi.symm
    · exact edgeReg_ne_spin _ _ hi.symm
    · exact hne (edgeReg_injective hi).symm
  have hedge0 : edgeBits u e = 0 := (g 4).trans hv.2.2
  have hedge1 : edgeBits u' e = 1 := g' 4
  have hocc : ∀ p : Torus N M × Fin 6, p ≠ end1 T e → p ≠ end2 T e →
      occ T (offPart a (insert e Q)) p.1 p.2 = occ T (offPart a Q) p.1 p.2 := fun p h1 h2 =>
    (occ_ends hN hM hT he (offPart a Q) p).2 h1 h2 _ fun e' hne => (onPart_insert hne).2
  have o1 : ∀ p, p = end1 T e ∨ p = end2 T e → occ T (offPart a Q) p.1 p.2 = 1 := fun p hp =>
    ((occ_ends hN hM hT he (offPart a Q) p).1 hp).mpr hoff
  have o2 : ∀ p, p = end1 T e ∨ p = end2 T e → occ T (offPart a (insert e Q)) p.1 p.2 = 0 := fun p hp =>
    f2_ne_one fun h => absurd (hoff'.symm.trans (((occ_ends hN hM hT he _ p).1 hp).mp h)) (by decide)
  have hshape : CodeShape T (offPart a Q) (spinBits u) ↔ CodeShape T (offPart a (insert e Q)) (spinBits u') := by
    refine and_congr (forall₂_congr fun x j => forall_congr' fun hx => ?_)
      (and_congr (forall₂_congr fun x j => forall_congr' fun hx => ?_) (forall₂_congr fun x hx => ?_))
    · by_cases h1 : (x, j) = end1 T e
      · have h3 := o1 (x, j) (Or.inl h1)
        have h4 := o2 (x, j) (Or.inl h1)
        simp only at h3 h4
        rw [h3, h4, h1]
        exact ⟨fun _ => g' 0, fun _ => (g 0).trans hv.1⟩
      by_cases h2 : (x, j) = end2 T e
      · have h3 := o1 (x, j) (Or.inr h2)
        have h4 := o2 (x, j) (Or.inr h2)
        simp only at h3 h4
        rw [h3, h4, h2]
        exact ⟨fun _ => g' 2, fun _ => (g 2).trans hv.2.1⟩
      rw [htag (x, j) hx h1 h2]
      have := hocc (x, j) h1 h2
      simp only at this
      rw [this]
    · by_cases h1 : (x, j) = end1 T e
      · have h3 := o1 (x, j) (Or.inl h1)
        simp only at h3
        rw [h3, h1]
        exact ⟨fun _ _ => g' 1, fun _ h => absurd h (by decide)⟩
      by_cases h2 : (x, j) = end2 T e
      · have h3 := o1 (x, j) (Or.inr h2)
        simp only at h3
        rw [h3, h2]
        exact ⟨fun _ _ => g' 3, fun _ h => absurd h (by decide)⟩
      rw [hval (x, j) hx h1 h2]
      have := hocc (x, j) h1 h2
      simp only at this
      rw [this]
    · rw [hspin x (hx _ _ t1).1 (hx _ _ t1).2 (hx _ _ t2).1 (hx _ _ t2).2]
  have hbits : edgeBits u = onPart a Q ↔ edgeBits u' = onPart a (insert e Q) := by
    constructor
    · intro h
      funext e'
      by_cases hne : e' = e
      · rw [hne, hedge1, hon']
      · rw [← hedge e' hne, h, (onPart_insert hne).1]
    · intro h
      funext e'
      by_cases hne : e' = e
      · rw [hne, hedge0, hon]
      · rw [hedge e' hne, h, (onPart_insert hne).1]
  have hprod : ∏ e', bondFactor T (offPart a Q) (spinBits u) e' =
      eps (v 1) (v 3) / Real.sqrt 2 * ∏ e', bondFactor T (offPart a (insert e Q)) (spinBits u') e' := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase Finset.univ (bondFactor T (offPart a (insert e Q)) (spinBits u')) (Finset.mem_univ e)]
    have h1 : bondFactor T (offPart a Q) (spinBits u) e = eps (v 1) (v 3) / Real.sqrt 2 := by
      rw [bondFactor, ite_eq_left ⟨he, hoff⟩]
      have k1 : spinBits u (valSite (end1 T e)) = v 1 := g 1
      have k3 : spinBits u (valSite (end2 T e)) = v 3 := g 3
      rw [k1, k3]
    have h2 : bondFactor T (offPart a (insert e Q)) (spinBits u') e = 1 := by
      rw [bondFactor, ite_eq_right]
      rintro ⟨-, h⟩
      exact absurd (hoff'.symm.trans h) (by decide)
    rw [h1, h2, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun e' he' => ?_
    have hne := Finset.ne_of_mem_erase he'
    rw [bondFactor, bondFactor, (onPart_insert hne).2]
    by_cases hact : Active T e'
    · obtain ⟨k1, k2⟩ := e1 e' hact
      rw [hval _ k1 (fun h => hne (e2 _ _ hact he h)) (e4 _ _ hact he),
        hval _ k2 (fun h => e4 _ _ he hact h.symm) (fun h => hne (e3 _ _ hact he h))]
    · rw [ite_eq_right fun h => hact h.1, ite_eq_right fun h => hact h.1]
  rw [stQ, stQ, edgeIn, ite_eq_left hv, hstart]
  by_cases hc : startBits u' = T ∧ edgeBits u' = onPart a (insert e Q) ∧
      CodeShape T (offPart a (insert e Q)) (spinBits u')
  · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hbits.mpr hc.2.1, hshape.mpr hc.2.2⟩, hprod, Complex.ofReal_mul]
  · rw [ite_eq_right hc, ite_eq_right fun h => hc ⟨h.1, hbits.mp h.2.1, hshape.mp h.2.2⟩, mul_zero]

/-- The gate at an edge decodes this edge. -/
theorem edgeGate_stQ (hN : 1000 ≤ N) (hM : 1000 ≤ M) (hT : Tiling T) {e : Edge N M}
    (ha : ¬ Active T e → a e = 0) {Q : Finset (Edge N M)} (heQ : e ∉ Q) [DecidableEq (Edge N M)] :
    gate.edgeGate e *ᵥ stQ T a Q = stQ T a (insert e Q) := by
  classical
  -- without the bit nothing changes
  have hsame : a e = 0 → stQ T a (insert e Q) = stQ T a Q := by
    intro h0
    have h1 : onPart a (insert e Q) = onPart a Q := funext fun e' => by
      by_cases hne : e' = e
      · subst hne; simp [onPart, h0]
      · exact (onPart_insert hne).1
    have h2 : offPart a (insert e Q) = offPart a Q := funext fun e' => by
      by_cases hne : e' = e
      · subst hne; simp [offPart, h0]
      · exact (onPart_insert hne).2
    funext s
    rw [stQ, stQ, h1, h2]
  funext s
  by_cases hboth : Active (startBits s) e ∧ Function.Injective (edgeRegs (startBits s) e)
  swap
  · have h1 : (gate.edgeGate e *ᵥ stQ T a Q) s = stQ T a Q s := by
      have h2 : ∀ t, gate.edgeGate e s t = (1 : Op (Reg N M)) s t := fun t => by
        rw [gate.edgeGate, ite_eq_right hboth]
      simp only [Matrix.mulVec, dotProduct, h2]
      exact congrFun (Matrix.one_mulVec (stQ T a Q)) s
    rw [h1]
    by_cases hs : startBits s = T
    · rw [hsame (ha fun h => hboth (by rw [hs]; exact ⟨h, fiveRegs_injective hN hM hT h⟩))]
    · rw [stQ, stQ, ite_eq_right fun h => hs h.1, ite_eq_right fun h => hs h.1]
  have hact := hboth.1
  have h1 : (gate.edgeGate e *ᵥ stQ T a Q) s =
      (push (fiveRegs (startBits s) e) (swapGate edgeIn edgeOut) *ᵥ stQ T a Q) s := by
    have h2 : ∀ t, gate.edgeGate e s t =
        push (fiveRegs (startBits s) e) (swapGate edgeIn edgeOut) s t := fun t => by
      rw [gate.edgeGate, ite_eq_left hboth]; rfl
    simp only [Matrix.mulVec, dotProduct, h2]
  rw [h1]
  by_cases hs : startBits s = T
  swap
  · -- all configurations reached by the gate have the same start bits
    rw [stQ, ite_eq_right fun h => hs h.1]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : startBits t = T
    · rw [push_of_not_agree, zero_mul]
      obtain ⟨x, hx⟩ := Function.ne_iff.mp (fun h => hs (h.trans ht) : startBits s ≠ startBits t)
      refine ⟨(x, 1), ?_, hx⟩
      rintro ⟨i, hi⟩
      fin_cases i
      · exact absurd (Prod.ext_iff.mp hi).2 (by decide : ¬ (0 : Fin 4) = 1)
      · exact absurd (Prod.ext_iff.mp hi).2 (by decide : ¬ (0 : Fin 4) = 1)
      · exact absurd (Prod.ext_iff.mp hi).2 (by decide : ¬ (0 : Fin 4) = 1)
      · exact absurd (Prod.ext_iff.mp hi).2 (by decide : ¬ (0 : Fin 4) = 1)
      · exact edgeReg_ne_start _ _ hi
    · rw [stQ, ite_eq_right fun h => ht h.1, mul_zero]
  rw [hs] at hact ⊢
  have hf := fiveRegs_injective hN hM hT hact
  rw [push_mulVec hf]
  by_cases hae : a e = 1
  · simp only [stQ_glue hN hM hT hact hae heQ, ← mul_assoc]
    rw [← Finset.sum_mul]
    have h2 : ∑ v, swapGate edgeIn edgeOut (s ∘ fiveRegs T e) v * edgeIn () v = edgeOut () (s ∘ fiveRegs T e) :=
      congrFun edgeSwap_in _
    rw [h2, edgeOut_apply]
    split_ifs with h3
    · rw [one_mul, ← h3, glue_self hf]
    · rw [zero_mul]
      symm
      by_contra hne
      apply h3
      obtain ⟨r1, -, r3⟩ := stQ_regs hN hM hT hact hne
      have hoff' : offPart a (insert e Q) e = 0 := by simp [offPart]
      have hon' : onPart a (insert e Q) e = 1 := by simp [onPart, hae]
      have r4 := r3 hoff'
      funext i
      fin_cases i
      · exact r4 0 (by decide)
      · exact r4 1 (by decide)
      · exact r4 2 (by decide)
      · exact r4 3 (by decide)
      · exact r1.trans hon'
  · have hae0 := f2_ne_one hae
    rw [hsame hae0]
    have hz : ∀ t : Cfg (Reg N M), stQ T a Q t ≠ 0 → t ∘ fiveRegs T e = 0 := by
      intro t ht
      obtain ⟨r1, -, r3⟩ := stQ_regs hN hM hT hact ht
      have hoff : offPart a Q e = 0 := by simp [offPart, hae0]
      have hon : onPart a Q e = 0 := by simp [onPart, hae0]
      funext i
      by_cases hi : i = 4
      · subst hi; exact r1.trans hon
      · exact r3 hoff i hi
    rw [Finset.sum_eq_single 0]
    · rw [edgeSwap_zero]
      split_ifs with h3
      · rw [one_mul, ← h3, glue_self hf]
      · rw [zero_mul]
        symm
        by_contra hne
        exact h3 (hz s hne)
    · intro v _ hv
      have : stQ T a Q (glue (fiveRegs T e) s v) = 0 := by
        by_contra hne
        have h4 := hz _ hne
        rw [glue_comp hf] at h4
        exact hv h4
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
end gate

/-- The stages 2 and 3 turn the occupied pairs of slots into edge bits. -/
theorem stage23 (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    {z : Cfg (Edge N M)} (_ : Legal z) {K : ℕ} (c : Torus N M → Fin K) :
    stageOp (gate 3) c *ᵥ (stageOp (gate 2) c *ᵥ st2 T (coarse T z)) = st3 T (coarse T z) := by
  classical
  have ha : ∀ e, ¬ Active T e → coarse T z e = 0 := fun e he => by rw [coarse, ite_eq_right he]
  let Q₀ : Finset (Torus N M) → Finset (Edge N M) := fun D => D.image fun x => (x, 0)
  let Q₁ : Finset (Torus N M) → Finset (Edge N M) := fun D => Q₀ Finset.univ ∪ D.image fun x => (x, 1)
  have m0 : ∀ D x, ((x, 0) : Edge N M) ∈ Q₀ D ↔ x ∈ D := fun D x => by simp [Q₀]
  have m1 : ∀ D x, ((x, 1) : Edge N M) ∈ Q₁ D ↔ x ∈ D := fun D x => by simp [Q₁, Q₀]
  have h2 := stageOp_mulVec (gate 2) c (fun D => stQ T (coarse T z) (Q₀ D)) fun D x hx => by
    have h3 := edgeGate_stQ hN hM hT (ha (x, 0)) (Q := Q₀ D) (fun h => hx ((m0 D x).mp h))
    have h4 : Q₀ (insert x D) = insert (x, 0) (Q₀ D) := Finset.image_insert _ _ _
    rw [h4]
    exact h3
  have h5 := stageOp_mulVec (gate 3) c (fun D => stQ T (coarse T z) (Q₁ D)) fun D x hx => by
    have h3 := edgeGate_stQ hN hM hT (ha (x, 1)) (Q := Q₁ D) (fun h => hx ((m1 D x).mp h))
    have h4 : Q₁ (insert x D) = insert (x, 1) (Q₁ D) := by
      simp only [Q₁]
      rw [Finset.image_insert, Finset.union_insert]
    rw [h4]
    exact h3
  have e0 : Q₀ ∅ = ∅ := rfl
  have e1 : Q₁ ∅ = Q₀ Finset.univ := by simp [Q₁]
  simp only [e0, e1, stQ_empty] at h2 h5
  rw [h2, h5]
  refine stQ_univ T _ fun e => ?_
  obtain ⟨x, d⟩ := e
  have hd : d = 0 ∨ d = 1 := by decide +revert
  rcases hd with rfl | rfl
  · exact Finset.mem_union_left _ ((m0 _ x).mpr (Finset.mem_univ _))
  · exact (m1 _ x).mpr (Finset.mem_univ _)

end SpinLiquid
