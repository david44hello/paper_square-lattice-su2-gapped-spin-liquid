-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.LinAlg
public import SpinLiquid.Proofs.CircuitLocal
public import SpinLiquid.Proofs.Tilings
public import SpinLiquid.Proofs.States

/-! # Stages 4, 5 and 6: the uniform superposition of all legal lifts -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
set_option linter.unusedSectionVars false
variable {N M : ℕ} [NeZero N] [NeZero M]

/-! ### Vectors with fixed start bits and clean spins -/

open Classical in
/-- The vector `φ` on the edge bits, with start bits `T` and all spins zero. -/
noncomputable def liftsVec (T : Cfg (Torus N M)) (φ : Cfg (Edge N M) → ℂ) : Vec (Reg N M) :=
  fun s => if startBits s = T ∧ spinBits s = 0 then φ (edgeBits s) else 0

open Classical in
/-- The vector with the constant value `κ` on all edge configurations with property `P`. -/
noncomputable def liftsInd (T : Cfg (Torus N M)) (κ : ℂ) (P : Cfg (Edge N M) → Prop) :
    Vec (Reg N M) := liftsVec T fun e => if P e then κ else 0

theorem liftsInd_congr (T : Cfg (Torus N M)) (κ : ℂ) {P Q : Cfg (Edge N M) → Prop}
    (h : ∀ e, P e ↔ Q e) : liftsInd T κ P = liftsInd T κ Q := by
  have : P = Q := funext fun e => propext (h e)
  rw [this]

theorem lifts_edgeReg_inj {e e' : Edge N M} (h : edgeReg e = edgeReg e') : e = e' := by
  obtain ⟨x, k⟩ := e
  obtain ⟨y, j⟩ := e'
  have h1 : x = y := congrArg Prod.fst h
  have h2 : (if k = 0 then (2 : Fin 4) else 3) = if j = 0 then 2 else 3 := congrArg Prod.snd h
  have h3 : ∀ k j : Fin 2, (if k = 0 then (2 : Fin 4) else 3) = (if j = 0 then 2 else 3) → k = j := by
    decide
  rw [h1, h3 k j h2]

theorem lifts_edgeReg_ne (e : Edge N M) (x : Torus N M) :
    ((x, 0) : Reg N M) ≠ edgeReg e ∧ ((x, 1) : Reg N M) ≠ edgeReg e := by
  obtain ⟨y, k⟩ := e
  have h3 : ∀ k : Fin 2, (0 : Fin 4) ≠ (if k = 0 then 2 else 3) ∧
      (1 : Fin 4) ≠ (if k = 0 then 2 else 3) := by decide
  exact ⟨fun h => (h3 k).1 (congrArg Prod.snd h), fun h => (h3 k).2 (congrArg Prod.snd h)⟩

theorem lifts_start_update (s : Cfg (Reg N M)) (e : Edge N M) (b : Fin 2) :
    startBits (Function.update s (edgeReg e) b) = startBits s :=
  funext fun x => Function.update_of_ne (lifts_edgeReg_ne e x).2 _ _

theorem lifts_spin_update (s : Cfg (Reg N M)) (e : Edge N M) (b : Fin 2) :
    spinBits (Function.update s (edgeReg e) b) = spinBits s :=
  funext fun x => Function.update_of_ne (lifts_edgeReg_ne e x).1 _ _

theorem lifts_edge_update (s : Cfg (Reg N M)) (e : Edge N M) (b : Fin 2) :
    edgeBits (Function.update s (edgeReg e) b) = Function.update (edgeBits s) e b := by
  funext e'
  change Function.update s (edgeReg e) b (edgeReg e') = _
  by_cases h : e' = e
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (lifts_edgeReg_inj h')]
    rfl

theorem lifts_vec_update (T : Cfg (Torus N M)) (φ : Cfg (Edge N M) → ℂ) (s : Cfg (Reg N M))
    (e : Edge N M) (b : Fin 2) : liftsVec T φ (Function.update s (edgeReg e) b) =
      liftsVec T (fun e' => φ (Function.update e' e b)) s := by
  unfold liftsVec
  rw [lifts_start_update, lifts_spin_update, lifts_edge_update]

theorem lifts_flipGate_mulVec {W : Type*} [Fintype W] [DecidableEq W] (w : W) (b : Cfg W → Fin 2)
    (F : Vec W) (s : Cfg W) : (flipGate w b *ᵥ F) s = F (Function.update s w (s w + b s)) := by
  simp only [Matrix.mulVec, dotProduct, flipGate]
  rw [Finset.sum_eq_single (Function.update s w (s w + b s))]
  · simp
  · intro t _ ht
    simp [ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The action of the gates -/

/-- The bit that the last stage adds to an inner horizontal edge. -/
def liftsRule (T : Cfg (Torus N M)) (e : Cfg (Edge N M)) (x : Torus N M) : Fin 2 :=
  Fin.ofNat 2 (back T x + 1) + e (left x (back T x + 1), 0) +
    ∑ i ∈ Finset.range (back T x + 1), (e (left x i, 1) + e (down (left x i), 1))

theorem lifts_gate6 (T : Cfg (Torus N M)) (φ : Cfg (Edge N M) → ℂ) (x : Torus N M) :
    gate 6 x *ᵥ liftsVec T φ = liftsVec T fun e =>
      φ (Function.update e (x, 0) (e (x, 0) + if Active T (x, 0) then 0 else liftsRule T e x)) := by
  funext s
  refine (lifts_flipGate_mulVec _ _ _ _).trans ?_
  refine (lifts_vec_update T φ s (x, 0) _).trans ?_
  unfold liftsVec
  by_cases h : startBits s = T ∧ spinBits s = 0
  · rw [ite_eq_left h, ite_eq_left h, h.1]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

theorem lifts_gate5 (T : Cfg (Torus N M)) (φ : Cfg (Edge N M) → ℂ) (x : Torus N M) :
    gate 5 x *ᵥ liftsVec T φ = liftsVec T fun e =>
      φ (Function.update e (x, 1) (e (x, 1) + if Active T (x, 1) then bundleTail T e x else 0)) := by
  funext s
  refine (lifts_flipGate_mulVec _ _ _ _).trans ?_
  refine (lifts_vec_update T φ s (x, 1) _).trans ?_
  unfold liftsVec
  by_cases h : startBits s = T ∧ spinBits s = 0
  · rw [ite_eq_left h, ite_eq_left h, h.1]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

theorem lifts_glue_unit {W : Type*} [DecidableEq W] (w : W) (s : Cfg W) (v : Cfg Unit) :
    glue (fun _ : Unit => w) s v = Function.update s w (v ()) := by
  have hf : Function.Injective fun _ : Unit => w := fun _ _ _ => rfl
  funext w'
  by_cases h : w' = w
  · subst h
    rw [Function.update_self]
    exact glue_apply hf s v ()
  · rw [Function.update_of_ne h, glue_of_notMem]
    rintro ⟨_, h'⟩
    exact h h'.symm

theorem lifts_sum_unit (G : Cfg Unit → ℂ) : ∑ v, G v = G (fun _ => 0) + G fun _ => 1 := by
  rw [← (Equiv.funUnique Unit (Fin 2)).symm.sum_comp G, Fin.sum_univ_two]
  rfl

theorem lifts_gate4 (T : Cfg (Torus N M)) (φ : Cfg (Edge N M) → ℂ) (x : Torus N M) :
    gate 4 x *ᵥ liftsVec T φ = liftsVec T fun e => if Active T (x, 1) then φ e else
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * φ (Function.update e (x, 1) 0) +
        hadamard (fun _ => e (x, 1)) (fun _ => 1) * φ (Function.update e (x, 1) 1) := by
  funext s
  have e1 : (gate 4 x *ᵥ liftsVec T φ) s = ∑ t, (if Active (startBits s) (x, 1) then
      (1 : Op (Reg N M)) s t else push (fun _ : Unit => ((x, 3) : Reg N M)) hadamard s t) *
        liftsVec T φ t := rfl
  have hf : Function.Injective fun _ : Unit => ((x, 3) : Reg N M) := fun _ _ _ => rfl
  rw [e1]
  by_cases h : startBits s = T ∧ spinBits s = 0
  · by_cases ha : Active T (x, 1)
    · have e2 : ∑ t, (if Active (startBits s) (x, 1) then (1 : Op (Reg N M)) s t else
          push (fun _ : Unit => ((x, 3) : Reg N M)) hadamard s t) * liftsVec T φ t =
            ((1 : Op (Reg N M)) *ᵥ liftsVec T φ) s := by
        simp only [h.1, ha, ite_true]
        rfl
      rw [e2, Matrix.one_mulVec]
      unfold liftsVec
      rw [ite_eq_left h, ite_eq_left h]
      exact (ite_eq_left ha).symm
    · have e2 : ∑ t, (if Active (startBits s) (x, 1) then (1 : Op (Reg N M)) s t else
          push (fun _ : Unit => ((x, 3) : Reg N M)) hadamard s t) * liftsVec T φ t =
            (push (fun _ : Unit => ((x, 3) : Reg N M)) hadamard *ᵥ liftsVec T φ) s := by
        simp only [h.1, ha, ite_false]
        rfl
      have e3 : ∀ b, liftsVec T φ (Function.update s ((x, 3) : Reg N M) b) =
          φ (Function.update (edgeBits s) (x, 1) b) := by
        intro b
        refine (lifts_vec_update T φ s (x, 1) b).trans ?_
        unfold liftsVec
        rw [ite_eq_left h]
      rw [e2, push_mulVec hf, lifts_sum_unit, lifts_glue_unit, lifts_glue_unit, e3, e3]
      unfold liftsVec
      rw [ite_eq_left h]
      refine Eq.trans ?_ (ite_eq_right ha).symm
      have e5 : hadamard (s ∘ fun _ : Unit => ((x, 3) : Reg N M)) (fun _ => 0) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [hadamard]
      rw [e5]
      rfl
  · have e4 : ∀ t, (if Active (startBits s) (x, 1) then (1 : Op (Reg N M)) s t else
        push (fun _ : Unit => ((x, 3) : Reg N M)) hadamard s t) * liftsVec T φ t = 0 := by
      intro t
      by_cases ht : startBits t = T ∧ spinBits t = 0
      · have hst : ∃ w, w ∉ Set.range (fun _ : Unit => ((x, 3) : Reg N M)) ∧ s w ≠ t w := by
          by_contra hc
          push Not at hc
          refine h ⟨?_, ?_⟩
          · rw [← ht.1]
            funext y
            refine hc (y, 1) ?_
            rintro ⟨_, hy⟩
            exact absurd (show (3 : Fin 4) = 1 from congrArg Prod.snd hy) (by decide)
          · rw [← ht.2]
            funext y
            refine hc (y, 0) ?_
            rintro ⟨_, hy⟩
            exact absurd (show (3 : Fin 4) = 0 from congrArg Prod.snd hy) (by decide)
        have h1 : (1 : Op (Reg N M)) s t = 0 := by
          refine Matrix.one_apply_ne ?_
          rintro rfl
          obtain ⟨w, _, hw⟩ := hst
          exact hw rfl
        rw [push_of_not_agree _ hst, h1, ite_self, zero_mul]
      · unfold liftsVec
        rw [ite_eq_right ht, mul_zero]
    rw [Finset.sum_eq_zero fun t _ => e4 t]
    unfold liftsVec
    rw [ite_eq_right h]

/-! ### Stage 4: free vertical bits -/

open Classical in
/-- The sites of `D` with a free vertical edge. -/
noncomputable def liftsFree (T : Cfg (Torus N M)) (D : Finset (Torus N M)) : Finset (Torus N M) :=
  D.filter fun x => ¬ Active T (x, 1)

/-- The configurations after the gates of stage 4 at the sites of `D`. -/
def LiftsA (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) (D : Finset (Torus N M))
    (e : Cfg (Edge N M)) : Prop :=
  ∀ y, e (y, 0) = a (y, 0) ∧ ((y ∈ D ∧ ¬ Active T (y, 1)) ∨ e (y, 1) = a (y, 1))

theorem lifts_update_zero (e : Cfg (Edge N M)) (x y : Torus N M) (b : Fin 2) :
    Function.update e (x, 1) b (y, 0) = e (y, 0) :=
  Function.update_of_ne (fun h => absurd (show (0 : Fin 2) = 1 from congrArg Prod.snd h) (by decide)) _ _

theorem lifts_update_one (e : Cfg (Edge N M)) (x y : Torus N M) (b : Fin 2) :
    Function.update e (x, 0) b (y, 1) = e (y, 1) :=
  Function.update_of_ne (fun h => absurd (show (1 : Fin 2) = 0 from congrArg Prod.snd h) (by decide)) _ _

theorem lifts_update_ne (e : Cfg (Edge N M)) {x y : Torus N M} (h : y ≠ x) (k : Fin 2) (b : Fin 2) :
    Function.update e (x, k) b (y, k) = e (y, k) :=
  Function.update_of_ne (fun h' => h (congrArg Prod.fst h')) _ _

theorem lifts_stage4 {T : Cfg (Torus N M)} {a : Cfg (Edge N M)}
    (ha : ∀ e, ¬ Active T e → a e = 0) {K : ℕ} (c : Torus N M → Fin K) :
    stageOp (gate 4) c *ᵥ st3 T a =
      liftsInd T (((Real.sqrt 2)⁻¹ ^ freeCount T : ℝ) : ℂ) (LiftsA T a Finset.univ) := by
  classical
  have h0 : st3 T a = liftsInd T (((Real.sqrt 2)⁻¹ ^ (liftsFree T ∅).card : ℝ) : ℂ)
      (LiftsA T a ∅) := by
    funext s
    have hA : LiftsA T a ∅ (edgeBits s) ↔ edgeBits s = a := by
      constructor
      · intro h
        funext ⟨y, k⟩
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · exact (h y).1
        · exact (h y).2.resolve_left fun h' => absurd h'.1 (Finset.notMem_empty _)
      · intro h y
        rw [h]
        exact ⟨rfl, Or.inr rfl⟩
    unfold st3 liftsInd liftsVec
    simp only [hA]
    by_cases h1 : startBits s = T <;> by_cases h2 : spinBits s = 0 <;>
      by_cases h3 : edgeBits s = a <;> simp [h1, h2, h3, liftsFree]
  have h1 : liftsFree T Finset.univ = Finset.univ.filter fun x => ¬ Active T (x, 1) := rfl
  have h2 : freeCount T = (liftsFree T Finset.univ).card := by
    unfold freeCount liftsFree
    congr
  rw [h0, h2]
  refine stageOp_mulVec (gate 4) c (fun D => liftsInd T
    (((Real.sqrt 2)⁻¹ ^ (liftsFree T D).card : ℝ) : ℂ) (LiftsA T a D)) ?_
  intro D x hx
  unfold liftsInd
  rw [lifts_gate4]
  congr 1
  funext e
  by_cases hact : Active T (x, 1)
  · have hc : liftsFree T (insert x D) = liftsFree T D := by
      unfold liftsFree
      rw [Finset.filter_insert, ite_eq_right (not_not.2 hact)]
    have hP : LiftsA T a (insert x D) e ↔ LiftsA T a D e := by
      refine forall_congr' fun y => and_congr_right fun _ => or_congr_left ?_
      refine and_congr_left fun hy => ?_
      rw [Finset.mem_insert, or_iff_right]
      rintro rfl
      exact hy hact
    rw [ite_eq_left hact, hc]
    exact if_congr hP.symm rfl rfl
  · have hc : (liftsFree T (insert x D)).card = (liftsFree T D).card + 1 := by
      unfold liftsFree
      rw [Finset.filter_insert, ite_eq_left hact, Finset.card_insert_of_notMem]
      exact fun h => hx (Finset.mem_filter.1 h).1
    have hP1 : ¬ LiftsA T a D (Function.update e (x, 1) 1) := by
      intro h
      have := (h x).2.resolve_left fun h' => hx h'.1
      rw [Function.update_self, ha _ hact] at this
      exact absurd this (by decide)
    have hP0 : LiftsA T a D (Function.update e (x, 1) 0) ↔ LiftsA T a (insert x D) e := by
      refine forall_congr' fun y => ?_
      rw [lifts_update_zero]
      refine and_congr_right fun _ => ?_
      by_cases hy : y = x
      · subst hy
        rw [Function.update_self, ha _ hact]
        exact iff_of_true (Or.inr rfl) (Or.inl ⟨Finset.mem_insert_self _ _, hact⟩)
      · rw [lifts_update_ne e hy, Finset.mem_insert, or_iff_right hy]
    rw [ite_eq_right hact, ite_eq_right hP1, mul_zero, add_zero, hc]
    by_cases hP : LiftsA T a (insert x D) e
    · rw [ite_eq_left (hP0.2 hP), ite_eq_left hP, pow_succ']
      push_cast
      rfl
    · rw [ite_eq_right fun h => hP (hP0.1 h), ite_eq_right hP, mul_zero]

/-! ### Stage 5: parities of the bundles -/

/-- The tail of a bundle only reads edges that are not active. -/
theorem lifts_tail_congr {T : Cfg (Torus N M)} {e e' : Cfg (Edge N M)}
    (h : ∀ y, ¬ Active T (y, 1) → e (y, 1) = e' (y, 1)) (x : Torus N M) :
    bundleTail T e x = bundleTail T e' x := by
  classical
  unfold bundleTail
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  by_cases hc : ∀ j ∈ Finset.Icc 1 i, ¬ Active T (right x j, 1)
  · rw [ite_eq_left hc, ite_eq_left hc, h _ (hc i (Finset.mem_Icc.2 ⟨hi.1, le_rfl⟩))]
  · rw [ite_eq_right hc, ite_eq_right hc]

open Classical in
/-- The configurations after the gates of stage 5 at the sites of `D`. -/
def LiftsB (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) (D : Finset (Torus N M))
    (e : Cfg (Edge N M)) : Prop :=
  ∀ y, e (y, 0) = a (y, 0) ∧
    (Active T (y, 1) → e (y, 1) + (if y ∈ D then bundleTail T e y else 0) = a (y, 1))

theorem lifts_stage5 {T : Cfg (Torus N M)} {a : Cfg (Edge N M)} (κ : ℂ) {K : ℕ}
    (c : Torus N M → Fin K) :
    stageOp (gate 5) c *ᵥ liftsInd T κ (LiftsA T a Finset.univ) =
      liftsInd T κ (LiftsB T a Finset.univ) := by
  classical
  have h0 : liftsInd T κ (LiftsA T a Finset.univ) = liftsInd T κ (LiftsB T a ∅) := by
    refine liftsInd_congr T κ fun e => forall_congr' fun y => and_congr_right fun _ => ?_
    simp only [Finset.mem_univ, true_and, Finset.notMem_empty, ite_false, add_zero]
    tauto
  rw [h0]
  refine stageOp_mulVec (gate 5) c (fun D => liftsInd T κ (LiftsB T a D)) ?_
  intro D x hx
  unfold liftsInd
  rw [lifts_gate5]
  congr 1
  funext e
  refine if_congr ?_ rfl rfl
  by_cases hact : Active T (x, 1)
  · rw [ite_eq_left hact]
    have ht : ∀ b y, bundleTail T (Function.update e (x, 1) b) y = bundleTail T e y := by
      intro b y
      refine lifts_tail_congr (fun v hv => lifts_update_ne e ?_ 1 b) y
      rintro rfl
      exact hv hact
    refine forall_congr' fun y => ?_
    rw [lifts_update_zero, ht]
    refine and_congr_right fun _ => ?_
    by_cases hy : y = x
    · subst hy
      rw [Function.update_self, ite_eq_right hx, ite_eq_left (Finset.mem_insert_self _ _), add_zero]
    · rw [lifts_update_ne e hy]
      simp only [Finset.mem_insert, hy, false_or]
  · rw [ite_eq_right hact, add_zero, Function.update_eq_self]
    refine forall_congr' fun y => and_congr_right fun _ => forall_congr' fun hy => ?_
    have hne : y ≠ x := by
      rintro rfl
      exact hact hy
    simp only [Finset.mem_insert, hne, false_or]

/-! ### Stage 6: inner horizontal bits -/

open Classical in
/-- The configurations after the gates of stage 6 at the sites of `D`. -/
def LiftsC (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) (D : Finset (Torus N M))
    (e : Cfg (Edge N M)) : Prop :=
  ∀ y, e (y, 0) + (if y ∈ D ∧ ¬ Active T (y, 0) then liftsRule T e y else 0) = a (y, 0) ∧
    (Active T (y, 1) → coarse T e (y, 1) = a (y, 1))

/-- The edge to the left of a tile is a cut edge. -/
theorem lifts_cut {T : Cfg (Torus N M)} (hT : Tiling T) (x : Torus N M) :
    Active T (left x (back T x + 1), 0) := by
  rw [tiling_active_zero, tiling_right_left_of_le x (Nat.le_add_left 1 _), Nat.add_sub_cancel]
  exact (tiling_back_spec hT x).1

theorem lifts_rule_update {T : Cfg (Torus N M)} (hT : Tiling T) (e : Cfg (Edge N M))
    {x : Torus N M} (hx : ¬ Active T (x, 0)) (b : Fin 2) (y : Torus N M) :
    liftsRule T (Function.update e (x, 0) b) y = liftsRule T e y := by
  have h : left y (back T y + 1) ≠ x := by
    intro h
    exact hx (h ▸ lifts_cut hT y)
  unfold liftsRule
  rw [lifts_update_ne e h]
  simp only [lifts_update_one]

theorem lifts_stage6 {T : Cfg (Torus N M)} (hT : Tiling T) {a : Cfg (Edge N M)} (κ : ℂ) {K : ℕ}
    (c : Torus N M → Fin K) :
    stageOp (gate 6) c *ᵥ liftsInd T κ (LiftsB T a Finset.univ) =
      liftsInd T κ (LiftsC T a Finset.univ) := by
  classical
  have h0 : liftsInd T κ (LiftsB T a Finset.univ) = liftsInd T κ (LiftsC T a ∅) := by
    refine liftsInd_congr T κ fun e => forall_congr' fun y => ?_
    simp only [Finset.mem_univ, ite_true, Finset.notMem_empty, false_and, ite_false, add_zero]
    refine and_congr_right fun _ => forall_congr' fun hy => ?_
    rw [tiling_coarse_one e hy]
    rfl
  rw [h0]
  refine stageOp_mulVec (gate 6) c (fun D => liftsInd T κ (LiftsC T a D)) ?_
  intro D x hx
  unfold liftsInd
  rw [lifts_gate6]
  congr 1
  funext e
  refine if_congr ?_ rfl rfl
  by_cases hact : Active T (x, 0)
  · rw [ite_eq_left hact, add_zero, Function.update_eq_self]
    refine forall_congr' fun y => and_congr_left fun _ => ?_
    by_cases hy : y = x
    · subst hy
      simp only [hact, not_true_eq_false, and_false]
    · simp only [Finset.mem_insert, hy, false_or]
  · rw [ite_eq_right hact]
    refine forall_congr' fun y => and_congr ?_ (forall_congr' fun hy => ?_)
    · rw [lifts_rule_update hT e hact]
      by_cases hy : y = x
      · subst hy
        rw [Function.update_self, ite_eq_right fun h => hx h.1,
          ite_eq_left ⟨Finset.mem_insert_self _ _, hact⟩, add_zero]
      · rw [lifts_update_ne e hy]
        simp only [Finset.mem_insert, hy, false_or]
    · rw [tiling_coarse_one _ hy, tiling_coarse_one _ hy, tilingSuffix, tilingSuffix,
        lifts_update_one, lifts_tail_congr fun v _ => lifts_update_one e x v _]

/-! ### The recursion describes exactly the legal lifts -/

theorem lifts_sum_one (n : ℕ) : ∑ _i ∈ Finset.range n, (1 : Fin 2) = Fin.ofNat 2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ext
    simp [Fin.val_add]

/-- The rule, with the sites counted from the first site of the tile. -/
theorem lifts_rule_start (T : Cfg (Torus N M)) (e : Cfg (Edge N M)) (x : Torus N M) :
    liftsRule T e x = Fin.ofNat 2 (back T x + 1) + e (left (start T x) 1, 0) +
      (∑ i ∈ Finset.range (back T x + 1), e (right (start T x) i, 1) +
        ∑ i ∈ Finset.range (back T x + 1), e (down (right (start T x) i), 1)) := by
  have h1 : left (start T x) 1 = left x (back T x + 1) := by
    simp only [start, left, Nat.cast_add, sub_sub]
  unfold liftsRule
  rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h2 : left x (back T x + 1 - 1 - i) = right (start T x) i := by
    rw [start, tiling_right_left_of_le x (by omega)]
    congr 1
  rw [h2]

/-- The rule holds at `x` exactly if the incidences from the first site of the tile to `x` have
the right sum. -/
theorem lifts_rule_iff (T : Cfg (Torus N M)) (e : Cfg (Edge N M)) (x : Torus N M) :
    e (x, 0) = liftsRule T e x ↔
      ∑ i ∈ Finset.range (back T x + 1), inc e (right (start T x) i) =
        Fin.ofNat 2 (back T x + 1) := by
  rw [lifts_rule_start, tiling_sum_inc, tiling_left_right_of_le _ (Nat.le_add_left 1 _),
    Nat.add_sub_cancel, tiling_right_start]
  generalize e (x, 0) = p, e (left (start T x) 1, 0) = q, Fin.ofNat 2 (back T x + 1) = r,
    ∑ i ∈ Finset.range (back T x + 1), e (right (start T x) i, 1) = u,
    ∑ i ∈ Finset.range (back T x + 1), e (down (right (start T x) i), 1) = v
  revert p q r u v
  decide

/-- A chain is legal exactly if the rule holds at all sites. -/
theorem lifts_legal_iff {T : Cfg (Torus N M)} (hT : Tiling T) (e : Cfg (Edge N M)) :
    Legal e ↔ ∀ x, e (x, 0) = liftsRule T e x := by
  constructor
  · intro h x
    rw [lifts_rule_iff, ← lifts_sum_one]
    exact Finset.sum_congr rfl fun i _ => h _
  · intro h x
    have h1 := (lifts_rule_iff T e x).1 (h x)
    rw [← lifts_sum_one, Finset.sum_range_succ, Finset.sum_range_succ, tiling_right_start] at h1
    have h2 : ∑ i ∈ Finset.range (back T x), inc e (right (start T x) i) =
        ∑ _i ∈ Finset.range (back T x), (1 : Fin 2) := by
      rcases Nat.eq_zero_or_pos (back T x) with h0 | h0
      · rw [h0]
        rfl
      · have h3 := tiling_back_eq hT (tiling_start_spec hT x) (i := back T x - 1)
          (by have := tiling_back_lt hT x; omega)
        have h4 := (lifts_rule_iff T e (right (start T x) (back T x - 1))).1 (h _)
        rwa [h3.1, h3.2, Nat.sub_add_cancel h0, ← lifts_sum_one] at h4
    rw [h2] at h1
    exact add_left_cancel h1

/-- At the last site of a tile the rule depends only on the coarse chain. -/
theorem lifts_rule_last {T : Cfg (Torus N M)} (hT : Tiling T) {e z : Cfg (Edge N M)}
    (h : coarse T e = coarse T z) {x : Torus N M} (hx : Active T (x, 0)) :
    liftsRule T e x = liftsRule T z x := by
  have hx' := (tiling_active_zero T x).1 hx
  have hs := tiling_start_spec hT x
  have hl : left (start T x) 1 = left x (back T x + 1) := by
    simp only [start, left, Nat.cast_add, sub_sub]
  have hn : T (right (start T x) (back T x + 1)) = 1 := by
    rw [← tiling_right_right, tiling_right_start, hx']
  have hc := lifts_cut hT x
  have a1 : Active T (start T x, 1) := (tiling_active_one T _).2 (Or.inl hs)
  have a2 : Active T (right (start T x) (back T x + 1), 1) := (tiling_active_one T _).2 (Or.inl hn)
  have a3 : Active T (down (start T x), 1) :=
    (tiling_active_one T _).2 (Or.inr (by rw [tiling_up_down]; exact hs))
  have a4 : Active T (right (down (start T x)) (back T x + 1), 1) :=
    (tiling_active_one T _).2 (Or.inr (by rw [tiling_up_right, tiling_up_down]; exact hn))
  rw [lifts_rule_start, lifts_rule_start, hl, ← tiling_coarse_zero e hc, ← tiling_coarse_zero z hc, h]
  simp only [tiling_down_right]
  rw [tiling_sum_coarse hT e a1 a2, tiling_sum_coarse hT z a1 a2, tiling_sum_coarse hT e a3 a4,
    tiling_sum_coarse hT z a3 a4, h]

theorem lifts_final {T : Cfg (Torus N M)} (hT : Tiling T) {z : Cfg (Edge N M)} (hz : Legal z)
    (e : Cfg (Edge N M)) : LiftsC T (coarse T z) Finset.univ e ↔
      Legal e ∧ coarse T e = coarse T z := by
  classical
  constructor
  · intro h
    have h0 : ∀ x, Active T (x, 0) → e (x, 0) = coarse T z (x, 0) := by
      intro x hx
      have := (h x).1
      rwa [ite_eq_right fun h' => h'.2 hx, add_zero] at this
    have hc : coarse T e = coarse T z := by
      funext ⟨x, k⟩
      by_cases hx : Active T (x, k)
      · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · rw [tiling_coarse_zero e hx, h0 x hx]
        · exact (h x).2 hx
      · rw [tiling_coarse_not e hx, tiling_coarse_not z hx]
    refine ⟨(lifts_legal_iff hT e).2 fun x => ?_, hc⟩
    by_cases hx : Active T (x, 0)
    · rw [h0 x hx, tiling_coarse_zero z hx, lifts_rule_last hT hc hx]
      exact (lifts_legal_iff hT z).1 hz x
    · have h1 := (h x).1
      rw [ite_eq_left ⟨Finset.mem_univ _, hx⟩, tiling_coarse_not z hx] at h1
      generalize e (x, 0) = p, liftsRule T e x = q at h1
      revert p q
      decide
  · rintro ⟨h1, h2⟩ y
    refine ⟨?_, fun _ => by rw [h2]⟩
    by_cases hy : Active T (y, 0)
    · rw [ite_eq_right fun h' => h'.2 hy, add_zero, ← h2, tiling_coarse_zero e hy]
    · rw [ite_eq_left ⟨Finset.mem_univ _, hy⟩, tiling_coarse_not z hy,
        ← (lifts_legal_iff hT e).1 h1 y, tiling_two]

theorem stage456 (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    {z : Cfg (Edge N M)} (hz : Legal z) {K : ℕ} (c : Torus N M → Fin K) :
    stageOp (gate 6) c *ᵥ (stageOp (gate 5) c *ᵥ (stageOp (gate 4) c *ᵥ st3 T (coarse T z))) =
      st4 T (coarse T z) := by
  classical
  rw [lifts_stage4 (a := coarse T z) (fun e he => tiling_coarse_not z he), lifts_stage5, lifts_stage6 hT,
    liftsInd_congr T _ (lifts_final hT hz)]
  funext s
  unfold liftsInd liftsVec st4
  by_cases h1 : startBits s = T <;> by_cases h2 : spinBits s = 0 <;>
    by_cases h3 : Legal (edgeBits s) ∧ coarse T (edgeBits s) = coarse T z <;> simp [h1, h2, h3]

end SpinLiquid
