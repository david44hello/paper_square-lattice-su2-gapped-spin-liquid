-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.LinAlg
public import SpinLiquid.Proofs.Coloring
public import SpinLiquid.Proofs.Marker
public import SpinLiquid.Proofs.TileStates

/-! # All gates and all reference terms are translates of fixed plane matrices -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
set_option linter.unusedSectionVars false

theorem gateEdgeOut_apply (i : Unit) (s : Cfg (Fin 5)) :
    edgeOut i s = if s = ![0, 0, 0, 0, 1] then 1 else 0 := by
  rw [edgeOut, Pi.single_apply]

/-! ### Pushing in two steps, and positions in a box -/

/-- Like `push_push`, but the inner map need not be injective. -/
theorem gatePush_push {X Y W : Type*} {f : X → Y} {g : Y → W} (hg : Function.Injective g)
    (A : Op X) : push g (push f A) = push (g ∘ f) A := by
  ext s t
  by_cases h : ∀ w, w ∉ Set.range (g ∘ f) → s w = t w
  · rw [push_of_agree _ h, push_of_agree, push_of_agree]
    · rfl
    · intro y hy
      exact h (g y) fun ⟨x, hx⟩ => hy ⟨x, hg hx⟩
    · intro w hw
      exact h w fun ⟨x, hx⟩ => hw ⟨f x, hx⟩
  · push Not at h
    rw [push_of_not_agree _ h]
    obtain ⟨w, hw, hn⟩ := h
    by_cases h2 : ∀ w, w ∉ Set.range g → s w = t w
    · rw [push_of_agree _ h2]
      have hwg : w ∈ Set.range g := by
        by_contra hc
        exact hn (h2 w hc)
      obtain ⟨y, rfl⟩ := hwg
      have h3 : ∃ y, y ∉ Set.range f ∧ (s ∘ g) y ≠ (t ∘ g) y :=
        ⟨y, fun ⟨x, hx⟩ => hw ⟨x, congrArg g hx⟩, hn⟩
      exact push_of_not_agree _ h3
    · push Not at h2
      exact push_of_not_agree _ h2

/-- The point `z` of the box, and the center if `z` is not in the box. -/
def gateBox (r : ℕ) (z : Plane) : Box r :=
  if h : z ∈ Box r then ⟨z, h⟩ else ⟨0, by rw [mem_box]; simp⟩

theorem gateZero_mem (r : ℕ) : (0 : Plane) ∈ Box r := by rw [mem_box]; simp

theorem gateBox_val {r : ℕ} {z : Plane} (h : z ∈ Box r) : (gateBox r z : Plane) = z := by
  rw [gateBox, dite_eq_left h]

theorem gateBox_inj {r : ℕ} {z z' : Plane} (h : z ∈ Box r) (h' : z' ∈ Box r)
    (he : gateBox r z = gateBox r z') : z = z' := by
  rw [← gateBox_val h, he, gateBox_val h']

theorem gatePlace {N M r : ℕ} (x : Torus N M) {z : Plane} (h : z ∈ Box r) (i : Fin 4) :
    place r x (gateBox r z, i) = (toTorus x z, i) := by
  rw [place, gateBox_val h]

theorem gateTorus_zero {N M : ℕ} (x : Torus N M) : toTorus x 0 = x := by simp [toTorus]

theorem gateTorus_right {N M : ℕ} (x : Torus N M) (i : ℕ) : right x i = toTorus x ((i : ℤ), 0) := by
  simp [right, toTorus]

theorem gateTorus_left {N M : ℕ} (x : Torus N M) (i : ℕ) : left x i = toTorus x (-(i : ℤ), 0) := by
  simp [left, toTorus, sub_eq_add_neg]

theorem gateTorus_up {N M : ℕ} (x : Torus N M) : up x = toTorus x (0, 1) := by
  simp [up, toTorus]

theorem gateTorus_down {N M : ℕ} (x : Torus N M) : down x = toTorus x (0, -1) := by
  simp [down, toTorus, sub_eq_add_neg]

theorem gateTorus_up_right {N M : ℕ} (x : Torus N M) (i : ℕ) :
    up (right x i) = toTorus x ((i : ℤ), 1) := by simp [up, right, toTorus]

theorem gateTorus_left_up {N M : ℕ} (x : Torus N M) (i : ℕ) :
    left (up x) i = toTorus x (-(i : ℤ), 1) := by simp [up, left, toTorus, sub_eq_add_neg]

theorem gateTorus_down_left {N M : ℕ} (x : Torus N M) (i : ℕ) :
    down (left x i) = toTorus x (-(i : ℤ), -1) := by simp [down, left, toTorus, sub_eq_add_neg]

/-! ### Diagonal terms and sums of bits -/

section
variable {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- A diagonal operator whose entries are read in the range is pushed. -/
theorem gateDiag_push {f : X → W} (hf : Function.Injective f) (d : Cfg W → ℂ) (d' : Cfg X → ℂ)
    (h : ∀ s, d s = d' (s ∘ f)) : Matrix.diagonal d = push f (Matrix.diagonal d') := by
  ext s t
  by_cases hst : ∀ w, w ∉ Set.range f → s w = t w
  · rw [push_of_agree _ hst, Matrix.diagonal_apply, Matrix.diagonal_apply, h]
    refine if_congr ⟨fun hs => by rw [hs], fun hs => ?_⟩ rfl rfl
    rw [← glue_self hf s, hs, glue_eq hf hst]
  · push Not at hst
    rw [push_of_not_agree _ hst, Matrix.diagonal_apply, ite_eq_right]
    rintro rfl
    obtain ⟨w, _, hn⟩ := hst
    exact hn rfl

/-- A diagonal matrix with entries zero and one is a projection. -/
theorem gateDiag_projection (p : Cfg X → Prop) [DecidablePred p] :
    (Matrix.diagonal fun v => if p v then (1 : ℂ) else 0).IsHermitian ∧
    (Matrix.diagonal fun v => if p v then (1 : ℂ) else 0) *
      (Matrix.diagonal fun v => if p v then (1 : ℂ) else 0) =
        Matrix.diagonal fun v => if p v then (1 : ℂ) else 0 := by
  constructor
  · rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext v
    rw [Pi.star_apply]
    split_ifs <;> simp
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext v
    split_ifs <;> simp

/-- `(1 - F) / 2`, where `F` adds the word `S`. -/
noncomputable def gateFlip (S : Cfg W) : Op W := fun s t =>
  ((if s = t then 1 else 0) - if t = fun p => s p + S p then 1 else 0) / 2

theorem gateBit_add (a b : Fin 2) : a + b + b = a := by revert a b; decide

theorem gateAdd_iff (S s t : Cfg W) : (t = fun p => s p + S p) ↔ s = fun p => t p + S p := by
  constructor
  · rintro rfl; funext p; exact (gateBit_add _ _).symm
  · rintro rfl; funext p; exact (gateBit_add _ _).symm

theorem gateFlip_projection (S : Cfg W) :
    (gateFlip S).IsHermitian ∧ gateFlip S * gateFlip S = gateFlip S := by
  constructor
  · ext s t
    rw [Matrix.conjTranspose_apply]
    simp only [gateFlip]
    rw [if_congr (eq_comm (a := t) (b := s)) rfl rfl, if_congr (gateAdd_iff S t s) rfl rfl]
    split_ifs <;> simp
  · let F : Op W := fun s t => if t = fun p => s p + S p then 1 else 0
    have hF : gateFlip S = (1 / 2 : ℂ) • (1 - F) := by
      ext s t
      rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply]
      simp only [gateFlip, F, smul_eq_mul]
      ring
    have hFF : F * F = 1 := by
      ext s t
      rw [Matrix.mul_apply, Finset.sum_eq_single fun p => s p + S p]
      · simp only [F, ite_true, one_mul, Matrix.one_apply]
        refine if_congr ?_ rfl rfl
        simp only [gateBit_add]
        exact eq_comm
      · intro r _ hr
        simp only [F]
        rw [ite_eq_right hr, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (1 - F) * (1 - F) = (2 : ℂ) • (1 - F) := by
      rw [sub_mul, mul_sub, mul_sub, hFF, two_smul]
      simp
      abel
    rw [hF, Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul, smul_smul]
    norm_num

theorem gateFlip_push {f : X → W} (hf : Function.Injective f) (S : Cfg W) (S' : Cfg X)
    (h1 : ∀ x, S (f x) = S' x) (h2 : ∀ w, w ∉ Set.range f → S w = 0) :
    gateFlip S = push f (gateFlip S') := by
  ext s t
  by_cases hst : ∀ w, w ∉ Set.range f → s w = t w
  · rw [push_of_agree _ hst]
    simp only [gateFlip]
    have e1 : s = t ↔ s ∘ f = t ∘ f :=
      ⟨fun hs => by rw [hs], fun hs => by rw [← glue_self hf s, hs, glue_eq hf hst]⟩
    have e2 : (t = fun p => s p + S p) ↔ t ∘ f = fun x => (s ∘ f) x + S' x := by
      constructor
      · intro ht
        funext x
        rw [← h1]
        exact congrFun ht (f x)
      · intro ht
        funext w
        by_cases hw : w ∈ Set.range f
        · obtain ⟨x, rfl⟩ := hw
          rw [h1]
          exact congrFun ht x
        · rw [h2 w hw, add_zero, hst w hw]
    rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  · push Not at hst
    obtain ⟨w, hw, hn⟩ := hst
    rw [push_of_not_agree _ ⟨w, hw, hn⟩]
    simp only [gateFlip]
    rw [ite_eq_right fun h => hn (congrFun h w), ite_eq_right, sub_zero, zero_div]
    intro ht
    apply hn
    rw [ht]
    simp only
    rw [h2 w hw, add_zero]
end

/-! ### Quantities read off the start bits near a site -/

section
variable {N M N' M' : ℕ}

/-- Two words agree in the boxes of radius `r` around `x` and `x'`. -/
def GateAgree (r : ℕ) (x : Torus N M) (x' : Torus N' M') (T : Cfg (Torus N M))
    (T' : Cfg (Torus N' M')) : Prop := ∀ z ∈ Box r, T (toTorus x z) = T' (toTorus x' z)

variable {r : ℕ} {x : Torus N M} {x' : Torus N' M'} {T : Cfg (Torus N M)} {T' : Cfg (Torus N' M')}

theorem GateAgree.at_right (hr : 80 ≤ r) (h : GateAgree r x x' T T') {j : ℕ} (hj : j ≤ 80) :
    T (right x j) = T' (right x' j) := by
  rw [gateTorus_right, gateTorus_right]
  exact h ((j : ℤ), 0) (mem_box.mpr (by push_cast; omega))

theorem GateAgree.at_left (hr : 80 ≤ r) (h : GateAgree r x x' T T') {j : ℕ} (hj : j ≤ 80) :
    T (left x j) = T' (left x' j) := by
  rw [gateTorus_left, gateTorus_left]
  exact h (-(j : ℤ), 0) (mem_box.mpr (by push_cast; omega))

theorem GateAgree.at_up_right (hr : 80 ≤ r) (h : GateAgree r x x' T T') {j : ℕ} (hj : j ≤ 80) :
    T (up (right x j)) = T' (up (right x' j)) := by
  rw [gateTorus_up_right, gateTorus_up_right]
  exact h ((j : ℤ), 1) (mem_box.mpr (by push_cast; omega))

theorem GateAgree.at_left_up (hr : 80 ≤ r) (h : GateAgree r x x' T T') {j : ℕ} (hj : j ≤ 80) :
    T (left (up x) j) = T' (left (up x') j) := by
  rw [gateTorus_left_up, gateTorus_left_up]
  exact h (-(j : ℤ), 1) (mem_box.mpr (by push_cast; omega))

theorem GateAgree.center (hr : 80 ≤ r) (h : GateAgree r x x' T T') : T x = T' x' := by
  have := h.at_right hr (j := 0) (by omega)
  rwa [tiling_right_zero, tiling_right_zero] at this

theorem GateAgree.at_up (hr : 80 ≤ r) (h : GateAgree r x x' T T') : T (up x) = T' (up x') := by
  have := h.at_up_right hr (j := 0) (by omega)
  rwa [tiling_right_zero, tiling_right_zero] at this

theorem gateBack_congr {y : Torus N M} {y' : Torus N' M'}
    (h : ∀ j ≤ 70, T (left y j) = T' (left y' j)) : back T y = back T' y' := by
  unfold back
  congr 1
  refine List.find?_congr rfl fun j hj => ?_
  rw [List.mem_range] at hj
  rw [h j (by omega)]

theorem GateAgree.back_center (hr : 80 ≤ r) (h : GateAgree r x x' T T') : back T x = back T' x' :=
  gateBack_congr fun _ hj => h.at_left hr (by omega)

theorem GateAgree.back_up (hr : 80 ≤ r) (h : GateAgree r x x' T T') : back T (up x) = back T' (up x') :=
  gateBack_congr fun _ hj => h.at_left_up hr (by omega)

theorem GateAgree.tlen_eq (hr : 80 ≤ r) (h : GateAgree r x x' T T') : tlen T x = tlen T' x' := by
  unfold tlen
  rw [h.at_right hr (by omega)]

theorem GateAgree.active_zero (hr : 80 ≤ r) (h : GateAgree r x x' T T') : Active T (x, 0) ↔ Active T' (x', 0) := by
  rw [tiling_active_zero, tiling_active_zero, h.at_right hr (by omega)]

theorem GateAgree.active_right (hr : 80 ≤ r) (h : GateAgree r x x' T T') {j : ℕ} (hj : j ≤ 70) :
    Active T (right x j, 1) ↔ Active T' (right x' j, 1) := by
  rw [tiling_active_one, tiling_active_one, h.at_right hr (by omega), h.at_up_right hr (by omega)]

theorem GateAgree.active_one (hr : 80 ≤ r) (h : GateAgree r x x' T T') : Active T (x, 1) ↔ Active T' (x', 1) := by
  have := h.active_right hr (j := 0) (by omega)
  rwa [tiling_right_zero, tiling_right_zero] at this

/-- The bit that gate `5` adds. -/
noncomputable def gateBitV (x : Torus N M) (s : Cfg (Reg N M)) : Fin 2 :=
  if Active (startBits s) (x, 1) then bundleTail (startBits s) (edgeBits s) x else 0

/-- The bit that gate `6` adds. -/
def gateBitH (x : Torus N M) (s : Cfg (Reg N M)) : Fin 2 :=
  if Active (startBits s) (x, 0) then 0 else
    Fin.ofNat 2 (back (startBits s) x + 1) + s (left x (back (startBits s) x + 1), 2) +
      ∑ i ∈ Finset.range (back (startBits s) x + 1), (s (left x i, 3) + s (down (left x i), 3))

variable {s : Cfg (Reg N M)} {s' : Cfg (Reg N' M')}

theorem gateBitV_congr (hr : 80 ≤ r) (h : GateAgree r x x' (startBits s) (startBits s'))
    (h3 : ∀ z ∈ Box r, z ≠ 0 → s (toTorus x z, 3) = s' (toTorus x' z, 3)) :
    gateBitV x s = gateBitV x' s' := by
  unfold gateBitV
  refine if_congr (h.active_one hr) ?_ rfl
  unfold bundleTail
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  have hiff : (∀ j ∈ Finset.Icc 1 i, ¬ Active (startBits s) (right x j, 1)) ↔
      ∀ j ∈ Finset.Icc 1 i, ¬ Active (startBits s') (right x' j, 1) := by
    refine forall₂_congr fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    exact not_congr (h.active_right hr (by omega))
  have he : edgeBits s (right x i, 1) = edgeBits s' (right x' i, 1) := by
    change s (right x i, 3) = s' (right x' i, 3)
    rw [gateTorus_right, gateTorus_right]
    refine h3 ((i : ℤ), 0) (mem_box.mpr (by push_cast; omega)) fun h0 => ?_
    have := congrArg Prod.fst h0
    simp only [Prod.fst_zero] at this
    omega
  exact tiling_ite_congr hiff he

theorem gateBitH_congr [NeZero N] [NeZero M] (hr : 80 ≤ r) (h : GateAgree r x x' (startBits s) (startBits s'))
    (h2 : ∀ z ∈ Box r, z ≠ 0 → s (toTorus x z, 2) = s' (toTorus x' z, 2))
    (h3 : ∀ z ∈ Box r, s (toTorus x z, 3) = s' (toTorus x' z, 3)) :
    gateBitH x s = gateBitH x' s' := by
  unfold gateBitH
  refine if_congr (h.active_zero hr) rfl ?_
  have hb := back_le (startBits s) x
  rw [← h.back_center hr]
  congr 1
  · congr 1
    rw [gateTorus_left, gateTorus_left]
    refine h2 (-((back (startBits s) x + 1 : ℕ) : ℤ), 0) (mem_box.mpr (by push_cast; omega)) fun h0 => ?_
    have := congrArg Prod.fst h0
    simp only [Prod.fst_zero] at this
    omega
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [gateTorus_down_left, gateTorus_down_left, gateTorus_left, gateTorus_left,
      h3 (-(i : ℤ), 0) (mem_box.mpr (by push_cast; omega)),
      h3 (-(i : ℤ), -1) (mem_box.mpr (by push_cast; omega))]
end

/-! ### Words on the box as words on one fixed torus -/

section
variable {r A B : ℕ}

/-- The word on one fixed torus that equals `v` on the box and vanishes outside. -/
noncomputable def gateExt (A B : ℕ) (v : Cfg (Box r × Fin 4)) : Cfg (Reg A B) :=
  glue (place r (0 : Torus A B)) 0 v

theorem gateExt_apply (hA : 2 * r + 1 ≤ A) (hB : 2 * r + 1 ≤ B) (v : Cfg (Box r × Fin 4)) {z : Plane} (hz : z ∈ Box r) (i : Fin 4) :
    gateExt A B v (toTorus 0 z, i) = v (gateBox r z, i) := by
  rw [← gatePlace 0 hz, gateExt, glue_apply (place_injective r hA hB 0)]

theorem gateExt_start (hA : 2 * r + 1 ≤ A) (hB : 2 * r + 1 ≤ B) {v v' : Cfg (Box r × Fin 4)} (h : ∀ p, v (p, 1) = v' (p, 1)) :
    startBits (gateExt A B v) = startBits (gateExt A B v') := by
  funext y
  change glue _ 0 v (y, 1) = glue _ 0 v' (y, 1)
  have hinj := place_injective r hA hB 0
  by_cases hy : ((y, 1) : Reg A B) ∈ Set.range (place r (0 : Torus A B))
  · obtain ⟨⟨p, i⟩, hp⟩ := hy
    have hi : i = 1 := congrArg Prod.snd hp
    subst hi
    rw [← hp, glue_apply hinj, glue_apply hinj, h]
  · rw [glue_of_notMem _ _ hy, glue_of_notMem _ _ hy]

section
variable {N M : ℕ} (hA : 2 * r + 1 ≤ A) (hB : 2 * r + 1 ≤ B) (x : Torus N M) (s : Cfg (Reg N M))
include hA hB

theorem gateExt_eq {z : Plane} (hz : z ∈ Box r) (i : Fin 4) :
    s (toTorus x z, i) = gateExt A B (s ∘ place r x) (toTorus 0 z, i) := by
  rw [gateExt_apply hA hB _ hz, Function.comp_apply, gatePlace x hz]

theorem gateExt_agree : GateAgree r x 0 (startBits s) (startBits (gateExt A B (s ∘ place r x))) :=
  fun _ hz => gateExt_eq hA hB x s hz 1
end
end

/-! ### Gates controlled by start bits -/

section
variable {r A B : ℕ}

/-- The gate that acts as `L T` when the start bits are `T`. -/
noncomputable def gateCtl (L : Cfg (Torus A B) → Op (Box r × Fin 4)) : Op (Box r × Fin 4) :=
  fun v v' => L (startBits (gateExt A B v)) v v'

/-- The operator does not change start bits. -/
def GateKeep (A : Op (Box r × Fin 4)) : Prop := ∀ v v', A v v' ≠ 0 → ∀ p, v (p, 1) = v' (p, 1)

theorem gateKeep_one : GateKeep (1 : Op (Box r × Fin 4)) := fun v v' h p => by
  by_contra hc
  exact h (Matrix.one_apply_ne fun e => hc (by rw [e]))

theorem gateKeep_push {X : Type*} (g : X → Box r × Fin 4) (hg : ∀ i, (g i).2 ≠ 1) (A : Op X) :
    GateKeep (push g A) := fun v v' h p => by
  by_contra hc
  exact h (push_of_not_agree _ ⟨(p, 1), fun ⟨i, hi⟩ => hg i (by rw [hi]), hc⟩)

section
variable {L : Cfg (Torus A B) → Op (Box r × Fin 4)}

theorem gateCtl_hermitian (hA : 2 * r + 1 ≤ A) (hB : 2 * r + 1 ≤ B) (h1 : ∀ T, (L T)ᴴ = L T) (hk : ∀ T, GateKeep (L T)) :
    (gateCtl L)ᴴ = gateCtl L := by
  have key : ∀ v v', L (startBits (gateExt A B v)) v v' ≠ 0 →
      star (L (startBits (gateExt A B v')) v' v) = L (startBits (gateExt A B v)) v v' := by
    intro v v' h
    rw [← gateExt_start hA hB (hk _ v v' h), ← Matrix.conjTranspose_apply, h1]
  ext v v'
  rw [Matrix.conjTranspose_apply]
  change star (L (startBits (gateExt A B v')) v' v) = L (startBits (gateExt A B v)) v v'
  by_cases h : L (startBits (gateExt A B v)) v v' = 0
  · by_contra hc
    have h2 : L (startBits (gateExt A B v')) v' v ≠ 0 := fun h3 => hc (by rw [h3, h, star_zero])
    have h3 := key v' v h2
    rw [h, star_zero] at h3
    exact h2 h3.symm
  · exact key v v' h

theorem gateCtl_sq (hA : 2 * r + 1 ≤ A) (hB : 2 * r + 1 ≤ B) (h1 : ∀ T, L T * L T = 1) (hk : ∀ T, GateKeep (L T)) :
    gateCtl L * gateCtl L = 1 := by
  ext v v'
  rw [← h1 (startBits (gateExt A B v)), Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  change L (startBits (gateExt A B v)) v r * L (startBits (gateExt A B r)) r v' = _
  by_cases h : L (startBits (gateExt A B v)) v r = 0
  · rw [h, zero_mul, zero_mul]
  · rw [gateExt_start hA hB (hk _ v r h)]

theorem gateCtl_push {N M : ℕ} (x : Torus N M) (G : Op (Reg N M))
    (h : ∀ s t, G s t = push (place r x) (L (startBits (gateExt A B (s ∘ place r x)))) s t) :
    G = push (place r x) (gateCtl L) := by
  ext s t
  rw [h]
  by_cases hst : ∀ w, w ∉ Set.range (place r x) → s w = t w
  · rw [push_of_agree _ hst, push_of_agree _ hst]; rfl
  · push Not at hst
    rw [push_of_not_agree _ hst, push_of_not_agree _ hst]
end
end

/-! ### Gates that add a bit -/

section
variable {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

theorem gateFlipGate_push {f : X → W} (hf : Function.Injective f) (p : X) (b : Cfg W → Fin 2)
    (b' : Cfg X → Fin 2) (h : ∀ s, b s = b' (s ∘ f)) :
    flipGate (f p) b = push f (flipGate p b') := by
  ext s t
  by_cases hst : ∀ w, w ∉ Set.range f → s w = t w
  · rw [push_of_agree _ hst]
    unfold flipGate
    refine if_congr ?_ rfl rfl
    rw [← h]
    have h1 : Function.update s (f p) (s (f p) + b s) ∘ f =
        Function.update (s ∘ f) p ((s ∘ f) p + b s) := Function.update_comp_eq_of_injective _ hf _ _
    rw [← h1]
    constructor
    · intro ht; rw [← ht]
    · intro ht
      funext w
      by_cases hw : w ∈ Set.range f
      · obtain ⟨y, rfl⟩ := hw
        exact congrFun ht y
      · rw [Function.update_of_ne fun h2 => hw ⟨p, h2.symm⟩, hst w hw]
  · push Not at hst
    obtain ⟨w, hw, hn⟩ := hst
    rw [push_of_not_agree _ ⟨w, hw, hn⟩]
    unfold flipGate
    rw [ite_eq_right]
    intro ht
    apply hn
    rw [ht, Function.update_of_ne fun h2 => hw ⟨p, h2.symm⟩]

/-- Adding a bit that does not depend on the target is a self-adjoint unitary. -/
theorem gateFlipGate_sq (p : X) (b : Cfg X → Fin 2)
    (hb : ∀ v c, b (Function.update v p c) = b v) :
    (flipGate p b)ᴴ = flipGate p b ∧ flipGate p b * flipGate p b = 1 := by
  have hinv : ∀ s : Cfg X, Function.update (Function.update s p (s p + b s)) p
      (Function.update s p (s p + b s) p + b (Function.update s p (s p + b s))) = s := by
    intro s
    rw [hb, Function.update_self, gateBit_add, Function.update_idem, Function.update_eq_self]
  constructor
  · ext s t
    rw [Matrix.conjTranspose_apply]
    unfold flipGate
    have h : (s = Function.update t p (t p + b t)) ↔ t = Function.update s p (s p + b s) := by
      constructor
      · intro h; rw [h, hinv]
      · intro h; rw [h, hinv]
    rw [if_congr h rfl rfl]
    split_ifs <;> simp
  · ext s t
    rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update s p (s p + b s))]
    · unfold flipGate
      rw [ite_eq_left rfl, one_mul, hinv, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    · intro r _ hr
      unfold flipGate
      rw [ite_eq_right hr, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
end

/-! ### The matrices of the gates square to one -/

theorem gateEdgeIn_norm : ∀ i j : Unit, star (edgeIn i) ⬝ᵥ edgeIn j = if i = j then 1 else 0 := by
  intro i j
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  let P : Cfg (Fin 5) → Prop := fun s => s 0 = 1 ∧ s 2 = 1 ∧ s 4 = 0 ∧ s 1 ≠ s 3
  have h1 : ∀ s : Cfg (Fin 5), star (edgeIn i s) * edgeIn j s = if P s then 1 / 2 else 0 := by
    intro s
    have hc : ∀ a b : Fin 2, eps a b * eps a b = if a ≠ b then 1 else 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [eps]
    simp only [edgeIn, P]
    by_cases h5 : s 0 = 1 ∧ s 2 = 1 ∧ s 4 = 0
    · rw [ite_eq_left h5, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        div_mul_div_comm, h2, hc]
      by_cases h6 : s 1 ≠ s 3
      · rw [ite_eq_left h6, ite_eq_left ⟨h5.1, h5.2.1, h5.2.2, h6⟩]; norm_num
      · rw [ite_eq_right h6, ite_eq_right fun h => h6 h.2.2.2]; norm_num
    · rw [ite_eq_right h5, ite_eq_right fun h => h5 ⟨h.1, h.2.1, h.2.2.1⟩, mul_zero]
  have h3 : (Finset.univ.filter P).card = 2 := by decide
  rw [ite_eq_left (Subsingleton.elim i j)]
  simp only [dotProduct, Pi.star_apply, h1]
  rw [← Finset.sum_filter, Finset.sum_const, h3]
  norm_num

theorem gateEdgeOut_norm : ∀ i j : Unit, star (edgeOut i) ⬝ᵥ edgeOut j = if i = j then 1 else 0 := by
  intro i j
  simp only [dotProduct, Pi.star_apply, gateEdgeOut_apply]
  rw [Finset.sum_eq_single ![0, 0, 0, 0, 1]]
  · simp
  · intro s _ hs
    rw [ite_eq_right hs, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem gateEdge_orth : ∀ i j : Unit, star (edgeIn i) ⬝ᵥ edgeOut j = 0 := by
  intro i j
  simp only [dotProduct, Pi.star_apply, gateEdgeOut_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s = ![0, 0, 0, 0, 1]
  · subst hs; simp [edgeIn]
  · rw [ite_eq_right hs, mul_zero]

theorem gateHadamard : hadamardᴴ = hadamard ∧ hadamard * hadamard = 1 := by
  constructor
  · ext s t
    rw [Matrix.conjTranspose_apply]
    simp only [hadamard]
    rw [Complex.star_def, Complex.conj_ofReal, if_congr and_comm rfl rfl]
  · have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    let G : Fin 2 → Fin 2 → ℝ := fun a b => (if a = 1 ∧ b = 1 then -1 else 1) / Real.sqrt 2
    have hG : ∀ a b : Fin 2, ∑ c, G a c * G c b = if a = b then 1 else 0 := by
      intro a b
      simp only [G, Fin.sum_univ_two, div_mul_div_comm, h2]
      fin_cases a <;> fin_cases b <;> norm_num
    ext s t
    have h3 : (hadamard * hadamard) s t = ∑ r : Cfg Unit, ((G (s ()) (r ()) * G (r ()) (t ()) : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.ofReal_mul]
      rfl
    have h4 : ∑ r : Cfg Unit, ((G (s ()) (r ()) * G (r ()) (t ()) : ℝ) : ℂ) =
        ∑ c : Fin 2, ((G (s ()) c * G c (t ()) : ℝ) : ℂ) :=
      Fintype.sum_equiv (Equiv.funUnique Unit (Fin 2)) _ _ fun _ => rfl
    rw [h3, h4, ← Complex.ofReal_sum, hG, Matrix.one_apply]
    by_cases h : s = t
    · rw [ite_eq_left h, ite_eq_left (congrFun h ()), Complex.ofReal_one]
    · rw [ite_eq_right h, ite_eq_right fun h5 => h (funext fun _ => h5), Complex.ofReal_zero]

/-! ### The registers of the edge gates -/

/-- A register given by a plane position, as a register of the box. -/
def gateReg (r : ℕ) (p : Plane × Fin 4) : Box r × Fin 4 := (gateBox r p.1, p.2)

theorem gateReg_inj {r : ℕ} {X : Type*} {f : X → Plane × Fin 4} (hm : ∀ i, (f i).1 ∈ Box r)
    (hf : Function.Injective f) : Function.Injective (gateReg r ∘ f) := by
  intro i j h
  have h1 : gateBox r (f i).1 = gateBox r (f j).1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : Box r × Fin 4 => p.2) h
  exact hf (Prod.ext (gateBox_inj (hm i) (hm j) h1) h2)

theorem gateMem {r : ℕ} {a b : ℤ} (h1 : -(r : ℤ) ≤ a) (h2 : a ≤ r) (h3 : -(r : ℤ) ≤ b) (h4 : b ≤ r) :
    ((a, b) : Plane) ∈ Box r := mem_box.mpr ⟨⟨h1, h2⟩, h3, h4⟩

/-- Positions of the five registers of a horizontal edge; `b` is the distance to the start of the
left tile. -/
def gatePosH (b : ℕ) : Fin 5 → Plane × Fin 4 :=
  ![((44 - (b : ℤ), 0), 0), ((65 - (b : ℤ), 0), 0), ((41, 0), 0), ((65, 0), 0), (0, 2)]

/-- Positions of the five registers of a vertical edge. -/
def gatePosV (b b' : ℕ) (j j' : Fin 6) : Fin 5 → Plane × Fin 4 :=
  ![((40 + 4 * ((j : ℕ) : ℤ) - (b : ℤ), 0), 0), ((64 + ((j : ℕ) : ℤ) - (b : ℤ), 0), 0),
    ((40 + 4 * ((j' : ℕ) : ℤ) - (b' : ℤ), 1), 0), ((64 + ((j' : ℕ) : ℤ) - (b' : ℤ), 1), 0), (0, 3)]

section
variable {r : ℕ} (hr : 80 ≤ r)
include hr

theorem gatePosH_mem {b : ℕ} (hb : b ≤ 70) (i : Fin 5) : (gatePosH b i).1 ∈ Box r := by
  fin_cases i
  · exact gateMem (a := 44 - (b : ℤ)) (b := 0) (by omega) (by omega) (by omega) (by omega)
  · exact gateMem (a := 65 - (b : ℤ)) (b := 0) (by omega) (by omega) (by omega) (by omega)
  · exact gateMem (a := 41) (b := 0) (by omega) (by omega) (by omega) (by omega)
  · exact gateMem (a := 65) (b := 0) (by omega) (by omega) (by omega) (by omega)
  · exact gateZero_mem r

theorem gatePosV_mem {b b' : ℕ} (hb : b ≤ 70) (hb' : b' ≤ 70) (j j' : Fin 6) (i : Fin 5) :
    (gatePosV b b' j j' i).1 ∈ Box r := by
  have h1 := j.isLt
  have h2 := j'.isLt
  fin_cases i
  · exact gateMem (a := 40 + 4 * ((j : ℕ) : ℤ) - (b : ℤ)) (b := 0) (by omega) (by omega) (by omega) (by omega)
  · exact gateMem (a := 64 + ((j : ℕ) : ℤ) - (b : ℤ)) (b := 0) (by omega) (by omega) (by omega) (by omega)
  · exact gateMem (a := 40 + 4 * ((j' : ℕ) : ℤ) - (b' : ℤ)) (b := 1) (by omega) (by omega) (by omega) (by omega)
  · exact gateMem (a := 64 + ((j' : ℕ) : ℤ) - (b' : ℤ)) (b := 1) (by omega) (by omega) (by omega) (by omega)
  · exact gateZero_mem r
end

/-- If the left tile has length 70 or 71, then the five registers are distinct. -/
theorem gatePosH_inj {b : ℕ} (hb : 69 ≤ b) : Function.Injective (gatePosH b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; simp [gatePosH] at h; done)
    | (exfalso; simp [gatePosH] at h; omega)

theorem gatePosV_inj (b b' : ℕ) (j j' : Fin 6) : Function.Injective (gatePosV b b' j j') := by
  have h1 := j.isLt
  have h2 := j'.isLt
  intro i k h
  fin_cases i <;> fin_cases k <;> first
    | rfl
    | (exfalso; simp [gatePosV] at h; done)
    | (exfalso; simp [gatePosV] at h; omega)

section
variable {N M : ℕ}

theorem gateTorus_slot (x : Torus N M) (b n : ℕ) (m : ℤ) (h : m = (n : ℤ)) :
    right (left x b) n = toTorus x (m - (b : ℤ), 0) := by
  subst h
  rw [gateTorus_left, gateTorus_right, toTorus_toTorus]
  congr 1
  ext
  · simp; ring
  · simp

theorem gateTorus_slot_up (x : Torus N M) (b n : ℕ) (m : ℤ) (h : m = (n : ℤ)) :
    right (left (up x) b) n = toTorus x (m - (b : ℤ), 1) := by
  subst h
  rw [gateTorus_left_up, gateTorus_right, toTorus_toTorus]
  congr 1
  ext
  · simp; ring
  · simp

theorem gateTorus_slot_right (x : Torus N M) (n : ℕ) (m : ℤ) (h : m = ((1 + n : ℕ) : ℤ)) :
    right (right x 1) n = toTorus x (m, 0) := by
  subst h
  rw [tiling_right_right, gateTorus_right]

variable [NeZero N] [NeZero M]

theorem gateFive_zero {r : ℕ} (hr : 80 ≤ r) (T : Cfg (Torus N M)) (x : Torus N M) :
    edgeRegs T (x, 0) = place r x ∘ (gateReg r ∘ gatePosH (back T x)) := by
  funext i
  have h1 : (place r x ∘ (gateReg r ∘ gatePosH (back T x))) i =
      (toTorus x (gatePosH (back T x) i).1, (gatePosH (back T x) i).2) :=
    gatePlace x (gatePosH_mem hr (back_le T x) i) _
  rw [h1]
  have key : ∀ {y y' : Torus N M}, y = y' → ((y, 0) : Reg N M) = (y', 0) := fun h => by rw [h]
  fin_cases i
  · change ((tagSite (end1 T (x, 0)), 0) : Reg N M) = _
    rw [tiling_end1_zero]
    exact key (gateTorus_slot x (back T x) (40 + 4 * ((1 : Fin 6) : ℕ)) 44 rfl)
  · change ((valSite (end1 T (x, 0)), 0) : Reg N M) = _
    rw [tiling_end1_zero]
    exact key (gateTorus_slot x (back T x) (64 + ((1 : Fin 6) : ℕ)) 65 rfl)
  · change ((tagSite (end2 T (x, 0)), 0) : Reg N M) = _
    rw [tiling_end2_zero]
    exact key (gateTorus_slot_right x (40 + 4 * ((0 : Fin 6) : ℕ)) 41 rfl)
  · change ((valSite (end2 T (x, 0)), 0) : Reg N M) = _
    rw [tiling_end2_zero]
    exact key (gateTorus_slot_right x (64 + ((0 : Fin 6) : ℕ)) 65 rfl)
  · change ((x, 2) : Reg N M) = (toTorus x 0, 2)
    rw [gateTorus_zero]

theorem gateFive_one {r : ℕ} (hr : 80 ≤ r) (T : Cfg (Torus N M)) (x : Torus N M) :
    edgeRegs T (x, 1) = place r x ∘ (gateReg r ∘ gatePosV (back T x) (back T (up x))
      (if T x = 1 then 2 else 3) (if T (up x) = 1 then 4 else 5)) := by
  generalize hj : (if T x = 1 then (2 : Fin 6) else 3) = j
  generalize hj' : (if T (up x) = 1 then (4 : Fin 6) else 5) = j'
  have e1 : end1 T (x, 1) = (start T x, j) := by rw [tiling_end1_one, hj]
  have e2 : end2 T (x, 1) = (start T (up x), j') := by rw [tiling_end2_one, hj']
  funext i
  have h1 : (place r x ∘ (gateReg r ∘ gatePosV (back T x) (back T (up x)) j j')) i =
      (toTorus x (gatePosV (back T x) (back T (up x)) j j' i).1,
        (gatePosV (back T x) (back T (up x)) j j' i).2) :=
    gatePlace x (gatePosV_mem hr (back_le T x) (back_le T (up x)) j j' i) _
  rw [h1]
  have key : ∀ {y y' : Torus N M}, y = y' → ((y, 0) : Reg N M) = (y', 0) := fun h => by rw [h]
  fin_cases i
  · change ((tagSite (end1 T (x, 1)), 0) : Reg N M) = _
    rw [e1]
    exact key (gateTorus_slot x (back T x) (40 + 4 * (j : ℕ)) (40 + 4 * ((j : ℕ) : ℤ)) (by push_cast; rfl))
  · change ((valSite (end1 T (x, 1)), 0) : Reg N M) = _
    rw [e1]
    exact key (gateTorus_slot x (back T x) (64 + (j : ℕ)) (64 + ((j : ℕ) : ℤ)) (by push_cast; rfl))
  · change ((tagSite (end2 T (x, 1)), 0) : Reg N M) = _
    rw [e2]
    exact key (gateTorus_slot_up x (back T (up x)) (40 + 4 * (j' : ℕ)) (40 + 4 * ((j' : ℕ) : ℤ)) (by push_cast; rfl))
  · change ((valSite (end2 T (x, 1)), 0) : Reg N M) = _
    rw [e2]
    exact key (gateTorus_slot_up x (back T (up x)) (64 + (j' : ℕ)) (64 + ((j' : ℕ) : ℤ)) (by push_cast; rfl))
  · change ((x, 3) : Reg N M) = (toTorus x 0, 3)
    rw [gateTorus_zero]
end

/-! ### The gates on the box -/

section
variable {r A B : ℕ}

/-- The gate of a tile of length `n` that starts at the center. -/
noncomputable def gateTile (r n : ℕ) : Op (Box r × Fin 4) :=
  push (fun i : Fin n => (gateBox r ((i : ℤ), 0), 0)) (swapGate (tileIn n) (tileOut n))

/-- Gate `0` on the box. -/
noncomputable def gateBoxMarker (r : ℕ) : Op (Box r × Fin 4) :=
  push (Sum.elim (fun i : Fin 40 => (gateBox r ((i : ℤ), 0), 0)) fun _ => (gateBox r 0, 1)) markerGate

/-- Gate `1` on the box for given start bits. -/
noncomputable def gateBoxTile (r : ℕ) (T : Cfg (Torus A B)) : Op (Box r × Fin 4) :=
  if T 0 = 0 then 1 else gateTile r (tlen T 0)

open Classical in
/-- Gate `2` on the box for given start bits, used only if the five registers are distinct. -/
noncomputable def gateBoxI (r : ℕ) (T : Cfg (Torus A B)) : Op (Box r × Fin 4) :=
  if Active T (0, 0) ∧ Function.Injective (gateReg r ∘ gatePosH (back T 0)) then
    push (gateReg r ∘ gatePosH (back T 0)) (swapGate edgeIn edgeOut) else 1

/-- Gate `3` on the box for given start bits. -/
noncomputable def gateBoxV (r : ℕ) (T : Cfg (Torus A B)) : Op (Box r × Fin 4) :=
  if Active T (0, 1) then push (gateReg r ∘ gatePosV (back T 0) (back T (up 0))
    (if T 0 = 1 then 2 else 3) (if T (up 0) = 1 then 4 else 5)) (swapGate edgeIn edgeOut) else 1

/-- Gate `4` on the box for given start bits. -/
noncomputable def gateBoxHad (r : ℕ) (T : Cfg (Torus A B)) : Op (Box r × Fin 4) :=
  if Active T (0, 1) then 1 else push (fun _ : Unit => (gateBox r 0, 3)) hadamard

theorem gateOne_spec : (1 : Op (Box r × Fin 4))ᴴ = 1 ∧
    (1 : Op (Box r × Fin 4)) * 1 = 1 ∧ GateKeep (1 : Op (Box r × Fin 4)) :=
  ⟨Matrix.conjTranspose_one, Matrix.one_mul _, gateKeep_one⟩

theorem gateSwap_hermitian {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X] {W : Type*}
    [Fintype W] [DecidableEq W] (f : X → W) (v w : ι → Vec X) :
    (push f (swapGate v w))ᴴ = push f (swapGate v w) := by
  classical
  rw [← push_conjTranspose, swapGate_conjTranspose]

theorem gateSwap_sq {W : Type*} [Fintype W] [DecidableEq W] {f : Fin 5 → W}
    (hf : Function.Injective f) :
    push f (swapGate edgeIn edgeOut) * push f (swapGate edgeIn edgeOut) = 1 := by
  rw [← push_mul hf, swapGate_mul_self gateEdgeIn_norm gateEdgeOut_norm gateEdge_orth, push_one hf]

theorem gateTile_sq (hr : 80 ≤ r) {n : ℕ} (hn : n = 70 ∨ n = 71) : gateTile r n * gateTile r n = 1 := by
  classical
  have hinj : Function.Injective fun i : Fin n => ((gateBox r ((i : ℤ), 0), 0) : Box r × Fin 4) := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have h1 := gateBox_inj (gateMem (by omega) (by omega) (by omega) (by omega))
      (gateMem (by omega) (by omega) (by omega) (by omega)) (congrArg Prod.fst hij)
    have h2 := congrArg Prod.fst h1
    simp only at h2
    exact Fin.ext (by omega)
  rw [gateTile, ← push_mul hinj, swapGate_mul_self (tileIn_orthonormal hn) (tileOut_orthonormal hn)
    (tileIn_tileOut hn), push_one hinj]

theorem gateTlen (T : Cfg (Torus A B)) (x : Torus A B) : tlen T x = 70 ∨ tlen T x = 71 := by
  unfold tlen; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem gateBoxMarker_spec (hr : 80 ≤ r) :
    (gateBoxMarker r)ᴴ = gateBoxMarker r ∧ gateBoxMarker r * gateBoxMarker r = 1 := by
  have hinj : Function.Injective (Sum.elim (fun i : Fin 40 => ((gateBox r ((i : ℤ), 0), 0) : Box r × Fin 4))
      fun _ : Unit => (gateBox r 0, 1)) := by
    rintro (i | i) (j | j) h
    · have hi := i.isLt
      have hj := j.isLt
      have h1 := gateBox_inj (gateMem (by omega) (by omega) (by omega) (by omega))
        (gateMem (by omega) (by omega) (by omega) (by omega)) (congrArg Prod.fst h)
      have h2 := congrArg Prod.fst h1
      simp only at h2
      exact congrArg Sum.inl (Fin.ext (by omega))
    · exact absurd (congrArg Prod.snd h) (by simp)
    · exact absurd (congrArg Prod.snd h) (by simp)
    · rfl
  rw [gateBoxMarker, ← push_conjTranspose, markerGate_conjTranspose, ← push_mul hinj,
    markerGate_mul_self, push_one hinj]
  exact ⟨rfl, rfl⟩

theorem gateBoxTile_spec (hr : 80 ≤ r) (T : Cfg (Torus A B)) : (gateBoxTile r T)ᴴ = gateBoxTile r T ∧
    gateBoxTile r T * gateBoxTile r T = 1 ∧ GateKeep (gateBoxTile r T) := by
  unfold gateBoxTile
  split_ifs
  · exact gateOne_spec
  · exact ⟨gateSwap_hermitian _ _ _, gateTile_sq hr (gateTlen T 0),
      gateKeep_push _ (fun _ => by simp) _⟩

theorem gateReg_keepH (b : ℕ) (i : Fin 5) : ((gateReg r ∘ gatePosH b) i).2 ≠ 1 := by
  fin_cases i
  · exact (by decide : (0 : Fin 4) ≠ 1)
  · exact (by decide : (0 : Fin 4) ≠ 1)
  · exact (by decide : (0 : Fin 4) ≠ 1)
  · exact (by decide : (0 : Fin 4) ≠ 1)
  · exact (by decide : (2 : Fin 4) ≠ 1)

theorem gateReg_keepV (b b' : ℕ) (j j' : Fin 6) (i : Fin 5) :
    ((gateReg r ∘ gatePosV b b' j j') i).2 ≠ 1 := by
  fin_cases i
  · exact (by decide : (0 : Fin 4) ≠ 1)
  · exact (by decide : (0 : Fin 4) ≠ 1)
  · exact (by decide : (0 : Fin 4) ≠ 1)
  · exact (by decide : (0 : Fin 4) ≠ 1)
  · exact (by decide : (3 : Fin 4) ≠ 1)

theorem gateBoxI_spec (T : Cfg (Torus A B)) : (gateBoxI r T)ᴴ = gateBoxI r T ∧
    gateBoxI r T * gateBoxI r T = 1 ∧ GateKeep (gateBoxI r T) := by
  unfold gateBoxI
  split_ifs with h
  · exact ⟨gateSwap_hermitian _ _ _, gateSwap_sq h.2, gateKeep_push _ (gateReg_keepH _) _⟩
  · exact gateOne_spec

theorem gateBoxV_spec [NeZero A] [NeZero B] (hr : 80 ≤ r) (T : Cfg (Torus A B)) :
    (gateBoxV r T)ᴴ = gateBoxV r T ∧ gateBoxV r T * gateBoxV r T = 1 ∧ GateKeep (gateBoxV r T) := by
  by_cases h : Active T (0, 1)
  · rw [gateBoxV, ite_eq_left h]
    exact ⟨gateSwap_hermitian _ _ _,
      gateSwap_sq (gateReg_inj (gatePosV_mem hr (back_le T 0) (back_le T (up 0)) _ _) (gatePosV_inj _ _ _ _)),
      gateKeep_push _ (gateReg_keepV _ _ _ _) _⟩
  · rw [gateBoxV, ite_eq_right h]
    exact gateOne_spec

theorem gateBoxHad_spec (T : Cfg (Torus A B)) : (gateBoxHad r T)ᴴ = gateBoxHad r T ∧
    gateBoxHad r T * gateBoxHad r T = 1 ∧ GateKeep (gateBoxHad r T) := by
  have hinj : Function.Injective fun _ : Unit => ((gateBox r 0, 3) : Box r × Fin 4) := fun _ _ _ => rfl
  unfold gateBoxHad
  split_ifs
  · exact gateOne_spec
  · refine ⟨by rw [← push_conjTranspose, gateHadamard.1], ?_, gateKeep_push _ (fun _ => ?_) _⟩
    · rw [← push_mul hinj, gateHadamard.2, push_one hinj]
    · exact (by decide : (3 : Fin 4) ≠ 1)

/-! ### The added bits do not depend on the target -/

theorem gateExt_update (hA : 2 * r + 1 ≤ A) (hB : 2 * r + 1 ≤ B) (v : Cfg (Box r × Fin 4))
    (j : Fin 4) (c : Fin 2) {z : Plane} (hz : z ∈ Box r) (i : Fin 4) (h : z ≠ 0 ∨ i ≠ j) :
    gateExt A B (Function.update v (gateBox r 0, j) c) (toTorus 0 z, i) = gateExt A B v (toTorus 0 z, i) := by
  rw [gateExt_apply hA hB _ hz, gateExt_apply hA hB _ hz, Function.update_of_ne]
  intro he
  rcases h with h | h
  · exact h (gateBox_inj hz (gateZero_mem r) (congrArg Prod.fst he))
  · exact h (congrArg Prod.snd he)

theorem gateBitV_update (hr : 80 ≤ r) (hA : 2 * r + 1 ≤ A) (hB : 2 * r + 1 ≤ B)
    (v : Cfg (Box r × Fin 4)) (c : Fin 2) :
    gateBitV 0 (gateExt A B (Function.update v (gateBox r 0, 3) c)) = gateBitV 0 (gateExt A B v) :=
  gateBitV_congr hr (fun _ hz => gateExt_update hA hB v 3 c hz 1 (Or.inr (by decide)))
    fun _ hz h0 => gateExt_update hA hB v 3 c hz 3 (Or.inl h0)

theorem gateBitH_update [NeZero A] [NeZero B] (hr : 80 ≤ r) (hA : 2 * r + 1 ≤ A) (hB : 2 * r + 1 ≤ B)
    (v : Cfg (Box r × Fin 4)) (c : Fin 2) :
    gateBitH 0 (gateExt A B (Function.update v (gateBox r 0, 2) c)) = gateBitH 0 (gateExt A B v) :=
  gateBitH_congr hr (fun _ hz => gateExt_update hA hB v 2 c hz 1 (Or.inr (by decide)))
    (fun _ hz h0 => gateExt_update hA hB v 2 c hz 2 (Or.inl h0))
    fun _ hz => gateExt_update hA hB v 2 c hz 3 (Or.inr (by decide))
end

/-! ### The gates on the torus are pushed from the box -/

section
variable {r A B N M : ℕ} [NeZero N] [NeZero M] (hr : 80 ≤ r) (hA : 2 * r + 1 ≤ A)
  (hB : 2 * r + 1 ≤ B) (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M) (x : Torus N M)
include hr hN hM

theorem gateZero_push : gate 0 x = push (place r x) (gateBoxMarker r) := by
  rw [gateBoxMarker, gatePush_push (place_injective r hN hM x)]
  change push (Sum.elim (fun i : Fin 40 => ((right x i, 0) : Reg N M)) fun _ => (x, 1)) markerGate = _
  congr 1
  funext i
  rcases i with i | i
  · have hi := i.isLt
    rw [Function.comp_apply, Sum.elim_inl, Sum.elim_inl,
      gatePlace x (gateMem (by omega) (by omega) (by omega) (by omega)), gateTorus_right]
  · rw [Function.comp_apply, Sum.elim_inr, Sum.elim_inr, gatePlace x (gateZero_mem r), gateTorus_zero]

include hA hB

theorem gateOne_push : gate 1 x = push (place r x) (gateCtl (gateBoxTile (A := A) (B := B) r)) := by
  have hP := place_injective r hN hM x
  refine gateCtl_push x _ fun s t => ?_
  have hag := gateExt_agree hA hB x s
  have key : ∀ n ≤ 71, push (fun i : Fin n => ((right x i, 0) : Reg N M)) (swapGate (tileIn n) (tileOut n)) =
      push (place r x) (gateTile r n) := by
    intro n hn
    rw [gateTile, gatePush_push hP]
    congr 1
    funext i
    have hi := i.isLt
    rw [Function.comp_apply, gatePlace x (gateMem (by omega) (by omega) (by omega) (by omega)),
      gateTorus_right]
  change (if startBits s x = 0 then (1 : Op (Reg N M)) s t else
    push (fun i : Fin (tlen (startBits s) x) => ((right x i, 0) : Reg N M))
        (swapGate (tileIn _) (tileOut _)) s t) = _
  rw [key _ (tiling_tlen_bounds _ _).2, hag.tlen_eq hr, hag.center hr, gateBoxTile]
  split_ifs
  · rw [push_one hP]
  · rfl

theorem gateEdge_zero_push :
    gate.edgeGate (x, 0) = push (place r x) (gateCtl (gateBoxI (A := A) (B := B) r)) := by
  have hP := place_injective r hN hM x
  refine gateCtl_push x _ fun s t => ?_
  have hag := gateExt_agree hA hB x s
  have hiff : (Active (startBits s) (x, 0) ∧ Function.Injective (edgeRegs (startBits s) (x, 0))) ↔
      Active (startBits (gateExt A B (s ∘ place r x))) (0, 0) ∧
        Function.Injective (gateReg r ∘ gatePosH (back (startBits (gateExt A B (s ∘ place r x))) 0)) := by
    rw [hag.active_zero hr, gateFive_zero hr, hP.of_comp_iff, hag.back_center hr]
  rw [gate.edgeGate]
  by_cases h : Active (startBits s) (x, 0) ∧ Function.Injective (edgeRegs (startBits s) (x, 0))
  · rw [ite_eq_left h, gateBoxI, ite_eq_left (hiff.mp h), gatePush_push hP,
      ← hag.back_center hr, ← gateFive_zero hr]
  · rw [ite_eq_right h, gateBoxI, ite_eq_right fun h' => h (hiff.mpr h'), push_one hP]

theorem gateEdge_one_push :
    gate.edgeGate (x, 1) = push (place r x) (gateCtl (gateBoxV (A := A) (B := B) r)) := by
  have hP := place_injective r hN hM x
  refine gateCtl_push x _ fun s t => ?_
  have hag := gateExt_agree hA hB x s
  have hinj : Function.Injective (edgeRegs (startBits s) (x, 1)) := by
    rw [gateFive_one hr]
    exact hP.comp (gateReg_inj (gatePosV_mem hr (back_le _ _) (back_le _ _) _ _) (gatePosV_inj _ _ _ _))
  rw [gate.edgeGate]
  by_cases h : Active (startBits s) (x, 1)
  · rw [ite_eq_left ⟨h, hinj⟩, gateBoxV, ite_eq_left ((hag.active_one hr).mp h), gatePush_push hP,
      ← hag.back_center hr, ← hag.back_up hr, ← hag.center hr, ← hag.at_up hr, ← gateFive_one hr]
  · rw [ite_eq_right fun h' => h h'.1, gateBoxV, ite_eq_right fun h' => h ((hag.active_one hr).mpr h'), push_one hP]

theorem gateFour_push : gate 4 x = push (place r x) (gateCtl (gateBoxHad (A := A) (B := B) r)) := by
  have hP := place_injective r hN hM x
  refine gateCtl_push x _ fun s t => ?_
  have hag := gateExt_agree hA hB x s
  have key : (fun _ : Unit => ((x, 3) : Reg N M)) = place r x ∘ fun _ : Unit => (gateBox r 0, 3) := by
    funext _
    rw [Function.comp_apply, gatePlace x (gateZero_mem r), gateTorus_zero]
  change (if Active (startBits s) (x, 1) then (1 : Op (Reg N M)) s t else
    push (fun _ : Unit => ((x, 3) : Reg N M)) hadamard s t) = _
  by_cases h : Active (startBits s) (x, 1)
  · rw [ite_eq_left h, gateBoxHad, ite_eq_left ((hag.active_one hr).mp h), push_one hP]
  · rw [ite_eq_right h, gateBoxHad, ite_eq_right fun h' => h ((hag.active_one hr).mpr h'),
      gatePush_push hP, key]

theorem gateFive_push : gate 5 x = push (place r x)
    (flipGate (gateBox r 0, 3) fun v => gateBitV 0 (gateExt A B v)) := by
  rw [← gateFlipGate_push (place_injective r hN hM x) _ (gateBitV x) _ fun s =>
    gateBitV_congr hr (gateExt_agree hA hB x s) fun z hz _ => gateExt_eq hA hB x s hz 3,
    gatePlace x (gateZero_mem r), gateTorus_zero]
  rfl

theorem gateSix_push : gate 6 x = push (place r x)
    (flipGate (gateBox r 0, 2) fun v => gateBitH 0 (gateExt A B v)) := by
  rw [← gateFlipGate_push (place_injective r hN hM x) _ (gateBitH x) _ fun s =>
    gateBitH_congr hr (gateExt_agree hA hB x s) (fun z hz _ => gateExt_eq hA hB x s hz 2)
      fun z hz => gateExt_eq hA hB x s hz 3,
    gatePlace x (gateZero_mem r), gateTorus_zero]
  rfl
end

/-- The seven gates on the box, with the matrix `H` for the horizontal edges. -/
noncomputable def gateBoxes (r A B : ℕ) (H : Op (Box r × Fin 4)) (k : Fin 7) : Op (Box r × Fin 4) :=
  match k with
  | 0 => gateBoxMarker r
  | 1 => gateCtl (gateBoxTile (A := A) (B := B) r)
  | 2 => H
  | 3 => gateCtl (gateBoxV (A := A) (B := B) r)
  | 4 => gateCtl (gateBoxHad (A := A) (B := B) r)
  | 5 => flipGate (gateBox r 0, 3) fun v => gateBitV 0 (gateExt A B v)
  | 6 => flipGate (gateBox r 0, 2) fun v => gateBitH 0 (gateExt A B v)

theorem gateBoxes_spec {r A B : ℕ} [NeZero A] [NeZero B] (hr : 80 ≤ r) (hA : 2 * r + 1 ≤ A)
    (hB : 2 * r + 1 ≤ B) (H : Op (Box r × Fin 4)) (k : Fin 7) (hk : k ≠ 2) :
    ((gateBoxes r A B H k)ᴴ = gateBoxes r A B H k ∧ gateBoxes r A B H k * gateBoxes r A B H k = 1) ∧
    ∀ (N M : ℕ) [NeZero N] [NeZero M], 2 * r + 1 ≤ N → 2 * r + 1 ≤ M → ∀ x : Torus N M,
      gate k x = push (place r x) (gateBoxes r A B H k) := by
  match k with
  | 0 => exact ⟨gateBoxMarker_spec hr, fun N M _ _ hN hM x => gateZero_push hr hN hM x⟩
  | 1 => exact ⟨⟨gateCtl_hermitian hA hB (fun T => (gateBoxTile_spec hr T).1) fun T => (gateBoxTile_spec hr T).2.2,
      gateCtl_sq hA hB (fun T => (gateBoxTile_spec hr T).2.1) fun T => (gateBoxTile_spec hr T).2.2⟩,
      fun N M _ _ hN hM x => gateOne_push hr hA hB hN hM x⟩
  | 2 => exact absurd rfl hk
  | 3 => exact ⟨⟨gateCtl_hermitian hA hB (fun T => (gateBoxV_spec hr T).1) fun T => (gateBoxV_spec hr T).2.2,
      gateCtl_sq hA hB (fun T => (gateBoxV_spec hr T).2.1) fun T => (gateBoxV_spec hr T).2.2⟩,
      fun N M _ _ hN hM x => gateEdge_one_push hr hA hB hN hM x⟩
  | 4 => exact ⟨⟨gateCtl_hermitian hA hB (fun T => (gateBoxHad_spec T).1) fun T => (gateBoxHad_spec T).2.2,
      gateCtl_sq hA hB (fun T => (gateBoxHad_spec T).2.1) fun T => (gateBoxHad_spec T).2.2⟩,
      fun N M _ _ hN hM x => gateFour_push hr hA hB hN hM x⟩
  | 5 => exact ⟨gateFlipGate_sq _ _ (gateBitV_update hr hA hB),
      fun N M _ _ hN hM x => gateFive_push hr hA hB hN hM x⟩
  | 6 => exact ⟨gateFlipGate_sq _ _ (gateBitH_update hr hA hB),
      fun N M _ _ hN hM x => gateSix_push hr hA hB hN hM x⟩

/-! ### The gates -/

/-- The gates are translates of seven self-adjoint unitary matrices on a box of radius 80. -/
theorem gate_eq_push : ∃ u : Fin 7 → Op (Box 80 × Fin 4),
    (∀ k, (u k)ᴴ = u k ∧ u k * u k = 1) ∧
    ∀ (N M : ℕ) [NeZero N] [NeZero M], 1000 ≤ N → 1000 ≤ M → ∀ k (x : Torus N M),
      gate k x = push (place 80 x) (u k) := by
  obtain ⟨r, hr⟩ : ∃ r, r = 80 := ⟨80, rfl⟩
  rw [← hr]
  have hr' : 80 ≤ r := hr.ge
  have : NeZero (2 * r + 1) := ⟨by omega⟩
  let H : Op (Box r × Fin 4) := gateCtl (gateBoxI (A := 2 * r + 1) (B := 2 * r + 1) r)
  have hH : Hᴴ = H ∧ H * H = 1 :=
    ⟨gateCtl_hermitian le_rfl le_rfl (fun T => (gateBoxI_spec T).1) fun T => (gateBoxI_spec T).2.2,
      gateCtl_sq le_rfl le_rfl (fun T => (gateBoxI_spec T).2.1) fun T => (gateBoxI_spec T).2.2⟩
  refine ⟨gateBoxes r (2 * r + 1) (2 * r + 1) H, fun k => ?_, fun N M _ _ hN hM k x => ?_⟩
  · by_cases hk : k = 2
    · subst hk
      exact hH
    · exact (gateBoxes_spec hr' le_rfl le_rfl H k hk).1
  · by_cases hk : k = 2
    · subst hk
      exact gateEdge_zero_push hr' le_rfl le_rfl (by omega) (by omega) x
    · exact (gateBoxes_spec hr' le_rfl le_rfl H k hk).2 N M (by omega) (by omega) x

/-! ### The reference terms -/

/-- The four registers of the edges around the face at the center. -/
def gateFace (r : ℕ) : Cfg (Box r × Fin 4) := fun q =>
  if q = (gateBox r 0, 2) ∨ q = (gateBox r (0, 1), 2) ∨ q = (gateBox r 0, 3) ∨
    q = (gateBox r (1, 0), 3) then 1 else 0

/-- The four reference terms on a box. -/
noncomputable def gateRef {w : ℕ} (h : Op (Fin w)) (r : ℕ) (k : Fin 4) : Op (Box r × Fin 4) :=
  match k with
  | 0 => push (fun i : Fin w => (gateBox r ((i : ℤ), 0), 1)) h
  | 1 => Matrix.diagonal fun v => if v (gateBox r 0, 2) + v (gateBox r (-1, 0), 2) +
      v (gateBox r 0, 3) + v (gateBox r (0, -1), 3) = 0 then 1 else 0
  | 2 => gateFlip (gateFace r)
  | 3 => Matrix.diagonal fun v => if v (gateBox r 0, 0) = 1 then 1 else 0

theorem gateRef_projection {w : ℕ} {h : Op (Fin w)} (hh : h.IsHermitian) (hh2 : h * h = h) (k : Fin 4) :
    (gateRef h (w + 2) k).IsHermitian ∧ gateRef h (w + 2) k * gateRef h (w + 2) k = gateRef h (w + 2) k := by
  match k with
  | 0 =>
    refine ⟨push_isHermitian _ hh, ?_⟩
    have hinj : Function.Injective fun i : Fin w => ((gateBox (w + 2) ((i : ℤ), 0), 1) : Box (w + 2) × Fin 4) := by
      intro i j hij
      have h1 := gateBox_inj (by rw [mem_box]; push_cast; omega) (by rw [mem_box]; push_cast; omega)
        (congrArg Prod.fst hij)
      have h2 := congrArg Prod.fst h1
      simp only at h2
      exact Fin.ext (by omega)
    change push _ h * push _ h = push _ h
    rw [← push_mul hinj, hh2]
  | 1 => exact gateDiag_projection _
  | 2 => exact gateFlip_projection _
  | 3 => exact gateDiag_projection _

theorem gateFace_eq {N M : ℕ} [NeZero N] [NeZero M] {r : ℕ} (hr : 1 ≤ r) (x : Torus N M)
    (hP : Function.Injective (place r x)) :
    faceTerm x = push (place r x) (gateFlip (gateFace r)) := by
  classical
  let S : Cfg (Reg N M) := fun p => if ∃ e ∈ faceEdges x, edgeReg e = p then 1 else 0
  have h0 := gateZero_mem r
  have h1 : ((0, 1) : Plane) ∈ Box r := by rw [mem_box]; push_cast; omega
  have h2 : ((1, 0) : Plane) ∈ Box r := by rw [mem_box]; push_cast; omega
  have hS : ∀ p, (∃ e ∈ faceEdges x, edgeReg e = p) ↔ p = place r x (gateBox r 0, 2) ∨
      p = place r x (gateBox r (0, 1), 2) ∨ p = place r x (gateBox r 0, 3) ∨
        p = place r x (gateBox r (1, 0), 3) := by
    intro p
    rw [gatePlace x h0, gatePlace x h0, gatePlace x h1, gatePlace x h2, gateTorus_zero,
      ← gateTorus_up]
    have h3 : toTorus x (1, 0) = right x 1 := by rw [gateTorus_right]; rfl
    rw [h3]
    simp only [faceEdges, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      edgeReg, ite_true, one_ne_zero, ite_false, eq_comm (b := p)]
  have hface : faceTerm x = gateFlip S := by
    ext s t
    simp only [faceTerm, gateFlip, S]
  rw [hface]
  refine gateFlip_push hP S _ (fun q => ?_) fun p hp => ?_
  · simp only [S, gateFace]
    refine if_congr ?_ rfl rfl
    rw [hS, hP.eq_iff, hP.eq_iff, hP.eq_iff, hP.eq_iff]
  · simp only [S]
    rw [ite_eq_right]
    rw [hS]
    rintro (h | h | h | h) <;> exact hp ⟨_, h.symm⟩

theorem gateRef_eq {w : ℕ} (h : Op (Fin w)) {N M : ℕ} [NeZero N] [NeZero M] (hN : 2 * (w + 2) + 1 ≤ N)
    (hM : 2 * (w + 2) + 1 ≤ M) (k : Fin 4) (x : Torus N M) :
    refTerm h k x = push (place (w + 2) x) (gateRef h (w + 2) k) := by
  have hP := place_injective (w + 2) hN hM x
  have h0 := gateZero_mem (w + 2)
  match k with
  | 0 =>
    change push _ h = push _ (push _ h)
    rw [gatePush_push hP]
    congr 1
    funext i
    rw [Function.comp_apply, gatePlace x (by rw [mem_box]; push_cast; omega), ← gateTorus_right]
  | 1 =>
    refine gateDiag_push hP _ _ fun s => if_congr (iff_of_eq (congrArg (· = 0) ?_)) rfl rfl
    simp only [Function.comp_apply]
    rw [gatePlace x h0, gatePlace x h0, gatePlace x (by rw [mem_box]; push_cast; omega),
      gatePlace x (by rw [mem_box]; push_cast; omega), gateTorus_zero, ← gateTorus_down]
    have h3 : toTorus x (-1, 0) = left x 1 := by rw [gateTorus_left]; rfl
    rw [h3]
    rfl
  | 2 => exact gateFace_eq (by omega) x hP
  | 3 =>
    refine gateDiag_push hP _ _ fun s => if_congr (iff_of_eq (congrArg (· = 1) ?_)) rfl rfl
    simp only [Function.comp_apply]
    rw [gatePlace x h0, gateTorus_zero]

/-- The reference terms are translates of four fixed projections. -/
theorem refTerm_eq_push {w : ℕ} (h : Op (Fin w)) (hh : h.IsHermitian) (hh2 : h * h = h) :
    ∃ (ρ : ℕ) (g : Fin 4 → Op (Box ρ × Fin 4)), (∀ k, (g k).IsHermitian ∧ g k * g k = g k) ∧
    ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ k (x : Torus N M),
      refTerm h k x = push (place ρ x) (g k) :=
  ⟨w + 2, gateRef h (w + 2), gateRef_projection hh hh2, 2 * (w + 2) + 1,
    fun _ _ _ _ hN hM k x => gateRef_eq h hN hM k x⟩

end SpinLiquid
