-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Lattice

/-!
# The construction: tilings, coded singlet states, the decoder and the reference system

Tiles are horizontal intervals of 70 or 71 sites. Every lattice site carries four two-level
systems: register `0` is the physical spin, register `1` a start bit, registers `2` and `3` the
bits of the outgoing horizontal and vertical edge.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace SpinLiquid

variable {N M : ℕ}

/-- The site `i` steps to the right of `x`. -/
def right (x : Torus N M) (i : ℕ) : Torus N M := (x.1 + (i : ZMod N), x.2)
/-- The site `i` steps to the left of `x`. -/
def left (x : Torus N M) (i : ℕ) : Torus N M := (x.1 - (i : ZMod N), x.2)
/-- The site above `x`. -/
def up (x : Torus N M) : Torus N M := (x.1, x.2 + 1)
/-- The site below `x`. -/
def down (x : Torus N M) : Torus N M := (x.1, x.2 - 1)

/-- Edges: `(x, 0)` goes from `x` to `right x 1`, `(x, 1)` from `x` to `up x`. -/
abbrev Edge (N M : ℕ) := Torus N M × Fin 2

/-- The enlarged system: four two-level systems at every site. -/
abbrev Reg (N M : ℕ) := Torus N M × Fin 4

/-! ### Fine chains -/

/-- Incidence sum modulo two of an edge configuration at a site. -/
def inc (z : Cfg (Edge N M)) (x : Torus N M) : Fin 2 :=
  z (x, 0) + z (left x 1, 0) + z (x, 1) + z (down x, 1)

/-- Legal fine chains: odd incidence at every site. -/
def Legal (z : Cfg (Edge N M)) : Prop := ∀ x, inc z x = 1

/-- The two winding parities: crossings of a vertical and of a horizontal seam. -/
def wind [NeZero N] [NeZero M] (z : Cfg (Edge N M)) : Fin 2 × Fin 2 :=
  (∑ y : ZMod M, z (((0 : ZMod N), y), 0), ∑ x : ZMod N, z ((x, (0 : ZMod M)), 1))

open Classical in
/-- The legal chains of one sector. -/
noncomputable def sector (N M : ℕ) [NeZero N] [NeZero M] (h : Fin 2 × Fin 2) :
    Finset (Cfg (Edge N M)) := Finset.univ.filter fun z => Legal z ∧ wind z = h

open Classical in
/-- The normalized uniform vector on the legal chains of a sector. -/
noncomputable def fineVec (N M : ℕ) [NeZero N] [NeZero M] (h : Fin 2 × Fin 2) : Vec (Edge N M) :=
  fun z => if z ∈ sector N M h then ((Real.sqrt (sector N M h).card)⁻¹ : ℝ) else 0

/-! ### Tilings of a ring and of the torus -/

/-- Words on a ring in which successive ones have distance `L` or `L + 1`. -/
def LegalWord {n : ℕ} (L : ℕ) (w : Cfg (ZMod n)) : Prop :=
  (∀ x, w x = 1 → ∀ j : ℕ, 1 ≤ j → j < L → w (x + (j : ZMod n)) = 0) ∧
  (∀ x, ∃ j : ℕ, j ≤ L ∧ w (x + (j : ZMod n)) = 1)

open Classical in
/-- Each legal word gets the weight `2^{-(number of ones)/2}`. -/
noncomputable def wordAmp {n : ℕ} [NeZero n] (L : ℕ) (w : Cfg (ZMod n)) : ℝ :=
  if LegalWord L w then (Real.sqrt 2)⁻¹ ^ (Finset.univ.filter fun x => w x = 1).card else 0

/-- The normalized superposition of all legal words. -/
noncomputable def rowVec (n : ℕ) [NeZero n] (L : ℕ) : Vec (ZMod n) :=
  fun w => ((wordAmp L w / Real.sqrt (∑ w' : Cfg (ZMod n), wordAmp L w' ^ 2) : ℝ) : ℂ)

/-- Start configurations of the torus: a one at the first site of each tile. -/
def Tiling (T : Cfg (Torus N M)) : Prop := ∀ y, LegalWord 70 fun x => T (x, y)

/-- Steps to the left from `x` to the nearest one of `T`, searched among `0, …, 70`. -/
def back (T : Cfg (Torus N M)) (x : Torus N M) : ℕ :=
  ((List.range 71).find? fun j => T (left x j) = 1).getD 0

/-- The first site of the tile that contains `x`. -/
def start (T : Cfg (Torus N M)) (x : Torus N M) : Torus N M := left x (back T x)

/-- The length of the tile that starts at `x`. -/
def tlen (T : Cfg (Torus N M)) (x : Torus N M) : ℕ := if T (right x 70) = 1 then 70 else 71

/-- Edges that represent a coarse edge: a horizontal edge at a cut, and the first edge of each
bundle of vertical edges between the same two tiles. -/
def Active (T : Cfg (Torus N M)) (e : Edge N M) : Prop :=
  if e.2 = 0 then T (right e.1 1) = 1 else (T e.1 = 1 ∨ T (up e.1) = 1)

instance (T : Cfg (Torus N M)) (e : Edge N M) : Decidable (Active T e) := by
  unfold Active; infer_instance

open Classical in
/-- The sum modulo two over the vertical edges from `x` to the end of its bundle, without `x`. -/
noncomputable def bundleTail (T : Cfg (Torus N M)) (z : Cfg (Edge N M)) (x : Torus N M) : Fin 2 :=
  ∑ i ∈ Finset.Icc 1 70,
    if ∀ j ∈ Finset.Icc 1 i, ¬ Active T (right x j, 1) then z (right x i, 1) else 0

/-- The coarse chain of `z`: cut edges keep their bit, the first edge of a bundle gets the
parity of the bundle, all other edges get zero. -/
noncomputable def coarse (T : Cfg (Torus N M)) (z : Cfg (Edge N M)) : Cfg (Edge N M) := fun e =>
  if Active T e then (if e.2 = 0 then z e else z e + bundleTail T z e.1) else 0

/-! ### Slots. Each tile has six: left, right, two up, two down -/

/-- The tile (by its first site) and the slot at the lower or left end of an active edge. -/
def end1 (T : Cfg (Torus N M)) (e : Edge N M) : Torus N M × Fin 6 :=
  if e.2 = 0 then (start T e.1, 1) else (start T e.1, if T e.1 = 1 then 2 else 3)

/-- The tile and the slot at the upper or right end of an active edge. -/
def end2 (T : Cfg (Torus N M)) (e : Edge N M) : Torus N M × Fin 6 :=
  if e.2 = 0 then (right e.1 1, 0) else (start T (up e.1), if T (up e.1) = 1 then 4 else 5)

/-- The site of the free spin of a slot. -/
def valSite (p : Torus N M × Fin 6) : Torus N M := right p.1 (64 + p.2)
/-- The first of the four sites of the tag of a slot. -/
def tagSite (p : Torus N M × Fin 6) : Torus N M := right p.1 (40 + 4 * p.2)

open Classical in
/-- Occupied slots: those at the ends of an active edge with bit one. -/
noncomputable def occ (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) (x : Torus N M) : Cfg (Fin 6) :=
  fun j => if ∃ e, Active T e ∧ a e = 1 ∧ (end1 T e = (x, j) ∨ end2 T e = (x, j)) then 1 else 0

/-! ### Singlets inside one tile -/

/-- The alternating tensor on two spins. -/
def eps (a b : Fin 2) : ℝ := if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

/-- Read position `i` of a word of length `n`, zero outside. -/
def rd {n : ℕ} (s : Cfg (Fin n)) (i : ℕ) : Fin 2 := if h : i < n then s ⟨i, h⟩ else 0

/-- The even marker positions `4, 6, …, 38`. -/
def evenPos (i : Fin 18) : ℕ := 4 + 2 * i
/-- The odd marker positions `1, 3, 7, 11, 13, …, 39`. -/
def oddPos (i : Fin 18) : ℕ := if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 3 else
  if (i : ℕ) = 2 then 7 else 2 * i + 5

/-- The marker before normalization: singlets on the pairs `0,2` and `5,9`, and the singlet of
two fully symmetric blocks of 18 spins on the other even and odd positions (a permanent). -/
def markerRaw (r : ℕ → Fin 2) : ℝ :=
  eps (r 0) (r 2) * eps (r 5) (r 9) *
    ∑ p : Equiv.Perm (Fin 18), ∏ i, eps (r (evenPos (p i))) (r (oddPos i))

/-- The normalized marker state on 40 spins. -/
noncomputable def marker (r : ℕ → Fin 2) : ℝ :=
  markerRaw r / Real.sqrt (∑ s : Cfg (Fin 40), markerRaw (rd s) ^ 2)

/-- Two orthonormal singlets on four spins: `0` marks an empty and `1` an occupied slot. -/
noncomputable def tag (o : Fin 2) (r : ℕ → Fin 2) : ℝ :=
  if o = 0 then eps (r 0) (r 1) * eps (r 2) (r 3) / 2
  else (eps (r 0) (r 2) * eps (r 1) (r 3) + eps (r 0) (r 3) * eps (r 1) (r 2)) / Real.sqrt 12

/-- Normalized singlets on successive pairs of a list of spins. -/
noncomputable def pairs : List (Fin 2) → ℝ
  | [] => 1
  | [_] => 0
  | a :: b :: l => eps a b / Real.sqrt 2 * pairs l

/-- Positions of the empty slots of a tile of length `n`, and of the last site if `n = 71`. -/
def emptyPos (n : ℕ) (S : Cfg (Fin 6)) : List ℕ :=
  ((List.range (n - 64)).filter fun j => ∀ h : j < 6, S ⟨j, h⟩ = 0).map (64 + ·)

/-- The state of a tile of length `n` with occupied slots `S`, as a function of all its spins.
The spins at the occupied slots are free. -/
noncomputable def tileAmp (n : ℕ) (S : Cfg (Fin 6)) (r : ℕ → Fin 2) : ℝ :=
  marker r * (∏ j : Fin 6, tag (S j) fun k => r (40 + 4 * j + k)) * pairs ((emptyPos n S).map r)

/-- The physical state of a tiling `T` and a coarse chain `a`. -/
noncomputable def tileState [NeZero N] [NeZero M] (T : Cfg (Torus N M)) (a : Cfg (Edge N M)) :
    Vec (Torus N M) := fun s =>
  (((∏ x : Torus N M, if T x = 1 then tileAmp (tlen T x) (occ T a x) fun i => s (right x i) else 1) *
    ∏ e : Edge N M, if Active T e ∧ a e = 1 then
      eps (s (valSite (end1 T e))) (s (valSite (end2 T e))) / Real.sqrt 2 else 1 : ℝ) : ℂ)

open Classical in
/-- Vertical edges that are not the first of their bundle. -/
noncomputable def freeCount [NeZero N] [NeZero M] (T : Cfg (Torus N M)) : ℕ :=
  (Finset.univ.filter fun x : Torus N M => ¬ Active T (x, 1)).card

/-- The four ground states. -/
noncomputable def psi (N M : ℕ) [NeZero N] [NeZero M] (h : Fin 2 × Fin 2) : Vec (Torus N M) :=
  ∑ T : Cfg (Torus N M), (∏ y, rowVec N 70 fun x => T (x, y)) •
    (((Real.sqrt (sector N M h).card)⁻¹ * (Real.sqrt 2)⁻¹ ^ freeCount T : ℝ) : ℂ) •
      ∑ z ∈ sector N M h, tileState T (coarse T z)

/-! ### The decoder -/

/-- `1 - ∑ |vᵢ - wᵢ⟩⟨vᵢ - wᵢ|`: exchanges `vᵢ` and `wᵢ` when all these vectors are orthonormal. -/
noncomputable def swapGate {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X] (v w : ι → Vec X) : Op X :=
  1 - ∑ i, Matrix.vecMulVec (v i - w i) (star (v i - w i))

/-- Test the marker on 40 spins and flip the start bit if it is there. -/
noncomputable def markerGate : Op (Fin 40 ⊕ Unit) := fun s t =>
  (if s = t then 1 else 0) - ((marker (rd (s ∘ Sum.inl)) * marker (rd (t ∘ Sum.inl)) *
    (if s (Sum.inr ()) = t (Sum.inr ()) then 1 else -1) : ℝ) : ℂ)

/-- Occupied sets of the right parity, with the values of the spins in the occupied slots. -/
def SlotData (n : ℕ) := {p : Cfg (Fin 6) × Cfg (Fin 6) //
  ((∑ j, ((p.1 j : Fin 2) : ℕ)) + n) % 2 = 0 ∧ ∀ j, p.1 j = 0 → p.2 j = 0}

noncomputable instance (n : ℕ) : Fintype (SlotData n) := by
  classical unfold SlotData; infer_instance

/-- A tile state with prescribed spins in the occupied slots. -/
noncomputable def tileIn (n : ℕ) (p : SlotData n) : Vec (Fin n) := fun s =>
  if ∀ j : Fin 6, p.1.1 j = 1 → rd s (64 + j) = p.1.2 j then ((tileAmp n p.1.1 (rd s) : ℝ) : ℂ) else 0

/-- The plain code word: occupations at the tag sites and values at the slot sites. -/
noncomputable def codeWord (n : ℕ) (S x : Cfg (Fin 6)) : Cfg (Fin n) := fun i =>
  if h : ∃ j : Fin 6, (i : ℕ) = 40 + 4 * j then S h.choose
  else if h : ∃ j : Fin 6, (i : ℕ) = 64 + j then x h.choose else 0

/-- The basis vector of the plain code word. -/
noncomputable def tileOut (n : ℕ) (p : SlotData n) : Vec (Fin n) :=
  Pi.single (codeWord n p.1.1 p.1.2) 1

/-- Occupied, singlet, occupied, with the edge bit zero. Order: tag, value, tag, value, edge. -/
noncomputable def edgeIn (_ : Unit) : Vec (Fin 5) := fun s =>
  if s 0 = 1 ∧ s 2 = 1 ∧ s 4 = 0 then ((eps (s 1) (s 3) / Real.sqrt 2 : ℝ) : ℂ) else 0
/-- Two empty slots with the edge bit one. -/
noncomputable def edgeOut (_ : Unit) : Vec (Fin 5) := Pi.single ![0, 0, 0, 0, 1] 1

/-- The Hadamard gate. -/
noncomputable def hadamard : Op Unit := fun s t =>
  (((if s () = 1 ∧ t () = 1 then -1 else 1) / Real.sqrt 2 : ℝ) : ℂ)

/-- Add `b s` to the bit at `w`. -/
def flipGate {W : Type*} [DecidableEq W] [Fintype W] (w : W) (b : Cfg W → Fin 2) : Op W :=
  fun s t => if t = Function.update s w (s w + b s) then 1 else 0

/-- The start bits of a configuration of the enlarged system. -/
def startBits (s : Cfg (Reg N M)) : Cfg (Torus N M) := fun x => s (x, 1)
/-- The edge bits of a configuration of the enlarged system. -/
def edgeBits (s : Cfg (Reg N M)) : Cfg (Edge N M) := fun e => s (e.1, if e.2 = 0 then 2 else 3)

/-- The register of an edge. -/
def edgeReg (e : Edge N M) : Reg N M := (e.1, if e.2 = 0 then 2 else 3)

/-- The five registers of the gate at the edge `e`: tag and value at both ends, and the edge bit. -/
def edgeRegs (T : Cfg (Torus N M)) (e : Edge N M) : Fin 5 → Reg N M :=
  ![((tagSite (end1 T e), 0) : Reg N M), (valSite (end1 T e), 0),
    (tagSite (end2 T e), 0), (valSite (end2 T e), 0), edgeReg e]

/-- The gates of the decoder at the site `x`, in seven stages. -/
noncomputable def gate [NeZero N] [NeZero M] (k : Fin 7) (x : Torus N M) : Op (Reg N M) :=
  match k with
  | 0 => push (Sum.elim (fun i : Fin 40 => (right x i, 0)) fun _ => (x, 1)) markerGate
  | 1 => fun s t => if s (x, 1) = 0 then (1 : Op (Reg N M)) s t else
      push (fun i : Fin (tlen (startBits s) x) => ((right x i, 0) : Reg N M))
        (swapGate (tileIn _) (tileOut _)) s t
  | 2 => edgeGate (x, 0)
  | 3 => edgeGate (x, 1)
  | 4 => fun s t => if Active (startBits s) (x, 1) then (1 : Op (Reg N M)) s t else
      push (fun _ : Unit => ((x, 3) : Reg N M)) hadamard s t
  | 5 => flipGate (x, 3) fun s =>
      if Active (startBits s) (x, 1) then bundleTail (startBits s) (edgeBits s) x else 0
  | 6 => flipGate (x, 2) fun s =>
      if Active (startBits s) (x, 0) then 0 else
        Fin.ofNat 2 (back (startBits s) x + 1) + s (left x (back (startBits s) x + 1), 2) +
          ∑ i ∈ Finset.range (back (startBits s) x + 1), (s (left x i, 3) + s (down (left x i), 3))
where
  /-- Turn an occupied pair of slots into the bit of its edge. The five registers are distinct
  for every tiling. For other start bits the gate may find coinciding registers and does nothing. -/
  edgeGate (e : Edge N M) : Op (Reg N M) := fun s t =>
    open Classical in
    if Active (startBits s) e ∧ Function.Injective (edgeRegs (startBits s) e) then
      push (edgeRegs (startBits s) e) (swapGate edgeIn edgeOut) s t
    else (1 : Op (Reg N M)) s t

/-! ### Circuits scheduled by a coloring -/

/-- The box of all plane vectors with sup norm at most `r`. -/
abbrev Box (r : ℕ) : Finset Plane := Finset.Icc ((-(r : ℤ), -(r : ℤ)) : Plane) ((r : ℤ), (r : ℤ))

/-- The box around the torus site `x`, with all its registers. -/
def place (r : ℕ) (x : Torus N M) : Box r × Fin 4 → Reg N M := fun p => (toTorus x p.1, p.2)

/-- Sites of equal color have disjoint boxes of radius `r`. -/
def Proper (r : ℕ) {K : ℕ} (c : Torus N M → Fin K) : Prop :=
  ∀ x y, c x = c y → x ≠ y →
    Disjoint (toTorus x '' (Box r : Set Plane)) (toTorus y '' (Box r : Set Plane))

/-- All gates `u x` of color `k`, multiplied. -/
noncomputable def colorLayer [NeZero N] [NeZero M] {W : Type*} [Fintype W] [DecidableEq W] {K : ℕ}
    (u : Torus N M → Op W) (c : Torus N M → Fin K) (k : Fin K) : Op W :=
  ((Finset.univ.filter fun x => c x = k).toList.map u).prod

/-- One stage: the colors `0, 1, …` one after the other, the last one stands on the left. -/
noncomputable def stageOp [NeZero N] [NeZero M] {W : Type*} [Fintype W] [DecidableEq W] {K : ℕ}
    (u : Torus N M → Op W) (c : Torus N M → Fin K) : Op W :=
  ((List.finRange K).reverse.map (colorLayer u c)).prod

/-- A circuit of `n` stages, the last one stands on the left. -/
noncomputable def circuit [NeZero N] [NeZero M] {W : Type*} [Fintype W] [DecidableEq W] {n K : ℕ}
    (u : Fin n → Torus N M → Op W) (c : Torus N M → Fin K) : Op W :=
  ((List.finRange n).reverse.map fun k => stageOp (u k) c).prod

open Classical in
/-- Adjoin clean auxiliary bits: the inclusion `v ↦ v ⊗ |0⋯0⟩`. -/
noncomputable def adjoin (V : Type*) : Matrix (Cfg (V × Fin 4)) (Cfg V) ℂ := fun s t =>
  if (∀ v, s (v, 0) = t v) ∧ ∀ v i, i ≠ 0 → s (v, i) = 0 then 1 else 0

/-! ### The reference system -/

/-- The decoded states: rows, fine chains, and all spins reset. -/
noncomputable def phi (N M : ℕ) [NeZero N] [NeZero M] (h : Fin 2 × Fin 2) : Vec (Reg N M) :=
  fun s => (∏ y, rowVec N 70 fun x => s ((x, y), 1)) * fineVec N M h (edgeBits s) *
    if ∀ x, s (x, 0) = 0 then 1 else 0

/-- Penalty for even incidence at `x`. -/
def vertexTerm [NeZero N] [NeZero M] (x : Torus N M) : Op (Reg N M) :=
  Matrix.diagonal fun s => if inc (edgeBits s) x = 0 then 1 else 0

/-- The four edges around the face whose lower left corner is `x`. -/
def faceEdges (x : Torus N M) : Finset (Edge N M) := {(x, 0), (up x, 0), (x, 1), (right x 1, 1)}

/-- `(1 - ∏ X) / 2` over the edges of a face. -/
noncomputable def faceTerm [NeZero N] [NeZero M] (x : Torus N M) : Op (Reg N M) := fun s t =>
  ((if s = t then 1 else 0) - if t = fun p => s p + if ∃ e ∈ faceEdges x, edgeReg e = p then 1 else 0
    then 1 else 0) / 2

/-- Penalty for a spin that is not reset. -/
def resetTerm [NeZero N] [NeZero M] (x : Torus N M) : Op (Reg N M) :=
  Matrix.diagonal fun s => if s (x, 0) = 1 then 1 else 0

/-- A penalty `h` for the start bits in the window `x, …, x + (w - 1)` of a row. -/
noncomputable def rowTerm {w : ℕ} (h : Op (Fin w)) (x : Torus N M) : Op (Reg N M) :=
  push (fun i : Fin w => ((right x i, 1) : Reg N M)) h

/-- The four kinds of terms of the reference Hamiltonian. -/
noncomputable def refTerm [NeZero N] [NeZero M] {w : ℕ} (h : Op (Fin w)) (k : Fin 4)
    (x : Torus N M) : Op (Reg N M) :=
  match k with
  | 0 => rowTerm h x
  | 1 => vertexTerm x
  | 2 => faceTerm x
  | 3 => resetTerm x

end SpinLiquid
