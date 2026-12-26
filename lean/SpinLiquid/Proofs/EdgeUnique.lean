-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Fine
public import SpinLiquid.Proofs.Coloring

/-! # Edge bits without vertex and face penalties in a box

All patterns of the edge bits in a box that satisfy the vertex rule inside have the same
probability, because two of them differ by a sum of faces. Matrix units that change the pattern by
a closed chain act like a sum of faces, all others have expectation zero. -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

/-! ### Potentials of closed patterns in the plane -/

/-- Patterns on the edges of the plane. The edge `(z, 0)` goes to the right, `(z, 1)` upwards. -/
abbrev EdgePat := Plane × Fin 2 → Fin 2

/-- The incidence sum at a site of the plane. -/
def patInc (g : EdgePat) (z : Plane) : Fin 2 :=
  g (z, 0) + g (z - (1, 0), 0) + g (z, 1) + g (z - (0, 1), 1)

/-- A potential on the faces, summed along the rows from the column `i₀`. -/
def edgePot (g : EdgePat) (i₀ : ℤ) (v : ℤ → Fin 2) (z : Plane) : Fin 2 :=
  v z.2 + ∑ i ∈ Finset.Ioc i₀ z.1, g ((i, z.2), 1)

theorem edgePot_step (g : EdgePat) (i₀ : ℤ) (v : ℤ → Fin 2) {n : ℤ} (j : ℤ) (h : i₀ ≤ n) :
    edgePot g i₀ v (n + 1, j) = edgePot g i₀ v (n, j) + g ((n + 1, j), 1) := by
  have h1 : Finset.Ioc i₀ (n + 1) = insert (n + 1) (Finset.Ioc i₀ n) := by
    ext a; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  simp only [edgePot]
  rw [h1, Finset.sum_insert (by simp), add_comm (g _), add_assoc]

theorem edgePot_left (g : EdgePat) (i₀ : ℤ) (v : ℤ → Fin 2) {z : Plane} (h : i₀ < z.1) :
    edgePot g i₀ v z + edgePot g i₀ v (z - (1, 0)) = g (z, 1) := by
  obtain ⟨i, j⟩ := z
  have h1 := edgePot_step g i₀ v (n := i - 1) j (by simp only at h; omega)
  rw [sub_add_cancel] at h1
  have h2 : ((i, j) : Plane) - (1, 0) = (i - 1, j) := by simp
  rw [h2, h1]
  generalize edgePot g i₀ v (i - 1, j) = a
  generalize g ((i, j), 1) = b
  revert a b; decide

theorem edgePot_down (g : EdgePat) (i₀ : ℤ) (v : ℤ → Fin 2) {z : Plane}
    (hv : v z.2 + v (z.2 - 1) = g ((i₀, z.2), 0))
    (hinc : ∀ i, i₀ < i → i ≤ z.1 → patInc g (i, z.2) = 0) (hz : i₀ ≤ z.1) :
    edgePot g i₀ v z + edgePot g i₀ v (z - (0, 1)) = g (z, 0) := by
  obtain ⟨i, j⟩ := z
  have h2 : ((i, j) : Plane) - (0, 1) = (i, j - 1) := by simp
  rw [h2]
  simp only at hv hinc hz
  induction i, hz using Int.leInduction with
  | base => simpa [edgePot] using hv
  | succ n hn ih =>
    have h3 := ih (fun i h h' => hinc i h (by omega)) (by simp)
    have h4 := hinc (n + 1) (by omega) le_rfl
    have h5 : ((n + 1, j) : Plane) - (1, 0) = (n, j) := by simp
    have h6 : ((n + 1, j) : Plane) - (0, 1) = (n + 1, j - 1) := by simp
    rw [patInc, h5, h6] at h4
    rw [edgePot_step _ _ _ _ hn, edgePot_step _ _ _ _ hn]
    generalize edgePot g i₀ v (n, j) = a at *
    generalize edgePot g i₀ v (n, j - 1) = b at *
    generalize g ((n + 1, j), 1) = c at *
    generalize g ((n + 1, j - 1), 1) = d at *
    generalize g ((n + 1, j), 0) = e at *
    generalize g ((n, j), 0) = f at *
    clear * - h3 h4
    revert a b c d e f; decide

/-- A closed pattern with support in a box is the boundary of faces in the box. -/
theorem edge_closed {ρ : ℕ} {g : EdgePat} (hs : ∀ z i, z ∉ Box ρ → g (z, i) = 0)
    (hinc : ∀ z, patInc g z = 0) : ∃ h : Plane → Fin 2, (∀ z, z ∉ Box ρ → h z = 0) ∧
      ∀ z, h z + h (z - (0, 1)) = g (z, 0) ∧ h z + h (z - (1, 0)) = g (z, 1) := by
  let h := edgePot g (-(ρ : ℤ) - 1) 0
  have hsmall : ∀ z : Plane, z.1 ≤ -(ρ : ℤ) - 1 → h z = 0 := fun z hz => by
    simp only [h, edgePot, Finset.Ioc_eq_empty (not_lt.mpr hz), Finset.sum_empty]; rfl
  have hrow : ∀ z : Plane, (z.2 < -(ρ : ℤ) ∨ (ρ : ℤ) < z.2) → h z = 0 := fun z hz => by
    simp only [h, edgePot]
    rw [Finset.sum_eq_zero fun i _ => hs _ _ (by rw [mem_box]; simp only; omega)]; rfl
  have hdown : ∀ z, h z + h (z - (0, 1)) = g (z, 0) := by
    intro z
    by_cases hz : -(ρ : ℤ) - 1 ≤ z.1
    · exact edgePot_down g _ 0 (by rw [hs _ _ (by rw [mem_box]; simp only; omega)]; rfl)
        (fun i _ _ => hinc _) hz
    · rw [hsmall z (by omega), hsmall _ (by simp only [Prod.fst_sub]; omega),
        hs _ _ (by rw [mem_box]; omega)]; rfl
  refine ⟨h, fun z hz => ?_, fun z => ⟨hdown z, ?_⟩⟩
  · by_cases h1 : z.1 ≤ -(ρ : ℤ) - 1
    · exact hsmall z h1
    by_cases h2 : z.2 < -(ρ : ℤ) ∨ (ρ : ℤ) < z.2
    · exact hrow z h2
    have h3 : (ρ : ℤ) < z.1 := by rw [mem_box] at hz; omega
    have h4 : ∀ n : ℤ, -(ρ : ℤ) - 1 ≤ n → h (z.1, n) = 0 := by
      intro n hn
      induction n, hn using Int.leInduction with
      | base => exact hrow _ (Or.inl (by simp only; omega))
      | succ n _ ih =>
        have h5 := hdown (z.1, n + 1)
        have h6 : ((z.1, n + 1) : Plane) - (0, 1) = (z.1, n) := by simp
        rwa [h6, ih, add_zero, hs _ _ (by rw [mem_box]; simp only; omega)] at h5
    exact h4 z.2 (by omega)
  · by_cases hz : -(ρ : ℤ) - 1 < z.1
    · exact edgePot_left g _ 0 hz
    · rw [hsmall z (by omega), hsmall _ (by simp only [Prod.fst_sub]; omega),
        hs _ _ (by rw [mem_box]; omega)]; rfl

/-- A pattern in a box without incidence at the inner sites is the boundary of faces, as far as
the box can see. -/
theorem edge_extend {ρ : ℕ} (η : EdgePat) (hinc : ∀ z ∈ Box ρ, z - (1, 0) ∈ Box ρ →
      z - (0, 1) ∈ Box ρ → patInc η z = 0) :
    ∃ h : Plane → Fin 2, ∀ z ∈ Box ρ, h z + h (z - (0, 1)) = η (z, 0) ∧
      h z + h (z - (1, 0)) = η (z, 1) := by
  let r : ℤ := ρ
  let g : EdgePat := fun p =>
    if p.1 ∈ Box ρ then η p
    else if p.2 = 1 then (if p.1.2 = -r - 1 ∧ -r < p.1.1 ∧ p.1.1 ≤ r then
      η ((p.1.1, -r), 0) + η ((p.1.1 - 1, -r), 0) + η ((p.1.1, -r), 1) else 0)
    else (if p.1.1 = -r - 1 ∧ -r ≤ p.1.2 ∧ p.1.2 ≤ r then
      η ((-r, p.1.2), 0) + η ((-r, p.1.2), 1) + (if p.1.2 = -r then 0 else η ((-r, p.1.2 - 1), 1)) else 0)
  have hin : ∀ {i j : ℤ} (k : Fin 2), -r ≤ i → i ≤ r → -r ≤ j → j ≤ r → g ((i, j), k) = η ((i, j), k) := by
    intro i j k h1 h2 h3 h4
    exact ite_eq_left (mem_box.mpr ⟨⟨h1, h2⟩, h3, h4⟩)
  have hbot : ∀ {i : ℤ}, -r < i → i ≤ r → g ((i, -r - 1), 1) =
      η ((i, -r), 0) + η ((i - 1, -r), 0) + η ((i, -r), 1) := by
    intro i h1 h2
    have h3 : ((i, -r - 1) : Plane) ∉ Box ρ := by rw [mem_box]; simp only; omega
    simp only [g]
    rw [ite_eq_right h3, ite_eq_left trivial, ite_eq_left ⟨trivial, h1, h2⟩]
  have hcor : g ((-r, -r - 1), 1) = 0 := by
    have h3 : ((-r, -r - 1) : Plane) ∉ Box ρ := by rw [mem_box]; simp only; omega
    simp only [g]
    rw [ite_eq_right h3, ite_eq_left trivial, ite_eq_right fun h => absurd h.2.1 (lt_irrefl _)]
  have hleft : ∀ {j : ℤ}, -r ≤ j → j ≤ r → g ((-r - 1, j), 0) =
      η ((-r, j), 0) + η ((-r, j), 1) + (if j = -r then 0 else η ((-r, j - 1), 1)) := by
    intro j h1 h2
    have h3 : ((-r - 1, j) : Plane) ∉ Box ρ := by rw [mem_box]; simp only; omega
    simp only [g]
    rw [ite_eq_right h3, ite_eq_right (by decide), ite_eq_left ⟨trivial, h1, h2⟩]
  have hr : 0 ≤ r := Int.natCast_nonneg ρ
  have key : ∀ i j : ℤ, -r ≤ i → i ≤ r → -r ≤ j → j ≤ r → patInc g (i, j) = 0 := by
    intro i j h1 h2 h3 h4
    have e1 : ((i, j) : Plane) - (1, 0) = (i - 1, j) := by simp
    have e2 : ((i, j) : Plane) - (0, 1) = (i, j - 1) := by simp
    rw [patInc, e1, e2, hin 0 h1 h2 h3 h4, hin 1 h1 h2 h3 h4]
    by_cases hi : i = -r
    · subst hi
      rw [hleft h3 h4]
      by_cases hj : j = -r
      · subst hj
        rw [hcor, ite_eq_left rfl]
        generalize η ((-r, -r), 0) = a
        generalize η ((-r, -r), 1) = b
        revert a b; decide
      · rw [ite_eq_right hj, hin 1 h1 h2 (by omega) (by omega)]
        generalize η ((-r, j), 0) = a
        generalize η ((-r, j), 1) = b
        generalize η ((-r, j - 1), 1) = c
        revert a b c; decide
    · rw [hin 0 (by omega) (by omega) h3 h4]
      by_cases hj : j = -r
      · subst hj
        rw [hbot (by omega) h2]
        generalize η ((i, -r), 0) = a
        generalize η ((i, -r), 1) = b
        generalize η ((i - 1, -r), 0) = c
        revert a b c; decide
      · rw [hin 1 h1 h2 (by omega) (by omega)]
        have h5 := hinc (i, j) (mem_box.mpr ⟨⟨h1, h2⟩, h3, h4⟩)
          (by rw [e1]; exact mem_box.mpr ⟨⟨by simp only; omega, by simp only; omega⟩, h3, h4⟩)
          (by rw [e2]; exact mem_box.mpr ⟨⟨h1, h2⟩, by simp only; omega, by simp only; omega⟩)
        rwa [patInc, e1, e2] at h5
  let v : ℤ → Fin 2 := fun j => ∑ j' ∈ Finset.Ioc (-r - 1) j, g ((-r - 1, j'), 0)
  refine ⟨edgePot g (-r - 1) v, fun z hz => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_box.mp hz
  have h1' : -r ≤ z.1 := h1
  have h3' : -r ≤ z.2 := h3
  constructor
  · rw [edgePot_down g _ v ?_ (fun i hi hi' => key i z.2 (by omega) (hi'.trans h2) h3 h4) (by omega)]
    · exact hin 0 h1 h2 h3 h4
    · have h5 : Finset.Ioc (-r - 1) z.2 = insert z.2 (Finset.Ioc (-r - 1) (z.2 - 1)) := by
        ext a; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      simp only [v]
      rw [h5, Finset.sum_insert (by simp)]
      generalize ∑ j' ∈ Finset.Ioc (-r - 1) (z.2 - 1), g ((-r - 1, j'), 0) = a
      generalize g ((-r - 1, z.2), 0) = b
      revert a b; decide
  · rw [edgePot_left g _ v (by omega)]
    exact hin 1 h1 h2 h3 h4

/-! ### Positive operators without a penalty -/

theorem edge_kill {n : Type*} [Fintype n] [DecidableEq n] {D T : Matrix n n ℂ} (hD : D.PosSemidef)
    (hT : T.IsHermitian ∧ T * T = T) (h : (D * T).trace = 0) : D * T = 0 ∧ T * D = 0 := by
  obtain ⟨B, rfl⟩ : ∃ B : Matrix n n ℂ, D = Bᴴ * B := by
    open scoped MatrixOrder in exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  have h1 : ((B * T)ᴴ * (B * T)).trace = 0 := by
    rw [Matrix.conjTranspose_mul, hT.1.eq, mul_assoc, Matrix.trace_mul_comm, ← mul_assoc Bᴴ, mul_assoc,
      hT.2, h]
  have h2 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h1
  have h3 : Bᴴ * B * T = 0 := by rw [mul_assoc, h2, mul_zero]
  refine ⟨h3, ?_⟩
  have h4 := congrArg Matrix.conjTranspose h3
  rwa [Matrix.conjTranspose_mul, hD.1.eq, hT.1.eq, Matrix.conjTranspose_zero] at h4

variable {N M : ℕ} [NeZero N] [NeZero M]

/-- The sum of the faces in `f`. -/
noncomputable def faceSum (f : Cfg (Torus N M)) : Cfg (Reg N M) := ∑ y, if f y = 1 then faceCfg y else 0

theorem faceSum_absorb {D : Op (Reg N M)} (hD : D.PosSemidef) {f : Cfg (Torus N M)}
    (h : ∀ y, f y = 1 → (D * faceTerm y).trace = 0) :
    D * addOp (faceSum f) = D ∧ addOp (faceSum f) * D = D := by
  classical
  have h1 : D * addOp (faceSum f) = D := by
    rw [faceSum]
    refine Finset.sum_induction (fun y => if f y = 1 then faceCfg y else 0) (fun L => D * addOp L = D)
      (fun a b ha hb => ?_) ?_ fun y _ => ?_
    · rw [← addOp_mul, ← mul_assoc, ha, hb]
    · rw [addOp_zero, mul_one]
    · by_cases hy : f y = 1
      · rw [ite_eq_left hy]
        have h2 := (edge_kill hD (faceTerm_projection y) (h y hy)).1
        rw [faceTerm_eq, mul_smul_comm, mul_sub, mul_one] at h2
        have h3 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
        exact (sub_eq_zero.mp h3).symm
      · rw [ite_eq_right hy, addOp_zero, mul_one]
  refine ⟨h1, ?_⟩
  have h2 := congrArg Matrix.conjTranspose h1
  rwa [Matrix.conjTranspose_mul, hD.1.eq, (addOp_isHermitian _).eq] at h2

/-- No vertex penalty: only configurations with odd incidence occur. -/
theorem edge_vertex {D : Op (Reg N M)} (hD : D.PosSemidef) {y : Torus N M}
    (h : (D * vertexTerm y).trace = 0) (u v : Cfg (Reg N M))
    (huv : inc (edgeBits u) y = 0 ∨ inc (edgeBits v) y = 0) : D u v = 0 := by
  obtain ⟨h1, h2⟩ := edge_kill hD (diagPen_projection fun s => inc (edgeBits s) y = 0) h
  rcases huv with hu | hv
  · have h3 := congrFun (congrFun h2 u) v
    rwa [diagPen, Matrix.diagonal_mul, ite_eq_left hu, one_mul] at h3
  · have h3 := congrFun (congrFun h1 u) v
    rwa [diagPen, Matrix.mul_diagonal, ite_eq_left hv, mul_one] at h3

/-! ### From the plane to the torus -/

/-- The register of the edge `(z, i)` near the site `x`. -/
def edgeAt (x : Torus N M) (p : Plane × Fin 2) : Reg N M := (toTorus x p.1, if p.2 = 0 then 2 else 3)

/-- The registers of the edges from the sites of a box. -/
def edgePos (ρ : ℕ) (x : Torus N M) : Box ρ × Fin 2 → Reg N M := fun p => edgeAt x (p.1, p.2)

omit [NeZero N] [NeZero M] in
theorem edgeAt_inj {ρ : ℕ} (hN : 2 * ρ + 1 ≤ N) (hM : 2 * ρ + 1 ≤ M) {x : Torus N M}
    {p q : Plane × Fin 2} (hp : p.1 ∈ Box ρ) (hq : q.1 ∈ Box ρ) (h : edgeAt x p = edgeAt x q) : p = q := by
  have h1 := @toTorus_injOn ρ N M hN hM x ⟨p.1, hp⟩ ⟨q.1, hq⟩ (Prod.ext_iff.mp h).1
  have h2 : (if p.2 = 0 then (2 : Fin 4) else 3) = if q.2 = 0 then 2 else 3 := (Prod.ext_iff.mp h).2
  refine Prod.ext (congrArg (fun a : Box ρ => (a : Plane)) h1) ?_
  revert h2
  generalize p.2 = a
  generalize q.2 = b
  revert a b; decide

omit [NeZero N] [NeZero M] in
theorem edgePos_injective {ρ : ℕ} (hN : 2 * ρ + 1 ≤ N) (hM : 2 * ρ + 1 ≤ M) (x : Torus N M) :
    Function.Injective (edgePos ρ x) := by
  intro p q h
  have h1 := edgeAt_inj hN hM p.1.2 q.1.2 h
  exact Prod.ext (Subtype.ext (Prod.ext_iff.mp h1).1) (Prod.ext_iff.mp h1).2

/-- The incidence sum on the torus, read off near `x`. -/
theorem edge_inc (u : Cfg (Reg N M)) (x : Torus N M) (z : Plane) :
    inc (edgeBits u) (toTorus x z) = patInc (fun p => u (edgeAt x p)) z := by
  have h1 : left (toTorus x z) 1 = toTorus x (z - (1, 0)) := by
    simp [left, toTorus, sub_eq_add_neg, add_assoc]
  have h2 : down (toTorus x z) = toTorus x (z - (0, 1)) := by
    simp [down, toTorus, sub_eq_add_neg, add_assoc]
  rw [inc, h1, h2]
  rfl

theorem faceSum_at (hN : 3 ≤ N) (hM : 3 ≤ M) (f : Cfg (Torus N M)) (x : Torus N M) (z : Plane) :
    faceSum f (edgeAt x (z, 0)) = f (toTorus x z) + f (toTorus x (z - (0, 1))) ∧
    faceSum f (edgeAt x (z, 1)) = f (toTorus x z) + f (toTorus x (z - (1, 0))) := by
  have h1 : left (toTorus x z) 1 = toTorus x (z - (1, 0)) := by
    simp [left, toTorus, sub_eq_add_neg, add_assoc]
  have h2 : down (toTorus x z) = toTorus x (z - (0, 1)) := by
    simp [down, toTorus, sub_eq_add_neg, add_assoc]
  have h3 := sum_faces hN hM f (toTorus x z)
  rw [h1, h2] at h3
  exact h3

theorem faceSum_spin (f : Cfg (Torus N M)) (y : Torus N M) :
    faceSum f (y, 0) = 0 ∧ faceSum f (y, 1) = 0 := by
  constructor
  · rw [faceSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs
    · exact faceCfg_spin w y
    · rfl
  · rw [faceSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs
    · exact faceCfg_start w y
    · rfl

open Classical in
/-- Faces of the plane in a box, on the torus. -/
noncomputable def edgeLift (R : ℕ) (h : Plane → Fin 2) (x : Torus N M) : Cfg (Torus N M) := fun y =>
  if ∃ z ∈ Box R, toTorus x z = y ∧ h z = 1 then 1 else 0

omit [NeZero N] [NeZero M] in
theorem edgeLift_eq {R R' : ℕ} (hR : R ≤ R') (hN : 2 * R' + 1 ≤ N) (hM : 2 * R' + 1 ≤ M)
    (h : Plane → Fin 2) (x : Torus N M) {z : Plane} (hz : z ∈ Box R') :
    edgeLift R h x (toTorus x z) = if z ∈ Box R then h z else 0 := by
  classical
  have key : (∃ y ∈ Box R, toTorus x y = toTorus x z ∧ h y = 1) ↔ z ∈ Box R ∧ h z = 1 := by
    constructor
    · rintro ⟨y, hy, h1, h2⟩
      have hy' : y ∈ Box R' := by rw [mem_box] at hy ⊢; omega
      have h3 := congrArg (fun a : Box R' => (a : Plane))
        (@toTorus_injOn R' N M hN hM x ⟨y, hy'⟩ ⟨z, hz⟩ h1)
      simp only at h3
      subst h3
      exact ⟨hy, h2⟩
    · exact fun h1 => ⟨z, h1.1, rfl, h1.2⟩
  rw [edgeLift, if_congr key rfl rfl]
  by_cases h1 : z ∈ Box R
  · rw [ite_eq_left h1]
    generalize h z = a
    revert a
    simp only [h1, true_and]
    decide
  · simp [h1]

/-! ### Matrix units of edge bits -/

theorem edge_unit_apply {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] {e : X → W}
    (a b : Cfg X) (u v : Cfg W) : push e (Matrix.single a b (1 : ℂ)) u v = open Classical in
      if (u ∘ e = a ∧ v ∘ e = b) ∧ ∀ w, w ∉ Set.range e → u w = v w then 1 else 0 := by
  classical
  by_cases h : ∀ w, w ∉ Set.range e → u w = v w
  · rw [push_of_agree _ h, Matrix.single_apply]
    refine if_congr ⟨fun h1 => ⟨⟨h1.1.symm, h1.2.symm⟩, h⟩, fun h1 => ⟨h1.1.1.symm, h1.1.2.symm⟩⟩ rfl rfl
  · rw [ite_eq_right fun h1 => h h1.2]
    push Not at h
    exact push_of_not_agree _ h

theorem edge_addOp_mul (L : Cfg (Reg N M)) (A : Op (Reg N M)) (u v : Cfg (Reg N M)) :
    (A * addOp L) u v = A u (v + L) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (v + L)]
  · rw [addOp, ite_eq_left (by rw [add_assoc, cfg_add_self, add_zero]), mul_one]
  · intro w _ hw
    rw [addOp, ite_eq_right, mul_zero]
    rintro rfl
    exact hw (by rw [add_assoc, cfg_add_self, add_zero])
  · exact fun h => absurd (Finset.mem_univ _) h

theorem edge_addOp_mul' (L : Cfg (Reg N M)) (A : Op (Reg N M)) (u v : Cfg (Reg N M)) :
    (addOp L * A) u v = A (u + L) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (u + L)]
  · rw [addOp, ite_eq_left rfl, one_mul]
  · intro w _ hw
    rw [addOp, ite_eq_right hw, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Zero outside the box. -/
def edgeZero {ρ : ℕ} (a : Cfg (Box ρ × Fin 2)) : EdgePat := fun p =>
  if h : p.1 ∈ Box ρ then a (⟨p.1, h⟩, p.2) else 0

/-- The vertex rule at the inner sites of the box. -/
def EdgeLegal {ρ : ℕ} (a : Cfg (Box ρ × Fin 2)) : Prop :=
  ∀ z ∈ Box ρ, z - (1, 0) ∈ Box ρ → z - (0, 1) ∈ Box ρ → patInc (edgeZero a) z = 1

theorem edgeZero_at {ρ : ℕ} (a : Cfg (Box ρ × Fin 2)) (z : Box ρ) (i : Fin 2) :
    edgeZero a (z.1, i) = a (z, i) := dite_eq_left z.2

theorem patInc_add (g g' : EdgePat) (z : Plane) :
    patInc (fun p => g p + g' p) z = patInc g z + patInc g' z := by
  simp only [patInc]; abel

section box
variable {ρ : ℕ} (hN : 2 * (ρ + 2) + 1 ≤ N) (hM : 2 * (ρ + 2) + 1 ≤ M) {x : Torus N M}
  {D : Op (Reg N M)} (hD : D.PosSemidef)
  (hv : ∀ z ∈ Box (ρ + 1), (D * vertexTerm (toTorus x z)).trace = 0)
  (hf : ∀ z ∈ Box (ρ + 1), (D * faceTerm (toTorus x z)).trace = 0)
include hN hM hD

include hv in
theorem edge_illegal {a : Cfg (Box ρ × Fin 2)} (ha : ¬ EdgeLegal a) :
    (D * push (edgePos ρ x) (Matrix.single a a 1)).trace = 0 := by
  classical
  simp only [EdgeLegal, not_forall] at ha
  obtain ⟨z, hz, hz1, hz2, h1⟩ := ha
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [edge_unit_apply]
  split_ifs with h
  swap
  · exact mul_zero _
  rw [edge_vertex hD (hv z (by rw [mem_box] at hz ⊢; push_cast; omega)) u v (Or.inr ?_), zero_mul]
  rw [edge_inc]
  have h2 : ∀ y ∈ Box ρ, ∀ i, v (edgeAt x (y, i)) = edgeZero a (y, i) := fun y hy i => by
    rw [edgeZero_at a ⟨y, hy⟩ i, ← h.1.1]; rfl
  have h3 : patInc (fun p => v (edgeAt x p)) z = patInc (edgeZero a) z := by
    simp only [patInc, h2 z hz, h2 _ hz1, h2 _ hz2]
  rw [h3]
  revert h1
  generalize patInc (edgeZero a) z = b
  revert b; decide

include hf in
theorem edge_same {a a' : Cfg (Box ρ × Fin 2)} (ha : EdgeLegal a) (ha' : EdgeLegal a') :
    (D * push (edgePos ρ x) (Matrix.single a a 1)).trace =
      (D * push (edgePos ρ x) (Matrix.single a' a' 1)).trace := by
  classical
  obtain ⟨h, hh⟩ := edge_extend (ρ := ρ) (fun p => edgeZero a p + edgeZero a' p) fun z hz hz1 hz2 => by
    rw [patInc_add, ha z hz hz1 hz2, ha' z hz hz1 hz2]; rfl
  let L := faceSum (edgeLift (ρ + 1) h x)
  obtain ⟨h1, h2⟩ := faceSum_absorb hD (f := edgeLift (ρ + 1) h x) fun y hy => by
    simp only [edgeLift] at hy
    by_cases hc : ∃ z ∈ Box (ρ + 1), toTorus x z = y ∧ h z = 1
    · obtain ⟨z, hz, rfl, -⟩ := hc
      exact hf z hz
    · rw [ite_eq_right hc] at hy
      exact absurd hy (by decide)
  have hL : L ∘ edgePos ρ x = a + a' := by
    funext p
    obtain ⟨z, i⟩ := p
    have hz := mem_box.mp z.2
    have h3 := hh z.1 z.2
    have h4 := faceSum_at (by omega) (by omega) (edgeLift (ρ + 1) h x) x z.1
    have e0 : z.1 ∈ Box (ρ + 1) := by rw [mem_box]; push_cast; omega
    have e1 : z.1 - (0, 1) ∈ Box (ρ + 1) := by
      rw [mem_box]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; omega
    have e2 : z.1 - (1, 0) ∈ Box (ρ + 1) := by
      rw [mem_box]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; omega
    rw [edgeLift_eq le_rfl (by omega) (by omega) h x e0, edgeLift_eq le_rfl (by omega) (by omega) h x e1,
      edgeLift_eq le_rfl (by omega) (by omega) h x e2, ite_eq_left e0, ite_eq_left e1, ite_eq_left e2,
      h3.1, h3.2, edgeZero_at, edgeZero_at, edgeZero_at, edgeZero_at] at h4
    fin_cases i
    · exact h4.1
    · exact h4.2
  have hcov : addOp L * push (edgePos ρ x) (Matrix.single a a (1 : ℂ)) * addOp L =
      push (edgePos ρ x) (Matrix.single a' a' 1) := by
    funext u v
    rw [edge_addOp_mul, edge_addOp_mul', edge_unit_apply, edge_unit_apply]
    have h5 : ∀ s : Cfg (Reg N M), (s + L) ∘ edgePos ρ x = a ↔ s ∘ edgePos ρ x = a' := by
      intro s
      have h6 : (s + L) ∘ edgePos ρ x = s ∘ edgePos ρ x + (a + a') := by rw [← hL]; rfl
      rw [h6]
      constructor
      · intro h7
        have h8 : s ∘ edgePos ρ x + (a + a') + (a + a') = a + (a + a') := congrArg (· + (a + a')) h7
        rw [add_assoc, cfg_add_self (a + a'), add_zero] at h8
        rw [h8, ← add_assoc, cfg_add_self, zero_add]
      · rintro h7
        rw [h7, add_comm a a', ← add_assoc, cfg_add_self, zero_add]
    refine if_congr (and_congr (and_congr (h5 u) (h5 v)) (forall₂_congr fun w _ => ?_)) rfl rfl
    exact add_left_inj _
  calc (D * push (edgePos ρ x) (Matrix.single a a 1)).trace
      = ((addOp L * D * addOp L) * push (edgePos ρ x) (Matrix.single a a 1)).trace := by rw [h2, h1]
    _ = (D * (addOp L * push (edgePos ρ x) (Matrix.single a a 1) * addOp L)).trace := by
      rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm]
      simp only [mul_assoc]
    _ = _ := by rw [hcov]

theorem edge_total : ∑ a, (D * push (edgePos ρ x) (Matrix.single a a 1)).trace = D.trace := by
  classical
  rw [← Matrix.trace_sum, ← Finset.mul_sum, ← push_sum]
  have h1 : ∑ a : Cfg (Box ρ × Fin 2), Matrix.single a a (1 : ℂ) = 1 := by
    ext u v
    rw [Matrix.sum_apply, Matrix.one_apply]
    by_cases h : u = v
    · subst h
      rw [Finset.sum_eq_single u] <;> simp +contextual [Matrix.single_apply]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Matrix.single_apply, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact h rfl
  rw [h1, push_one (edgePos_injective (by omega) (by omega) x), mul_one]

include hv in
/-- A matrix unit that changes the incidence has expectation zero. -/
theorem edge_open {a b : Cfg (Box ρ × Fin 2)} {z : Plane}
    (hz : patInc (edgeZero (a + b)) z ≠ 0) :
    (D * push (edgePos ρ x) (Matrix.single a b 1)).trace = 0 := by
  classical
  have hzb : z ∈ Box (ρ + 1) := by
    by_contra hc
    apply hz
    rw [mem_box] at hc
    push_cast at hc
    have h0 : ∀ y : Plane, y ∉ Box ρ → ∀ i, edgeZero (a + b) (y, i) = 0 := fun y hy i => dite_eq_right hy
    simp only [patInc]
    rw [h0 z (by rw [mem_box]; omega), h0 z (by rw [mem_box]; omega),
      h0 _ (by rw [mem_box]; simp only [Prod.fst_sub, Prod.snd_sub]; omega),
      h0 _ (by rw [mem_box]; simp only [Prod.fst_sub, Prod.snd_sub]; omega)]
    rfl
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [edge_unit_apply]
  split_ifs with h
  swap
  · exact mul_zero _
  have h2 : ∀ y ∈ Box (ρ + 2), ∀ i, v (edgeAt x (y, i)) + u (edgeAt x (y, i)) = edgeZero (a + b) (y, i) := by
    intro y hy i
    by_cases hy' : y ∈ Box ρ
    · rw [edgeZero_at (a + b) ⟨y, hy'⟩ i, ← h.1.1, ← h.1.2]; rfl
    · rw [edgeZero, dite_eq_right hy', h.2, f2_self]
      rintro ⟨p, hp⟩
      have hp1 : p.1.1 ∈ Box (ρ + 2) := by
        have := mem_box.mp p.1.2
        rw [mem_box]; push_cast; omega
      have h3 := edgeAt_inj hN hM (p := (p.1.1, p.2)) (q := (y, i)) hp1 hy hp
      have h5 : p.1.1 = y := (Prod.ext_iff.mp h3).1
      exact hy' (h5 ▸ p.1.2)
  have h4 : patInc (fun p => v (edgeAt x p)) z + patInc (fun p => u (edgeAt x p)) z =
      patInc (edgeZero (a + b)) z := by
    have hzb' := mem_box.mp hzb
    push_cast at hzb'
    rw [← patInc_add]
    simp only [patInc]
    rw [h2 z (by rw [mem_box]; push_cast; omega), h2 z (by rw [mem_box]; push_cast; omega),
      h2 _ (by rw [mem_box]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; omega),
      h2 _ (by rw [mem_box]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; omega)]
  rw [edge_vertex hD (hv z hzb) u v ?_, zero_mul]
  rw [edge_inc, edge_inc]
  rw [← h4] at hz
  revert hz
  generalize patInc (fun p => v (edgeAt x p)) z = c
  generalize patInc (fun p => u (edgeAt x p)) z = d
  revert c d; decide

include hf in
/-- A matrix unit that changes the pattern by a closed chain has the expectation of a diagonal one. -/
theorem edge_shift {a b : Cfg (Box ρ × Fin 2)} (hz : ∀ z, patInc (edgeZero (a + b)) z = 0) :
    (D * push (edgePos ρ x) (Matrix.single a b 1)).trace =
      (D * push (edgePos ρ x) (Matrix.single a a 1)).trace := by
  classical
  obtain ⟨h, hh0, hh⟩ := edge_closed (g := edgeZero (a + b)) (fun z i hz => dite_eq_right hz) hz
  let L := faceSum (edgeLift ρ h x)
  obtain ⟨h1, h2⟩ := faceSum_absorb hD (f := edgeLift ρ h x) fun y hy => by
    simp only [edgeLift] at hy
    by_cases hc : ∃ z ∈ Box ρ, toTorus x z = y ∧ h z = 1
    · obtain ⟨z, hz, rfl, -⟩ := hc
      exact hf z (by rw [mem_box] at hz ⊢; push_cast; omega)
    · rw [ite_eq_right hc] at hy
      exact absurd hy (by decide)
  have hlift : ∀ z ∈ Box (ρ + 2), edgeLift ρ h x (toTorus x z) = h z := fun z hz => by
    rw [edgeLift_eq (by omega) hN hM h x hz]
    split_ifs with h3
    · rfl
    · exact (hh0 z h3).symm
  have hL1 : ∀ z ∈ Box (ρ + 1), ∀ i, L (edgeAt x (z, i)) = edgeZero (a + b) (z, i) := by
    intro z hz i
    have hz' := mem_box.mp hz
    push_cast at hz'
    have h4 := faceSum_at (by omega) (by omega) (edgeLift ρ h x) x z
    rw [hlift z (by rw [mem_box]; push_cast; omega),
      hlift _ (by rw [mem_box]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; omega),
      hlift _ (by rw [mem_box]; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; omega),
      (hh z).1, (hh z).2] at h4
    fin_cases i
    · exact h4.1
    · exact h4.2
  have hin : L ∘ edgePos ρ x = a + b := by
    funext p
    have hp := mem_box.mp p.1.2
    change L (edgeAt x (p.1.1, p.2)) = _
    rw [hL1 _ (by rw [mem_box]; push_cast; omega), edgeZero_at (a + b) p.1 p.2]
  have hout : ∀ w, w ∉ Set.range (edgePos ρ x) → L w = 0 := by
    rintro ⟨y, i⟩ hw
    by_cases hi : i = 0 ∨ i = 1
    · rcases hi with rfl | rfl
      · exact (faceSum_spin _ y).1
      · exact (faceSum_spin _ y).2
    have hi' : ∃ k : Fin 2, i = if k = 0 then 2 else 3 :=
      (by decide : ∀ i : Fin 4, ¬ (i = 0 ∨ i = 1) → ∃ k : Fin 2, i = if k = 0 then 2 else 3) i hi
    obtain ⟨k, rfl⟩ := hi'
    by_cases hy : ∃ z ∈ Box (ρ + 1), toTorus x z = y
    · obtain ⟨z, hz, rfl⟩ := hy
      have h5 := hL1 z hz k
      rw [edgeAt] at h5
      rw [h5, edgeZero, dite_eq_right]
      exact fun hz' => hw ⟨(⟨z, hz'⟩, k), rfl⟩
    · have hzero : ∀ y' : Torus N M, (∀ z ∈ Box ρ, toTorus x z ≠ y') → edgeLift ρ h x y' = 0 := by
        intro y' hy'
        rw [edgeLift, ite_eq_right]
        rintro ⟨z, hz, h6, -⟩
        exact hy' z hz h6
      have h7 := sum_faces (by omega) (by omega) (edgeLift ρ h x) y
      have h8 : edgeLift ρ h x y = 0 := hzero _ fun z hz h9 =>
        hy ⟨z, by rw [mem_box] at hz ⊢; push_cast; omega, h9⟩
      have h9 : edgeLift ρ h x (down y) = 0 := hzero _ fun z hz h9 => hy ⟨z + (0, 1), by
        rw [mem_box] at hz ⊢; simp only [Prod.fst_add, Prod.snd_add]; push_cast; omega, by
        rw [← toTorus_toTorus, h9]; simp [down, toTorus]⟩
      have h10 : edgeLift ρ h x (left y 1) = 0 := hzero _ fun z hz h9 => hy ⟨z + (1, 0), by
        rw [mem_box] at hz ⊢; simp only [Prod.fst_add, Prod.snd_add]; push_cast; omega, by
        rw [← toTorus_toTorus, h9]; simp [left, toTorus]⟩
      rw [h8, h9, h10] at h7
      fin_cases k
      · exact h7.1
      · exact h7.2
  have hcov : push (edgePos ρ x) (Matrix.single a b (1 : ℂ)) =
      push (edgePos ρ x) (Matrix.single a a 1) * addOp L := by
    funext u v
    rw [edge_addOp_mul, edge_unit_apply, edge_unit_apply]
    have h5 : (v + L) ∘ edgePos ρ x = a ↔ v ∘ edgePos ρ x = b := by
      have h6 : (v + L) ∘ edgePos ρ x = v ∘ edgePos ρ x + (a + b) := by rw [← hin]; rfl
      rw [h6]
      constructor
      · intro h7
        have h8 : v ∘ edgePos ρ x + (a + b) + (a + b) = a + (a + b) := congrArg (· + (a + b)) h7
        rw [add_assoc, cfg_add_self (a + b), add_zero] at h8
        rw [h8, ← add_assoc, cfg_add_self, zero_add]
      · rintro h7
        rw [h7, add_comm a b, ← add_assoc, cfg_add_self, zero_add]
    refine if_congr (and_congr (and_congr Iff.rfl h5.symm) (forall₂_congr fun w hw => ?_)) rfl rfl
    rw [Pi.add_apply, hout w hw, add_zero]
  rw [hcov, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, h2]

end box

open Classical in
/-- Matrix units of the edge bits in a box have a fixed expectation, relative to the trace. -/
theorem edge_unique (ρ : ℕ) (a b : Cfg (Box ρ × Fin 2)) : ∃ c : ℂ, ∀ (N M : ℕ) [NeZero N] [NeZero M],
    2 * (ρ + 2) + 1 ≤ N → 2 * (ρ + 2) + 1 ≤ M → ∀ (x : Torus N M) (D : Op (Reg N M)), D.PosSemidef →
      (∀ z ∈ Box (ρ + 1), (D * vertexTerm (toTorus x z)).trace = 0) →
      (∀ z ∈ Box (ρ + 1), (D * faceTerm (toTorus x z)).trace = 0) →
        (D * push (edgePos ρ x) (Matrix.single a b 1)).trace = c * D.trace := by
  let n : ℕ := (Finset.univ.filter fun a : Cfg (Box ρ × Fin 2) => EdgeLegal a).card
  refine ⟨if (∀ z, patInc (edgeZero (a + b)) z = 0) ∧ EdgeLegal a then (n : ℂ)⁻¹ else 0, ?_⟩
  intro N M _ _ hN hM x D hD hv hf
  by_cases h1 : ∀ z, patInc (edgeZero (a + b)) z = 0
  · rw [edge_shift hN hM hD hf h1]
    by_cases h2 : EdgeLegal a
    · rw [ite_eq_left ⟨h1, h2⟩]
      have h3 := edge_total hN hM hD (x := x)
      rw [← Finset.sum_filter_add_sum_filter_not _ fun a : Cfg (Box ρ × Fin 2) => EdgeLegal a,
        Finset.sum_eq_zero (s := Finset.univ.filter fun a => ¬ EdgeLegal a) fun a' ha' =>
          edge_illegal hN hM hD hv (Finset.mem_filter.mp ha').2, add_zero,
        Finset.sum_congr rfl fun a' ha' => edge_same hN hM hD hf (Finset.mem_filter.mp ha').2 h2,
        Finset.sum_const, nsmul_eq_mul] at h3
      have hn : (n : ℂ) ≠ 0 := by
        have : 0 < n := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        exact_mod_cast this.ne'
      rw [← h3, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    · rw [ite_eq_right fun h => h2 h.2, zero_mul, edge_illegal hN hM hD hv h2]
  · rw [ite_eq_right fun h => h1 h.1, zero_mul]
    push Not at h1
    obtain ⟨z, hz⟩ := h1
    exact edge_open hN hM hD hv hz

end SpinLiquid
