-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.LinAlg
public import SpinLiquid.Proofs.CircuitLocal
public import SpinLiquid.Proofs.RowDefs
public import SpinLiquid.Proofs.FineChains

/-! # The reference system: odd vertex rule, rows and reset spins -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
set_option linter.unusedSectionVars false
variable {N M : ℕ} [NeZero N] [NeZero M]

/-! ### Splitting the registers into start bits and the rest -/

/-- The registers 0, 2, 3. -/
def reg3 : Fin 3 → Fin 4 := ![0, 2, 3]
/-- The start bits. -/
def emb1 (x : Torus N M) : Reg N M := (x, 1)
/-- All registers except the start bits. -/
def emb3 (p : Torus N M × Fin 3) : Reg N M := (p.1, reg3 p.2)

theorem emb1_injective : Function.Injective (emb1 : Torus N M → Reg N M) := fun _ _ h =>
  (Prod.ext_iff.mp h).1

theorem reg3_injective : Function.Injective reg3 := by decide
theorem reg3_ne (i : Fin 3) : reg3 i ≠ 1 := by decide +revert

theorem emb3_injective : Function.Injective (emb3 : Torus N M × Fin 3 → Reg N M) := fun _ _ h =>
  Prod.ext (Prod.ext_iff.mp h).1 (reg3_injective (Prod.ext_iff.mp h).2)

theorem emb_disjoint : Disjoint (Set.range (emb1 : Torus N M → Reg N M))
    (Set.range (emb3 : Torus N M × Fin 3 → Reg N M)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
  exact reg3_ne p.2 (Prod.ext_iff.mp hp).2

theorem emb_cover (r : Reg N M) : r ∈ Set.range (emb1 : Torus N M → Reg N M) ∨
    r ∈ Set.range (emb3 : Torus N M × Fin 3 → Reg N M) := by
  obtain ⟨x, i⟩ := r
  fin_cases i
  · exact Or.inr ⟨(x, 0), rfl⟩
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨(x, 1), rfl⟩
  · exact Or.inr ⟨(x, 2), rfl⟩

/-- Configurations as pairs: start bits, and all other registers. -/
noncomputable def splitReg : Cfg (Reg N M) ≃ Cfg (Torus N M) × Cfg (Torus N M × Fin 3) where
  toFun s := (s ∘ emb1, s ∘ emb3)
  invFun q := glue emb1 (glue emb3 0 q.2) q.1
  left_inv s := by
    funext r
    rcases emb_cover r with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · exact glue_apply emb1_injective _ _ _
    · have h : (emb3 p : Reg N M) ∉ Set.range (emb1 : Torus N M → Reg N M) := fun h =>
        Set.disjoint_left.mp emb_disjoint h ⟨p, rfl⟩
      simp only
      rw [glue_of_notMem _ _ h, glue_apply emb3_injective]; rfl
  right_inv q := by
    refine Prod.ext (glue_comp emb1_injective _ _) (funext fun p => ?_)
    have h : (emb3 p : Reg N M) ∉ Set.range (emb1 : Torus N M → Reg N M) := fun h =>
      Set.disjoint_left.mp emb_disjoint h ⟨p, rfl⟩
    simp only [Function.comp_apply]
    rw [glue_of_notMem _ _ h, glue_apply emb3_injective]

/-! ### The two factors of the reference states -/

/-- The product of the row states. -/
noncomputable def rowsVec (N M : ℕ) [NeZero N] [NeZero M] : Vec (Torus N M) := fun T =>
  ∏ y, rowVec N 70 fun x => T (x, y)

/-- The edge bits of a configuration of the registers 0, 2, 3. -/
def edge3 (v : Cfg (Torus N M × Fin 3)) : Cfg (Edge N M) := fun e => v (e.1, if e.2 = 0 then 1 else 2)

/-- The fine state with reset spins. -/
noncomputable def restVec (p : Fin 2 × Fin 2) : Vec (Torus N M × Fin 3) := fun v =>
  fineVec N M p (edge3 v) * if ∀ x, v (x, 0) = 0 then 1 else 0

theorem edge3_emb3 (s : Cfg (Reg N M)) : edge3 (s ∘ emb3) = edgeBits s := by
  funext ⟨x, d⟩
  fin_cases d <;> rfl

theorem phi_eq (p : Fin 2 × Fin 2) (s : Cfg (Reg N M)) :
    phi N M p s = rowsVec N M (s ∘ emb1) * restVec p (s ∘ emb3) := by
  rw [phi, restVec, edge3_emb3, ← mul_assoc]
  rfl

theorem rowsVec_norm (h : star (rowVec N 70) ⬝ᵥ rowVec N 70 = 1) :
    star (rowsVec N M) ⬝ᵥ rowsVec N M = 1 := by
  let e : (ZMod M → ZMod N → Fin 2) ≃ Cfg (Torus N M) :=
    { toFun := fun f x => f x.2 x.1
      invFun := fun T y x => T (x, y)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [dotProduct, Pi.star_apply]
  rw [← Equiv.sum_comp e]
  have h1 : ∀ f : ZMod M → ZMod N → Fin 2, star (rowsVec N M (e f)) * rowsVec N M (e f) =
      ∏ y, star (rowVec N 70 (f y)) * rowVec N 70 (f y) := by
    intro f
    rw [rowsVec, star_prod, ← Finset.prod_mul_distrib]
    rfl
  simp only [h1]
  rw [← Fintype.prod_sum fun (_ : ZMod M) (w : Cfg (ZMod N)) => star (rowVec N 70 w) * rowVec N 70 w]
  refine Finset.prod_eq_one fun y _ => ?_
  exact h

theorem mem_sector_iff {h : Fin 2 × Fin 2} {z : Cfg (Edge N M)} :
    z ∈ sector N M h ↔ Legal z ∧ wind z = h := by
  classical
  simp [sector]

/-- Edge bits with reset spins. -/
def ofEdge (z : Cfg (Edge N M)) : Cfg (Torus N M × Fin 3) := fun p =>
  if p.2 = 0 then 0 else z (p.1, if p.2 = 1 then 0 else 1)

theorem edge3_ofEdge (z : Cfg (Edge N M)) : edge3 (ofEdge z) = z := by
  funext ⟨x, d⟩
  fin_cases d <;> simp [edge3, ofEdge]

theorem ofEdge_edge3 {v : Cfg (Torus N M × Fin 3)} (h : ∀ x, v (x, 0) = 0) : ofEdge (edge3 v) = v := by
  funext ⟨x, i⟩
  fin_cases i
  · simp [ofEdge, h]
  · simp [edge3, ofEdge]
  · simp [edge3, ofEdge]

/-- Sums against the fine state reduce to sums over the sector. -/
theorem sum_restVec (p : Fin 2 × Fin 2) (F : Cfg (Torus N M × Fin 3) → ℂ) :
    ∑ v, restVec p v * F v = ∑ z ∈ sector N M p,
      ((Real.sqrt (sector N M p).card)⁻¹ : ℝ) * F (ofEdge z) := by
  classical
  have hinj : Function.Injective (ofEdge : Cfg (Edge N M) → _) := fun a b h => by
    rw [← edge3_ofEdge a, h, edge3_ofEdge]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : Cfg (Torus N M × Fin 3) => ∀ x, v (x, 0) = 0)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun v : Cfg (Torus N M × Fin 3) =>
    ¬ ∀ x, v (x, 0) = 0), add_zero]
  swap
  · intro v hv
    rw [restVec, ite_eq_right (Finset.mem_filter.mp hv).2, mul_zero, zero_mul]
  have h1 : (Finset.univ.filter fun v : Cfg (Torus N M × Fin 3) => ∀ x, v (x, 0) = 0) =
      Finset.univ.image ofEdge := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨_, ofEdge_edge3 h⟩, by rintro ⟨z, rfl⟩ x; simp [ofEdge]⟩
  rw [h1, Finset.sum_image fun a _ b _ h => hinj h]
  have h2 : ∀ z : Cfg (Edge N M), restVec p (ofEdge z) * F (ofEdge z) =
      if z ∈ sector N M p then (((Real.sqrt (sector N M p).card)⁻¹ : ℝ) : ℂ) * F (ofEdge z) else 0 := by
    intro z
    have h3 : ∀ x : Torus N M, ofEdge z (x, 0) = 0 := fun x => by simp [ofEdge]
    rw [restVec, edge3_ofEdge, ite_eq_left h3, mul_one, fineVec, ite_mul, zero_mul]
  simp only [h2]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem restVec_star (p : Fin 2 × Fin 2) (v : Cfg (Torus N M × Fin 3)) :
    star (restVec p v) = restVec p v := by
  classical
  simp only [restVec, fineVec]
  split_ifs <;> simp

theorem restVec_orthonormal (hN : 3 ≤ N) (hM : 3 ≤ M) (h2 : Even (N * M)) (p q : Fin 2 × Fin 2) :
    star (restVec (N := N) (M := M) p) ⬝ᵥ restVec q = if p = q then 1 else 0 := by
  classical
  simp only [dotProduct, Pi.star_apply, restVec_star]
  rw [sum_restVec]
  have h3 : ∀ z : Cfg (Edge N M), restVec q (ofEdge z) = fineVec N M q z := fun z => by
    have h3 : ∀ x : Torus N M, ofEdge z (x, 0) = 0 := fun x => by simp [ofEdge]
    rw [restVec, edge3_ofEdge, ite_eq_left h3, mul_one]
  simp only [h3]
  split_ifs with hpq
  · subst hpq
    rw [Finset.sum_congr rfl fun z hz => by rw [fineVec, ite_eq_left hz], Finset.sum_const, nsmul_eq_mul]
    have h4 : (0 : ℝ) < (sector N M p).card := by
      exact_mod_cast Finset.card_pos.mpr (sector_nonempty hN hM h2 p)
    have h5 : ((sector N M p).card : ℝ) * ((Real.sqrt (sector N M p).card)⁻¹ *
        (Real.sqrt (sector N M p).card)⁻¹) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt h4.le, mul_inv_cancel₀ h4.ne']
    exact_mod_cast h5
  · refine Finset.sum_eq_zero fun z hz => ?_
    rw [fineVec, ite_eq_right, mul_zero]
    intro hz'
    exact hpq ((mem_sector_iff.mp hz).2.symm.trans (mem_sector_iff.mp hz').2)

/-! ### The projections on the two factors -/

/-- Projection on the row states, identity on all other registers. -/
noncomputable def rowsProj (N M : ℕ) [NeZero N] [NeZero M] : Op (Reg N M) :=
  push emb1 (Matrix.vecMulVec (rowsVec N M) (star (rowsVec N M)))
/-- Projection on the four fine states with reset spins, identity on the start bits. -/
noncomputable def restProj (N M : ℕ) [NeZero N] [NeZero M] : Op (Reg N M) :=
  push emb3 (∑ p, Matrix.vecMulVec (restVec p) (star (restVec p)))

theorem unit_projection {n : Type*} [Fintype n] [DecidableEq n] {v : n → ℂ} (h : star v ⬝ᵥ v = 1) :
    (Matrix.vecMulVec v (star v)).IsHermitian ∧
      Matrix.vecMulVec v (star v) * Matrix.vecMulVec v (star v) = Matrix.vecMulVec v (star v) := by
  have := sum_projection (ι := Unit) (v := fun _ => v) (fun i j => by simpa using h)
  exact ⟨by simpa using this.1, by simpa using this.2.1⟩

theorem push_projection {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    {f : X → W} (hf : Function.Injective f) {P : Op X} (h : P.IsHermitian ∧ P * P = P) :
    (push f P).IsHermitian ∧ push f P * push f P = push f P :=
  ⟨push_isHermitian f h.1, by rw [← push_mul hf, h.2]⟩

theorem proj_mul : rowsProj N M * restProj N M =
    ∑ p, Matrix.vecMulVec (phi N M p) (star (phi N M p)) := by
  classical
  ext s t
  rw [rowsProj, restProj, push_mul_push_of_disjoint emb1_injective emb_disjoint, ite_eq_left]
  · rw [Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, phi_eq, star_mul']
    ring
  · intro r h1 h2
    exact ((emb_cover r).resolve_left h1 |> h2).elim

theorem proj_comm : rowsProj N M * restProj N M = restProj N M * rowsProj N M :=
  push_commute emb1_injective emb3_injective emb_disjoint _ _

/-! ### Vertex, face and reset terms -/

/-- Addition of a fixed configuration. -/
def addOp (L : Cfg (Reg N M)) : Op (Reg N M) := fun s t => if t = s + L then 1 else 0

theorem addOp_mulVec (L : Cfg (Reg N M)) (v : Vec (Reg N M)) (s : Cfg (Reg N M)) :
    (addOp L *ᵥ v) s = v (s + L) := by
  simp only [Matrix.mulVec, dotProduct, addOp, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

theorem cfg_add_self {W : Type*} (L : Cfg W) : L + L = 0 := funext fun _ => f2_self _

theorem addOp_mul (L L' : Cfg (Reg N M)) : addOp L * addOp L' = addOp (L + L') := by
  refine ext_mulVec fun v => funext fun s => ?_
  rw [← Matrix.mulVec_mulVec, addOp_mulVec, addOp_mulVec, addOp_mulVec, add_assoc]

theorem addOp_zero : (addOp 0 : Op (Reg N M)) = 1 := by
  refine ext_mulVec fun v => funext fun s => ?_
  rw [addOp_mulVec, add_zero, Matrix.one_mulVec]

theorem addOp_isHermitian (L : Cfg (Reg N M)) : (addOp L).IsHermitian := by
  ext s t
  rw [Matrix.conjTranspose_apply, addOp, addOp]
  have h : s = t + L ↔ t = s + L := by
    constructor <;> rintro rfl <;> rw [add_assoc, cfg_add_self, add_zero]
  simp only [h]
  split_ifs <;> simp

/-- The registers of the edges of a face. -/
noncomputable def faceCfg (x : Torus N M) : Cfg (Reg N M) := fun p =>
  if ∃ e ∈ faceEdges x, edgeReg e = p then 1 else 0

theorem faceTerm_eq (x : Torus N M) : faceTerm x = (1 / 2 : ℂ) • (1 - addOp (faceCfg x)) := by
  ext s t
  simp only [faceTerm, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, addOp, faceCfg,
    smul_eq_mul]
  rw [div_eq_inv_mul, one_div]
  rfl

theorem faceTerm_projection (x : Torus N M) :
    (faceTerm x).IsHermitian ∧ faceTerm x * faceTerm x = faceTerm x := by
  rw [faceTerm_eq]
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, (addOp_isHermitian _).eq]
    congr 1
    simp
  · rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, addOp_mul, cfg_add_self, addOp_zero, one_mul,
      one_mul, mul_one]
    rw [show (1 : Op (Reg N M)) - addOp (faceCfg x) - (addOp (faceCfg x) - 1) =
      (2 : ℂ) • (1 - addOp (faceCfg x)) by rw [two_smul]; abel, smul_smul]
    norm_num

/-- A diagonal penalty. -/
def diagPen (c : Cfg (Reg N M) → Prop) [DecidablePred c] : Op (Reg N M) :=
  Matrix.diagonal fun s => if c s then 1 else 0

theorem diagPen_projection (c : Cfg (Reg N M) → Prop) [DecidablePred c] :
    (diagPen c).IsHermitian ∧ diagPen c * diagPen c = diagPen c := by
  constructor
  · rw [diagPen, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext s
    simp only [Pi.star_apply]
    split_ifs <;> simp
  · rw [diagPen, Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    split_ifs <;> simp

theorem diagPen_mulVec_eq_zero {c : Cfg (Reg N M) → Prop} [DecidablePred c] {v : Vec (Reg N M)} :
    diagPen c *ᵥ v = 0 ↔ ∀ s, c s → v s = 0 := by
  constructor
  · intro h s hs
    have := congrFun h s
    rwa [diagPen, Matrix.mulVec_diagonal, ite_eq_left hs, one_mul] at this
  · intro h
    funext s
    rw [diagPen, Matrix.mulVec_diagonal]
    split_ifs with hs
    · rw [h s hs, mul_zero]; rfl
    · rw [zero_mul]; rfl

theorem diagPen_comm (c d : Cfg (Reg N M) → Prop) [DecidablePred c] [DecidablePred d] :
    diagPen c * diagPen d = diagPen d * diagPen c := by
  rw [diagPen, diagPen, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  exact mul_comm _ _

theorem diagPen_addOp {c : Cfg (Reg N M) → Prop} [DecidablePred c] {L : Cfg (Reg N M)}
    (h : ∀ s, c (s + L) ↔ c s) : diagPen c * addOp L = addOp L * diagPen c := by
  refine ext_mulVec fun v => funext fun s => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, addOp_mulVec, diagPen, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, addOp_mulVec]
  simp only [h]

theorem vertexTerm_eq (x : Torus N M) : vertexTerm x = diagPen fun s => inc (edgeBits s) x = 0 := rfl
theorem resetTerm_eq (x : Torus N M) : resetTerm x = diagPen fun s => s (x, 0) = 1 := rfl

/-- The chain of a face, by its two directions. -/
theorem edgeBits_faceCfg (hN : 3 ≤ N) (hM : 3 ≤ M) (x : Torus N M) (y : Torus N M) :
    edgeBits (faceCfg x) (y, 0) = (if y = x then 1 else 0) + (if y = up x then 1 else 0) ∧
    edgeBits (faceCfg x) (y, 1) = (if y = x then 1 else 0) + (if y = right x 1 then 1 else 0) := by
  have h1 : up x ≠ x := by
    intro h
    have h2 := (Prod.ext_iff.mp h).2
    simp only [up, add_eq_left] at h2
    have : Fact (1 < M) := ⟨by omega⟩
    exact one_ne_zero h2
  have h2 : right x 1 ≠ x := by
    intro h
    have h2 := (Prod.ext_iff.mp h).1
    simp only [right, Nat.cast_one, add_eq_left] at h2
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero h2
  constructor
  · have h3 : (∃ e ∈ faceEdges x, edgeReg e = ((y, 2) : Reg N M)) ↔ y = x ∨ y = up x := by
      simp [faceEdges, edgeReg, eq_comm]
    simp only [edgeBits, faceCfg, ite_true]
    simp only [h3]
    by_cases ha : y = x
    · subst ha
      simp [h1.symm]
    · by_cases hb : y = up x
      · subst hb; simp [h1]
      · simp [ha, hb]
  · have h3 : (∃ e ∈ faceEdges x, edgeReg e = ((y, 3) : Reg N M)) ↔ y = x ∨ y = right x 1 := by
      simp [faceEdges, edgeReg, eq_comm]
    simp only [edgeBits, faceCfg, one_ne_zero, ite_false]
    simp only [h3]
    by_cases ha : y = x
    · subst ha
      simp [h2.symm]
    · by_cases hb : y = right x 1
      · subst hb; simp [h2]
      · simp [ha, hb]

theorem faceCfg_spin (x y : Torus N M) : faceCfg x (y, 0) = 0 := by
  rw [faceCfg, ite_eq_right]
  rintro ⟨⟨z, d⟩, -, he⟩
  have := (Prod.ext_iff.mp he).2
  simp only [edgeReg] at this
  split_ifs at this <;> exact absurd this (by decide)

theorem faceCfg_start (x y : Torus N M) : faceCfg x (y, 1) = 0 := by
  rw [faceCfg, ite_eq_right]
  rintro ⟨⟨z, d⟩, -, he⟩
  have := (Prod.ext_iff.mp he).2
  simp only [edgeReg] at this
  split_ifs at this <;> exact absurd this (by decide)

theorem edgeBits_add (s L : Cfg (Reg N M)) : edgeBits (s + L) = edgeBits s + edgeBits L := rfl

theorem inc_add (z z' : Cfg (Edge N M)) (x : Torus N M) : inc (z + z') x = inc z x + inc z' x := by
  simp only [inc, Pi.add_apply]; abel

/-- A face has zero incidence everywhere. -/
theorem inc_faceCfg (hN : 3 ≤ N) (hM : 3 ≤ M) (x y : Torus N M) : inc (edgeBits (faceCfg x)) y = 0 := by
  simp only [inc, (edgeBits_faceCfg hN hM x _).1, (edgeBits_faceCfg hN hM x _).2, left_one]
  have h1 : (((y.1 - 1, y.2) : Torus N M) = x) ↔ y = right x 1 := by
    simp only [right, Nat.cast_one, Prod.ext_iff, sub_eq_iff_eq_add]
  have h2 : (((y.1 - 1, y.2) : Torus N M) = up x) ↔ y = right (up x) 1 := by
    simp only [right, up, Nat.cast_one, Prod.ext_iff, sub_eq_iff_eq_add]
  have h3 : (down y = x) ↔ y = up x := by
    simp only [down, up, Prod.ext_iff, sub_eq_iff_eq_add]
  have h4 : (down y = right x 1) ↔ y = right (up x) 1 := by
    simp only [down, right, up, Nat.cast_one, Prod.ext_iff, sub_eq_iff_eq_add]
  simp only [h1, h2, h3, h4]
  have key : ∀ a b c d : Fin 2, a + b + (c + d) + (a + c) + (b + d) = 0 := by decide
  exact key _ _ _ _

/-- Vertex, face and reset terms, as one family. -/
noncomputable def restTerm : Torus N M ⊕ Torus N M ⊕ Torus N M → Op (Reg N M) :=
  Sum.elim vertexTerm (Sum.elim faceTerm resetTerm)

theorem restTerm_projection (i : Torus N M ⊕ Torus N M ⊕ Torus N M) :
    (restTerm i).IsHermitian ∧ restTerm i * restTerm i = restTerm i := by
  rcases i with x | x | x
  · exact diagPen_projection _
  · exact faceTerm_projection x
  · exact diagPen_projection _

theorem comm_faceTerm {A : Op (Reg N M)} {x : Torus N M}
    (h : A * addOp (faceCfg x) = addOp (faceCfg x) * A) : A * faceTerm x = faceTerm x * A := by
  rw [faceTerm_eq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, h, one_mul, mul_one]

theorem restTerm_comm (hN : 3 ≤ N) (hM : 3 ≤ M) (i j : Torus N M ⊕ Torus N M ⊕ Torus N M) :
    restTerm i * restTerm j = restTerm j * restTerm i := by
  have hv : ∀ x y : Torus N M, vertexTerm y * faceTerm x = faceTerm x * vertexTerm y := fun x y =>
    comm_faceTerm (diagPen_addOp fun s => by
      rw [edgeBits_add, inc_add, inc_faceCfg hN hM, add_zero])
  have hr : ∀ x y : Torus N M, resetTerm y * faceTerm x = faceTerm x * resetTerm y := fun x y =>
    comm_faceTerm (diagPen_addOp fun s => by
      rw [Pi.add_apply, faceCfg_spin, add_zero])
  rcases i with x | x | x <;> rcases j with y | y | y
  · exact diagPen_comm _ _
  · exact hv y x
  · exact diagPen_comm _ _
  · exact (hv x y).symm
  · refine comm_faceTerm (Eq.symm (comm_faceTerm ?_))
    rw [addOp_mul, addOp_mul, add_comm]
  · exact (hr x y).symm
  · exact diagPen_comm _ _
  · exact hr y x
  · exact diagPen_comm _ _

/-- A vector without vertex and reset penalties lives on legal chains and reset spins; without
face penalties it does not change under faces. -/
theorem restTerm_kernel {v : Vec (Reg N M)} (h : ∀ i, restTerm i *ᵥ v = 0) :
    (∀ s, v s ≠ 0 → Legal (edgeBits s) ∧ ∀ x, s (x, 0) = 0) ∧
      ∀ x s, v (s + faceCfg x) = v s := by
  refine ⟨fun s hs => ⟨fun x => ?_, fun x => ?_⟩, fun x s => ?_⟩
  · have h1 := diagPen_mulVec_eq_zero.mp (h (Sum.inl x)) s
    have key : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
    exact key _ fun hc => hs (h1 hc)
  · have h1 := diagPen_mulVec_eq_zero.mp (h (Sum.inr (Sum.inr x))) s
    have key : ∀ a : Fin 2, a ≠ 1 → a = 0 := by decide
    exact key _ fun hc => hs (h1 hc)
  · have h1 := congrFun (h (Sum.inr (Sum.inl x))) s
    change (faceTerm x *ᵥ v) s = 0 at h1
    rw [faceTerm_eq, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      Pi.sub_apply, addOp_mulVec, smul_eq_mul] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
    exact (sub_eq_zero.mp h2).symm

theorem add_faces_invariant {v : Vec (Reg N M)} (h : ∀ x s, v (s + faceCfg x) = v s)
    (f : Cfg (Torus N M)) (s : Cfg (Reg N M)) :
    v (s + ∑ x, if f x = 1 then faceCfg x else 0) = v s := by
  classical
  have key : ∀ S : Finset (Torus N M), v (s + ∑ x ∈ S, if f x = 1 then faceCfg x else 0) = v s := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, add_comm (ite _ _ _), ← add_assoc]
      split_ifs
      · rw [h, ih]
      · rw [add_zero, ih]
  exact key _

/-- Value of a sum of faces at the registers. -/
theorem sum_faces (hN : 3 ≤ N) (hM : 3 ≤ M) (f : Cfg (Torus N M)) (y : Torus N M) :
    (∑ x, if f x = 1 then faceCfg x else 0) (y, 2) = f y + f (down y) ∧
    (∑ x, if f x = 1 then faceCfg x else 0) (y, 3) = f y + f (left y 1) := by
  have h1 : ∀ (x : Torus N M) (r : Reg N M), (if f x = 1 then faceCfg x else 0) r =
      if f x = 1 then faceCfg x r else 0 := fun x r => by split_ifs <;> rfl
  have h2 : ∀ x : Torus N M, faceCfg x (y, 2) = _ := fun x => (edgeBits_faceCfg hN hM x y).1
  have h3 : ∀ x : Torus N M, faceCfg x (y, 3) = _ := fun x => (edgeBits_faceCfg hN hM x y).2
  have h4 : ∀ a b c : Fin 2, (if a = 1 then b + c else 0) = (if a = 1 then b else 0) +
      (if a = 1 then c else 0) := by decide
  have h5 : ∀ (x z : Torus N M), (if f x = 1 then (if z = x then (1 : Fin 2) else 0) else 0) =
      if z = x then f x else 0 := by
    intro x z
    have : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases this (f x) with h | h <;> simp [h]
  have e1 : ∀ x : Torus N M, y = up x ↔ down y = x := fun x => by
    simp only [down, up, Prod.ext_iff, sub_eq_iff_eq_add]
  have e2 : ∀ x : Torus N M, y = right x 1 ↔ left y 1 = x := fun x => by
    simp only [left, right, Nat.cast_one, Prod.ext_iff, sub_eq_iff_eq_add]
  constructor
  · rw [Finset.sum_apply]
    simp only [h1, h2, h4, e1, h5]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  · rw [Finset.sum_apply]
    simp only [h1, h3, h4, e2, h5]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp

/-- On the common kernel, the value depends only on start bits and sector. -/
theorem kernel_const (hN : 3 ≤ N) (hM : 3 ≤ M) {v : Vec (Reg N M)} (h : ∀ i, restTerm i *ᵥ v = 0)
    {s t : Cfg (Reg N M)} (h1 : ∀ x, s (x, 1) = t (x, 1)) (h0 : ∀ x, s (x, 0) = 0 ∧ t (x, 0) = 0)
    (hs : Legal (edgeBits s)) (ht : Legal (edgeBits t)) (hw : wind (edgeBits s) = wind (edgeBits t)) :
    v t = v s := by
  obtain ⟨f, hf⟩ := sector_connected hN hM hs ht hw
  rw [← add_faces_invariant (restTerm_kernel h).2 f s]
  congr 1
  funext ⟨x, i⟩
  have hz : ∀ i : Fin 4, i = 0 ∨ i = 1 → (∑ x, if f x = 1 then faceCfg x else 0) ((x, i) : Reg N M) = 0 := by
    intro i hi
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs
    · rcases hi with rfl | rfl
      · exact faceCfg_spin _ _
      · exact faceCfg_start _ _
    · rfl
  rw [Pi.add_apply]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +revert
  rcases hi with rfl | rfl | rfl | rfl
  · exact ((h0 x).2.trans (h0 x).1.symm).trans (by rw [hz 0 (Or.inl rfl), add_zero])
  · exact (h1 x).symm.trans (by rw [hz 1 (Or.inr rfl), add_zero])
  · exact (hf x).1.trans (by rw [(sum_faces hN hM f x).1, add_assoc]; rfl)
  · exact (hf x).2.trans (by rw [(sum_faces hN hM f x).2, add_assoc]; rfl)

theorem restProj_fix (hN : 3 ≤ N) (hM : 3 ≤ M) (h2 : Even (N * M)) {v : Vec (Reg N M)}
    (h : ∀ i, restTerm i *ᵥ v = 0) : restProj N M *ᵥ v = v := by
  classical
  obtain ⟨hk, -⟩ := restTerm_kernel h
  funext s
  rw [restProj, push_mulVec emb3_injective]
  have h1 : ∀ w, (∑ p, Matrix.vecMulVec (restVec p) (star (restVec p)) :
      Op (Torus N M × Fin 3)) (s ∘ emb3) w * v (glue emb3 s w) =
      ∑ p, restVec p (s ∘ emb3) * (restVec p w * v (glue emb3 s w)) := by
    intro w
    rw [Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.vecMulVec_apply, Pi.star_apply, restVec_star, mul_assoc]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_restVec]
  have hedge : ∀ z : Cfg (Edge N M), edgeBits (glue emb3 s (ofEdge z)) = z := fun z => by
    rw [← edge3_emb3, glue_comp emb3_injective, edge3_ofEdge]
  have hspin : ∀ (z : Cfg (Edge N M)) x, glue emb3 s (ofEdge z) (x, 0) = 0 := fun z x => by
    have := glue_apply emb3_injective s (ofEdge z) (x, 0)
    exact this.trans (by simp [ofEdge])
  have hstart : ∀ (z : Cfg (Edge N M)) x, glue emb3 s (ofEdge z) (x, 1) = s (x, 1) := fun z x =>
    glue_of_notMem _ _ fun hc => Set.disjoint_left.mp emb_disjoint ⟨x, rfl⟩ hc
  by_cases hs : Legal (edgeBits s) ∧ ∀ x, s (x, 0) = 0
  · obtain ⟨hl, h0⟩ := hs
    rw [Finset.sum_eq_single (wind (edgeBits s))]
    · have hmem : edgeBits s ∈ sector N M (wind (edgeBits s)) := mem_sector_iff.mpr ⟨hl, rfl⟩
      have h3 : ∀ z ∈ sector N M (wind (edgeBits s)), v (glue emb3 s (ofEdge z)) = v s := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := mem_sector_iff.mp hz
        exact kernel_const hN hM h (fun x => (hstart z x).symm) (fun x => ⟨h0 x, hspin z x⟩) hl
          ((hedge z).symm ▸ hz1) (by rw [hedge, hz2])
      have h0' : ∀ x, (s ∘ emb3) ((x, 0) : Torus N M × Fin 3) = 0 := h0
      rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, restVec, edge3_emb3, fineVec,
        ite_eq_left hmem, ite_eq_left h0', mul_one]
      have h5 : (0 : ℝ) < (sector N M (wind (edgeBits s))).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
      have h6 : (Real.sqrt (sector N M (wind (edgeBits s))).card)⁻¹ *
          ((sector N M (wind (edgeBits s))).card * (Real.sqrt (sector N M (wind (edgeBits s))).card)⁻¹) = 1 := by
        rw [mul_left_comm, ← mul_inv, Real.mul_self_sqrt h5.le, mul_inv_cancel₀ h5.ne']
      have h7 := congrArg (fun r : ℝ => (r : ℂ) * v s) h6
      simp only [Complex.ofReal_mul, Complex.ofReal_one, one_mul, Complex.ofReal_natCast] at h7
      refine Eq.trans ?_ h7
      ring
    · intro p _ hp
      rw [restVec, edge3_emb3, fineVec, ite_eq_right, zero_mul, zero_mul]
      intro hc
      exact hp (mem_sector_iff.mp hc).2.symm
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · have h3 : v s = 0 := by
      by_contra hc
      exact hs (hk s hc)
    rw [h3]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [restVec, edge3_emb3, fineVec]
    by_cases hl : edgeBits s ∈ sector N M p
    · have h0 : ¬ ∀ x, (s ∘ emb3) ((x, 0) : Torus N M × Fin 3) = 0 := fun hc =>
        hs ⟨(mem_sector_iff.mp hl).1, hc⟩
      rw [ite_eq_right h0, mul_zero, zero_mul]
    · rw [ite_eq_right hl, zero_mul, zero_mul]

/-! ### The rows -/

/-- The start bits of the row `y`. -/
def embRow (y : ZMod M) (x : ZMod N) : Reg N M := ((x, y), 1)

theorem embRow_injective (y : ZMod M) : Function.Injective (embRow (N := N) y) := fun _ _ h =>
  (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1

theorem embRow_disjoint {y y' : ZMod M} (h : y ≠ y') :
    Disjoint (Set.range (embRow (N := N) y)) (Set.range (embRow y')) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨x', hx⟩
  exact h (Prod.ext_iff.mp (Prod.ext_iff.mp hx).1).2.symm

/-- Projection on the row state in the row `y`. -/
noncomputable def rowProj (N : ℕ) {M : ℕ} [NeZero N] [NeZero M] (y : ZMod M) : Op (Reg N M) :=
  push (embRow y) (Matrix.vecMulVec (rowVec N 70) (star (rowVec N 70)))

theorem rowTerm_eq {w : ℕ} (h : Op (Fin w)) (hw : w ≤ N) (x : ZMod N) (y : ZMod M) :
    rowTerm h ((x, y) : Torus N M) = push (embRow y) (ringTerm h x) := by
  rw [ringTerm, push_push (ringEmb_injective hw x) (embRow_injective y)]
  rfl

/-- Put the word `r` in the row `y`. -/
theorem rowsVec_row (y : ZMod M) (s : Cfg (Reg N M)) :
    rowsVec N M (s ∘ emb1) = ∏ y, rowVec N 70 (s ∘ embRow y) := rfl

theorem rowsProj_fix (hr : star (rowVec N 70) ⬝ᵥ rowVec N 70 = 1) {v : Vec (Reg N M)}
    (h : ∀ y, rowProj N y *ᵥ v = v) : rowsProj N M *ᵥ v = v := by
  classical
  -- exchanging one row
  have h1 : ∀ (y : ZMod M) (s : Cfg (Reg N M)) (r : Cfg (ZMod N)),
      v s * rowVec N 70 r = v (glue (embRow y) s r) * rowVec N 70 (s ∘ embRow y) := by
    intro y s r
    have h2 := congrFun (h y) s
    have h3 := congrFun (h y) (glue (embRow y) s r)
    rw [rowProj, push_mulVec (embRow_injective y)] at h2 h3
    rw [glue_comp (embRow_injective y)] at h3
    simp only [glue_glue (embRow_injective y), Matrix.vecMulVec_apply, mul_assoc] at h2 h3
    rw [← Finset.mul_sum] at h2 h3
    rw [← h2, ← h3]; ring
  -- exchanging all rows
  have h4 : ∀ (S : Finset (ZMod M)) (s t : Cfg (Reg N M)), (∀ r, (∀ x, ∀ y ∈ S, r ≠ embRow y x) → s r = t r) →
      v s * ∏ y ∈ S, rowVec N 70 (t ∘ embRow y) = v t * ∏ y ∈ S, rowVec N 70 (s ∘ embRow y) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro s t hst
      have : s = t := funext fun r => hst r fun _ _ hy => absurd hy (Finset.notMem_empty _)
      rw [this]
    | insert y S hy ih =>
      intro s t hst
      let u := glue (embRow y) s (t ∘ embRow y)
      have hu : ∀ y' ∈ S, u ∘ embRow y' = s ∘ embRow y' := by
        intro y' hy'
        funext x
        refine glue_of_notMem _ _ fun hc => ?_
        have hne : y ≠ y' := by rintro rfl; exact hy hy'
        exact Set.disjoint_left.mp (embRow_disjoint hne) hc ⟨x, rfl⟩
      have h5 := ih u t fun r hr => by
        by_cases hrr : r ∈ Set.range (embRow (N := N) y)
        · obtain ⟨x, rfl⟩ := hrr
          exact glue_apply (embRow_injective y) _ _ _
        · rw [show u r = s r from glue_of_notMem _ _ hrr]
          refine hst r fun x y' hy' => ?_
          rcases Finset.mem_insert.mp hy' with rfl | hy'
          · exact fun hc => hrr ⟨x, hc.symm⟩
          · exact hr x y' hy'
      have h6 := h1 y s (t ∘ embRow y)
      rw [Finset.prod_insert hy, Finset.prod_insert hy, ← mul_assoc, h6]
      have h7 : ∏ y ∈ S, rowVec N 70 (u ∘ embRow y) = ∏ y ∈ S, rowVec N 70 (s ∘ embRow y) :=
        Finset.prod_congr rfl fun y' hy' => by rw [hu y' hy']
      rw [h7] at h5
      calc v u * rowVec N 70 (s ∘ embRow y) * ∏ y ∈ S, rowVec N 70 (t ∘ embRow y)
          = (v u * ∏ y ∈ S, rowVec N 70 (t ∘ embRow y)) * rowVec N 70 (s ∘ embRow y) := by ring
        _ = _ := by rw [h5]; ring
  funext s
  rw [rowsProj, push_mulVec emb1_injective]
  have h8 : ∀ T : Cfg (Torus N M), Matrix.vecMulVec (rowsVec N M) (star (rowsVec N M)) (s ∘ emb1) T *
      v (glue emb1 s T) = v s * (star (rowsVec N M T) * rowsVec N M T) := by
    intro T
    have h9 := h4 Finset.univ s (glue emb1 s T) fun r hr => by
      refine (glue_of_notMem _ _ ?_).symm
      rintro ⟨x, rfl⟩
      exact hr x.1 x.2 (Finset.mem_univ _) rfl
    have h10 : ∏ y, rowVec N 70 (glue emb1 s T ∘ embRow y) = rowsVec N M T := by
      rw [← rowsVec_row 0, glue_comp emb1_injective]
    rw [h10, ← rowsVec_row 0] at h9
    rw [Matrix.vecMulVec_apply, Pi.star_apply]
    calc rowsVec N M (s ∘ emb1) * star (rowsVec N M T) * v (glue emb1 s T)
        = star (rowsVec N M T) * (v (glue emb1 s T) * rowsVec N M (s ∘ emb1)) := by ring
      _ = _ := by rw [← h9]; ring
  simp only [h8]
  rw [← Finset.mul_sum]
  have h11 := rowsVec_norm (M := M) hr
  simp only [dotProduct, Pi.star_apply] at h11
  rw [h11, mul_one]

/-- The reference state without the factor of the row `y`. -/
noncomputable def phiRest (y : ZMod M) (p : Fin 2 × Fin 2) (s : Cfg (Reg N M)) : ℂ :=
  (∏ y' ∈ Finset.univ.erase y, rowVec N 70 (s ∘ embRow y')) * restVec p (s ∘ emb3)

theorem phi_glue_row (y : ZMod M) (p : Fin 2 × Fin 2) (s : Cfg (Reg N M)) (r : Cfg (ZMod N)) :
    phi N M p (glue (embRow y) s r) = phiRest y p s * rowVec N 70 r := by
  classical
  have h1 : ∀ y', y' ≠ y → glue (embRow y) s r ∘ embRow y' = s ∘ embRow y' := by
    intro y' hy
    funext x
    exact glue_of_notMem _ _ fun hc => Set.disjoint_left.mp (embRow_disjoint hy.symm) hc ⟨x, rfl⟩
  have h2 : glue (embRow y) s r ∘ emb3 = s ∘ emb3 := by
    funext q
    refine glue_of_notMem _ _ ?_
    rintro ⟨x, hx⟩
    exact reg3_ne q.2 (Prod.ext_iff.mp hx).2.symm
  rw [phi_eq, rowsVec_row 0, h2, phiRest, ← Finset.mul_prod_erase _ _ (Finset.mem_univ y),
    glue_comp (embRow_injective y),
    Finset.prod_congr rfl fun y' hy' => by rw [h1 y' (Finset.ne_of_mem_erase hy')]]
  ring

/-- Faces do not change the winding parities. -/
theorem wind_add_face (hN : 3 ≤ N) (hM : 3 ≤ M) (x : Torus N M) (z : Cfg (Edge N M)) :
    wind (z + edgeBits (faceCfg x)) = wind z := by
  have key : ∀ a b : Fin 2, a + (b + b) = a := by decide
  refine Prod.ext ?_ ?_
  · simp only [wind, Pi.add_apply]
    rw [Finset.sum_add_distrib]
    simp only [(edgeBits_faceCfg hN hM x _).1]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ y : ZMod M, (if ((0 : ZMod N), y) = up x then (1 : Fin 2) else 0) =
        ∑ y : ZMod M, if ((0 : ZMod N), y) = x then 1 else 0 := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod M))]
      refine Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
      simp only [up, Prod.ext_iff, Equiv.coe_addRight, add_left_inj]
    rw [h1]; exact key _ _
  · simp only [wind, Pi.add_apply]
    rw [Finset.sum_add_distrib]
    simp only [(edgeBits_faceCfg hN hM x _).2]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i : ZMod N, (if (i, (0 : ZMod M)) = right x 1 then (1 : Fin 2) else 0) =
        ∑ i : ZMod N, if (i, (0 : ZMod M)) = x then 1 else 0 := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))]
      refine Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
      simp only [right, Nat.cast_one, Prod.ext_iff, Equiv.coe_addRight, add_left_inj]
    rw [h1]; exact key _ _

theorem phi_add_face (hN : 3 ≤ N) (hM : 3 ≤ M) (x : Torus N M) (p : Fin 2 × Fin 2)
    (s : Cfg (Reg N M)) : phi N M p (s + faceCfg x) = phi N M p s := by
  classical
  have h1 : edgeBits (s + faceCfg x) ∈ sector N M p ↔ edgeBits s ∈ sector N M p := by
    rw [mem_sector_iff, mem_sector_iff, edgeBits_add, wind_add_face hN hM]
    refine and_congr_left fun _ => forall_congr' fun y => ?_
    rw [inc_add, inc_faceCfg hN hM, add_zero]
  simp only [phi, fineVec, h1, Pi.add_apply, faceCfg_spin, faceCfg_start, add_zero]

/-- The reference states are orthonormal zero vectors, and the reference Hamiltonian is at
least `49/50` off their span. The hypotheses are the row estimate for `h`. -/
theorem ref_gap {w : ℕ} (h : Op (Fin w)) (hh : h.IsHermitian) (hh2 : h * h = h) {n₀ : ℕ}
    (hrow : ∀ (n : ℕ) [NeZero n], n₀ ≤ n → star (rowVec n 70) ⬝ᵥ rowVec n 70 = 1 ∧
      (∀ x, ringTerm h x *ᵥ rowVec n 70 = 0) ∧
      ((∑ x, ringTerm h x) - ((49 / 50 : ℝ) : ℂ) •
        (1 - Matrix.vecMulVec (rowVec n 70) (star (rowVec n 70)))).PosSemidef)
    (hN : 1000 ≤ N) (hM : 1000 ≤ M) (hN0 : n₀ ≤ N) (h2 : Even (N * M)) (hwN : w ≤ N) :
    (∀ p q, star (phi N M p) ⬝ᵥ phi N M q = if p = q then 1 else 0) ∧
    (∀ k x p, refTerm h k x *ᵥ phi N M p = 0) ∧
    ((∑ k, ∑ x : Torus N M, refTerm h k x) - ((49 / 50 : ℝ) : ℂ) •
      (1 - ∑ p, Matrix.vecMulVec (phi N M p) (star (phi N M p)))).PosSemidef := by
  classical
  obtain ⟨hr1, hr2, hr3⟩ := hrow N hN0
  have hN3 : 3 ≤ N := by omega
  have hM3 : 3 ≤ M := by omega
  have hrest := sum_projection (restVec_orthonormal hN3 hM3 h2)
  have hQ₁ : (rowsProj N M).IsHermitian ∧ rowsProj N M * rowsProj N M = rowsProj N M := push_projection emb1_injective (unit_projection (rowsVec_norm (M := M) hr1))
  have hQ₂ : (restProj N M).IsHermitian ∧ restProj N M * restProj N M = restProj N M := push_projection emb3_injective ⟨hrest.1, hrest.2.1⟩
  have horth : ∀ p q, star (phi N M p) ⬝ᵥ phi N M q = if p = q then 1 else 0 := by
    intro p q
    simp only [dotProduct]
    rw [← Equiv.sum_comp splitReg.symm, Fintype.sum_prod_type]
    have e : ∀ T w, phi N M p (splitReg.symm (T, w)) = rowsVec N M T * restVec p w ∧
        phi N M q (splitReg.symm (T, w)) = rowsVec N M T * restVec q w := by
      intro T w
      have h1 := splitReg.apply_symm_apply (T, w)
      have h3 : (splitReg.symm (T, w)) ∘ emb1 = T := (Prod.ext_iff.mp h1).1
      have h4 : (splitReg.symm (T, w)) ∘ emb3 = w := (Prod.ext_iff.mp h1).2
      rw [phi_eq, phi_eq, h3, h4]
      exact ⟨rfl, rfl⟩
    simp only [Pi.star_apply, e, star_mul']
    have e2 : ∀ T w, star (rowsVec N M T) * star (restVec p w) * (rowsVec N M T * restVec q w) =
        (star (rowsVec N M T) * rowsVec N M T) * (star (restVec (N := N) (M := M) p w) * restVec q w) :=
      fun T w => by ring
    simp only [e2, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have h5 := rowsVec_norm (M := M) hr1
    have h6 := restVec_orthonormal hN3 hM3 h2 p q
    simp only [dotProduct, Pi.star_apply] at h5 h6
    rw [h5, h6, one_mul]
  have hkill : ∀ k x p, refTerm h k x *ᵥ phi N M p = 0 := by
    intro k x p
    fin_cases k
    · change rowTerm h x *ᵥ phi N M p = 0
      rw [show x = (x.1, x.2) from rfl, rowTerm_eq h hwN, push_mulVec_eq_zero (embRow_injective _)]
      intro s
      have h3 : (fun r => phi N M p (glue (embRow x.2) s r)) = fun r =>
          (phiRest x.2 p s) * rowVec N 70 r := by
        funext r
        exact phi_glue_row x.2 p s r
      rw [h3]
      have h4 : (fun r => phiRest x.2 p s * rowVec N 70 r) = phiRest x.2 p s • rowVec N 70 := rfl
      rw [h4, Matrix.mulVec_smul, hr2, smul_zero]
    · refine diagPen_mulVec_eq_zero.mpr fun s hs => ?_
      by_contra hc
      have h3 : edgeBits s ∈ sector N M p := by
        by_contra hc'
        exact hc (by rw [phi, fineVec, ite_eq_right hc', mul_zero, zero_mul])
      have h4 := (mem_sector_iff.mp h3).1 x
      rw [hs] at h4
      exact absurd h4 (by decide)
    · change faceTerm x *ᵥ phi N M p = 0
      funext s
      rw [faceTerm_eq, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        Pi.sub_apply, addOp_mulVec, phi_add_face hN3 hM3, sub_self, smul_zero]
      rfl
    · refine diagPen_mulVec_eq_zero.mpr fun s hs => ?_
      rw [phi, ite_eq_right, mul_zero]
      intro hc
      rw [hc x] at hs
      exact absurd hs (by decide)
  refine ⟨horth, hkill, ?_⟩
  -- the three estimates
  have hrows : (∑ x : Torus N M, rowTerm h x - ((49 / 50 : ℝ) : ℂ) • (1 - rowsProj N M)).PosSemidef := by
    have h3 : ∀ y : ZMod M, (∑ x : ZMod N, rowTerm h ((x, y) : Torus N M) -
        ((49 / 50 : ℝ) : ℂ) • (1 - rowProj N y)).PosSemidef := by
      intro y
      have h4 := push_posSemidef (embRow_injective (N := N) y) hr3
      rw [push_sub, push_sum, push_smul, push_sub, push_one (embRow_injective y)] at h4
      simp only [rowTerm_eq h hwN]
      exact h4
    have hq : ∀ y : ZMod M, (rowProj N y).IsHermitian ∧ rowProj N y * rowProj N y = rowProj N y :=
      fun y => push_projection (embRow_injective y) (unit_projection hr1)
    have h5 := commuting_gap (g := fun y : ZMod M => 1 - rowProj N y)
      (fun y => (one_sub_projection (hq y).1 (hq y).2).1)
      (fun y => (one_sub_projection (hq y).1 (hq y).2).2) (fun y y' => by
        have h6 : rowProj N y * rowProj N y' = rowProj N y' * rowProj N y := by
          by_cases hy : y = y'
          · rw [hy]
          · exact push_commute (embRow_injective _) (embRow_injective _) (embRow_disjoint hy) _ _
        simp only [sub_mul, mul_sub, one_mul, mul_one, h6]
        abel) hQ₁.1 hQ₁.2 (fun v hv => rowsProj_fix hr1 fun y => by
          have := hv y
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
          exact this.symm)
    have h7 := Matrix.posSemidef_sum Finset.univ fun y (_ : y ∈ Finset.univ) => h3 y
    have h8 := h7.add (h5.smul (show (0 : ℂ) ≤ ((49 / 50 : ℝ) : ℂ) by
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 49 / 50)))
    have h9 : ∑ x : Torus N M, rowTerm h x = ∑ y : ZMod M, ∑ x : ZMod N, rowTerm h ((x, y) : Torus N M) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [h9]
    convert h8 using 1
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
    module
  have hothers : (∑ i, restTerm i - (1 - restProj N M)).PosSemidef :=
    commuting_gap (fun i => (restTerm_projection i).1) (fun i => (restTerm_projection i).2)
      (restTerm_comm hN3 hM3) hQ₂.1 hQ₂.2 fun v hv => restProj_fix hN3 hM3 h2 hv
  obtain ⟨hS₁, hS₁'⟩ := one_sub_projection hQ₁.1 hQ₁.2
  obtain ⟨hS₂, hS₂'⟩ := one_sub_projection hQ₂.1 hQ₂.2
  have hcross : ((1 - rowsProj N M) * (1 - restProj N M)).PosSemidef := by
    have hc : (1 - rowsProj N M) * (1 - restProj N M) = (1 - restProj N M) * (1 - rowsProj N M) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, proj_comm (N := N) (M := M)]
      abel
    refine projection_posSemidef ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hS₁.eq, hS₂.eq, hc]
    · calc (1 - rowsProj N M) * (1 - restProj N M) * ((1 - rowsProj N M) * (1 - restProj N M))
          = (1 - rowsProj N M) * ((1 - restProj N M) * (1 - rowsProj N M)) * (1 - restProj N M) := by
            simp only [mul_assoc]
        _ = ((1 - rowsProj N M) * (1 - rowsProj N M)) * ((1 - restProj N M) * (1 - restProj N M)) := by
            rw [← hc]; simp only [mul_assoc]
        _ = _ := by rw [hS₁', hS₂']
  have hpos2 := projection_posSemidef hS₂ hS₂'
  have hsum : ∑ k, ∑ x : Torus N M, refTerm h k x = ∑ x : Torus N M, rowTerm h x + ∑ i, restTerm i := by
    rw [Fin.sum_univ_four, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [refTerm, restTerm, Sum.elim_inl, Sum.elim_inr]
    abel
  rw [hsum, ← proj_mul]
  have hfinal := ((hrows.add hothers).add (hpos2.smul (show (0 : ℂ) ≤ ((1 / 50 : ℝ) : ℂ) by
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 50)))).add (hcross.smul
      (show (0 : ℂ) ≤ ((49 / 50 : ℝ) : ℂ) by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 49 / 50)))
  convert hfinal using 1
  have hc1 : ((1 / 50 : ℝ) : ℂ) = 1 - ((49 / 50 : ℝ) : ℂ) := by push_cast; norm_num
  rw [hc1, sub_smul, one_smul]
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  module

end SpinLiquid
