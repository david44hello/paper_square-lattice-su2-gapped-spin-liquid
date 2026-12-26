-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.PathRows

/-! # From the odd to the ordinary vertex rule -/

@[expose] public section
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator ContDiff
namespace SpinLiquid

/-! ### Products of one-site operators that may differ from site to site -/

section product
variable {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- The product operator `⨂ u w`. -/
def flipProd (u : W → Matrix (Fin 2) (Fin 2) ℂ) : Op W := fun s t => ∏ w, u w (s w) (t w)

theorem flipProd_mul (u v : W → Matrix (Fin 2) (Fin 2) ℂ) :
    flipProd (fun w => u w * v w) = flipProd u * flipProd v := by
  ext s t
  simp only [flipProd, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib

theorem flipProd_one : flipProd (fun _ : W => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext s t
  rw [flipProd, Matrix.one_apply]
  split_ifs with h
  · subst h; simp
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (Matrix.one_apply_ne hx)

theorem flipProd_conjTranspose (u : W → Matrix (Fin 2) (Fin 2) ℂ) :
    flipProd (fun w => (u w)ᴴ) = (flipProd u)ᴴ := by
  ext s t
  simp only [flipProd, Matrix.conjTranspose_apply, star_prod]

theorem flipProd_unitary {u : W → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ w, (u w)ᴴ * u w = 1 ∧ u w * (u w)ᴴ = 1) :
    (flipProd u)ᴴ * flipProd u = 1 ∧ flipProd u * (flipProd u)ᴴ = 1 := by
  rw [← flipProd_conjTranspose, ← flipProd_mul, ← flipProd_mul]
  simp only [(hu _).1, (hu _).2, flipProd_one, and_self]

theorem flipProd_mul_push_apply {f : X → W} (hf : Function.Injective f) (A : Op X)
    (u : W → Matrix (Fin 2) (Fin 2) ℂ) (s t : Cfg W) : (flipProd u * push f A : Op W) s t =
      (∏ w ∈ (Finset.univ.image f)ᶜ, u w (s w) (t w)) *
        (flipProd (fun x => u (f x)) * A : Op X) (s ∘ f) (t ∘ f) := by
  rw [Matrix.mul_apply, sum_glue hf t _ fun r hr => ?_, Matrix.mul_apply, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [push_of_agree A fun w hw => glue_of_notMem t v hw, glue_comp hf, ← mul_assoc]
    congr 1
    simp only [flipProd]
    rw [prod_range_mul hf, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun w hw => by rw [glue_of_notMem _ _ (notMem_range_of_compl hw)]
    · exact Finset.prod_congr rfl fun x _ => by rw [glue_apply hf]; rfl
  · obtain ⟨w, hw, hn⟩ := hr
    rw [push_of_not_agree A ⟨w, hw, hn.symm⟩, mul_zero]

theorem push_mul_flipProd_apply {f : X → W} (hf : Function.Injective f) (A : Op X)
    (u : W → Matrix (Fin 2) (Fin 2) ℂ) (s t : Cfg W) : (push f A * flipProd u : Op W) s t =
      (∏ w ∈ (Finset.univ.image f)ᶜ, u w (s w) (t w)) *
        (A * flipProd (fun x => u (f x)) : Op X) (s ∘ f) (t ∘ f) := by
  rw [Matrix.mul_apply, sum_glue hf s _ fun r hr => ?_, Matrix.mul_apply, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [push_glue_right hf, mul_left_comm]
    congr 1
    simp only [flipProd]
    rw [prod_range_mul hf, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun w hw => by rw [glue_of_notMem _ _ (notMem_range_of_compl hw)]
    · exact Finset.prod_congr rfl fun x _ => by rw [glue_apply hf]; rfl
  · rw [push_of_not_agree A hr, zero_mul]

/-- Conjugation of a local operator by a product of one-site unitaries is local. -/
theorem flipProd_conj_push {f : X → W} (hf : Function.Injective f) (A : Op X)
    {u : W → Matrix (Fin 2) (Fin 2) ℂ} (hu : ∀ w, (u w)ᴴ * u w = 1 ∧ u w * (u w)ᴴ = 1) :
    (flipProd u)ᴴ * push f A * flipProd u =
      push f ((flipProd fun x => u (f x))ᴴ * A * flipProd fun x => u (f x)) := by
  have h : push f A * flipProd u =
      flipProd u * push f ((flipProd fun x => u (f x))ᴴ * A * flipProd fun x => u (f x)) := by
    ext s t
    rw [flipProd_mul_push_apply hf, push_mul_flipProd_apply hf, ← mul_assoc (flipProd _),
      ← mul_assoc (flipProd _), (flipProd_unitary fun x => hu (f x)).2, one_mul]
  rw [mul_assoc, h, ← mul_assoc, (flipProd_unitary hu).1, one_mul]

end product

/-! ### Smooth matrices, and unitary conjugation of the gap estimate -/

/-- A matrix with smooth entries is smooth. -/
theorem flip_contDiff {X : Type*} [Fintype X] [DecidableEq X] {f : ℝ → Op X}
    (h : ∀ s t, ContDiff ℝ ∞ fun τ => f τ s t) : ContDiff ℝ ∞ f := by
  have h1 : f = fun τ => ∑ s, ∑ t, (LinearMap.toContinuousLinearMap
      ((LinearMap.toSpanSingleton ℂ (Op X) (Matrix.single s t 1)).restrictScalars ℝ)) (f τ s t) := by
    funext τ
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f τ)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    simp
  rw [h1]
  exact ContDiff.sum fun s _ => ContDiff.sum fun t _ => (ContinuousLinearMap.contDiff _).comp (h s t)

theorem flip_fourGap_conj {W : Type*} [Fintype W] [DecidableEq W] {g : ℝ} {H P U : Op W}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (h : FourGap g H P) : FourGap g (Uᴴ * H * U) (Uᴴ * P * U) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc : ∀ A B : Op W, Uᴴ * A * U * (Uᴴ * B * U) = Uᴴ * (A * B) * U := fun A B => by
    calc Uᴴ * A * U * (Uᴴ * B * U) = Uᴴ * A * (U * Uᴴ) * B * U := by simp only [mul_assoc]
      _ = _ := by rw [hU.2, mul_one]; simp only [mul_assoc]
  refine ⟨?_, by rw [hc, h2], ?_, by rw [hc, h4, mul_zero, zero_mul], ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h1.eq, mul_assoc]
  · have h6 : (Uᴴ * P * U).rank = P.rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hU.1),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hU.2)]
    exact (Matrix.finrank_range_mulVecLin _).trans
      (h6.trans ((Matrix.finrank_range_mulVecLin P).symm.trans h3))
  · have h7 := h5.conjTranspose_mul_mul_same U
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, hU.1] at h7
    exact h7

theorem flip_goodLabel_mono {K b₀ n₀ n₁ : ℕ} (h : n₀ ≤ n₁) {N M : ℕ} {l : Torus N M → Label K}
    (hl : GoodLabel K b₀ n₁ l) : GoodLabel K b₀ n₀ l :=
  ⟨h.trans hl.large_fst, h.trans hl.large_snd, hl.even_area, hl.coloring, hl.blocks, hl.legal⟩

/-- Only the values on large tori with admissible labels matter. -/
theorem flip_congr {K b₀ n₁ : ℕ} {H₀ H₁ H₀' H₁' : Family K} (h : Connected b₀ H₀ H₁)
    (he : ∀ (N M : ℕ) [NeZero N] [NeZero M] (l : Torus N M → Label K), GoodLabel K b₀ n₁ l →
      H₀ N M l = H₀' N M l ∧ H₁ N M l = H₁' N M l) : Connected b₀ H₀' H₁' := by
  obtain ⟨R, k, n, C, g, n₀, rule, hn, hg, hr⟩ := h
  refine ⟨R, k, n, C, g, n₀ + n₁, rule, hn, hg, fun N M _ _ l hl => ?_⟩
  obtain ⟨h1, h2⟩ := he N M l (flip_goodLabel_mono (by omega) hl)
  rw [← h1, ← h2]
  exact hr N M l (flip_goodLabel_mono (by omega) hl)

/-! ### One-site penalties -/

theorem penalty_push {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    (f : X → W) (x : X) : push f (onePenalty x) = onePenalty (f x) := by
  funext s t
  by_cases h : ∀ w, w ∉ Set.range f → s w = t w
  · rw [push_of_agree _ h]
    by_cases hst : s = t
    · subst hst; simp [onePenalty]
    · have h1 : s ∘ f ≠ t ∘ f := fun hc => hst (funext fun w => by
        by_cases hw : w ∈ Set.range f
        · obtain ⟨y, rfl⟩ := hw; exact congrFun hc y
        · exact h w hw)
      rw [onePenalty, onePenalty, Matrix.diagonal_apply_ne _ h1, Matrix.diagonal_apply_ne _ hst]
  · push Not at h
    obtain ⟨w, hw, hne⟩ := h
    rw [push_of_not_agree _ ⟨w, hw, hne⟩, onePenalty, Matrix.diagonal_apply_ne]
    rintro rfl; exact hne rfl

theorem penalty_projection {W : Type*} [Fintype W] [DecidableEq W] (w : W) :
    (onePenalty w : Op W).IsHermitian ∧ (onePenalty w : Op W) * onePenalty w = onePenalty w := by
  constructor
  · rw [onePenalty, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; funext s; by_cases h : s w = 1 <;> simp [h]
  · rw [onePenalty, Matrix.diagonal_mul_diagonal]
    congr 1; funext s; by_cases h : s w = 1 <;> simp [h]

theorem penalty_comm {W : Type*} [Fintype W] [DecidableEq W] (w w' : W) :
    (onePenalty w : Op W) * onePenalty w' = onePenalty w' * onePenalty w := by
  rw [onePenalty, onePenalty, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext s; exact mul_comm _ _

theorem penalty_mulVec {W : Type*} [Fintype W] [DecidableEq W] (w : W) (v : Vec W) :
    onePenalty w *ᵥ v = 0 ↔ ∀ s, s w = 1 → v s = 0 := by
  constructor
  · intro h s hs
    have h1 := congrFun h s
    rwa [onePenalty, Matrix.mulVec_diagonal, ite_eq_left hs, one_mul] at h1
  · intro h
    funext s
    rw [onePenalty, Matrix.mulVec_diagonal]
    by_cases hs : s w = 1
    · rw [h s hs, mul_zero]; rfl
    · rw [ite_eq_right hs, zero_mul]; rfl

/-! ### The gates -/

/-- A path of unitary matrices from the identity to the exchange of the two basis vectors. -/
noncomputable def flipRot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  if i = j then (1 + Complex.exp (t * (Real.pi * Complex.I))) / 2
  else (1 - Complex.exp (t * (Real.pi * Complex.I))) / 2

theorem flipRot_unitary (t : ℝ) : (flipRot t)ᴴ * flipRot t = 1 ∧ flipRot t * (flipRot t)ᴴ = 1 := by
  have h1 : (flipRot t)ᴴ * flipRot t = 1 := by
    have he : (starRingEnd ℂ) (Complex.exp (t * (Real.pi * Complex.I))) *
        Complex.exp (t * (Real.pi * Complex.I)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, flipRot, Complex.star_def]
    fin_cases i <;> fin_cases j <;> simp [map_ofNat] <;>
      first | linear_combination (1 / 2) * he | linear_combination (-1 / 2) * he
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

theorem flipRot_zero : flipRot 0 = 1 := by
  ext i j
  rw [flipRot, Matrix.one_apply]
  split_ifs <;> simp

theorem flipRot_one (i j : Fin 2) : flipRot 1 i j = if j = i + 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [flipRot]

theorem flipRot_smooth (i j : Fin 2) : ContDiff ℝ ∞ fun t => flipRot t i j := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * (Real.pi * Complex.I)) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  by_cases h : i = j
  · simp only [flipRot, h, ite_true]
    exact (contDiff_const.add h1).div_const 2
  · simp only [flipRot, h, ite_false]
    exact (contDiff_const.sub h1).div_const 2

/-- The matching bit of the register `i`. -/
def flipBit {K : ℕ} (a : Label K) (i : Fin 4) : Fin 2 :=
  if i = 2 then a.2.2.1 else if i = 3 then a.2.2.2 else 0

/-- The one-site gate at the time `t`. -/
noncomputable def flipGateAt {K : ℕ} (t : ℝ) (a : Label K) (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if flipBit a i = 1 then flipRot t else 1

theorem flipGateAt_unitary {K : ℕ} (t : ℝ) (a : Label K) (i : Fin 4) :
    (flipGateAt t a i)ᴴ * flipGateAt t a i = 1 ∧ flipGateAt t a i * (flipGateAt t a i)ᴴ = 1 := by
  rw [flipGateAt]
  split_ifs
  · exact flipRot_unitary t
  · simp

theorem flipGateAt_zero {K : ℕ} (a : Label K) (i : Fin 4) : flipGateAt 0 a i = 1 := by
  rw [flipGateAt, flipRot_zero, ite_self]

theorem flipGateAt_one {K : ℕ} (a : Label K) (i : Fin 4) (b c : Fin 2) :
    flipGateAt 1 a i b c = if c = b + flipBit a i then 1 else 0 := by
  rw [flipGateAt]
  by_cases h : flipBit a i = 1
  · rw [ite_eq_left h, flipRot_one, h]
  · rw [ite_eq_right h, (by revert h; generalize flipBit a i = x; decide +revert : flipBit a i = 0),
      add_zero, Matrix.one_apply]
    simp only [eq_comm]

theorem flipGateAt_smooth {K : ℕ} (a : Label K) (i : Fin 4) (b c : Fin 2) :
    ContDiff ℝ ∞ fun t => flipGateAt t a i b c := by
  by_cases h : flipBit a i = 1
  · simp only [flipGateAt, h, ite_true]
    exact flipRot_smooth b c
  · simp only [flipGateAt, h, ite_false]
    exact contDiff_const

variable {N M : ℕ} [NeZero N] [NeZero M]

/-- The configuration of all matching bits. -/
def flipCfg {K : ℕ} (l : Torus N M → Label K) : Cfg (Reg N M) := fun p => flipBit (l p.1) p.2

theorem flipProd_one_eq {K : ℕ} (l : Torus N M → Label K) :
    (flipProd fun p : Reg N M => flipGateAt 1 (l p.1) p.2) = addOp (flipCfg l) := by
  ext s t
  simp only [flipProd, flipGateAt_one]
  rw [Finset.prod_ite_zero, addOp]
  simp only [Finset.prod_const_one, Finset.mem_univ, true_imp_iff]
  refine if_congr ?_ rfl rfl
  exact funext_iff.symm

theorem flip_diagonal (L : Cfg (Reg N M)) (d : Cfg (Reg N M) → ℂ) :
    addOp L * Matrix.diagonal d * addOp L = Matrix.diagonal fun s => d (s + L) := by
  refine ext_mulVec fun v => funext fun s => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, addOp_mulVec, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, addOp_mulVec, add_assoc, cfg_add_self, add_zero]

omit [NeZero N] [NeZero M] in
theorem flip_edgeBits {K : ℕ} (l : Torus N M → Label K) : edgeBits (flipCfg l) = matching l := by
  funext e
  rcases e with ⟨x, i⟩
  fin_cases i <;> simp [edgeBits, flipCfg, flipBit, matching]

omit [NeZero N] [NeZero M] in
theorem flip_star (hN : 3 ≤ N) (hM : 3 ≤ M) (x : Torus N M) (s : Cfg (Reg N M)) :
    ∑ p ∈ star4 x, s p = inc (edgeBits s) x := by
  have : Fact (1 < N) := ⟨by omega⟩
  have : Fact (1 < M) := ⟨by omega⟩
  have h1 : x ≠ toTorus x (-1, 0) := fun h => by
    have := (Prod.ext_iff.mp h).1
    simp [toTorus] at this
  have h2 : x ≠ toTorus x (0, -1) := fun h => by
    have := (Prod.ext_iff.mp h).2
    simp [toTorus] at this
  have h3 : left x 1 = toTorus x (-1, 0) := by simp [left, toTorus, sub_eq_add_neg]
  have h4 : down x = toTorus x (0, -1) := by simp [down, toTorus, sub_eq_add_neg]
  rw [star4, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, inc, h3, h4]
  · simp only [edgeBits, ite_true, one_ne_zero, ite_false]
    abel
  · simp [h2]
  · simp
  · simp [h1]

theorem flip_plaquette (x : Torus N M) : (faceTerm x : Op (Reg N M)) = plaquetteTerm x := by
  have h1 : ∀ p : Reg N M, (∃ e ∈ faceEdges x, edgeReg e = p) ↔ p ∈ face4 x := by
    intro p
    have h3 : right x 1 = toTorus x (1, 0) := by simp [right, toTorus]
    have h4 : up x = toTorus x (0, 1) := by simp [up, toTorus]
    simp only [faceEdges, face4, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, edgeReg, h3, h4, ite_true, one_ne_zero, ite_false]
    exact or_congr eq_comm (or_congr eq_comm (or_congr eq_comm eq_comm))
  funext s t
  simp only [faceTerm, plaquetteTerm, h1]

/-- The conjugated term at a site. -/
theorem flip_term {K : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) {l : Torus N M → Label K} (hl : Legal (matching l))
    (x : Torus N M) :
    addOp (flipCfg l) * (onePenalty ((x, 1) : Reg N M) + vertexTerm x + faceTerm x + resetTerm x) *
      addOp (flipCfg l) = starTerm x + plaquetteTerm x + onePenalty (x, 0) + onePenalty (x, 1) := by
  have h1 : addOp (flipCfg l) * onePenalty ((x, 1) : Reg N M) * addOp (flipCfg l) =
      onePenalty ((x, 1) : Reg N M) := by
    rw [onePenalty, flip_diagonal]
    congr 1; funext s
    have h : (s + flipCfg l) (x, 1) = s (x, 1) := by simp [flipCfg, flipBit]
    simp only [h]
  have h2 : addOp (flipCfg l) * resetTerm x * addOp (flipCfg l) = onePenalty ((x, 0) : Reg N M) := by
    rw [resetTerm, flip_diagonal, onePenalty]
    congr 1; funext s
    have h : (s + flipCfg l) (x, 0) = s (x, 0) := by simp [flipCfg, flipBit]
    simp only [h]
  have h3 : addOp (flipCfg l) * vertexTerm x * addOp (flipCfg l) = starTerm x := by
    rw [vertexTerm, flip_diagonal, starTerm]
    congr 1; funext s
    have h : inc (edgeBits (s + flipCfg l)) x = 0 ↔ ∑ p ∈ star4 x, s p = 1 := by
      rw [flip_star hN hM, edgeBits_add, inc_add, flip_edgeBits, hl x]
      generalize inc (edgeBits s) x = a
      revert a; decide
    simp only [h]
  have h4 : addOp (flipCfg l) * faceTerm x * addOp (flipCfg l) = faceTerm x := by
    rw [comm_faceTerm (x := x) (by rw [addOp_mul, addOp_mul, add_comm]), mul_assoc, addOp_mul,
      cfg_add_self, addOp_zero, mul_one]
  rw [mul_add, mul_add, mul_add, add_mul, add_mul, add_mul, h1, h2, h3, h4, flip_plaquette]
  abel

/-! ### The path -/

/-- The all-zero word is the only zero vector of the penalties on a ring. -/
theorem flip_ring_gap (n : ℕ) [NeZero n] :
    ((∑ x : ZMod n, onePenalty x) - ((1 : ℝ) : ℂ) • (1 - Matrix.vecMulVec (Pi.single 0 1 : Vec (ZMod n))
      (star (Pi.single 0 1 : Vec (ZMod n))))).PosSemidef := by
  have hr : star (Pi.single 0 1 : Vec (ZMod n)) ⬝ᵥ (Pi.single 0 1 : Vec (ZMod n)) = 1 := by simp
  obtain ⟨h1, h2⟩ := unit_projection hr
  rw [Complex.ofReal_one, one_smul]
  refine commuting_gap (fun x => (penalty_projection x).1) (fun x => (penalty_projection x).2)
    penalty_comm h1 h2 fun v hv => ?_
  have h3 : ∀ s, s ≠ 0 → v s = 0 := fun s hs => by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hs
    exact (penalty_mulVec x v).mp (hv x) s (Fin.eq_one_of_ne_zero _ hx)
  funext s
  rw [Matrix.vecMulVec_mulVec]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [h3 s hs]; simp [hs]

theorem flip_plain_fourGap {K : ℕ} (hN : 1000 ≤ N) (hM : 1000 ≤ M) (h2 : Even (N * M))
    (l : Torus N M → Label K) : ∃ P, FourGap 1 (plainHam K N M l) P := by
  have hr : star (Pi.single 0 1 : Vec (ZMod N)) ⬝ᵥ (Pi.single 0 1 : Vec (ZMod N)) = 1 := by simp
  obtain ⟨P, hP⟩ := fourGap_rows hN hM h2 one_pos le_rfl hr (by
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun x _ => (penalty_mulVec x _).mpr fun s hs => ?_
    refine Pi.single_eq_of_ne ?_ _
    rintro rfl
    exact absurd hs (by simp)) (flip_ring_gap N)
  refine ⟨P, ?_⟩
  convert hP using 1
  rw [plainHam, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [push_sum, penalty_push, restTerm, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type (f := fun x : Torus N M => onePenalty ((x, 1) : Reg N M)),
    Finset.sum_comm (f := fun (x : ZMod N) (y : ZMod M) => onePenalty (((x, y), 1) : Reg N M))]
  simp only [embRow, add_assoc]

/-- Rotating the bits of a legal chain turns the odd vertex rule into the ordinary one. -/
theorem connected_flip (K b₀ : ℕ) :
    Connected b₀ (plainHam K) fun N M _ _ _ => toricCode N M := by
  obtain ⟨hh, hh2, -⟩ := rowPen_spec 0
  obtain ⟨ρ, g, hg, n₁, href⟩ := refTerm_eq_push (rowPen 0) hh hh2
  let o : Box ρ := ⟨0, by rw [circuit_mem_box]; simp⟩
  let B : Op (Box ρ × Fin 4) := onePenalty (o, 1) + g 1 + g 2 + g 3
  have hB : B.IsHermitian :=
    (((penalty_projection _).1.add (hg 1).1).add (hg 2).1).add (hg 3).1
  let V : ℝ → (Box ρ → Label K) → Op (Box ρ × Fin 4) := fun t q =>
    flipProd fun p => flipGateAt t (q p.1) p.2
  let G : ℝ → ∀ (N M : ℕ) [NeZero N] [NeZero M], (Torus N M → Label K) → Op (Reg N M) :=
    fun t N M _ _ l => flipProd fun p : Reg N M => flipGateAt t (l p.1) p.2
  let F : ℝ → Family K := fun t N M _ _ l => (G t N M l)ᴴ * plainHam K N M l * G t N M l
  have hV : ∀ q s s', ContDiff ℝ ∞ fun t => V t q s s' := fun q s s' =>
    contDiff_prod fun p _ => flipGateAt_smooth _ _ _ _
  have hmain : Connected b₀ (F 0) (F 1) := by
    refine connected_of_smooth (R := ρ) (n₀ := 1000 + n₁ + 2 * ρ + 1)
      (rule := fun q t => (V t q)ᴴ * B * V t q) (fun q t => ?_) (fun q => ?_) one_pos ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hB.eq, mul_assoc]
    · refine flip_contDiff fun s s' => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
      refine ContDiff.sum fun a _ => ContDiff.mul (ContDiff.sum fun b _ => ContDiff.mul ?_ contDiff_const)
        (hV q a s')
      exact Complex.conjCLE.contDiff.comp (hV q b s)
    · intro N M _ _ l hl t _
      have h1 := hl.large_fst
      have h2 := hl.large_snd
      have hspot : ∀ x : Torus N M, Function.Injective (spot ρ x) := by
        intro x a b h
        have h3 := toTorus_injOn ρ (by omega) (by omega) x (Prod.ext_iff.mp h).1
        exact Prod.ext h3 (Prod.ext_iff.mp h).2
      constructor
      · have h3 : plainHam K N M l = ∑ x, push (spot ρ x) B := by
          rw [plainHam]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [B, push_add]
          have h4 := href N M (by omega) (by omega)
          rw [penalty_push]
          congr 1
          · congr 1
            · congr 1
              · congr 1
                simp [spot, o, toTorus]
              · exact h4 1 x
            · exact h4 2 x
          · exact h4 3 x
        change (G t N M l)ᴴ * plainHam K N M l * G t N M l = _
        rw [h3, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ =>
          flipProd_conj_push (hspot x) B fun p => flipGateAt_unitary t _ _
      · obtain ⟨P, hP⟩ := flip_plain_fourGap (K := K) (N := N) (M := M) (by omega) (by omega) hl.even_area l
        exact ⟨_, flip_fourGap_conj (flipProd_unitary fun p => flipGateAt_unitary t _ _) hP⟩
  refine flip_congr (n₁ := 3) hmain fun N M _ _ l hl => ⟨?_, ?_⟩
  · have h : G 0 N M l = 1 := by simp only [G, flipGateAt_zero, flipProd_one]
    change (G 0 N M l)ᴴ * plainHam K N M l * G 0 N M l = _
    rw [h, Matrix.conjTranspose_one, one_mul, mul_one]
  · have h : G 1 N M l = addOp (flipCfg l) := flipProd_one_eq l
    change (G 1 N M l)ᴴ * plainHam K N M l * G 1 N M l = _
    rw [h, (addOp_isHermitian _).eq, plainHam, Finset.mul_sum, Finset.sum_mul, toricCode]
    exact Finset.sum_congr rfl fun x _ => flip_term hl.large_fst hl.large_snd hl.legal x

end SpinLiquid
