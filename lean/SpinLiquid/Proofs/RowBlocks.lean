-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.RowClass
public import SpinLiquid.Proofs.BondModel

/-! # The ring cut into blocks, and penalties on pairs of neighboring blocks -/

@[expose] public section
open scoped Matrix ComplexOrder
set_option linter.unusedSectionVars false
namespace SpinLiquid

/-- The weight of a block word: legal words, normalized so that long classes have weight one. -/
noncomputable def blockWt {m : ℕ} (v : Cfg (Fin m)) : ℝ := open Classical in
  if WinLegal v then Real.sqrt 141 * winWeight v else 0

/-- The numbers of leading and trailing zeros as labels `0, …, 70`. -/
noncomputable def leadLab {m : ℕ} (v : Cfg (Fin m)) : Fin 71 := Fin.ofNat 71 (lead v)
/-- See `leadLab`. -/
noncomputable def trailLab {m : ℕ} (v : Cfg (Fin m)) : Fin 71 := Fin.ofNat 71 (trail v)

/-- Amplitudes on the bonds between blocks: nonnegative and normalized. -/
structure IsBondAmp (A : Fin 71 → Fin 71 → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ A a b
  norm : ∑ a, ∑ b, A a b ^ 2 = 1

/-- The amplitude of the row state: `b` trailing zeros and `a` leading zeros give a gap of 69 or
70 zeros. -/
noncomputable def rowAmp (b a : Fin 71) : ℝ :=
  if (b : ℕ) + a = 69 ∨ (b : ℕ) + a = 70 then (Real.sqrt 141)⁻¹ else 0

theorem blockRow_card : ((Finset.range 71 ×ˢ Finset.range 71).filter fun p : ℕ × ℕ =>
    p.1 + p.2 = 69 ∨ p.1 + p.2 = 70).card = 141 := by decide +kernel

theorem blockRow_sqrt_pos : 0 < Real.sqrt 141 := Real.sqrt_pos.2 (by norm_num)

theorem rowAmp_isBondAmp : IsBondAmp rowAmp := by
  refine ⟨fun a b => ?_, ?_⟩
  · unfold rowAmp; split_ifs <;> positivity
  · have h1 : ∀ a b : Fin 71, rowAmp a b ^ 2 =
        (fun i j : ℕ => if i + j = 69 ∨ i + j = 70 then (141 : ℝ)⁻¹ else 0) a b := by
      intro a b
      unfold rowAmp
      beta_reduce
      split_ifs
      · rw [inv_pow, Real.sq_sqrt (by norm_num)]
      · norm_num
    simp only [h1]
    have h2 : ∀ F : ℕ → ℕ → ℝ, ∑ a : Fin 71, ∑ b : Fin 71, F a b =
        ∑ p ∈ Finset.range 71 ×ˢ Finset.range 71, F p.1 p.2 := by
      intro F
      rw [Finset.sum_product, Finset.sum_range]
      exact Finset.sum_congr rfl fun a _ => (Finset.sum_range fun b => F a b).symm
    rw [h2 fun i j => if i + j = 69 ∨ i + j = 70 then (141 : ℝ)⁻¹ else 0, ← Finset.sum_filter,
      Finset.sum_const, blockRow_card]
    norm_num

/-- The joined vector of two blocks with outer labels `a`, `b`. -/
noncomputable def joinVec (m m' : ℕ) (A : Fin 71 → Fin 71 → ℝ) (a b : Fin 71) (v : Cfg (Fin (m + m'))) : ℝ :=
  let x : Cfg (Fin m) := fun i => v (Fin.castAdd m' i)
  let y : Cfg (Fin m') := fun i => v (Fin.natAdd m i)
  if leadLab x = a ∧ trailLab y = b then blockWt x * blockWt y * A (trailLab x) (leadLab y) else 0

/-- The projection off the joined vectors. Joined vectors with different labels have disjoint
supports, so the formula is explicit. -/
noncomputable def pairPen (m m' : ℕ) (A : Fin 71 → Fin 71 → ℝ) : Op (Fin (m + m')) := fun v v' =>
  (((if v = v' then 1 else 0) - ∑ a, ∑ b, joinVec m m' A a b v * joinVec m m' A a b v' /
    ∑ u, joinVec m m' A a b u ^ 2 : ℝ) : ℂ)

/-- Length of the block `i` of a ring of `n` sites: all blocks have `b` sites, the last one also
gets the remainder. -/
def blockLen (b n i : ℕ) : ℕ := if i + 1 = n / b then b + n % b else b

/-! ### Weights and labels of the blocks -/

theorem blockWt_legal {m : ℕ} {v : Cfg (Fin m)} (h : WinLegal v) :
    blockWt v = Real.sqrt 141 * winWeight v := by
  unfold blockWt; rw [ite_eq_left h]

theorem blockWt_illegal {m : ℕ} {v : Cfg (Fin m)} (h : ¬ WinLegal v) : blockWt v = 0 := by
  unfold blockWt; rw [ite_eq_right h]

theorem blockWt_nonneg {m : ℕ} (v : Cfg (Fin m)) : 0 ≤ blockWt v := by
  by_cases h : WinLegal v
  · rw [blockWt_legal h]; exact mul_nonneg (Real.sqrt_nonneg _) (rowc_weight_pos v).le
  · rw [blockWt_illegal h]

theorem blockLab_val {m : ℕ} (hm : 71 ≤ m) {v : Cfg (Fin m)} (h : WinLegal v) :
    ((leadLab v : Fin 71) : ℕ) = lead v ∧ ((trailLab v : Fin 71) : ℕ) = trail v := by
  have h1 := lead_le hm h
  have h2 := trail_le hm h
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

/-- The total weight of a class of block words. -/
theorem blockClass_sum {m : ℕ} (hm : 142 ≤ m) (a b : Fin 71) :
    ∑ v : Cfg (Fin m), (if leadLab v = a ∧ trailLab v = b then blockWt v ^ 2 else 0) =
      141 * (renew 70 (m - 1 - a - b) / 2) := by
  classical
  rw [← class_sum hm (by omega : (a : ℕ) ≤ 70) (by omega : (b : ℕ) ≤ 70), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : WinLegal v
  · obtain ⟨h1, h2⟩ := blockLab_val (by omega) h
    have h3 : (leadLab v = a ∧ trailLab v = b) ↔ (WinLegal v ∧ lead v = a ∧ trail v = b) := by
      rw [Fin.ext_iff, Fin.ext_iff, h1, h2]; tauto
    by_cases h4 : leadLab v = a ∧ trailLab v = b
    · rw [ite_eq_left h4, ite_eq_left (h3.1 h4), blockWt_legal h, mul_pow,
        Real.sq_sqrt (by norm_num)]
    · rw [ite_eq_right h4, ite_eq_right (fun hc => h4 (h3.2 hc)), mul_zero]
  · rw [ite_eq_right (fun hc : WinLegal v ∧ _ => h hc.1), blockWt_illegal h]
    simp

/-- For long blocks the classes have nearly weight one. -/
theorem exists_blockLen : ∃ b₀ : ℕ, 5000 ≤ b₀ ∧ ∀ m, b₀ ≤ m → ∀ a b : Fin 71,
    |∑ v : Cfg (Fin m), (if leadLab v = a ∧ trailLab v = b then blockWt v ^ 2 else 0) - 1| ≤ 1 / 1000 := by
  have h1 := renew_tendsto (L := 70) (by norm_num)
  rw [Metric.tendsto_atTop] at h1
  obtain ⟨K, hK⟩ := h1 (1 / 100000) (by norm_num)
  refine ⟨5000 + K, by omega, fun m hm a b => ?_⟩
  rw [blockClass_sum (by omega)]
  have h2 := hK (m - 1 - a - b) (by omega)
  rw [Real.dist_eq, abs_lt] at h2
  rw [abs_le]
  norm_num at h2 ⊢
  constructor <;> linarith [h2.1, h2.2]

/-- `b₀` is large enough for the estimates on the classes. -/
def GoodBlock (b₀ : ℕ) : Prop := 5000 ≤ b₀ ∧ ∀ m, b₀ ≤ m → ∀ a b : Fin 71,
    |∑ v : Cfg (Fin m), (if leadLab v = a ∧ trailLab v = b then blockWt v ^ 2 else 0) - 1| ≤ 1 / 1000

/-! ### The pair penalty as a projection -/

theorem GoodBlock.long {b₀ m : ℕ} (hb : GoodBlock b₀) (hm : b₀ ≤ m) : 5000 ≤ m := hb.1.trans hm

/-- Each class of block words contains a word of positive weight. -/
theorem GoodBlock.exists_word {b₀ m : ℕ} (hb : GoodBlock b₀) (hm : b₀ ≤ m) (a b : Fin 71) :
    ∃ v : Cfg (Fin m), leadLab v = a ∧ trailLab v = b ∧ blockWt v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := hb.2 m hm a b
  have h2 : ∑ v : Cfg (Fin m), (if leadLab v = a ∧ trailLab v = b then blockWt v ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with h
    · rw [hcon v h.1 h.2]; simp
    · rfl
  rw [h2] at h1
  norm_num at h1

/-- The first part of a word on two blocks. -/
def pairFst {m m' : ℕ} (v : Cfg (Fin (m + m'))) : Cfg (Fin m) := fun i => v (Fin.castAdd m' i)
/-- The second part of a word on two blocks. -/
def pairSnd {m m' : ℕ} (v : Cfg (Fin (m + m'))) : Cfg (Fin m') := fun i => v (Fin.natAdd m i)

theorem pairFst_append {m m' : ℕ} (x : Cfg (Fin m)) (y : Cfg (Fin m')) :
    pairFst (Fin.append x y) = x := funext fun i => Fin.append_left x y i
theorem pairSnd_append {m m' : ℕ} (x : Cfg (Fin m)) (y : Cfg (Fin m')) :
    pairSnd (Fin.append x y) = y := funext fun i => Fin.append_right x y i
theorem pair_append {m m' : ℕ} (v : Cfg (Fin (m + m'))) :
    Fin.append (pairFst v) (pairSnd v) = v := Fin.append_castAdd_natAdd

/-- The weight of a joined pair without its outer labels. -/
noncomputable def pairWt {m m' : ℕ} (A : Fin 71 → Fin 71 → ℝ) (v : Cfg (Fin (m + m'))) : ℝ :=
  blockWt (pairFst v) * blockWt (pairSnd v) * A (trailLab (pairFst v)) (leadLab (pairSnd v))

theorem joinVec_eq {m m' : ℕ} (A : Fin 71 → Fin 71 → ℝ) (a b : Fin 71) (v : Cfg (Fin (m + m'))) :
    joinVec m m' A a b v =
      if leadLab (pairFst v) = a ∧ trailLab (pairSnd v) = b then pairWt A v else 0 := rfl

/-- The joined vectors are not zero. -/
theorem joinVec_norm_pos {b₀ m m' : ℕ} (hb : GoodBlock b₀) (hm : b₀ ≤ m) (hm' : b₀ ≤ m')
    {A : Fin 71 → Fin 71 → ℝ} (hA : IsBondAmp A) (a b : Fin 71) :
    0 < ∑ u, joinVec m m' A a b u ^ 2 := by
  obtain ⟨c, d, hcd⟩ : ∃ c d, A c d ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hA.norm
    simp [hcon] at h1
  obtain ⟨x, hx1, hx2, hx3⟩ := hb.exists_word hm a c
  obtain ⟨y, hy1, hy2, hy3⟩ := hb.exists_word hm' d b
  refine Finset.sum_pos' (fun u _ => sq_nonneg _) ⟨Fin.append x y, Finset.mem_univ _, ?_⟩
  rw [joinVec_eq, pairFst_append, pairSnd_append, ite_eq_left ⟨hx1, hy2⟩, pairWt, pairFst_append,
    pairSnd_append, hx2, hy1]
  positivity

/-- The normalized joined vectors. -/
noncomputable def joinUnit (m m' : ℕ) (A : Fin 71 → Fin 71 → ℝ) (p : Fin 71 × Fin 71) :
    Vec (Fin (m + m')) := fun v =>
  ((joinVec m m' A p.1 p.2 v / Real.sqrt (∑ u, joinVec m m' A p.1 p.2 u ^ 2) : ℝ) : ℂ)

theorem joinUnit_orthonormal {b₀ m m' : ℕ} (hb : GoodBlock b₀) (hm : b₀ ≤ m) (hm' : b₀ ≤ m')
    {A : Fin 71 → Fin 71 → ℝ} (hA : IsBondAmp A) (p p' : Fin 71 × Fin 71) :
    star (joinUnit m m' A p) ⬝ᵥ joinUnit m m' A p' = if p = p' then 1 else 0 := by
  have h0 : ∀ v, star (joinUnit m m' A p) v * joinUnit m m' A p' v =
      ((joinVec m m' A p.1 p.2 v / Real.sqrt (∑ u, joinVec m m' A p.1 p.2 u ^ 2) *
        (joinVec m m' A p'.1 p'.2 v / Real.sqrt (∑ u, joinVec m m' A p'.1 p'.2 u ^ 2)) : ℝ) : ℂ) := by
    intro v
    rw [Pi.star_apply, joinUnit, joinUnit, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [dotProduct]
  simp only [h0]
  rw [← Complex.ofReal_sum]
  by_cases h : p = p'
  · subst h
    have h1 := joinVec_norm_pos hb hm hm' hA p.1 p.2
    rw [ite_eq_left rfl, ← Complex.ofReal_one]
    congr 1
    have h2 : ∀ v, joinVec m m' A p.1 p.2 v / Real.sqrt (∑ u, joinVec m m' A p.1 p.2 u ^ 2) *
        (joinVec m m' A p.1 p.2 v / Real.sqrt (∑ u, joinVec m m' A p.1 p.2 u ^ 2)) =
        joinVec m m' A p.1 p.2 v ^ 2 / ∑ u, joinVec m m' A p.1 p.2 u ^ 2 := by
      intro v
      rw [div_mul_div_comm, Real.mul_self_sqrt h1.le, pow_two]
    simp only [h2]
    rw [← Finset.sum_div, div_self h1.ne']
  · rw [ite_eq_right h, ← Complex.ofReal_zero]
    congr 1
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [joinVec_eq, joinVec_eq]
    by_cases h1 : leadLab (pairFst v) = p.1 ∧ trailLab (pairSnd v) = p.2
    · have h2 : ¬ (leadLab (pairFst v) = p'.1 ∧ trailLab (pairSnd v) = p'.2) := fun h2 =>
        h (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
      rw [ite_eq_right h2]; simp
    · rw [ite_eq_right h1]; simp

theorem pairPen_eq {b₀ m m' : ℕ} (hb : GoodBlock b₀) (hm : b₀ ≤ m) (hm' : b₀ ≤ m')
    {A : Fin 71 → Fin 71 → ℝ} (hA : IsBondAmp A) : pairPen m m' A =
      1 - ∑ p, Matrix.vecMulVec (joinUnit m m' A p) (star (joinUnit m m' A p)) := by
  ext v v'
  rw [Matrix.sub_apply, Matrix.sum_apply, Matrix.one_apply, Fintype.sum_prod_type, pairPen]
  push_cast
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 := joinVec_norm_pos hb hm hm' hA a b
    rw [Matrix.vecMulVec_apply, Pi.star_apply, joinUnit, joinUnit, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul (_ / _) (_ / _), div_mul_div_comm,
      Real.mul_self_sqrt h1.le]
    push_cast
    rfl

/-- The zeros of the pair penalty are the joined vectors with any function of the outer labels. -/
theorem pairPen_mulVec_eq_zero {b₀ m m' : ℕ} (hb : GoodBlock b₀) (hm : b₀ ≤ m) (hm' : b₀ ≤ m')
    {A : Fin 71 → Fin 71 → ℝ} (hA : IsBondAmp A) (f : Vec (Fin (m + m'))) :
    pairPen m m' A *ᵥ f = 0 ↔ ∃ g : Fin 71 → Fin 71 → ℂ, ∀ v,
      f v = (pairWt A v : ℂ) * g (leadLab (pairFst v)) (trailLab (pairSnd v)) := by
  rw [pairPen_eq hb hm hm' hA, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm,
    (sum_projection (joinUnit_orthonormal hb hm hm' hA)).2.2 f, Submodule.mem_span_range_iff_exists_fun]
  have h0 : ∀ (c : Fin 71 × Fin 71 → ℂ) v, (∑ p, c p • joinUnit m m' A p) v =
      (pairWt A v : ℂ) * (c (leadLab (pairFst v), trailLab (pairSnd v)) /
        (Real.sqrt (∑ u, joinVec m m' A (leadLab (pairFst v)) (trailLab (pairSnd v)) u ^ 2) : ℝ)) := by
    intro c v
    rw [Finset.sum_apply, Finset.sum_eq_single (leadLab (pairFst v), trailLab (pairSnd v))]
    · rw [Pi.smul_apply, smul_eq_mul, joinUnit, joinVec_eq, ite_eq_left ⟨rfl, rfl⟩]
      push_cast
      ring
    · intro p _ hp
      rw [Pi.smul_apply, smul_eq_mul, joinUnit, joinVec_eq, ite_eq_right, zero_div,
        Complex.ofReal_zero, mul_zero]
      exact fun h => hp (Prod.ext h.1.symm h.2.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun a b => c (a, b) / (Real.sqrt (∑ u, joinVec m m' A a b u ^ 2) : ℝ), fun v => h0 c v⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun p => g p.1 p.2 * (Real.sqrt (∑ u, joinVec m m' A p.1 p.2 u ^ 2) : ℝ), ?_⟩
    funext v
    rw [h0, hg v]
    have h1 := Real.sqrt_pos.2 (joinVec_norm_pos hb hm hm' hA (leadLab (pairFst v)) (trailLab (pairSnd v)))
    have h2 : ((Real.sqrt (∑ u, joinVec m m' A (leadLab (pairFst v)) (trailLab (pairSnd v)) u ^ 2) : ℝ) : ℂ)
        ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
    rw [mul_div_cancel_right₀ _ h2]

theorem pairPen_projection {b₀ m m' : ℕ} (hb : GoodBlock b₀) (hm : b₀ ≤ m) (hm' : b₀ ≤ m')
    {A : Fin 71 → Fin 71 → ℝ} (hA : IsBondAmp A) :
    (pairPen m m' A).IsHermitian ∧ pairPen m m' A * pairPen m m' A = pairPen m m' A := by
  obtain ⟨h1, h2, -⟩ := sum_projection (joinUnit_orthonormal hb hm hm' hA)
  rw [pairPen_eq hb hm hm' hA]
  exact one_sub_projection h1 h2

/-- Two Hermitian projections with the same kernel are equal. -/
theorem pairProj_unique {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n ℂ}
    (hP : P.IsHermitian) (hP2 : P * P = P) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (h : ∀ v, P *ᵥ v = 0 ↔ Q *ᵥ v = 0) : P = Q := by
  have h1 : P * Q = P := ext_mulVec fun v => by
    have h2 : Q *ᵥ (v - Q *ᵥ v) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ2, sub_self]
    have h3 := (h _).2 h2
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at h3
    exact h3.symm
  have h2 : Q * P = Q := ext_mulVec fun v => by
    have h2 : P *ᵥ (v - P *ᵥ v) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP2, sub_self]
    have h3 := (h _).1 h2
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at h3
    exact h3.symm
  have h3 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, hP.eq, hQ.eq, h2] at h3
  exact h3.symm

theorem pairWt_illegal {m m' : ℕ} (hm : 142 ≤ m) (hm' : 142 ≤ m') {v : Cfg (Fin (m + m'))}
    (h : ¬ WinLegal v) : pairWt rowAmp v = 0 := by
  have h1 := (append_spec hm hm' (pairFst v) (pairSnd v)).1
  rw [pair_append] at h1
  unfold pairWt
  by_cases h2 : WinLegal (pairFst v)
  · by_cases h3 : WinLegal (pairSnd v)
    · have h4 := (blockLab_val (by omega) h2).2
      have h5 := (blockLab_val (by omega) h3).1
      rw [rowAmp, ite_eq_right, mul_zero]
      rw [h4, h5]
      exact fun h6 => h (h1.2 ⟨h2, h3, h6⟩)
    · rw [blockWt_illegal h3]; simp
  · rw [blockWt_illegal h2]; simp

theorem pairWt_legal {m m' : ℕ} (hm : 142 ≤ m) (hm' : 142 ≤ m') {v : Cfg (Fin (m + m'))}
    (h : WinLegal v) : pairWt rowAmp v = Real.sqrt 141 * winWeight v ∧
      ((leadLab (pairFst v) : Fin 71) : ℕ) = lead v ∧ ((trailLab (pairSnd v) : Fin 71) : ℕ) = trail v := by
  obtain ⟨h1, h2, h3, h4⟩ := append_spec hm hm' (pairFst v) (pairSnd v)
  rw [pair_append] at h1 h2 h3 h4
  obtain ⟨h5, h6, h7⟩ := h1.1 h
  obtain ⟨h8, h9⟩ := blockLab_val (by omega) h5
  obtain ⟨h10, h11⟩ := blockLab_val (by omega) h6
  refine ⟨?_, h8.trans (h2 h5).symm, h11.trans (h3 h6).symm⟩
  unfold pairWt
  rw [rowAmp, h9, h10, ite_eq_left h7, blockWt_legal h5, blockWt_legal h6, h4]
  have := blockRow_sqrt_pos.ne'
  field_simp

/-- With the amplitude of the row state, the pair penalty is the window penalty. -/
theorem pairPen_rowAmp {b₀ m m' : ℕ} (hb : GoodBlock b₀) (hm : b₀ ≤ m) (hm' : b₀ ≤ m') :
    pairPen m m' rowAmp = rowPen (m + m') := by
  have hl := hb.long hm
  have hl' := hb.long hm'
  obtain ⟨h1, h2⟩ := pairPen_projection hb hm hm' rowAmp_isBondAmp
  obtain ⟨h3, h4, h5⟩ := rowPen_spec (m + m')
  refine pairProj_unique h1 h2 h3 h4 fun f => ?_
  rw [h5, pairPen_mulVec_eq_zero hb hm hm' rowAmp_isBondAmp]
  have h6 : ((Real.sqrt 141 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 blockRow_sqrt_pos.ne'
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun a b => (Real.sqrt 141 : ℝ) * g (Fin.ofNat 71 a) (Fin.ofNat 71 b), fun v hv => ?_,
      fun v hv => ?_⟩
    · rw [hg v, pairWt_illegal (by omega) (by omega) hv]; simp
    · obtain ⟨h7, h8, h9⟩ := pairWt_legal (by omega) (by omega) hv
      have h10 : Fin.ofNat 71 (lead v) = leadLab (pairFst v) := by
        rw [← h8]; exact Fin.ofNat_val_eq_self _
      have h11 : Fin.ofNat 71 (trail v) = trailLab (pairSnd v) := by
        rw [← h9]; exact Fin.ofNat_val_eq_self _
      rw [hg v, h7]
      beta_reduce
      rw [h10, h11]
      push_cast
      ring
  · rintro ⟨g, h0, hg⟩
    refine ⟨fun a b => (((Real.sqrt 141 : ℝ) : ℂ))⁻¹ * g a b, fun v => ?_⟩
    by_cases hv : WinLegal v
    · obtain ⟨h7, h8, h9⟩ := pairWt_legal (by omega) (by omega) hv
      rw [hg v hv, h7]
      beta_reduce
      rw [h8, h9]
      push_cast
      field_simp
    · rw [h0 v hv, pairWt_illegal (by omega) (by omega) hv]; simp

/-- The sum of the pair penalties around the ring. -/
noncomputable def ringPairs (b n : ℕ) [NeZero n] (A : Fin 71 → Fin 71 → ℝ) : Op (ZMod n) :=
  ∑ i ∈ Finset.range (n / b),
    ringTerm (pairPen (blockLen b n i) (blockLen b n ((i + 1) % (n / b))) A) ((i * b : ℕ) : ZMod n)

/-- The joined state around the ring, before normalization. -/
noncomputable def ringJoin (b n : ℕ) [NeZero n] (A : Fin 71 → Fin 71 → ℝ) : Vec (ZMod n) := fun s =>
  let x : ∀ i, Cfg (Fin (blockLen b n i)) := fun i j => s (((i * b + j : ℕ)) : ZMod n)
  ((∏ i ∈ Finset.range (n / b),
    (blockWt (x i) * A (trailLab (x i)) (leadLab (x ((i + 1) % (n / b))))) : ℝ) : ℂ)

/-! ### Cutting the ring into blocks -/

theorem blockRing_prod {q : ℕ} [NeZero q] {M : Type*} [CommMonoid M] (F : ℕ → M) :
    ∏ i : ZMod q, F i.val = ∏ i ∈ Finset.range q, F i :=
  Finset.prod_nbij' (fun i => i.val) (fun k => (k : ZMod q))
    (fun i _ => Finset.mem_range.2 (ZMod.val_lt i)) (fun _ _ => Finset.mem_univ _)
    (fun i _ => ZMod.natCast_zmod_val i)
    (fun k hk => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hk)])
    (fun _ _ => rfl)

theorem blockRing_sum {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ i : ZMod q, F i.val = ∑ i ∈ Finset.range q, F i :=
  Finset.sum_nbij' (fun i => i.val) (fun k => (k : ZMod q))
    (fun i _ => Finset.mem_range.2 (ZMod.val_lt i)) (fun _ _ => Finset.mem_univ _)
    (fun i _ => ZMod.natCast_zmod_val i)
    (fun k hk => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hk)])
    (fun _ _ => rfl)

theorem blockRing_val_succ {q : ℕ} [NeZero q] (hq : 4 ≤ q) (i : ZMod q) :
    (i + 1).val = (i.val + 1) % q := by
  rw [ZMod.val_add, ZMod.val_one'' (by omega)]

theorem blockLen_ge (b n i : ℕ) : b ≤ blockLen b n i := by
  unfold blockLen; split_ifs <;> omega

/-- A block ends where the next one starts, and the last one ends at `n`. -/
theorem blockRing_end (b n k : ℕ) :
    k * b + blockLen b n k = if k + 1 = n / b then n else (k + 1) * b := by
  have h1 := Nat.div_add_mod n b
  unfold blockLen
  split_ifs with h
  · rw [← h] at h1; linarith
  · ring

section cut
variable {b n : ℕ} [NeZero n] [NeZero (n / b)]

theorem blockRing_le {k k' : ℕ} (hk : k < k') (hk' : k' < n / b) :
    k * b + blockLen b n k ≤ k' * b := by
  rw [blockRing_end, ite_eq_right (by omega)]
  exact Nat.mul_le_mul_right b hk

theorem blockRing_le_n {k : ℕ} (hk : k < n / b) : k * b + blockLen b n k ≤ n := by
  rw [blockRing_end]
  split_ifs with h
  · exact le_rfl
  · exact (Nat.mul_le_mul_right b (by omega : k + 1 ≤ n / b)).trans (Nat.div_mul_le_self n b)

variable (b n) in
/-- The site number `j` of the block `i`. -/
def ringSite (p : Σ i : ZMod (n / b), Fin (blockLen b n i.val)) : ZMod n :=
  ((p.1.val * b + p.2 : ℕ) : ZMod n)

theorem ringSite_val (p : Σ i : ZMod (n / b), Fin (blockLen b n i.val)) :
    (ringSite b n p).val = p.1.val * b + p.2 := by
  have h1 := blockRing_le_n (b := b) (n := n) (ZMod.val_lt p.1)
  have h2 := p.2.2
  rw [ringSite, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem ringSite_injective : Function.Injective (ringSite b n) := by
  intro p p' h
  have h1 := congrArg ZMod.val h
  rw [ringSite_val, ringSite_val] at h1
  have h2 := p.2.2
  have h3 := p'.2.2
  have h4 : p.1.val = p'.1.val := by
    rcases lt_trichotomy p.1.val p'.1.val with h5 | h5 | h5
    · have := blockRing_le (b := b) (n := n) h5 (ZMod.val_lt p'.1); omega
    · exact h5
    · have := blockRing_le (b := b) (n := n) h5 (ZMod.val_lt p.1); omega
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := p'
  have h5 : i = i' := ZMod.val_injective _ h4
  subst h5
  have h6 : j = j' := Fin.ext (by simp only at h1; omega)
  rw [h6]

theorem ringSite_surjective : Function.Surjective (ringSite b n) := by
  intro x
  have hx := ZMod.val_lt x
  have hq : 0 < n / b := Nat.pos_of_ne_zero (NeZero.ne _)
  have hb : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hq
  obtain ⟨k, hk, hk1, hk2⟩ : ∃ k, k < n / b ∧ k * b ≤ x.val ∧ x.val < k * b + blockLen b n k := by
    by_cases h : x.val < (n / b - 1) * b
    · have h1 : x.val / b < n / b - 1 := (Nat.div_lt_iff_lt_mul hb).2 h
      refine ⟨x.val / b, by omega, Nat.div_mul_le_self _ _, ?_⟩
      rw [blockRing_end, ite_eq_right (by omega)]
      exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
    · refine ⟨n / b - 1, by omega, by omega, ?_⟩
      rw [blockRing_end, ite_eq_left (by omega)]
      exact hx
  have h1 : ((k : ℕ) : ZMod (n / b)).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  refine ⟨⟨(k : ZMod (n / b)), ⟨x.val - k * b, by rw [h1]; omega⟩⟩, ?_⟩
  refine ZMod.val_injective _ ?_
  rw [ringSite_val]
  simp only [h1]
  omega

variable (b n) in
/-- Every site is in exactly one block. -/
noncomputable def ringSites : (Σ i : ZMod (n / b), Fin (blockLen b n i.val)) ≃ ZMod n :=
  Equiv.ofBijective (ringSite b n) ⟨ringSite_injective, ringSite_surjective⟩

variable (b n) in
/-- A word on the ring is a family of words on the blocks. -/
noncomputable def ringCut : Cfg (ZMod n) ≃ ∀ i : ZMod (n / b), Cfg (Fin (blockLen b n i.val)) where
  toFun s i j := s (ringSite b n ⟨i, j⟩)
  invFun w x := w ((ringSites b n).symm x).1 ((ringSites b n).symm x).2
  left_inv s := funext fun x => congrArg s ((ringSites b n).apply_symm_apply x)
  right_inv w := funext fun i => funext fun j =>
    congrArg (fun p : Σ i : ZMod (n / b), Fin (blockLen b n i.val) => w p.1 p.2)
      ((ringSites b n).symm_apply_apply ⟨i, j⟩)

theorem ringCut_apply (s : Cfg (ZMod n)) (i : ZMod (n / b)) (j : Fin (blockLen b n i.val)) :
    ringCut b n s i j = s (ringSite b n ⟨i, j⟩) := rfl

/-- The next block starts at the end of a block, also around the ring. -/
theorem blockRing_next (hq : 4 ≤ n / b) (i : ZMod (n / b)) :
    ((i.val * b + blockLen b n i.val : ℕ) : ZMod n) = (((i + 1).val * b : ℕ) : ZMod n) := by
  have hi := ZMod.val_lt i
  rw [blockRing_end, blockRing_val_succ hq]
  split_ifs with h
  · rw [h, Nat.mod_self]; simp
  · rw [Nat.mod_eq_of_lt (by omega)]

variable (b n) in
/-- The sites of the blocks `i` and `i + 1`, one after the other. -/
def pairSite (i : ZMod (n / b)) (k : Fin (blockLen b n i.val + blockLen b n (i + 1).val)) : ZMod n :=
  ((i.val * b : ℕ) : ZMod n) + ((k : ℕ) : ZMod n)

theorem pairSite_fst (i : ZMod (n / b)) (j : Fin (blockLen b n i.val)) :
    pairSite b n i (Fin.castAdd _ j) = ringSite b n ⟨i, j⟩ := by
  rw [pairSite, ringSite, Fin.val_castAdd, ← Nat.cast_add]

theorem pairSite_snd (hq : 4 ≤ n / b) (i : ZMod (n / b)) (j : Fin (blockLen b n (i + 1).val)) :
    pairSite b n i (Fin.natAdd _ j) = ringSite b n ⟨i + 1, j⟩ := by
  rw [pairSite, ringSite, Fin.val_natAdd, ← Nat.cast_add, ← add_assoc, Nat.cast_add,
    blockRing_next hq, ← Nat.cast_add]

theorem pairSite_len (hq : 4 ≤ n / b) (i : ZMod (n / b)) :
    blockLen b n i.val + blockLen b n (i + 1).val ≤ n := by
  have hi := ZMod.val_lt i
  have h1 := Nat.div_add_mod n b
  have h2 : b * 4 ≤ b * (n / b) := Nat.mul_le_mul_left b hq
  rw [blockRing_val_succ hq]
  by_cases h : i.val + 1 = n / b
  · rw [h, Nat.mod_self]
    unfold blockLen
    rw [ite_eq_left h, ite_eq_right (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    unfold blockLen
    rw [ite_eq_right h]
    split_ifs <;> omega

theorem pairSite_injective (hq : 4 ≤ n / b) (i : ZMod (n / b)) :
    Function.Injective (pairSite b n i) := ringEmb_injective (pairSite_len hq i) _

theorem pairSite_notMem (hq : 4 ≤ n / b) {i k : ZMod (n / b)} (h1 : k ≠ i) (h2 : k ≠ i + 1)
    (j : Fin (blockLen b n k.val)) : ringSite b n ⟨k, j⟩ ∉ Set.range (pairSite b n i) := by
  rintro ⟨m, hm⟩
  induction m using Fin.addCases with
  | left m =>
    rw [pairSite_fst] at hm
    exact h1 (congrArg Sigma.fst (ringSite_injective hm)).symm
  | right m =>
    rw [pairSite_snd hq] at hm
    exact h2 (congrArg Sigma.fst (ringSite_injective hm)).symm

theorem ringCut_fst (s : Cfg (ZMod n)) (i : ZMod (n / b)) :
    pairFst (s ∘ pairSite b n i) = ringCut b n s i :=
  funext fun j => congrArg s (pairSite_fst i j)

theorem ringCut_snd (hq : 4 ≤ n / b) (s : Cfg (ZMod n)) (i : ZMod (n / b)) :
    pairSnd (s ∘ pairSite b n i) = ringCut b n s (i + 1) :=
  funext fun j => congrArg s (pairSite_snd hq i j)

theorem ringCut_glue_fst (hq : 4 ≤ n / b) (s : Cfg (ZMod n)) (i : ZMod (n / b))
    (u : Cfg (Fin (blockLen b n i.val + blockLen b n (i + 1).val))) :
    ringCut b n (glue (pairSite b n i) s u) i = pairFst u := by
  rw [← ringCut_fst, glue_comp (pairSite_injective hq i)]

theorem ringCut_glue_snd (hq : 4 ≤ n / b) (s : Cfg (ZMod n)) (i : ZMod (n / b))
    (u : Cfg (Fin (blockLen b n i.val + blockLen b n (i + 1).val))) :
    ringCut b n (glue (pairSite b n i) s u) (i + 1) = pairSnd u := by
  rw [← ringCut_snd hq, glue_comp (pairSite_injective hq i)]

theorem ringCut_glue_off (hq : 4 ≤ n / b) (s : Cfg (ZMod n)) {i k : ZMod (n / b)} (h1 : k ≠ i)
    (h2 : k ≠ i + 1) (u : Cfg (Fin (blockLen b n i.val + blockLen b n (i + 1).val))) :
    ringCut b n (glue (pairSite b n i) s u) k = ringCut b n s k :=
  funext fun j => glue_of_notMem _ _ (pairSite_notMem hq h1 h2 j)

/-- The blocks of the ring with their weights, labels and amplitudes. -/
noncomputable def ringBond (hb : GoodBlock b) {A : Fin 71 → Fin 71 → ℝ} (hA : IsBondAmp A) :
    BondData (n / b) (fun i => Cfg (Fin (blockLen b n i.val))) (Fin 71) where
  wt _ := blockWt
  lab _ := leadLab
  rab _ := trailLab
  amp := A
  wt_nonneg _ := blockWt_nonneg
  amp_nonneg := hA.nonneg
  amp_norm := hA.norm
  near i := hb.2 _ (blockLen_ge b n i.val)

theorem ringBond_ring (hq : 4 ≤ n / b) (hb : GoodBlock b) {A : Fin 71 → Fin 71 → ℝ}
    (hA : IsBondAmp A) (s : Cfg (ZMod n)) :
    (ringBond (n := n) hb hA).ring (ringCut b n s) = ringJoin b n A s := by
  unfold BondData.ring ringJoin
  congr 1
  let x : ∀ i, Cfg (Fin (blockLen b n i)) := fun i j => s (((i * b + j : ℕ)) : ZMod n)
  refine Eq.trans ?_ (blockRing_prod (q := n / b) fun k =>
    blockWt (x k) * A (trailLab (x k)) (leadLab (x ((k + 1) % (n / b)))))
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← blockRing_val_succ hq]
  rfl

/-- The zeros of a translated pair penalty are the coherent vectors. -/
theorem ringBond_ker (hq : 4 ≤ n / b) (hb : GoodBlock b) {A : Fin 71 → Fin 71 → ℝ}
    (hA : IsBondAmp A) (i : ZMod (n / b)) (F : Vec (ZMod n)) :
    push (pairSite b n i) (pairPen (blockLen b n i.val) (blockLen b n (i + 1).val) A) *ᵥ F = 0 ↔
      (ringBond (n := n) hb hA).Coherent i fun w => F ((ringCut b n).symm w) := by
  have hf := pairSite_injective hq i
  rw [push_mulVec_eq_zero hf]
  simp only [pairPen_mulVec_eq_zero hb (blockLen_ge b n _) (blockLen_ge b n _) hA]
  constructor
  · intro h
    choose g hg using h
    refine ⟨fun a c w => g (glue (pairSite b n i) ((ringCut b n).symm w) fun _ => 0) a c, ?_, ?_⟩
    · intro a c w w' h
      have h1 : glue (pairSite b n i) ((ringCut b n).symm w) (fun _ => 0) =
          glue (pairSite b n i) ((ringCut b n).symm w') (fun _ => 0) := by
        refine (ringCut b n).injective (funext fun k => ?_)
        by_cases h1 : k = i
        · subst h1; rw [ringCut_glue_fst hq, ringCut_glue_fst hq]
        by_cases h2 : k = i + 1
        · subst h2; rw [ringCut_glue_snd hq, ringCut_glue_snd hq]
        rw [ringCut_glue_off hq _ h1 h2, ringCut_glue_off hq _ h1 h2, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, h k h1 h2]
      beta_reduce
      rw [h1]
    · intro w
      have h1 := hg (glue (pairSite b n i) ((ringCut b n).symm w) fun _ => 0)
        ((ringCut b n).symm w ∘ pairSite b n i)
      rw [glue_glue hf, glue_self hf, pairWt, ringCut_fst, ringCut_snd hq,
        Equiv.apply_symm_apply] at h1
      exact h1
  · rintro ⟨f, hf0, hF⟩ s
    refine ⟨fun a c => f a c (ringCut b n s), fun v => ?_⟩
    have h1 := hF (ringCut b n (glue (pairSite b n i) s v))
    beta_reduce at h1
    rw [Equiv.symm_apply_apply] at h1
    rw [h1, hf0 _ _ _ (ringCut b n s) fun k h1 h2 => ringCut_glue_off hq s h1 h2 v,
      ringCut_glue_fst hq, ringCut_glue_snd hq]
    rfl

theorem ringPairs_eq (hq : 4 ≤ n / b) (A : Fin 71 → Fin 71 → ℝ) : ringPairs b n A =
    ∑ i : ZMod (n / b),
      push (pairSite b n i) (pairPen (blockLen b n i.val) (blockLen b n (i + 1).val) A) := by
  unfold ringPairs
  rw [← blockRing_sum (q := n / b) fun i =>
    ringTerm (pairPen (blockLen b n i) (blockLen b n ((i + 1) % (n / b))) A) ((i * b : ℕ) : ZMod n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← blockRing_val_succ hq]
  rfl

end cut

/-- Gap of the pair penalties for every bond amplitude. -/
theorem ringPairs_gap {b₀ n : ℕ} [NeZero n] (hb : GoodBlock b₀) (hn : 4 * b₀ ≤ n)
    {A : Fin 71 → Fin 71 → ℝ} (hA : IsBondAmp A) :
    ringJoin b₀ n A ≠ 0 ∧ ringPairs b₀ n A *ᵥ ringJoin b₀ n A = 0 ∧
    (ringPairs b₀ n A - ((49 / 50 : ℝ) : ℂ) • (1 - (star (ringJoin b₀ n A) ⬝ᵥ ringJoin b₀ n A)⁻¹ •
      Matrix.vecMulVec (ringJoin b₀ n A) (star (ringJoin b₀ n A)))).PosSemidef := by
  have hq : 4 ≤ n / b₀ := (Nat.le_div_iff_mul_le (by have := hb.1; omega)).2 hn
  have : NeZero (n / b₀) := ⟨by omega⟩
  let E := ringCut b₀ n
  let T : ZMod (n / b₀) → Op (ZMod n) := fun i =>
    push (pairSite b₀ n i) (pairPen (blockLen b₀ n i.val) (blockLen b₀ n (i + 1).val) A)
  have hT : ringPairs b₀ n A = ∑ i, T i := ringPairs_eq hq A
  have hJ : ∀ s, (ringBond (n := n) hb hA).ring (E s) = ringJoin b₀ n A s := ringBond_ring hq hb hA
  have hP : ∀ i : ZMod (n / b₀), _ := fun i =>
    pairPen_projection hb (blockLen_ge b₀ n i.val) (blockLen_ge b₀ n (i + 1).val) hA
  have hker : ∀ i v, (T i).submatrix E.symm E.symm *ᵥ v = 0 ↔
      (ringBond (n := n) hb hA).Coherent i v := by
    intro i v
    have h1 := ringBond_ker hq hb hA i (v ∘ E)
    have h2 : (fun w => (v ∘ E) ((ringCut b₀ n).symm w)) = v :=
      funext fun w => congrArg v (E.apply_symm_apply w)
    rw [h2] at h1
    rw [← h1, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
    constructor
    · intro h
      funext s
      have := congrFun h (E s)
      rw [Function.comp_apply, Equiv.symm_apply_apply] at this
      exact this
    · intro h
      funext w
      exact congrFun h (E.symm w)
  obtain ⟨h1, h2, h3⟩ := bond_gap hq (ringBond (n := n) hb hA)
    (fun i => (T i).submatrix E.symm E.symm)
    (fun i => (push_isHermitian _ (hP i).1).submatrix _)
    (fun i => by
      rw [Matrix.submatrix_mul_equiv, ← push_mul (pairSite_injective hq i), (hP i).2]) hker
  have hstar : star (ringJoin b₀ n A) ⬝ᵥ ringJoin b₀ n A =
      star (ringBond (n := n) hb hA).ring ⬝ᵥ (ringBond (n := n) hb hA).ring := by
    unfold dotProduct
    rw [← Equiv.sum_comp E]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Pi.star_apply, Pi.star_apply, hJ]
  refine ⟨fun h => h1 (funext fun w => ?_), ?_, ?_⟩
  · rw [← E.apply_symm_apply w, hJ, h]; rfl
  · rw [hT, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun i _ => (ringBond_ker hq hb hA i _).2 ?_
    have h4 : (fun w => ringJoin b₀ n A ((ringCut b₀ n).symm w)) = (ringBond (n := n) hb hA).ring :=
      funext fun w => by rw [← hJ, E.apply_symm_apply]
    rw [h4]
    exact BondData.ring_coherent (bond_steps hq).1 i
  · convert h3.submatrix E using 1
    ext s t
    simp only [hT, hstar, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, hJ, Equiv.symm_apply_apply,
      Matrix.one_apply, E.apply_eq_iff_eq]

section word
variable {b n : ℕ} [NeZero n] [NeZero (n / b)]

/-- A ring word is legal exactly if its restriction to each pair of neighboring blocks is legal. -/
theorem ringWord_legal_iff (hb : 5000 ≤ b) (s : Cfg (ZMod n)) :
    LegalWord 70 s ↔ ∀ i, WinLegal (s ∘ pairSite b n i) := by
  constructor
  · rintro ⟨h1, h2⟩ i
    refine ⟨fun k k' hk hkk hk' => ?_, fun k hk => ?_⟩
    · have h3 := h1 _ hk ((k' : ℕ) - k) (by omega) (by omega)
      rw [pairSite, add_assoc, ← Nat.cast_add, show (k : ℕ) + (k' - k) = k' by omega] at h3
      exact h3
    · obtain ⟨j, hj, hj'⟩ := h2 (pairSite b n i ⟨k, by omega⟩)
      rw [pairSite, add_assoc, ← Nat.cast_add] at hj'
      exact ⟨⟨k + j, by omega⟩, by simp, by simp only; omega, hj'⟩
  · intro h
    have h0 : ∀ x : ZMod n, ∃ (i : ZMod (n / b)) (k : ℕ),
        k + 70 < blockLen b n i.val + blockLen b n (i + 1).val ∧
        x = ((i.val * b : ℕ) : ZMod n) + (k : ZMod n) := by
      intro x
      obtain ⟨⟨i, j⟩, rfl⟩ := ringSite_surjective (b := b) (n := n) x
      have h1 := j.2
      have h2 := blockLen_ge b n (i + 1).val
      exact ⟨i, j, by omega, by rw [ringSite, Nat.cast_add]⟩
    refine ⟨fun x hx j hj hj' => ?_, fun x => ?_⟩
    · obtain ⟨i, k, hk, rfl⟩ := h0 x
      have h1 := (h i).1 ⟨k, by omega⟩ ⟨k + j, by omega⟩ hx (by simp only; omega) (by simp only; omega)
      rw [add_assoc, ← Nat.cast_add]
      exact h1
    · obtain ⟨i, k, hk, rfl⟩ := h0 x
      obtain ⟨j, hj1, hj2, hj3⟩ := (h i).2 k hk
      refine ⟨j - k, by omega, ?_⟩
      rw [add_assoc, ← Nat.cast_add, show k + ((j : ℕ) - k) = j by omega]
      exact hj3

/-- The weight of a ring word is the product of the weights of its blocks. -/
theorem ringWord_weight (s : Cfg (ZMod n)) :
    (Real.sqrt 2)⁻¹ ^ (Finset.univ.filter fun x => s x = 1).card =
      ∏ i : ZMod (n / b), winWeight (ringCut b n s i) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Equiv.prod_comp (ringSites b n),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [rowc_weight_prod]
  rfl

end word

/-- With the amplitude of the row state, the joined state is the sum over all legal words. -/
theorem ringJoin_rowAmp {b₀ n : ℕ} [NeZero n] (hb : GoodBlock b₀) (hn : 4 * b₀ ≤ n) :
    ringJoin b₀ n rowAmp = fun s => ((wordAmp 70 s : ℝ) : ℂ) := by
  have hb5 := hb.1
  have hq : 4 ≤ n / b₀ := (Nat.le_div_iff_mul_le (by omega)).2 hn
  have : NeZero (n / b₀) := ⟨by omega⟩
  have hlen : ∀ k, 5000 ≤ blockLen b₀ n k := fun k => hb.long (blockLen_ge b₀ n k)
  funext s
  rw [← ringBond_ring hq hb rowAmp_isBondAmp]
  unfold BondData.ring
  congr 1
  change ∏ i : ZMod (n / b₀), (blockWt (ringCut b₀ n s i) *
    rowAmp (trailLab (ringCut b₀ n s i)) (leadLab (ringCut b₀ n s (i + 1)))) = wordAmp 70 s
  unfold wordAmp
  have h142 : ∀ k, 142 ≤ blockLen b₀ n k := fun k => by have := hlen k; omega
  by_cases h : LegalWord 70 s
  · rw [ite_eq_left h, ringWord_weight (b := b₀)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 := (ringWord_legal_iff hb5 s).1 h i
    have h2 := (append_spec (h142 _) (h142 _) (pairFst (s ∘ pairSite b₀ n i))
      (pairSnd (s ∘ pairSite b₀ n i))).1
    rw [pair_append, ringCut_fst, ringCut_snd hq] at h2
    obtain ⟨h3, h4, h5⟩ := h2.1 h1
    have h6 := (blockLab_val (by have := hlen i.val; omega) h3).2
    have h7 := (blockLab_val (by have := hlen (i + 1).val; omega) h4).1
    rw [rowAmp, h6, h7, ite_eq_left h5, blockWt_legal h3]
    have := blockRow_sqrt_pos.ne'
    field_simp
  · rw [ite_eq_right h]
    rw [ringWord_legal_iff hb5 s] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have h1 := pairWt_illegal (h142 _) (h142 _) hi
    rw [pairWt, ringCut_fst, ringCut_snd hq] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h3, zero_mul])
      · exact Finset.prod_eq_zero (Finset.mem_univ (i + 1)) (by rw [h3, zero_mul])
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h2, mul_zero])

end SpinLiquid
