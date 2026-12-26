-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.RowDefs
public import SpinLiquid.Proofs.RowClass
public import SpinLiquid.Proofs.Renewal

/-! # Frustration-free states of the row look the same far inside an interval -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

/-! ### Window vectors on three pieces: left buffer, center, right buffer -/

open Classical in
/-- The weight of a legal word, zero for all other words. -/
noncomputable def rowlWt {m : ℕ} (v : Cfg (Fin m)) : ℝ := if WinLegal v then winWeight v else 0

/-- The condition at a cut: `p` zeros before it and `q` zeros behind it. -/
abbrev RowlCut (p q : ℕ) : Prop := p + q = 69 ∨ p + q = 70

/-- The weight of a center word between buffers with `p` trailing and `q` leading zeros. -/
noncomputable def rowlAmp {k : ℕ} (p q : ℕ) (c : Cfg (Fin k)) : ℝ :=
  if RowlCut p (lead c) ∧ RowlCut (trail c) q then rowlWt c else 0

/-- The value of an operator on the center between buffers with labels `p` and `q`. -/
noncomputable def rowlMid {k : ℕ} (A : Op (Fin k)) (p q : ℕ) : ℂ :=
  ∑ c, ∑ c', (rowlAmp p q c : ℂ) * (A c c' * (rowlAmp p q c' : ℂ))

/-- The sites of the center inside the long window. -/
def rowlCtr (M k : ℕ) : Fin k → Fin (M + k + M) := fun i => Fin.castAdd M (Fin.natAdd M i)

theorem rowlCtr_injective (M k : ℕ) : Function.Injective (rowlCtr M k) := by
  intro i j h
  have h1 := congrArg Fin.val h
  simp only [rowlCtr, Fin.val_castAdd, Fin.val_natAdd] at h1
  exact Fin.ext (by omega)

theorem rowlWt_legal {m : ℕ} {v : Cfg (Fin m)} (h : WinLegal v) : rowlWt v = winWeight v := by
  simp [rowlWt, h]

theorem rowlWt_illegal {m : ℕ} {v : Cfg (Fin m)} (h : ¬ WinLegal v) : rowlWt v = 0 := by
  simp [rowlWt, h]

theorem rowl_vec {M k : ℕ} (hM : 142 ≤ M) (hk : 142 ≤ k) {g : Vec (Fin (M + k + M))}
    (hg : g ∈ windowSpace (M + k + M)) : ∃ G : ℕ → ℕ → ℂ, ∀ l c r,
      g (Fin.append (Fin.append l c) r) =
        ((rowlWt l * rowlWt r : ℝ) : ℂ) * (rowlAmp (trail l) (lead r) c : ℂ) *
          G (lead l) (trail r) := by
  obtain ⟨G, h0, h1⟩ := hg
  refine ⟨G, fun l c r => ?_⟩
  obtain ⟨s1, s2, s3, s4⟩ := append_spec hM hk l c
  obtain ⟨t1, t2, t3, t4⟩ := append_spec (by omega) hM (Fin.append l c) r
  by_cases h : WinLegal (Fin.append (Fin.append l c) r)
  · obtain ⟨hlc, hr, hcut2⟩ := t1.1 h
    obtain ⟨hl, hc, hcut1⟩ := s1.1 hlc
    rw [s3 hc] at hcut2
    rw [h1 _ h, t2 hlc, s2 hl, t3 hr, t4, s4, rowlAmp, ite_eq_left ⟨hcut1, hcut2⟩, rowlWt_legal hl,
      rowlWt_legal hr, rowlWt_legal hc]
    push_cast
    ring
  · rw [h0 _ h]
    by_cases hl : WinLegal l
    · by_cases hr : WinLegal r
      · by_cases hc : WinLegal c
        · rw [rowlAmp, ite_eq_right, Complex.ofReal_zero, mul_zero, zero_mul]
          rintro ⟨hcut1, hcut2⟩
          rw [← s3 hc] at hcut2
          exact h (t1.2 ⟨s1.2 ⟨hl, hc, hcut1⟩, hr, hcut2⟩)
        · simp [rowlAmp, rowlWt_illegal hc]
      · simp [rowlWt_illegal hr]
    · simp [rowlWt_illegal hl]

theorem rowl_sum_append {m m' : ℕ} {R : Type*} [AddCommMonoid R] (F : Cfg (Fin (m + m')) → R) :
    ∑ v, F v = ∑ x : Cfg (Fin m), ∑ y : Cfg (Fin m'), F (Fin.append x y) := by
  rw [← (Fin.appendEquiv m m').sum_comp, Fintype.sum_prod_type]
  rfl

theorem rowl_comp_ctr {M k : ℕ} (l : Cfg (Fin M)) (c : Cfg (Fin k)) (r : Cfg (Fin M)) :
    (Fin.append (Fin.append l c) r : Cfg (Fin (M + k + M))) ∘ rowlCtr M k = c := by
  funext i
  simp only [Function.comp_apply, rowlCtr, Fin.append_left, Fin.append_right]

theorem rowl_glue_ctr {M k : ℕ} (l : Cfg (Fin M)) (c c' : Cfg (Fin k)) (r : Cfg (Fin M)) :
    glue (rowlCtr M k) (Fin.append (Fin.append l c) r) c' = Fin.append (Fin.append l c') r := by
  have h := glue_eq (rowlCtr_injective M k) (s := Fin.append (Fin.append l c) r)
    (t := Fin.append (Fin.append l c') r) ?_
  · rwa [rowl_comp_ctr] at h
  · intro i hi
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left j => rw [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]
      | right j => exact absurd ⟨j, rfl⟩ hi
    | right j => rw [Fin.append_right, Fin.append_right]

/-- The form of a center operator in a window vector, summed over the two buffers. -/
theorem rowl_form {M k : ℕ} (A : Op (Fin k)) {g : Vec (Fin (M + k + M))} {G : ℕ → ℕ → ℂ}
    (h : ∀ l c r, g (Fin.append (Fin.append l c) r) =
        ((rowlWt l * rowlWt r : ℝ) : ℂ) * (rowlAmp (trail l) (lead r) c : ℂ) *
          G (lead l) (trail r)) :
    star g ⬝ᵥ (push (rowlCtr M k) A *ᵥ g) = ∑ l : Cfg (Fin M), ((rowlWt l ^ 2 : ℝ) : ℂ) *
      ∑ r : Cfg (Fin M), ((rowlWt r ^ 2 : ℝ) : ℂ) *
        (((‖G (lead l) (trail r)‖ ^ 2 : ℝ) : ℂ) * rowlMid A (trail l) (lead r)) := by
  rw [dotProduct, rowl_sum_append, rowl_sum_append]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [rowlMid, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [push_mulVec (rowlCtr_injective M k), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [rowl_comp_ctr, rowl_glue_ctr, h, Pi.star_apply, h]
  have h1 : ((‖G (lead l) (trail r)‖ ^ 2 : ℝ) : ℂ) =
      (starRingEnd ℂ) (G (lead l) (trail r)) * G (lead l) (trail r) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1]
  simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- The weight of the buffer words with labels `a` and `b`. -/
noncomputable def rowlRho (M a b : ℕ) : ℝ := renew 70 (M - 1 - a - b) / 2

/-- A weighted sum over buffer words is a sum over their labels. -/
theorem rowl_group {M : ℕ} (hM : 142 ≤ M) (F : ℕ → ℕ → ℂ) :
    ∑ l : Cfg (Fin M), ((rowlWt l ^ 2 : ℝ) : ℂ) * F (lead l) (trail l) =
      ∑ a ∈ Finset.range 71, ∑ p ∈ Finset.range 71, (rowlRho M a p : ℂ) * F a p := by
  classical
  have h1 : ∀ a ∈ Finset.range 71, ∀ p ∈ Finset.range 71, (rowlRho M a p : ℂ) * F a p =
      ∑ l : Cfg (Fin M), if lead l = a ∧ trail l = p then ((rowlWt l ^ 2 : ℝ) : ℂ) * F a p else 0 := by
    intro a ha p hp
    rw [Finset.mem_range] at ha hp
    rw [rowlRho, ← class_sum hM (by omega) (by omega), Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : WinLegal l
    · by_cases h2 : lead l = a ∧ trail l = p
      · rw [ite_eq_left ⟨hl, h2⟩, ite_eq_left h2, rowlWt_legal hl]
      · rw [ite_eq_right fun hc => h2 hc.2, ite_eq_right h2, Complex.ofReal_zero, zero_mul]
    · rw [ite_eq_right fun hc => hl hc.1, rowlWt_illegal hl]
      simp
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (h1 a ha)]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : WinLegal l
  · have h2 := lead_le (by omega) hl
    have h3 := trail_le (by omega) hl
    rw [Finset.sum_eq_single (lead l), Finset.sum_eq_single (trail l), ite_eq_left ⟨rfl, rfl⟩]
    · exact fun p _ hp => ite_eq_right fun hc => hp hc.2.symm
    · exact fun hc => absurd (Finset.mem_range.2 (by omega)) hc
    · exact fun a _ ha => Finset.sum_eq_zero fun p _ => ite_eq_right fun hc => ha hc.1.symm
    · exact fun hc => absurd (Finset.mem_range.2 (by omega)) hc
  · rw [rowlWt_illegal hl]
    simp

/-- The value of a center operator between long buffers with outer labels `a` and `b`. -/
noncomputable def rowlN {k : ℕ} (A : Op (Fin k)) (M a b : ℕ) : ℂ :=
  ∑ p ∈ Finset.range 71, ∑ q ∈ Finset.range 71,
    ((rowlRho M a p : ℂ) * (rowlRho M q b : ℂ)) * rowlMid A p q

/-- The form of a center operator as a positive combination over the outer labels. -/
theorem rowl_form_labels {M k : ℕ} (hM : 142 ≤ M) (A : Op (Fin k)) {g : Vec (Fin (M + k + M))}
    {G : ℕ → ℕ → ℂ} (h : ∀ l c r, g (Fin.append (Fin.append l c) r) =
        ((rowlWt l * rowlWt r : ℝ) : ℂ) * (rowlAmp (trail l) (lead r) c : ℂ) *
          G (lead l) (trail r)) :
    star g ⬝ᵥ (push (rowlCtr M k) A *ᵥ g) = ∑ a ∈ Finset.range 71, ∑ b ∈ Finset.range 71,
      ((‖G a b‖ ^ 2 : ℝ) : ℂ) * rowlN A M a b := by
  rw [rowl_form A h]
  have h1 : ∀ a p : ℕ, ∑ r : Cfg (Fin M), ((rowlWt r ^ 2 : ℝ) : ℂ) *
      (((‖G a (trail r)‖ ^ 2 : ℝ) : ℂ) * rowlMid A p (lead r)) =
      ∑ q ∈ Finset.range 71, ∑ b ∈ Finset.range 71, (rowlRho M q b : ℂ) *
        (((‖G a b‖ ^ 2 : ℝ) : ℂ) * rowlMid A p q) := fun a p =>
    rowl_group hM fun q b => ((‖G a b‖ ^ 2 : ℝ) : ℂ) * rowlMid A p q
  simp only [h1]
  rw [rowl_group hM fun a p => ∑ q ∈ Finset.range 71, ∑ b ∈ Finset.range 71, (rowlRho M q b : ℂ) *
        (((‖G a b‖ ^ 2 : ℝ) : ℂ) * rowlMid A p q)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [rowlN, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  ring

/-! ### Long buffers -/

theorem rowlRho_tendsto (a b : ℕ) :
    Filter.Tendsto (fun M => rowlRho M a b) Filter.atTop (nhds (1 / 141)) := by
  have h1 := ((renew_tendsto (L := 70) (by norm_num)).comp
    (Filter.tendsto_sub_atTop_nat (1 + a + b))).div_const 2
  have h2 : (2 / (2 * ((70 : ℕ) : ℝ) + 1)) / 2 = 1 / 141 := by norm_num
  rw [h2] at h1
  refine h1.congr fun M => ?_
  rw [Function.comp_apply, rowlRho, show M - (1 + a + b) = M - 1 - a - b by omega]

/-- The sum of the center values over all labels at the two cuts. -/
noncomputable def rowlS {k : ℕ} (A : Op (Fin k)) : ℂ :=
  ∑ p ∈ Finset.range 71, ∑ q ∈ Finset.range 71, rowlMid A p q

theorem rowlN_tendsto {k : ℕ} (A : Op (Fin k)) (a b : ℕ) :
    Filter.Tendsto (fun M => rowlN A M a b) Filter.atTop
      (nhds (((1 / 141 : ℝ) : ℂ) * ((1 / 141 : ℝ) : ℂ) * rowlS A)) := by
  simp only [rowlS, Finset.mul_sum]
  refine tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => ?_
  exact (((Complex.continuous_ofReal.tendsto _).comp (rowlRho_tendsto a p)).mul
    ((Complex.continuous_ofReal.tendsto _).comp (rowlRho_tendsto q b))).mul_const _

theorem rowlMid_one {k : ℕ} (p q : ℕ) :
    rowlMid (1 : Op (Fin k)) p q = ((∑ c : Cfg (Fin k), rowlAmp p q c ^ 2 : ℝ) : ℂ) := by
  rw [rowlMid, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · rw [Matrix.one_apply_eq]
    push_cast
    ring
  · intro c' _ hc
    rw [Matrix.one_apply_ne hc.symm, zero_mul, mul_zero]
  · exact fun hc => absurd (Finset.mem_univ c) hc

/-- The normalization of the center is a positive number. -/
theorem rowlS_one_pos {k : ℕ} (hk : 5000 ≤ k) :
    ∃ r : ℝ, 0 < r ∧ rowlS (1 : Op (Fin k)) = (r : ℂ) := by
  refine ⟨∑ p ∈ Finset.range 71, ∑ q ∈ Finset.range 71, ∑ c : Cfg (Fin k), rowlAmp p q c ^ 2,
    ?_, ?_⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    obtain ⟨c, hc, -, -⟩ := rowc_fill (d := d) (by omega)
    have h1 := lead_le (by omega) hc
    have h2 := trail_le (by omega) hc
    have h3 : 0 < rowlAmp (70 - lead c) (70 - trail c) c := by
      rw [rowlAmp, ite_eq_left ⟨Or.inr (by omega), Or.inr (by omega)⟩, rowlWt_legal hc]
      exact rowc_weight_pos c
    refine Finset.sum_pos' (fun p _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg
      fun c _ => sq_nonneg _) ⟨70 - lead c, Finset.mem_range.2 (by omega), ?_⟩
    refine Finset.sum_pos' (fun q _ => Finset.sum_nonneg
      fun c _ => sq_nonneg _) ⟨70 - trail c, Finset.mem_range.2 (by omega), ?_⟩
    exact Finset.sum_pos' (fun c _ => sq_nonneg _) ⟨c, Finset.mem_univ c, by positivity⟩
  · rw [rowlS]
    push_cast
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [rowlMid_one]
    push_cast
    rfl

/-- In every vector of a long window space a center operator has nearly the same mean value. -/
theorem rowl_window {k : ℕ} (hk : 5000 ≤ k) (A : Op (Fin k)) : ∃ α : ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ g ∈ windowSpace (M + k + M),
      ‖star g ⬝ᵥ (push (rowlCtr M k) A *ᵥ g) - α * (star g ⬝ᵥ g)‖ ≤ ε * (star g ⬝ᵥ g).re := by
  obtain ⟨r, hr, hr1⟩ := rowlS_one_pos hk
  refine ⟨rowlS A / rowlS (1 : Op (Fin k)), fun ε hε => ?_⟩
  set α := rowlS A / rowlS (1 : Op (Fin k)) with hα
  have hr0 : rowlS (1 : Op (Fin k)) ≠ 0 := by
    rw [hr1]; exact_mod_cast hr.ne'
  have h1 : ∀ a b : ℕ, ∀ᶠ M in Filter.atTop,
      ‖rowlN A M a b - α * rowlN (1 : Op (Fin k)) M a b‖ < ε * (rowlN (1 : Op (Fin k)) M a b).re := by
    intro a b
    have h2 := ((rowlN_tendsto A a b).sub ((rowlN_tendsto (1 : Op (Fin k)) a b).const_mul α)).norm
    have h3 := (((Complex.continuous_re.tendsto _).comp
      (rowlN_tendsto (1 : Op (Fin k)) a b)).const_mul ε)
    refine h2.eventually_lt h3 ?_
    have h4 : ((1 / 141 : ℝ) : ℂ) * ((1 / 141 : ℝ) : ℂ) * rowlS A -
        α * (((1 / 141 : ℝ) : ℂ) * ((1 / 141 : ℝ) : ℂ) * rowlS (1 : Op (Fin k))) = 0 := by
      rw [hα]
      field_simp
      ring
    rw [h4, norm_zero, hr1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  have h2 : ∀ᶠ M in Filter.atTop, ∀ a ∈ Finset.range 71, ∀ b ∈ Finset.range 71,
      ‖rowlN A M a b - α * rowlN (1 : Op (Fin k)) M a b‖ < ε * (rowlN (1 : Op (Fin k)) M a b).re :=
    (Filter.eventually_all_finset _).2 fun a _ => (Filter.eventually_all_finset _).2 fun b _ => h1 a b
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 h2
  refine ⟨max M₀ 142, fun M hM g hg => ?_⟩
  obtain ⟨G, hG⟩ := rowl_vec ((le_max_right _ _).trans hM) (by omega) hg
  have h3 := hM₀ M ((le_max_left _ _).trans hM)
  have h4 := rowl_form_labels ((le_max_right _ _).trans hM) A hG
  have h5 := rowl_form_labels ((le_max_right _ _).trans hM) (1 : Op (Fin k)) hG
  rw [push_one (rowlCtr_injective M k), Matrix.one_mulVec] at h5
  rw [h4, h5, Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.re_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.re_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  rw [Complex.re_ofReal_mul]
  have h6 : ((‖G a b‖ ^ 2 : ℝ) : ℂ) * rowlN A M a b -
      α * (((‖G a b‖ ^ 2 : ℝ) : ℂ) * rowlN (1 : Op (Fin k)) M a b) =
      ((‖G a b‖ ^ 2 : ℝ) : ℂ) * (rowlN A M a b - α * rowlN (1 : Op (Fin k)) M a b) := by ring
  rw [h6, norm_mul, Complex.norm_of_nonneg (sq_nonneg _)]
  calc ‖G a b‖ ^ 2 * ‖rowlN A M a b - α * rowlN (1 : Op (Fin k)) M a b‖
      ≤ ‖G a b‖ ^ 2 * (ε * (rowlN (1 : Op (Fin k)) M a b).re) :=
        mul_le_mul_of_nonneg_left (h3 a ha b hb).le (sq_nonneg _)
    _ = _ := by ring

/-! ### Slices on long intervals of the ring -/

/-- The interval of `m` sites that starts at `y`. -/
def rowlEmb (n m : ℕ) (y : ZMod n) : Fin m → ZMod n := fun i => y + ((i : ℕ) : ZMod n)

theorem rowlEmb_injective {n m : ℕ} [NeZero n] (hm : m ≤ n) (y : ZMod n) :
    Function.Injective (rowlEmb n m y) := ringEmb_injective hm y

theorem rowl_glue_snoc {n m : ℕ} [NeZero n] (hm : m + 1 ≤ n) (y : ZMod n) (s : Cfg (ZMod n))
    (v : Cfg (Fin m)) (b : Fin 2) :
    glue (rowlEmb n (m + 1) y) s (Fin.snoc v b : Cfg (Fin (m + 1))) =
      glue (rowlEmb n m y) (Function.update s (y + (m : ZMod n)) b) v := by
  have hi := rowlEmb_injective hm y
  have h1 : (glue (rowlEmb n (m + 1) y) s (Fin.snoc v b : Cfg (Fin (m + 1)))) ∘ rowlEmb n m y = v := by
    funext i
    have := glue_apply hi s (Fin.snoc v b : Cfg (Fin (m + 1))) i.castSucc
    rw [Fin.snoc_castSucc] at this
    exact this
  conv_rhs => rw [← h1]
  refine (glue_eq (rowlEmb_injective (by omega) y) fun z hz => ?_).symm
  by_cases h2 : z = y + (m : ZMod n)
  · subst h2
    have := glue_apply hi s (Fin.snoc v b : Cfg (Fin (m + 1))) (Fin.last m)
    rw [Fin.snoc_last] at this
    rw [Function.update_self]
    exact this.symm
  · rw [Function.update_of_ne h2, glue_of_notMem]
    rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact h2 rfl
    | cast i => exact hz ⟨i, rfl⟩

theorem rowl_glue_cons {n m : ℕ} [NeZero n] (hm : m + 1 ≤ n) (y : ZMod n) (s : Cfg (ZMod n))
    (v : Cfg (Fin m)) (b : Fin 2) :
    glue (rowlEmb n (m + 1) y) s (Fin.cons b v : Cfg (Fin (m + 1))) =
      glue (rowlEmb n m (y + 1)) (Function.update s y b) v := by
  have hi := rowlEmb_injective hm y
  have h0 : ∀ i : Fin m, rowlEmb n (m + 1) y i.succ = rowlEmb n m (y + 1) i := by
    intro i
    simp only [rowlEmb, Fin.val_succ]
    push_cast
    ring
  have h00 : rowlEmb n (m + 1) y 0 = y := by simp [rowlEmb]
  have h1 : (glue (rowlEmb n (m + 1) y) s (Fin.cons b v : Cfg (Fin (m + 1)))) ∘
      rowlEmb n m (y + 1) = v := by
    funext i
    have := glue_apply hi s (Fin.cons b v : Cfg (Fin (m + 1))) i.succ
    rw [Fin.cons_succ, h0] at this
    exact this
  conv_rhs => rw [← h1]
  refine (glue_eq (rowlEmb_injective (by omega) (y + 1)) fun z hz => ?_).symm
  by_cases h2 : z = y
  · subst h2
    have := glue_apply hi s (Fin.cons b v : Cfg (Fin (m + 1))) 0
    rw [Fin.cons_zero, h00] at this
    rw [Function.update_self]
    exact this.symm
  · rw [Function.update_of_ne h2, glue_of_notMem]
    rintro ⟨i, rfl⟩
    induction i using Fin.cases with
    | zero => exact h2 h00
    | succ i => exact hz ⟨i, (h0 i).symm⟩

/-- If all window penalties inside a long interval kill a vector, all slices on the interval are
window vectors. -/
theorem rowl_extend {n w : ℕ} [NeZero n]
    (hw : ∀ s, w ≤ s → ∀ f : Vec (Fin (s + 1)),
      (∀ b : Fin 2, (fun v : Cfg (Fin s) => f (Fin.snoc v b)) ∈ windowSpace s) →
      (∀ b : Fin 2, (fun v : Cfg (Fin s) => f (Fin.cons b v)) ∈ windowSpace s) →
      f ∈ windowSpace (s + 1)) {N : ℕ} (hN : N ≤ n) (x₀ : ZMod n) {f : Vec (ZMod n)}
    (h : ∀ j : ℕ, j + w ≤ N → ringTerm (rowPen w) (x₀ + (j : ZMod n)) *ᵥ f = 0) (d : ℕ) :
    ∀ j : ℕ, j + (w + d) ≤ N → ∀ s : Cfg (ZMod n),
      (fun v : Cfg (Fin (w + d)) => f (glue (rowlEmb n (w + d) (x₀ + (j : ZMod n))) s v)) ∈
        windowSpace (w + d) := by
  induction d with
  | zero =>
    intro j hj s
    have h1 := h j hj
    rw [ringTerm, push_mulVec_eq_zero (ringEmb_injective (by omega) _)] at h1
    exact ((rowPen_spec w).2.2 _).1 (h1 s)
  | succ d ih =>
    intro j hj s
    refine hw (w + d) (by omega)
      (fun v : Cfg (Fin (w + d + 1)) => f (glue (rowlEmb n (w + d + 1) (x₀ + (j : ZMod n))) s v))
      (fun b => ?_) fun b => ?_
    · simp only [rowl_glue_snoc (show w + d + 1 ≤ n by omega)]
      exact ih j (by omega) _
    · simp only [rowl_glue_cons (show w + d + 1 ≤ n by omega)]
      have h1 := ih (j + 1) (by omega) (Function.update s (x₀ + (j : ZMod n)) b)
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at h1
      exact h1

/-! ### From slices to vectors and to positive matrices -/

/-- Summing over all slices counts each configuration equally often. -/
theorem rowl_average {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    {e : X → W} (he : Function.Injective e) (F : Cfg W → ℂ) :
    ∑ s : Cfg W, ∑ u : Cfg X, F (glue e s u) = (Fintype.card (Cfg X) : ℂ) * ∑ s, F s := by
  have hinv : Function.Involutive
      (fun p : Cfg W × Cfg X => ((glue e p.1 p.2, p.1 ∘ e) : Cfg W × Cfg X)) := by
    rintro ⟨s, u⟩
    simp only [glue_glue he, glue_self he, glue_comp he]
  rw [← Fintype.sum_prod_type' fun s u => F (glue e s u),
    ← Equiv.sum_comp (hinv.toPerm _) fun p : Cfg W × Cfg X => F (glue e p.1 p.2)]
  have h1 : ∀ p : Cfg W × Cfg X, F (glue e (hinv.toPerm _ p).1 (hinv.toPerm _ p).2) = F p.1 := by
    rintro ⟨s, u⟩
    change F (glue e (glue e s u) (s ∘ e)) = F s
    rw [glue_glue he, glue_self he]
  rw [Finset.sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

theorem rowl_slices {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    {e : X → W} (he : Function.Injective e) (B : Op X) (f : Vec W) :
    ∑ s : Cfg W, star (fun u => f (glue e s u)) ⬝ᵥ (B *ᵥ fun u => f (glue e s u)) =
      (Fintype.card (Cfg X) : ℂ) * (star f ⬝ᵥ (push e B *ᵥ f)) := by
  rw [dotProduct, ← rowl_average he fun s => star f s * (push e B *ᵥ f) s]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
  rw [push_mulVec he, glue_comp he]
  simp only [glue_glue he]
  rfl

/-- A bound for all slices is a bound for the vector. -/
theorem rowl_bound_vec {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    {e : X → W} (he : Function.Injective e) (B : Op X) (f : Vec W) (α : ℂ) (ε : ℝ)
    (h : ∀ s : Cfg W, ‖star (fun u => f (glue e s u)) ⬝ᵥ (B *ᵥ fun u => f (glue e s u)) -
      α * (star (fun u => f (glue e s u)) ⬝ᵥ fun u => f (glue e s u))‖ ≤
      ε * (star (fun u => f (glue e s u)) ⬝ᵥ fun u => f (glue e s u)).re) :
    ‖star f ⬝ᵥ (push e B *ᵥ f) - α * (star f ⬝ᵥ f)‖ ≤ ε * (star f ⬝ᵥ f).re := by
  have h1 := rowl_slices he B f
  have h2 := rowl_slices he (1 : Op X) f
  simp only [push_one he, Matrix.one_mulVec] at h2
  have hc : (0 : ℝ) < (Fintype.card (Cfg X) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h3 := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun s _ => h s)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, ← Finset.mul_sum, ← Complex.re_sum, h2,
    mul_left_comm α, ← mul_sub, norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul, mul_left_comm ε] at h3
  exact le_of_mul_le_mul_left h3 hc

/-- The trace against `Bᴴ * B` is a sum of forms. -/
theorem rowl_trace {m : Type*} [Fintype m] [DecidableEq m] (B P : Matrix m m ℂ) :
    (Bᴴ * B * P).trace = ∑ r, star (star (B r)) ⬝ᵥ (P *ᵥ star (B r)) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [star_star, Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

theorem row_local : ∃ w₀ : ℕ, ∀ w, w₀ ≤ w → ∀ (k : ℕ) (A : Op (Fin k)), ∃ a : ℂ, ∀ ε > 0,
    ∃ m n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → ∀ (x : ZMod n) (D : Op (ZMod n)), D.PosSemidef →
      (∀ j : ℤ, |j| ≤ m → (D * ringTerm (rowPen w) (x + (j : ZMod n))).trace = 0) →
      ‖(D * ringTerm A x).trace - a * D.trace‖ ≤ ε * ‖D.trace‖ := by
  obtain ⟨w₀, hw₀⟩ := windowSpace_glue
  refine ⟨w₀, fun w hw k A => ?_⟩
  obtain ⟨α, hα⟩ := rowl_window (k := k + 5000) (by omega) (push (Fin.castAdd 5000) A)
  refine ⟨α, fun ε hε => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hα ε hε
  obtain ⟨M, hM1, hM2⟩ : ∃ M, M₀ ≤ M ∧ w ≤ M := ⟨max M₀ w, le_max_left _ _, le_max_right _ _⟩
  refine ⟨M + (k + 5000), M + (k + 5000) + M, fun n _ hn x D hD hP => ?_⟩
  obtain ⟨B, rfl⟩ := exists_factor hD
  set x₀ : ZMod n := x - (M : ZMod n) with hx₀
  have he := rowlEmb_injective hn x₀
  -- the operator at `x` is a center operator of the long interval
  have hA : ringTerm A x =
      push (rowlEmb n (M + (k + 5000) + M) x₀) (push (rowlCtr M (k + 5000)) (push (Fin.castAdd 5000) A)) := by
    rw [push_push (rowlCtr_injective M _) he,
      push_push (Fin.castAdd_injective k 5000) (he.comp (rowlCtr_injective M _)), ringTerm]
    congr 1
    funext i
    simp only [Function.comp_apply, rowlEmb, rowlCtr, Fin.val_castAdd, Fin.val_natAdd, hx₀]
    push_cast
    ring
  -- each row of the factor is killed by the penalties inside the interval
  have hkill : ∀ r, ∀ j : ℕ, j + w ≤ M + (k + 5000) + M →
      ringTerm (rowPen w) (x₀ + (j : ZMod n)) *ᵥ star (B r) = 0 := by
    intro r j hj
    have h1 := hP ((j : ℤ) - (M : ℤ)) (by rw [abs_le]; push_cast; omega)
    have h2 : x + (((j : ℤ) - (M : ℤ) : ℤ) : ZMod n) = x₀ + (j : ZMod n) := by
      rw [hx₀]; push_cast; ring
    rw [h2, rowl_trace] at h1
    have h3 : (ringTerm (rowPen w) (x₀ + (j : ZMod n))).PosSemidef :=
      push_posSemidef (ringEmb_injective (by omega) _)
        (projection_posSemidef (rowPen_spec w).1 (rowPen_spec w).2.1)
    refine PosSemidef.mulVec_eq_zero h3 ?_
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ => h3.dotProduct_mulVec_nonneg _).1 h1 r
      (Finset.mem_univ r)
  -- the bound for each row
  have hrow : ∀ r, ‖star (star (B r)) ⬝ᵥ (ringTerm A x *ᵥ star (B r)) -
      α * (star (star (B r)) ⬝ᵥ star (B r))‖ ≤ ε * (star (star (B r)) ⬝ᵥ star (B r)).re := by
    intro r
    rw [hA]
    refine rowl_bound_vec he _ _ α ε fun s => hM₀ M hM1 _ ?_
    obtain ⟨d, hd⟩ : ∃ d, M + (k + 5000) + M = w + d := ⟨M + (k + 5000) + M - w, by omega⟩
    have h1 := rowl_extend (fun s hs => hw₀ s (hw.trans hs)) hn x₀ (hkill r) d 0 (by omega) s
    rw [Nat.cast_zero, add_zero] at h1
    rw [hd]
    exact h1
  have htr : (Bᴴ * B).trace = ∑ r, star (star (B r)) ⬝ᵥ star (B r) := by
    have := rowl_trace B 1
    simpa only [Matrix.mul_one, Matrix.one_mulVec] using this
  rw [rowl_trace, htr, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => hrow r).trans ?_)
  rw [← Finset.mul_sum, ← Complex.re_sum]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hε.le

end SpinLiquid
