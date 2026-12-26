-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.RowDefs
public import SpinLiquid.Proofs.Renewal

/-! # Class sums of window words, joining and cutting windows -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

/-! ### Positions of the ones -/

/-- Position `i` of the word carries a one. -/
def rowcOn {m : ℕ} (v : Cfg (Fin m)) (i : ℕ) : Prop := ∃ h : i < m, v ⟨i, h⟩ = 1

theorem rowc_zero_iff (x : Fin 2) : x = 0 ↔ ¬ x = 1 := by omega

theorem rowcOn_lt {m : ℕ} {v : Cfg (Fin m)} {i : ℕ} (h : rowcOn v i) : i < m := h.1

theorem rowcOn_coe {m : ℕ} {v : Cfg (Fin m)} (i : Fin m) : rowcOn v i ↔ v i = 1 :=
  ⟨fun h => h.2, fun h => ⟨i.2, h⟩⟩

theorem rowc_ext {m : ℕ} {v v' : Cfg (Fin m)} (h : ∀ i, rowcOn v i ↔ rowcOn v' i) : v = v' := by
  funext i
  have h1 := h i
  rw [rowcOn_coe, rowcOn_coe] at h1
  omega

/-- Legality in terms of the positions of the ones. -/
theorem rowc_legal_iff {m : ℕ} {v : Cfg (Fin m)} : WinLegal v ↔
    (∀ i j, rowcOn v i → rowcOn v j → i < j → i + 70 ≤ j) ∧
    ∀ i, i + 70 < m → ∃ j, i ≤ j ∧ j ≤ i + 70 ∧ rowcOn v j := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
    · by_contra hc
      have h3 := h1 ⟨i, hi.1⟩ ⟨j, hj.1⟩ hi.2 hij (by simp only; omega)
      rw [rowc_zero_iff] at h3
      exact h3 hj.2
    · obtain ⟨j, hj1, hj2, hj3⟩ := h2 i hi
      exact ⟨j, hj1, hj2, j.2, hj3⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hij hj => ?_, fun i hi => ?_⟩
    · rw [rowc_zero_iff]
      intro hc
      have := h1 i j ((rowcOn_coe i).2 hi) ((rowcOn_coe j).2 hc) hij
      omega
    · obtain ⟨j, hj1, hj2, hj3⟩ := h2 i hi
      exact ⟨⟨j, hj3.1⟩, hj1, hj2, hj3.2⟩

/-- The number of leading zeros is the position of the first one. -/
theorem rowc_lead_eq {m : ℕ} {v : Cfg (Fin m)} {a : ℕ} (ha : rowcOn v a)
    (h : ∀ i, rowcOn v i → a ≤ i) : lead v = a := by
  classical
  have h1 : (Finset.univ.filter fun i : Fin m => ∀ j ≤ i, v j = 0) = Finset.Iio ⟨a, ha.1⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
    constructor
    · intro hi
      by_contra hc
      have := hi ⟨a, ha.1⟩ (by rw [Fin.le_def]; simp only; omega)
      rw [rowc_zero_iff] at this
      exact this ha.2
    · intro hi j hj
      rw [rowc_zero_iff]
      intro hc
      have := h j ((rowcOn_coe j).2 hc)
      rw [Fin.le_def] at hj
      omega
  unfold lead
  convert congrArg Finset.card h1 using 1
  rw [Fin.card_Iio]

/-- The number of trailing zeros is given by the position of the last one. -/
theorem rowc_trail_eq {m : ℕ} {v : Cfg (Fin m)} {e : ℕ} (he : rowcOn v e)
    (h : ∀ i, rowcOn v i → i ≤ e) : trail v = m - 1 - e := by
  classical
  have h1 : (Finset.univ.filter fun i : Fin m => ∀ j ≥ i, v j = 0) = Finset.Ioi ⟨e, he.1⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def]
    constructor
    · intro hi
      by_contra hc
      have := hi ⟨e, he.1⟩ (by rw [ge_iff_le, Fin.le_def]; simp only; omega)
      rw [rowc_zero_iff] at this
      exact this he.2
    · intro hi j hj
      rw [rowc_zero_iff]
      intro hc
      have := h j ((rowcOn_coe j).2 hc)
      rw [ge_iff_le, Fin.le_def] at hj
      omega
  unfold trail
  convert congrArg Finset.card h1 using 1
  rw [Fin.card_Ioi]

theorem rowc_first {m : ℕ} {v : Cfg (Fin m)} (h : ∃ i, rowcOn v i) :
    rowcOn v (lead v) ∧ ∀ i, rowcOn v i → lead v ≤ i := by
  classical
  have h1 := Nat.find_spec h
  have h2 : ∀ i, rowcOn v i → Nat.find h ≤ i := fun i hi => Nat.find_min' h hi
  rw [rowc_lead_eq h1 h2]
  exact ⟨h1, h2⟩

theorem rowc_last {m : ℕ} {v : Cfg (Fin m)} (h : ∃ i, rowcOn v i) :
    ∃ e, rowcOn v e ∧ (∀ i, rowcOn v i → i ≤ e) ∧ trail v = m - 1 - e := by
  classical
  obtain ⟨i, hi⟩ := h
  have h1 := Nat.findGreatest_spec (P := rowcOn v) (n := m) hi.1.le hi
  have h2 : ∀ i, rowcOn v i → i ≤ Nat.findGreatest (rowcOn v) m :=
    fun i hi => Nat.le_findGreatest hi.1.le hi
  exact ⟨_, h1, h2, rowc_trail_eq h1 h2⟩

theorem rowc_exists {m : ℕ} (hm : 71 ≤ m) {v : Cfg (Fin m)} (hv : WinLegal v) :
    ∃ i, rowcOn v i := by
  obtain ⟨j, -, -, hj⟩ := (rowc_legal_iff.1 hv).2 0 (by omega)
  exact ⟨j, hj⟩

theorem lead_le {m : ℕ} (hm : 71 ≤ m) {v : Cfg (Fin m)} (hv : WinLegal v) : lead v ≤ 70 := by
  obtain ⟨j, -, hj, hj'⟩ := (rowc_legal_iff.1 hv).2 0 (by omega)
  have := (rowc_first ⟨j, hj'⟩).2 j hj'
  omega

theorem trail_le {m : ℕ} (hm : 71 ≤ m) {v : Cfg (Fin m)} (hv : WinLegal v) : trail v ≤ 70 := by
  obtain ⟨j, hj, -, hj'⟩ := (rowc_legal_iff.1 hv).2 (m - 71) (by omega)
  obtain ⟨e, -, he, h⟩ := rowc_last ⟨j, hj'⟩
  have := he j hj'
  omega

/-! ### Weights -/

theorem rowc_weight_prod {m : ℕ} (v : Cfg (Fin m)) :
    winWeight v = ∏ i, if v i = 1 then (Real.sqrt 2)⁻¹ else 1 := by
  rw [winWeight, ← Finset.prod_filter, Finset.prod_const]

theorem rowc_weight_pos {m : ℕ} (v : Cfg (Fin m)) : 0 < winWeight v := by
  unfold winWeight; positivity

/-- Setting one more bit costs a factor two in the squared weight. -/
theorem rowc_weight_update {m : ℕ} (v : Cfg (Fin m)) (e : Fin m) (he : v e = 1) :
    winWeight v ^ 2 = winWeight (Function.update v e 0) ^ 2 / 2 := by
  rw [rowc_weight_prod, rowc_weight_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
    ← Finset.mul_prod_erase _ (fun i => if Function.update v e 0 i = 1 then _ else _)
      (Finset.mem_univ e)]
  have h1 : ∏ x ∈ Finset.univ.erase e,
      (if Function.update v e 0 x = 1 then (Real.sqrt 2)⁻¹ else 1) =
      ∏ x ∈ Finset.univ.erase e, if v x = 1 then (Real.sqrt 2)⁻¹ else 1 :=
    Finset.prod_congr rfl fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [h1, Function.update_self, he]
  have h2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [ite_true, mul_pow, h2]
  norm_num
  ring

/-! ### The class sums -/

theorem rowcOn_update_zero {m : ℕ} (v : Cfg (Fin m)) {e : ℕ} (he : e < m) (i : ℕ) :
    rowcOn (Function.update v ⟨e, he⟩ 0) i ↔ rowcOn v i ∧ i ≠ e := by
  unfold rowcOn
  by_cases h : i = e
  · subst h; simp
  · simp [h]

theorem rowcOn_update_one {m : ℕ} (v : Cfg (Fin m)) {e : ℕ} (he : e < m) (i : ℕ) :
    rowcOn (Function.update v ⟨e, he⟩ 1) i ↔ rowcOn v i ∨ i = e := by
  unfold rowcOn
  by_cases h : i = e
  · subst h; simp [he]
  · simp [h]

/-- Words with first one at `a`, last one at `e`, and legal distances in between. -/
def rowcPat {m : ℕ} (a e : ℕ) (v : Cfg (Fin m)) : Prop :=
  rowcOn v a ∧ rowcOn v e ∧ (∀ i, rowcOn v i → a ≤ i ∧ i ≤ e) ∧
  (∀ i j, rowcOn v i → rowcOn v j → i < j → i + 70 ≤ j) ∧
  ∀ i, a ≤ i → i ≤ e → ∃ j, i ≤ j ∧ j ≤ i + 70 ∧ rowcOn v j

theorem rowcPat_iff {m : ℕ} (hm : 142 ≤ m) {a b : ℕ} (ha : a ≤ 70) (hb : b ≤ 70)
    (v : Cfg (Fin m)) :
    WinLegal v ∧ lead v = a ∧ trail v = b ↔ rowcPat a (m - 1 - b) v := by
  constructor
  · rintro ⟨hv, rfl, h2⟩
    obtain ⟨h3, h4⟩ := rowc_first (rowc_exists (by omega) hv)
    obtain ⟨e, h5, h6, h7⟩ := rowc_last (rowc_exists (by omega) hv)
    have h8 := h5.1
    have h9 : m - 1 - b = e := by omega
    rw [h9]
    rw [rowc_legal_iff] at hv
    refine ⟨h3, h5, fun i hi => ⟨h4 i hi, h6 i hi⟩, hv.1, fun i _ hi => ?_⟩
    by_cases h : i + 70 < m
    · exact hv.2 i h
    · exact ⟨e, hi, by omega, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨rowc_legal_iff.2 ⟨h4, fun i hi => ?_⟩, rowc_lead_eq h1 fun i hi => (h3 i hi).1, ?_⟩
    · by_cases h : a ≤ i
      · exact h5 i h (by omega)
      · exact ⟨a, by omega, by omega, h1⟩
    · rw [rowc_trail_eq h2 fun i hi => (h3 i hi).2]
      omega

open Classical in
/-- Removing the last tile, of length `δ`. -/
theorem rowc_shift {m a e δ : ℕ} (hδ : δ = 70 ∨ δ = 71) (h : a + δ ≤ e) (he : e < m) :
    ∑ v ∈ Finset.univ.filter (fun v : Cfg (Fin m) => rowcPat a e v ∧ rowcOn v (e - δ)),
      winWeight v ^ 2 =
    (∑ v ∈ Finset.univ.filter (fun v : Cfg (Fin m) => rowcPat a (e - δ) v), winWeight v ^ 2) / 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_nbij' (fun v => Function.update v ⟨e, he⟩ 0)
    (fun v => Function.update v ⟨e, he⟩ 1) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (rowcOn_update_zero v he a).2 ⟨h1, by omega⟩
    · exact (rowcOn_update_zero v he _).2 ⟨h6, by omega⟩
    · intro i hi
      rw [rowcOn_update_zero] at hi
      have h7 := h3 i hi.1
      refine ⟨h7.1, ?_⟩
      by_contra hc
      have h8 := h4 _ _ h6 hi.1 (by omega)
      have h9 := h4 _ _ hi.1 h2 (by omega)
      omega
    · intro i j hi hj
      rw [rowcOn_update_zero] at hi hj
      exact h4 i j hi.1 hj.1
    · intro i hi hi'
      obtain ⟨j, hj1, hj2, hj3⟩ := h5 i hi (by omega)
      by_cases hje : j = e
      · exact ⟨e - δ, hi', by omega, (rowcOn_update_zero v he _).2 ⟨h6, by omega⟩⟩
      · exact ⟨j, hj1, hj2, (rowcOn_update_zero v he _).2 ⟨hj3, hje⟩⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hv
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, (rowcOn_update_one v he _).2 (Or.inl h2)⟩
    · exact (rowcOn_update_one v he a).2 (Or.inl h1)
    · exact (rowcOn_update_one v he e).2 (Or.inr rfl)
    · intro i hi
      rw [rowcOn_update_one] at hi
      rcases hi with hi | rfl
      · have := h3 i hi; omega
      · omega
    · intro i j hi hj hij
      rw [rowcOn_update_one] at hi hj
      rcases hi with hi | rfl
      · rcases hj with hj | rfl
        · exact h4 i j hi hj hij
        · have := h3 i hi; omega
      · rcases hj with hj | rfl
        · have := h3 j hj; omega
        · omega
    · intro i hi hi'
      by_cases hie : i ≤ e - δ
      · obtain ⟨j, hj1, hj2, hj3⟩ := h5 i hi hie
        exact ⟨j, hj1, hj2, (rowcOn_update_one v he _).2 (Or.inl hj3)⟩
      · exact ⟨e, hi', by omega, (rowcOn_update_one v he _).2 (Or.inr rfl)⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine rowc_ext fun i => ?_
    rw [rowcOn_update_one, rowcOn_update_zero]
    have := hv.1.2.1
    by_cases hi : i = e
    · subst hi; tauto
    · tauto
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine rowc_ext fun i => ?_
    rw [rowcOn_update_zero, rowcOn_update_one]
    by_cases hi : i = e
    · subst hi
      have : ¬ rowcOn v i := fun hc => by have := hv.2.2.1 i hc; omega
      tauto
    · tauto
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact rowc_weight_update v ⟨e, he⟩ hv.1.2.1.2

/-- Before the last one there is a one at distance 70 or 71, and only one of the two. -/
theorem rowc_prev {m a e : ℕ} (hae : a < e) {v : Cfg (Fin m)} (hv : rowcPat a e v) :
    (a + 70 ≤ e ∧ rowcOn v (e - 70) ∧ ¬ (a + 71 ≤ e ∧ rowcOn v (e - 71))) ∨
    (a + 71 ≤ e ∧ rowcOn v (e - 71) ∧ ¬ (a + 70 ≤ e ∧ rowcOn v (e - 70))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  have h6 := h4 _ _ h1 h2 hae
  have h7 : ¬ (a + 71 ≤ e ∧ rowcOn v (e - 71) ∧ rowcOn v (e - 70)) := by
    rintro ⟨h, h8, h9⟩
    have := h4 _ _ h8 h9 (by omega)
    omega
  by_cases h8 : a + 71 ≤ e
  · obtain ⟨j, hj1, hj2, hj3⟩ := h5 (e - 71) (by omega) (by omega)
    have h9 := h4 _ _ hj3 h2 (by omega)
    have h10 : j = e - 71 ∨ j = e - 70 := by omega
    rcases h10 with rfl | rfl
    · right; tauto
    · left; exact ⟨by omega, hj3, by tauto⟩
  · have h9 : e - 70 = a := by omega
    left
    rw [h9]
    exact ⟨h6, h1, by tauto⟩

open Classical in
/-- The total weight of the words with first one at `a` and last one at `e`. -/
theorem rowc_pat_sum {m : ℕ} (a d : ℕ) (h : a + d < m) :
    ∑ v ∈ Finset.univ.filter (fun v : Cfg (Fin m) => rowcPat a (a + d) v), winWeight v ^ 2 =
      renew 70 d / 2 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | k
    · -- only the word with a single one
      rw [renew_zero, Finset.sum_eq_single (Function.update (fun _ => 0) ⟨a, h⟩ 1)]
      · rw [rowc_weight_update _ ⟨a, h⟩ (Function.update_self ..), Function.update_idem,
          winWeight]
        have h1 : (Finset.univ.filter fun i : Fin m =>
            Function.update (fun _ => (0 : Fin 2)) ⟨a, h⟩ 0 i = 1) = ∅ := by
          refine Finset.filter_eq_empty_iff.2 fun i _ => ?_
          rw [Function.update_apply]
          split_ifs <;> simp
        rw [h1]; simp
      · intro v hv hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine absurd (rowc_ext fun i => ?_) hne
        rw [rowcOn_update_one]
        constructor
        · intro hi; right; have := hv.2.2.1 i hi; omega
        · rintro (hi | rfl)
          · exact absurd hi.2 (by simp)
          · exact hv.1
      · intro hn
        refine absurd ?_ hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h0 : ∀ i, rowcOn (Function.update (fun _ => 0) (⟨a, h⟩ : Fin m) 1) i ↔ i = a := by
          intro i
          rw [rowcOn_update_one]
          constructor
          · rintro (hi | hi)
            · exact absurd hi.2 (by simp)
            · exact hi
          · exact Or.inr
        refine ⟨(h0 _).2 rfl, (h0 _).2 rfl, fun i hi => ?_, fun i j hi hj hij => ?_,
          fun i hi hi' => ⟨a, by omega, by omega, (h0 _).2 rfl⟩⟩
        · rw [h0] at hi; omega
        · rw [h0] at hi hj; omega
    · have h1 : ∑ v ∈ Finset.univ.filter (fun v : Cfg (Fin m) => rowcPat a (a + (k + 1)) v),
          winWeight v ^ 2 =
          (∑ v ∈ Finset.univ.filter (fun v : Cfg (Fin m) => rowcPat a (a + (k + 1)) v ∧
            (a + 70 ≤ a + (k + 1) ∧ rowcOn v (a + (k + 1) - 70))), winWeight v ^ 2) +
          ∑ v ∈ Finset.univ.filter (fun v : Cfg (Fin m) => rowcPat a (a + (k + 1)) v ∧
            (a + 71 ≤ a + (k + 1) ∧ rowcOn v (a + (k + 1) - 71))), winWeight v ^ 2 := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : rowcPat a (a + (k + 1)) v
        · rcases rowc_prev (by omega) hv with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
          · rw [ite_eq_left hv, ite_eq_left ⟨hv, h2, h3⟩, ite_eq_right fun hc => h4 hc.2, add_zero]
          · rw [ite_eq_left hv, ite_eq_right fun hc => h4 hc.2, ite_eq_left ⟨hv, h2, h3⟩, zero_add]
        · rw [ite_eq_right hv, ite_eq_right fun hc => hv hc.1, ite_eq_right fun hc => hv hc.1, add_zero]
      have h2 : ∀ δ, δ = 70 ∨ δ = 71 →
          ∑ v ∈ Finset.univ.filter (fun v : Cfg (Fin m) => rowcPat a (a + (k + 1)) v ∧
            (a + δ ≤ a + (k + 1) ∧ rowcOn v (a + (k + 1) - δ))), winWeight v ^ 2 =
          (if δ ≤ k + 1 then renew 70 (k + 1 - δ) else 0) / 2 / 2 := by
        intro δ hδ
        by_cases h3 : δ ≤ k + 1
        · rw [ite_eq_left h3, ← ih (k + 1 - δ) (by omega) (by omega),
            show a + (k + 1 - δ) = a + (k + 1) - δ by omega,
            ← rowc_shift hδ (by omega) h]
          refine Finset.sum_congr (Finset.filter_congr fun v _ => ?_) fun _ _ => rfl
          have : a + δ ≤ a + (k + 1) := by omega
          tauto
        · rw [ite_eq_right h3, Finset.sum_eq_zero]
          · norm_num
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            omega
      rw [h1, h2 70 (Or.inl rfl), h2 71 (Or.inr rfl), renew_succ (by norm_num)]
      have h3 : (if 71 ≤ k + 1 then renew 70 (k + 1 - 71) else 0) =
          if 70 ≤ k then renew 70 (k - 70) else 0 := by
        by_cases h4 : 70 ≤ k
        · rw [ite_eq_left h4, ite_eq_left (by omega)]; congr 1
        · rw [ite_eq_right h4, ite_eq_right (by omega)]
      rw [h3]
      ring

/-- The total weight of a class of window words is a value of the renewal sequence. -/
theorem class_sum {m : ℕ} (hm : 142 ≤ m) {a b : ℕ} (ha : a ≤ 70) (hb : b ≤ 70) :
    (∑ v : Cfg (Fin m), open Classical in
      if WinLegal v ∧ lead v = a ∧ trail v = b then winWeight v ^ 2 else 0) =
      renew 70 (m - 1 - a - b) / 2 := by
  classical
  rw [← rowc_pat_sum (m := m) a (m - 1 - a - b) (by omega), Finset.sum_filter,
    show a + (m - 1 - a - b) = m - 1 - b by omega]
  exact Finset.sum_congr rfl fun v _ => if_congr (rowcPat_iff hm ha hb v) rfl rfl

/-! ### Joining two windows -/

theorem rowcOn_append {m m' : ℕ} (v : Cfg (Fin m)) (v' : Cfg (Fin m')) (i : ℕ) :
    rowcOn (Fin.append v v') i ↔ rowcOn v i ∨ (m ≤ i ∧ rowcOn v' (i - m)) := by
  by_cases h : i < m
  · have h1 : (⟨i, by omega⟩ : Fin (m + m')) = Fin.castAdd m' ⟨i, h⟩ := rfl
    constructor
    · rintro ⟨h2, h3⟩
      rw [h1, Fin.append_left] at h3
      exact Or.inl ⟨h, h3⟩
    · rintro (⟨h2, h3⟩ | h2)
      · exact ⟨by omega, by rw [h1, Fin.append_left]; exact h3⟩
      · omega
  · constructor
    · rintro ⟨h2, h3⟩
      have h1 : (⟨i, h2⟩ : Fin (m + m')) = Fin.natAdd m ⟨i - m, by omega⟩ := by
        ext; simp only [Fin.natAdd_mk]; omega
      rw [h1, Fin.append_right] at h3
      exact Or.inr ⟨by omega, by omega, h3⟩
    · rintro (h2 | ⟨h2, h3, h4⟩)
      · exact absurd h2.1 h
      · have h1 : (⟨i, by omega⟩ : Fin (m + m')) = Fin.natAdd m ⟨i - m, by omega⟩ := by
          ext; simp only [Fin.natAdd_mk]; omega
        exact ⟨by omega, by rw [h1, Fin.append_right]; exact h4⟩

theorem rowc_weight_append {m m' : ℕ} (v : Cfg (Fin m)) (v' : Cfg (Fin m')) :
    winWeight (Fin.append v v') = winWeight v * winWeight v' := by
  simp only [rowc_weight_prod, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem rowc_lead_append {m m' : ℕ} (v : Cfg (Fin m)) (v' : Cfg (Fin m'))
    (h : ∃ i, rowcOn v i) : lead (Fin.append v v') = lead v := by
  obtain ⟨h1, h2⟩ := rowc_first h
  refine rowc_lead_eq ((rowcOn_append ..).2 (Or.inl h1)) fun i hi => ?_
  rcases (rowcOn_append ..).1 hi with hi | hi
  · exact h2 i hi
  · have := h1.1; omega

/-- Joining two windows: legality is legality of both parts and one condition at the cut. -/
theorem append_spec {m m' : ℕ} (hm : 142 ≤ m) (hm' : 142 ≤ m') (v : Cfg (Fin m))
    (v' : Cfg (Fin m')) :
    (WinLegal (Fin.append v v') ↔ WinLegal v ∧ WinLegal v' ∧
      (trail v + lead v' = 69 ∨ trail v + lead v' = 70)) ∧
    (WinLegal v → lead (Fin.append v v') = lead v) ∧
    (WinLegal v' → trail (Fin.append v v') = trail v') ∧
    winWeight (Fin.append v v') = winWeight v * winWeight v' := by
  refine ⟨⟨fun h => ?_, ?_⟩, fun h => rowc_lead_append v v' (rowc_exists (by omega) h),
    fun h => ?_, rowc_weight_append v v'⟩
  · rw [rowc_legal_iff] at h
    obtain ⟨h1, h2⟩ := h
    simp only [rowcOn_append] at h1 h2
    have hv : WinLegal v := by
      refine rowc_legal_iff.2 ⟨fun i j hi hj => h1 i j (Or.inl hi) (Or.inl hj), fun i hi => ?_⟩
      obtain ⟨j, hj1, hj2, hj3⟩ := h2 i (by omega)
      exact ⟨j, hj1, hj2, hj3.resolve_right (by omega)⟩
    have hv' : WinLegal v' := by
      refine rowc_legal_iff.2 ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
      · have := h1 (m + i) (m + j) (Or.inr ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩)
          (Or.inr ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩) (by omega)
        omega
      · obtain ⟨j, hj1, hj2, hj3⟩ := h2 (m + i) (by omega)
        rcases hj3 with hj3 | hj3
        · have := hj3.1; omega
        · exact ⟨j - m, by omega, by omega, hj3.2⟩
    obtain ⟨e, h3, h4, h5⟩ := rowc_last (rowc_exists (by omega) hv)
    obtain ⟨h6, h7⟩ := rowc_first (rowc_exists (by omega) hv')
    have h8 := trail_le (by omega) hv
    have h9 := h3.1
    refine ⟨hv, hv', ?_⟩
    have h10 := h1 e (m + lead v') (Or.inl h3)
      (Or.inr ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩) (by omega)
    obtain ⟨j, hj1, hj2, hj3⟩ := h2 (e + 1) (by omega)
    rcases hj3 with hj3 | hj3
    · have := h4 j hj3; omega
    · have := h7 _ hj3.2; omega
  · rintro ⟨hv, hv', h⟩
    obtain ⟨e, h3, h4, h5⟩ := rowc_last (rowc_exists (by omega) hv)
    obtain ⟨h6, h7⟩ := rowc_first (rowc_exists (by omega) hv')
    have h9 := h3.1
    rw [rowc_legal_iff] at hv hv' ⊢
    simp only [rowcOn_append]
    refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
    · rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact hv.1 i j hi hj hij
      · have := h4 i hi
        have := h7 _ hj.2
        omega
      · have := hj.1; omega
      · have := hv'.1 _ _ hi.2 hj.2 (by omega); omega
    · by_cases h10 : i ≤ e
      · by_cases h11 : i + 70 < m
        · obtain ⟨j, hj1, hj2, hj3⟩ := hv.2 i h11
          exact ⟨j, hj1, hj2, Or.inl hj3⟩
        · exact ⟨e, h10, by omega, Or.inl h3⟩
      · by_cases h11 : i ≤ m + lead v'
        · exact ⟨m + lead v', h11, by omega,
            Or.inr ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩⟩
        · obtain ⟨j, hj1, hj2, hj3⟩ := hv'.2 (i - m) (by omega)
          exact ⟨m + j, by omega, by omega, Or.inr ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩⟩
  · obtain ⟨e, h3, h4, h5⟩ := rowc_last (rowc_exists (by omega) h)
    rw [h5, rowc_trail_eq (e := m + e)
      ((rowcOn_append ..).2 (Or.inr ⟨by omega, by rwa [Nat.add_sub_cancel_left]⟩))]
    · omega
    · intro i hi
      rcases (rowcOn_append ..).1 hi with hi | hi
      · have := hi.1; omega
      · have := h4 _ hi.2; omega

/-! ### Cutting and gluing window vectors -/

/-- Window vectors vanish on illegal words, and `f v / winWeight v` depends only on the numbers
of leading and trailing zeros. -/
theorem rowc_mem_iff {w : ℕ} {f : Vec (Fin w)} : f ∈ windowSpace w ↔
    (∀ v, ¬ WinLegal v → f v = 0) ∧ ∀ v v', WinLegal v → WinLegal v' → lead v = lead v' →
      trail v = trail v' → f v * (winWeight v' : ℂ) = f v' * (winWeight v : ℂ) := by
  classical
  constructor
  · rintro ⟨g, h0, h1⟩
    refine ⟨h0, fun v v' hv hv' h2 h3 => ?_⟩
    rw [h1 v hv, h1 v' hv', h2, h3]
    ring
  · rintro ⟨h0, h1⟩
    refine ⟨fun a b => if h : ∃ v, WinLegal v ∧ lead v = a ∧ trail v = b then
      f h.choose / (winWeight h.choose : ℂ) else 0, h0, fun v hv => ?_⟩
    have h : ∃ v', WinLegal v' ∧ lead v' = lead v ∧ trail v' = trail v := ⟨v, hv, rfl, rfl⟩
    beta_reduce
    rw [dite_eq_left h]
    obtain ⟨h2, h3, h4⟩ := h.choose_spec
    have h5 := h1 v _ hv h2 h3.symm h4.symm
    have h6 : (winWeight h.choose : ℂ) ≠ 0 := by
      exact_mod_cast (rowc_weight_pos _).ne'
    field_simp
    rw [h5]
    ring

/-- Legality of a continued word depends only on the last one of the first part. -/
theorem rowc_append_transfer {s r : ℕ} {v v' : Cfg (Fin s)} (t : Cfg (Fin r)) {e : ℕ}
    (hv' : WinLegal v') (he : rowcOn v e) (he' : rowcOn v' e) (hl : ∀ i, rowcOn v i → i ≤ e)
    (hl' : ∀ i, rowcOn v' i → i ≤ e) (h : WinLegal (Fin.append v t)) :
    WinLegal (Fin.append v' t) := by
  rw [rowc_legal_iff] at h hv' ⊢
  simp only [rowcOn_append] at h ⊢
  have hes := he.1
  refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
  · rcases hi with hi | hi
    · rcases hj with hj | hj
      · exact hv'.1 i j hi hj hij
      · have h1 := hl' i hi
        have h2 := h.1 e j (Or.inl he) (Or.inr hj) (by omega)
        omega
    · rcases hj with hj | hj
      · have := hj.1; omega
      · exact h.1 i j (Or.inr hi) (Or.inr hj) hij
  · by_cases h1 : i + 70 < s
    · obtain ⟨j, hj1, hj2, hj3⟩ := hv'.2 i h1
      exact ⟨j, hj1, hj2, Or.inl hj3⟩
    · by_cases h2 : i ≤ e
      · exact ⟨e, h2, by omega, Or.inl he'⟩
      · obtain ⟨j, hj1, hj2, hj3⟩ := h.2 i hi
        rcases hj3 with hj3 | hj3
        · have := hl j hj3; omega
        · exact ⟨j, hj1, hj2, Or.inr hj3⟩

/-- Fixing the end of a longer window leaves a vector of the shorter window space. -/
theorem windowSpace_prefix {s r : ℕ} (hs : 142 ≤ s) {f : Vec (Fin (s + r))}
    (hf : f ∈ windowSpace (s + r)) (t : Cfg (Fin r)) :
    (fun v : Cfg (Fin s) => f (Fin.append v t)) ∈ windowSpace s := by
  rw [rowc_mem_iff] at hf ⊢
  obtain ⟨h0, h1⟩ := hf
  refine ⟨fun v hv => h0 _ fun hc => hv ?_, fun v v' hv hv' h2 h3 => ?_⟩
  · -- the first part of a legal word is legal
    rw [rowc_legal_iff] at hc ⊢
    simp only [rowcOn_append] at hc
    refine ⟨fun i j hi hj => hc.1 i j (Or.inl hi) (Or.inl hj), fun i hi => ?_⟩
    obtain ⟨j, hj1, hj2, hj3⟩ := hc.2 i (by omega)
    exact ⟨j, hj1, hj2, hj3.resolve_right (by omega)⟩
  · have hx := rowc_exists (by omega) hv
    have hx' := rowc_exists (by omega) hv'
    obtain ⟨e, h4, h5, h6⟩ := rowc_last hx
    obtain ⟨e', h4', h5', h6'⟩ := rowc_last hx'
    have h7 : e' = e := by have := h4.1; have := h4'.1; omega
    subst h7
    by_cases h8 : WinLegal (Fin.append v t)
    · have h9 := rowc_append_transfer t hv' h4 h4' h5 h5' h8
      have h10 : trail (Fin.append v t) = trail (Fin.append v' t) := by
        obtain ⟨c, h11, h12, h13⟩ := rowc_last (v := Fin.append v t)
          ⟨e', (rowcOn_append ..).2 (Or.inl h4)⟩
        rw [h13]
        refine (rowc_trail_eq ?_ fun i hi => ?_).symm
        · rcases (rowcOn_append ..).1 h11 with h | h
          · have h14 := h12 e' ((rowcOn_append ..).2 (Or.inl h4))
            have h15 := h5 c h
            rw [show c = e' by omega]
            exact (rowcOn_append ..).2 (Or.inl h4')
          · exact (rowcOn_append ..).2 (Or.inr h)
        · rcases (rowcOn_append ..).1 hi with h | h
          · have h14 := h12 e' ((rowcOn_append ..).2 (Or.inl h4))
            have h15 := h5' i h
            omega
          · exact h12 i ((rowcOn_append ..).2 (Or.inr h))
      have h11 := h1 _ _ h8 h9 (by rw [rowc_lead_append _ _ hx, rowc_lead_append _ _ hx', h2]) h10
      rw [rowc_weight_append, rowc_weight_append] at h11
      have h12 : (winWeight t : ℂ) ≠ 0 := by exact_mod_cast (rowc_weight_pos t).ne'
      push_cast at h11
      refine mul_right_cancel₀ h12 ?_
      linear_combination h11
    · have h9 : ¬ WinLegal (Fin.append v' t) := fun hc =>
        h8 (rowc_append_transfer t hv h4' h4 h5' h5 hc)
      rw [h0 _ h8, h0 _ h9]
      ring

/-! #### Removing the last or the first position -/

theorem rowcOn_init {s : ℕ} (v : Cfg (Fin (s + 1))) (i : ℕ) :
    rowcOn (Fin.init v : Cfg (Fin s)) i ↔ i < s ∧ rowcOn v i :=
  ⟨fun ⟨h, h1⟩ => ⟨h, by omega, h1⟩, fun ⟨h, _, h1⟩ => ⟨h, h1⟩⟩

theorem rowcOn_tail {s : ℕ} (v : Cfg (Fin (s + 1))) (i : ℕ) :
    rowcOn (Fin.tail v : Cfg (Fin s)) i ↔ rowcOn v (i + 1) :=
  ⟨fun ⟨h, h1⟩ => ⟨by omega, h1⟩, fun ⟨h, h1⟩ => ⟨by omega, h1⟩⟩

theorem rowc_weight_init {s : ℕ} (v : Cfg (Fin (s + 1))) :
    winWeight v = winWeight (Fin.init v : Cfg (Fin s)) *
      if v (Fin.last s) = 1 then (Real.sqrt 2)⁻¹ else 1 := by
  rw [rowc_weight_prod, rowc_weight_prod, Fin.prod_univ_castSucc]
  rfl

theorem rowc_weight_tail {s : ℕ} (v : Cfg (Fin (s + 1))) :
    winWeight v = (if v 0 = 1 then (Real.sqrt 2)⁻¹ else 1) *
      winWeight (Fin.tail v : Cfg (Fin s)) := by
  rw [rowc_weight_prod, rowc_weight_prod, Fin.prod_univ_succ]
  rfl

/-- Each clause of legality sees at most 71 positions. -/
theorem rowc_legal_succ {s : ℕ} (hs : 142 ≤ s) (v : Cfg (Fin (s + 1))) :
    WinLegal v ↔ WinLegal (Fin.init v : Cfg (Fin s)) ∧ WinLegal (Fin.tail v : Cfg (Fin s)) := by
  simp only [rowc_legal_iff, rowcOn_init, rowcOn_tail]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i j hi hj => h1 i j hi.2 hj.2, fun i hi => ?_⟩,
      ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩⟩
    · obtain ⟨j, hj1, hj2, hj3⟩ := h2 i (by omega)
      exact ⟨j, hj1, hj2, by omega, hj3⟩
    · have := h1 _ _ hi hj (by omega); omega
    · obtain ⟨j, hj1, hj2, hj3⟩ := h2 (i + 1) (by omega)
      exact ⟨j - 1, by omega, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
    · have hjs := hj.1
      by_cases h5 : j < s
      · exact h1 i j ⟨by omega, hi⟩ ⟨h5, hj⟩ hij
      · by_cases h6 : i = 0
        · omega
        · have := h3 (i - 1) (j - 1) (by rwa [Nat.sub_add_cancel (by omega)])
            (by rwa [Nat.sub_add_cancel (by omega)]) (by omega)
          omega
    · by_cases h5 : i + 70 < s
      · obtain ⟨j, hj1, hj2, hj3⟩ := h2 i h5
        exact ⟨j, hj1, hj2, hj3.2⟩
      · obtain ⟨j, hj1, hj2, hj3⟩ := h4 (i - 1) (by omega)
        exact ⟨j + 1, by omega, by omega, hj3⟩

/-- Words that agree up to a one have the same number of leading zeros. -/
theorem rowc_lead_congr {m m' : ℕ} {x : Cfg (Fin m)} {y : Cfg (Fin m')} {p : ℕ}
    (hp : rowcOn x p) (h : ∀ i ≤ p, rowcOn x i ↔ rowcOn y i) : lead y = lead x := by
  obtain ⟨h1, h2⟩ := rowc_first ⟨p, hp⟩
  have h3 := h2 p hp
  refine rowc_lead_eq ((h _ h3).1 h1) fun i hi => ?_
  by_cases h4 : i ≤ p
  · exact h2 i ((h i h4).2 hi)
  · omega

/-- Words that agree from a one on have the same number of trailing zeros. -/
theorem rowc_trail_congr {m : ℕ} {x y : Cfg (Fin m)} {q : ℕ}
    (hq : rowcOn x q) (h : ∀ i, q ≤ i → (rowcOn x i ↔ rowcOn y i)) : trail y = trail x := by
  obtain ⟨e, h1, h2, h3⟩ := rowc_last ⟨q, hq⟩
  have h4 := h2 q hq
  rw [h3]
  refine rowc_trail_eq ((h _ h4).1 h1) fun i hi => ?_
  by_cases h5 : q ≤ i
  · exact h2 i ((h i h5).2 hi)
  · omega

theorem rowc_lead_init {s : ℕ} (hs : 142 ≤ s) {v : Cfg (Fin (s + 1))} (hv : WinLegal v) :
    lead (Fin.init v : Cfg (Fin s)) = lead v := by
  have h1 := lead_le (by omega) hv
  have h2 := (rowc_first (rowc_exists (by omega) hv)).1
  refine rowc_lead_congr h2 fun i hi => ?_
  rw [rowcOn_init]
  exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

theorem rowc_trail_tail {s : ℕ} (hs : 142 ≤ s) {v : Cfg (Fin (s + 1))} (hv : WinLegal v) :
    trail (Fin.tail v : Cfg (Fin s)) = trail v := by
  have h1 := trail_le (by omega) hv
  obtain ⟨e, h2, h3, h4⟩ := rowc_last (rowc_exists (by omega) hv)
  have h5 := h2.1
  rw [h4, rowc_trail_eq (e := e - 1)]
  · omega
  · rw [rowcOn_tail, Nat.sub_add_cancel (by omega)]
    exact h2
  · intro i hi
    have := h3 _ ((rowcOn_tail ..).1 hi)
    omega

/-- Every long distance between two ones can be filled with tiles. -/
theorem rowc_fill {d : ℕ} (hd : 4830 ≤ d) : ∃ w : Cfg (Fin (d + 1)), WinLegal w ∧
    rowcOn w 0 ∧ rowcOn w d := by
  classical
  have h1 := class_sum (m := d + 1) (by omega) (Nat.zero_le 70) (Nat.zero_le 70)
  have h2 : 0 < renew 70 (d + 1 - 1 - 0 - 0) := renew_pos (by norm_num) (by omega)
  by_contra hc
  rw [Finset.sum_eq_zero] at h1
  · linarith
  · intro w _
    refine ite_eq_right fun hw => hc ?_
    obtain ⟨hw1, hw2, hw3⟩ := hw
    obtain ⟨h3, -⟩ := rowc_first (rowc_exists (by omega) hw1)
    obtain ⟨e, h4, -, h5⟩ := rowc_last (rowc_exists (by omega) hw1)
    have h6 := h4.1
    rw [hw2] at h3
    rw [show e = d by omega] at h4
    exact ⟨w, hw1, h3, h4⟩

/-- A legal word that begins like `x` and ends like `y`. -/
theorem rowc_mix {m : ℕ} (hm : 6000 ≤ m) {x y : Cfg (Fin m)} (hx : WinLegal x)
    (hy : WinLegal y) : ∃ (u : Cfg (Fin m)) (p q : ℕ), WinLegal u ∧ 71 ≤ p ∧ q + 72 ≤ m ∧
      rowcOn x p ∧ rowcOn y q ∧ (∀ i ≤ p, rowcOn x i ↔ rowcOn u i) ∧
      ∀ i, q ≤ i → (rowcOn y i ↔ rowcOn u i) := by
  rw [rowc_legal_iff] at hx hy
  obtain ⟨p, hp1, hp2, hp⟩ := hx.2 71 (by omega)
  obtain ⟨q, hq1, hq2, hq⟩ := hy.2 (m - 143) (by omega)
  obtain ⟨w, hw, hw0, hwd⟩ := rowc_fill (d := q - p) (by omega)
  rw [rowc_legal_iff] at hw
  let u : Cfg (Fin m) := fun i => if (i : ℕ) < p then x i else
    if h : (i : ℕ) ≤ q then w ⟨i - p, by omega⟩ else y i
  have hu1 : ∀ i, i < p → (rowcOn u i ↔ rowcOn x i) := by
    intro i hi
    unfold rowcOn
    simp only [u, hi, ite_true]
  have hu2 : ∀ i, p ≤ i → i ≤ q → (rowcOn u i ↔ rowcOn w (i - p)) := by
    intro i hi hi'
    unfold rowcOn
    have h1 : ¬ i < p := by omega
    simp only [u, h1, hi', ite_false, dite_true]
    exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨by omega, h⟩⟩
  have hu3 : ∀ i, q < i → (rowcOn u i ↔ rowcOn y i) := by
    intro i hi
    unfold rowcOn
    have h1 : ¬ i < p := by omega
    have h2 : ¬ i ≤ q := by omega
    simp only [u, h1, h2, ite_false, dite_false]
  have hup : rowcOn u p := (hu2 p le_rfl (by omega)).2 (by rwa [Nat.sub_self])
  have huq : rowcOn u q := (hu2 q (by omega) le_rfl).2 hwd
  have hu1' : ∀ i ≤ p, rowcOn x i ↔ rowcOn u i := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact (hu1 i h).symm
    · exact ⟨fun _ => hup, fun _ => hp⟩
  have hu3' : ∀ i, q ≤ i → (rowcOn y i ↔ rowcOn u i) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact (hu3 i h).symm
    · exact ⟨fun _ => huq, fun _ => hq⟩
  -- legality of the three pieces, one after the other
  have hs1 : ∀ i j, rowcOn u i → rowcOn u j → i < j → j ≤ p → i + 70 ≤ j :=
    fun i j hi hj hij hjp => hx.1 i j ((hu1' i (by omega)).2 hi) ((hu1' j hjp).2 hj) hij
  have hs2 : ∀ i j, rowcOn u i → rowcOn u j → i < j → p ≤ i → j ≤ q → i + 70 ≤ j := by
    intro i j hi hj hij hpi hjq
    have := hw.1 _ _ ((hu2 i hpi (by omega)).1 hi) ((hu2 j (by omega) hjq).1 hj) (by omega)
    omega
  have hs3 : ∀ i j, rowcOn u i → rowcOn u j → i < j → q ≤ i → i + 70 ≤ j :=
    fun i j hi hj hij hqi => hy.1 i j ((hu3' i hqi).2 hi) ((hu3' j (by omega)).2 hj) hij
  refine ⟨u, p, q, rowc_legal_iff.2 ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩, hp1, by omega,
    hp, hq, hu1', hu3'⟩
  · by_cases h1 : j ≤ p
    · exact hs1 i j hi hj hij h1
    · by_cases h2 : i < p
      · have := hs1 i p hi hup h2 le_rfl; omega
      · by_cases h3 : j ≤ q
        · exact hs2 i j hi hj hij (by omega) h3
        · by_cases h4 : i < q
          · have := hs2 i q hi huq h4 (by omega) le_rfl; omega
          · exact hs3 i j hi hj hij (by omega)
  · by_cases h1 : i ≤ p
    · obtain ⟨j, hj1, hj2, hj3⟩ := hx.2 i hi
      by_cases h2 : j ≤ p
      · exact ⟨j, hj1, hj2, (hu1' j h2).1 hj3⟩
      · exact ⟨p, h1, by omega, hup⟩
    · by_cases h2 : i ≤ q
      · by_cases h3 : i + 70 ≤ q
        · obtain ⟨j, hj1, hj2, hj3⟩ := hw.2 (i - p) (by omega)
          exact ⟨p + j, by omega, by omega,
            (hu2 (p + j) (by omega) (by omega)).2 (by rwa [Nat.add_sub_cancel_left])⟩
        · exact ⟨q, h2, by omega, huq⟩
      · obtain ⟨j, hj1, hj2, hj3⟩ := hy.2 i hi
        exact ⟨j, hj1, hj2, (hu3' j (by omega)).1 hj3⟩

/-- Two long overlapping windows glue: if all slices on the first `s` and on the last `s` of
`s + 1` positions are window vectors, the whole vector is one. -/
theorem windowSpace_glue : ∃ s₀ : ℕ, ∀ s, s₀ ≤ s → ∀ f : Vec (Fin (s + 1)),
    (∀ b : Fin 2, (fun v : Cfg (Fin s) => f (Fin.snoc v b)) ∈ windowSpace s) →
    (∀ b : Fin 2, (fun v : Cfg (Fin s) => f (Fin.cons b v)) ∈ windowSpace s) →
    f ∈ windowSpace (s + 1) := by
  refine ⟨6000, fun s hs f hl hr => ?_⟩
  simp only [rowc_mem_iff] at hl hr
  have el : ∀ v : Cfg (Fin (s + 1)),
      (Fin.snoc (Fin.init v : Cfg (Fin s)) (v (Fin.last s)) : Cfg (Fin (s + 1))) = v :=
    fun v => Fin.snoc_init_self v
  have er : ∀ v : Cfg (Fin (s + 1)),
      (Fin.cons (v 0) (Fin.tail v : Cfg (Fin s)) : Cfg (Fin (s + 1))) = v :=
    fun v => Fin.cons_self_tail v
  rw [rowc_mem_iff]
  constructor
  · intro v hv
    rw [rowc_legal_succ (by omega), not_and_or] at hv
    rcases hv with hv | hv
    · have := (hl (v (Fin.last s))).1 _ hv
      rwa [el] at this
    · have := (hr (v 0)).1 _ hv
      rwa [er] at this
  · intro v v' hv hv' hlead htrail
    obtain ⟨u, p, q, hu, hp1, hq1, hp, hq, hup, huq⟩ := rowc_mix (by omega) hv' hv
    have hlu : lead u = lead v' := rowc_lead_congr hp hup
    have htu : trail u = trail v := rowc_trail_congr hq huq
    have lv := (rowc_legal_succ (by omega) v).1 hv
    have lv' := (rowc_legal_succ (by omega) v').1 hv'
    have lu := (rowc_legal_succ (by omega) u).1 hu
    -- `u` and `v` agree at the end
    have h1 : f u * (winWeight v : ℂ) = f v * (winWeight u : ℂ) := by
      have hb : u (Fin.last s) = v (Fin.last s) := by
        have h := huq ((Fin.last s : Fin (s + 1)) : ℕ) (by rw [Fin.val_last]; omega)
        rw [rowcOn_coe, rowcOn_coe] at h
        omega
      have ht : trail (Fin.init u : Cfg (Fin s)) = trail (Fin.init v : Cfg (Fin s)) :=
        rowc_trail_congr (q := q) ((rowcOn_init ..).2 ⟨by omega, hq⟩) fun i hi => by
          rw [rowcOn_init, rowcOn_init, huq i hi]
      have h := (hl (v (Fin.last s))).2 _ _ lu.1 lv.1
        (by rw [rowc_lead_init (by omega) hu, rowc_lead_init (by omega) hv, hlu, hlead]) ht
      rw [el, ← hb, el] at h
      rw [rowc_weight_init u, rowc_weight_init v, hb]
      push_cast
      linear_combination (((if v (Fin.last s) = 1 then (Real.sqrt 2)⁻¹ else 1 : ℝ)) : ℂ) * h
    -- `u` and `v'` agree at the beginning
    have h2 : f u * (winWeight v' : ℂ) = f v' * (winWeight u : ℂ) := by
      have hb : u 0 = v' 0 := by
        have h := hup ((0 : Fin (s + 1)) : ℕ) (by rw [Fin.val_zero]; omega)
        rw [rowcOn_coe, rowcOn_coe] at h
        omega
      have ht : lead (Fin.tail u : Cfg (Fin s)) = lead (Fin.tail v' : Cfg (Fin s)) :=
        rowc_lead_congr (p := p - 1)
          ((rowcOn_tail ..).2 (by rwa [Nat.sub_add_cancel (by omega)])) fun i hi => by
          rw [rowcOn_tail, rowcOn_tail, hup (i + 1) (by omega)]
      have h := (hr (v' 0)).2 _ _ lu.2 lv'.2 ht
        (by rw [rowc_trail_tail (by omega) hu, rowc_trail_tail (by omega) hv', htu, htrail])
      rw [er, ← hb, er] at h
      rw [rowc_weight_tail u, rowc_weight_tail v', hb]
      push_cast
      linear_combination (((if v' 0 = 1 then (Real.sqrt 2)⁻¹ else 1 : ℝ)) : ℂ) * h
    have h3 : (winWeight u : ℂ) ≠ 0 := by exact_mod_cast (rowc_weight_pos u).ne'
    refine mul_right_cancel₀ h3 ?_
    linear_combination (winWeight v : ℂ) * h2 - (winWeight v' : ℂ) * h1

end SpinLiquid
