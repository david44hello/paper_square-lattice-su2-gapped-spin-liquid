-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Model

/-! # The renewal sequence of the two tile lengths -/

@[expose] public section
open Filter Topology
namespace SpinLiquid

/-- `renew L k` is the total weight `2^{-(number of parts)}` of all ordered compositions of `k`
into parts `L` and `L + 1`. -/
noncomputable def renew (L : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((if h : L ≤ k + 1 ∧ 0 < L then renew L (k + 1 - L) else 0) +
      if h : L ≤ k then renew L (k - L) else 0) / 2
termination_by k => k
decreasing_by all_goals omega

theorem renew_zero (L : ℕ) : renew L 0 = 1 := by unfold renew; rfl

theorem renew_succ {L : ℕ} (hL : 0 < L) (k : ℕ) : renew L (k + 1) =
    ((if L ≤ k + 1 then renew L (k + 1 - L) else 0) + if L ≤ k then renew L (k - L) else 0) / 2 := by
  rw [renew]
  simp [hL]

theorem renew_nonneg (L k : ℕ) : 0 ≤ renew L k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [renew_zero]; norm_num
    | succ k =>
      rw [renew]
      refine div_nonneg (add_nonneg ?_ ?_) (by norm_num)
      · split_ifs with h
        · exact ih _ (by omega)
        · exact le_rfl
      · split_ifs with h
        · exact ih _ (by omega)
        · exact le_rfl

/-- The recursion far from the origin. -/
theorem renew_rec {L : ℕ} (hL : 0 < L) (k : ℕ) :
    renew L (k + L + 1) = (renew L (k + 1) + renew L k) / 2 := by
  rw [renew_succ hL, ite_eq_left (by omega), ite_eq_left (by omega)]
  congr 3 <;> omega

theorem renew_add_left {L : ℕ} (hL : 0 < L) (k : ℕ) : renew L k / 2 ≤ renew L (k + L) := by
  obtain ⟨m, hm⟩ : ∃ m, k + L = m + 1 := ⟨k + L - 1, by omega⟩
  rw [hm, renew_succ hL, ite_eq_left (by omega), show m + 1 - L = k by omega]
  have : 0 ≤ if L ≤ m then renew L (m - L) else 0 := by
    split_ifs
    · exact renew_nonneg _ _
    · exact le_rfl
  linarith

theorem renew_add_right {L : ℕ} (hL : 0 < L) (k : ℕ) : renew L k / 2 ≤ renew L (k + L + 1) := by
  rw [renew_rec hL]
  have := renew_nonneg L (k + 1)
  linarith

theorem renew_pos_combination {L : ℕ} (hL : 0 < L) (q r : ℕ) : 0 < renew L (L * q + (L + 1) * r) := by
  induction q with
  | zero =>
    induction r with
    | zero => simp [renew_zero]
    | succ r ih =>
      have h := renew_add_right hL (L * 0 + (L + 1) * r)
      rw [show L * 0 + (L + 1) * (r + 1) = L * 0 + (L + 1) * r + L + 1 by ring]
      linarith
  | succ q ih =>
    have h := renew_add_left hL (L * q + (L + 1) * r)
    rw [show L * (q + 1) + (L + 1) * r = L * q + (L + 1) * r + L by ring]
    linarith

theorem renew_pos {L : ℕ} (hL : 2 ≤ L) {k : ℕ} (hk : L * (L - 1) ≤ k) : 0 < renew L k := by
  have h1 : k % L < L := Nat.mod_lt _ (by omega)
  have h2 : L * (k / L) + k % L = k := Nat.div_add_mod k L
  have h3 : k % L ≤ k / L := by
    have : L - 1 ≤ k / L := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
    omega
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h3
  have h4 : k = L * q + (L + 1) * (k % L) := by
    calc k = L * (k / L) + k % L := h2.symm
      _ = L * (k % L + q) + k % L := by rw [← hq]
      _ = _ := by ring
  rw [h4]
  exact renew_pos_combination (by omega) _ _

theorem renew_small {L k : ℕ} (h0 : 0 < k) (hk : k < L) : renew L k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [renew_succ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

/-- The invariant of the recursion. -/
theorem renew_invariant {L : ℕ} (hL : 2 ≤ L) (n : ℕ) :
    ∑ j ∈ Finset.range L, renew L (n + L - j) + renew L n / 2 = 1 := by
  induction n with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
      rw [show 0 + (m + 1) - 0 = m + 1 by omega, renew_succ (by omega), ite_eq_left le_rfl,
        ite_eq_right (by omega), Nat.sub_self, renew_zero]
      norm_num
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      exact renew_small (by omega) (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    rw [Finset.sum_range_succ'] 
    rw [Finset.sum_range_succ] at ih
    have h1 : ∑ j ∈ Finset.range m, renew (m + 1) (n + 1 + (m + 1) - (j + 1)) =
        ∑ j ∈ Finset.range m, renew (m + 1) (n + (m + 1) - j) :=
      Finset.sum_congr rfl fun j _ => by congr 1; omega
    rw [h1, show n + 1 + (m + 1) - 0 = n + (m + 1) + 1 by omega, renew_rec (by omega)]
    rw [show n + (m + 1) - m = n + 1 by omega] at ih
    linarith

/-- Later values are convex combinations of a window of earlier ones, and the weight of the
first one is again a value of the sequence. -/
theorem renew_window {L : ℕ} (hL : 2 ≤ L) (k : ℕ) : ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧
    ∑ i ∈ Finset.range (L + 1), a i = 1 ∧ a 0 = renew L k ∧
    ∀ n, L ≤ n → renew L (n + k) = ∑ i ∈ Finset.range (L + 1), a i * renew L (n - i) := by
  have hdelta : ∀ i₀, i₀ ≤ L → ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧
      ∑ i ∈ Finset.range (L + 1), a i = 1 ∧ (a 0 = if i₀ = 0 then 1 else 0) ∧
      ∀ n, L ≤ n → renew L (n - i₀) = ∑ i ∈ Finset.range (L + 1), a i * renew L (n - i) := by
    intro i₀ hi
    refine ⟨fun i => if i = i₀ then 1 else 0, fun i => by positivity, ?_, ?_, fun n _ => ?_⟩
    · rw [Finset.sum_ite_eq' , ite_eq_left (Finset.mem_range.mpr (by omega))]
    · simp only [eq_comm]
    · simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨a, h1, h2, h3, h4⟩ := hdelta 0 (by omega)
      exact ⟨a, h1, h2, by rw [h3, renew_zero]; simp, h4⟩
    have hA : ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i ∈ Finset.range (L + 1), a i = 1 ∧
        (a 0 = if L ≤ k then renew L (k - L) else 0) ∧
        ∀ n, L ≤ n → renew L (n + k - L) = ∑ i ∈ Finset.range (L + 1), a i * renew L (n - i) := by
      by_cases h : L ≤ k
      · obtain ⟨a, h1, h2, h3, h4⟩ := ih (k - L) (by omega)
        refine ⟨a, h1, h2, by rw [h3, ite_eq_left h], fun n hn => ?_⟩
        rw [← h4 n hn]; congr 1; omega
      · obtain ⟨a, h1, h2, h3, h4⟩ := hdelta (L - k) (by omega)
        refine ⟨a, h1, h2, by rw [h3, ite_eq_right h, ite_eq_right (by omega)], fun n hn => ?_⟩
        rw [← h4 n hn]; congr 1; omega
    have hB : ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i ∈ Finset.range (L + 1), a i = 1 ∧
        (a 0 = if L + 1 ≤ k then renew L (k - (L + 1)) else 0) ∧
        ∀ n, L ≤ n → renew L (n + k - (L + 1)) =
          ∑ i ∈ Finset.range (L + 1), a i * renew L (n - i) := by
      by_cases h : L + 1 ≤ k
      · obtain ⟨a, h1, h2, h3, h4⟩ := ih (k - (L + 1)) (by omega)
        refine ⟨a, h1, h2, by rw [h3, ite_eq_left h], fun n hn => ?_⟩
        rw [← h4 n hn]; congr 1; omega
      · obtain ⟨a, h1, h2, h3, h4⟩ := hdelta (L + 1 - k) (by omega)
        refine ⟨a, h1, h2, by rw [h3, ite_eq_right h, ite_eq_right (by omega)], fun n hn => ?_⟩
        rw [← h4 n hn]; congr 1; omega
    obtain ⟨a, a1, a2, a3, a4⟩ := hA
    obtain ⟨b, b1, b2, b3, b4⟩ := hB
    refine ⟨fun i => (a i + b i) / 2, fun i => by have := a1 i; have := b1 i; positivity, ?_, ?_, ?_⟩
    · rw [← Finset.sum_div, Finset.sum_add_distrib, a2, b2]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [a3, b3]
      rw [renew_succ (by omega)]
      congr 2
      by_cases h : L ≤ m
      · rw [ite_eq_left h, ite_eq_left (by omega)]; congr 1; omega
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    · intro n hn
      obtain ⟨m, hm⟩ : ∃ m, n + k = m + L + 1 := ⟨n + k - (L + 1), by omega⟩
      have e1 : m + 1 = n + k - L := by omega
      have e2 : m = n + k - (L + 1) := by omega
      rw [hm, renew_rec (by omega), e1, a4 n hn]
      conv_lhs => rw [e2]
      rw [b4 n hn, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- Bounds on a window persist. -/
theorem renew_window_bounds {L : ℕ} (hL : 2 ≤ L) {n : ℕ} (hn : L ≤ n) {lo hi : ℝ}
    (h : ∀ i ≤ L, lo ≤ renew L (n - i) ∧ renew L (n - i) ≤ hi) (k : ℕ) :
    lo + renew L k * (renew L n - lo) ≤ renew L (n + k) ∧
      renew L (n + k) ≤ hi - renew L k * (hi - renew L n) := by
  obtain ⟨a, h1, h2, h3, h4⟩ := renew_window hL k
  rw [h4 n hn]
  have e : ∀ c : ℝ, c = ∑ i ∈ Finset.range (L + 1), a i * c := fun c => by
    rw [← Finset.sum_mul, h2, one_mul]
  have hs : ∀ F : ℕ → ℝ, ∑ i ∈ Finset.range (L + 1), a i * F i =
      ∑ i ∈ Finset.range L, a (i + 1) * F (i + 1) + a 0 * F 0 := fun F => Finset.sum_range_succ' _ _
  constructor
  · have h5 : ∑ i ∈ Finset.range L, a (i + 1) * lo ≤
        ∑ i ∈ Finset.range L, a (i + 1) * renew L (n - (i + 1)) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (h (i + 1) (by have := Finset.mem_range.mp hi; omega)).1 (h1 _)
    have h6 := e lo
    rw [hs fun _ => lo] at h6
    rw [hs fun i => renew L (n - i), Nat.sub_zero, h3]
    rw [h3] at h6
    linarith
  · have h5 : ∑ i ∈ Finset.range L, a (i + 1) * renew L (n - (i + 1)) ≤
        ∑ i ∈ Finset.range L, a (i + 1) * hi :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (h (i + 1) (by have := Finset.mem_range.mp hi; omega)).2 (h1 _)
    have h6 := e hi
    rw [hs fun _ => hi] at h6
    rw [hs fun i => renew L (n - i), Nat.sub_zero, h3]
    rw [h3] at h6
    linarith

/-- The renewal limit: one over the mean length `L + 1/2`. -/
theorem renew_tendsto {L : ℕ} (hL : 2 ≤ L) :
    Tendsto (renew L) atTop (𝓝 (2 / (2 * L + 1))) := by
  let K := L * (L - 1)
  obtain ⟨ε, hε, hεk⟩ : ∃ ε > 0, ∀ k, K ≤ k → k ≤ K + L → ε ≤ renew L k := by
    have hne : (Finset.Icc K (K + L)).Nonempty := ⟨K, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image _ (renew L) hne
    exact ⟨renew L k₀, renew_pos hL (Finset.mem_Icc.mp hk₀).1,
      fun k h1 h2 => hmin k (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩
  -- nested intervals
  have hsup : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ L, renew L (L - i) ≤ C := by
    refine ⟨∑ i ∈ Finset.range (L + 1), renew L (L - i),
      Finset.sum_nonneg fun i _ => renew_nonneg _ _, fun i hi => ?_⟩
    exact Finset.single_le_sum (f := fun i => renew L (L - i)) (fun i _ => renew_nonneg _ _)
      (Finset.mem_range.mpr (by omega))
  obtain ⟨C, hC, hC'⟩ := hsup
  have hεle : ε ≤ 1 := by
    have h1 := hεk K le_rfl (by omega)
    obtain ⟨a, a1, a2, a3, -⟩ := renew_window hL K
    have h2 : a 0 ≤ ∑ i ∈ Finset.range (L + 1), a i :=
      Finset.single_le_sum (fun i _ => a1 i) (Finset.mem_range.mpr (by omega))
    linarith
  have hnest : ∀ j : ℕ, ∃ lo hi : ℝ, hi - lo ≤ (1 - ε) ^ j * C ∧
      ∀ i ≤ L, lo ≤ renew L (L + j * (K + L) - i) ∧ renew L (L + j * (K + L) - i) ≤ hi := by
    intro j
    induction j with
    | zero =>
      refine ⟨0, C, by simp, fun i hi => ?_⟩
      rw [zero_mul, add_zero]
      exact ⟨renew_nonneg _ _, hC' i hi⟩
    | succ j ih =>
      obtain ⟨lo, hi, h1, h2⟩ := ih
      set n := L + j * (K + L) with hn
      have h0 := h2 0 (by omega)
      rw [Nat.sub_zero] at h0
      refine ⟨lo + ε * (renew L n - lo), hi - ε * (hi - renew L n), ?_, fun i hi' => ?_⟩
      · have : (1 - ε) ^ (j + 1) * C = (1 - ε) * ((1 - ε) ^ j * C) := by ring
        rw [this]
        have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hεle)
        linarith
      · have e1 : L + (j + 1) * (K + L) - i = n + (K + L - i) := by
          rw [hn, add_mul, one_mul]; omega
        have h4 := renew_window_bounds hL (by omega : L ≤ n) h2 (K + L - i)
        have h5 := hεk (K + L - i) (by omega) (by omega)
        rw [e1]
        constructor
        · have := mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr h0.1)
          linarith [h4.1]
        · have := mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr h0.2)
          linarith [h4.2]
  have hLpos : (0 : ℝ) < 2 * L + 1 := by positivity
  have hclose : ∀ j n : ℕ, L + j * (K + L) ≤ n →
      |renew L n - 2 / (2 * L + 1)| ≤ (1 - ε) ^ j * C := by
    intro j n hn
    obtain ⟨lo, hi, h1, h2⟩ := hnest j
    set m := L + j * (K + L) with hm
    have h0 := h2 0 (by omega)
    rw [Nat.sub_zero] at h0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h3 := renew_window_bounds hL (by omega : L ≤ m) h2 k
    have h4 : lo ≤ renew L (m + k) ∧ renew L (m + k) ≤ hi := by
      have hk := renew_nonneg L k
      constructor
      · have := mul_nonneg hk (sub_nonneg.mpr h0.1); linarith [h3.1]
      · have := mul_nonneg hk (sub_nonneg.mpr h0.2); linarith [h3.2]
    have h5 := renew_invariant hL (m - L)
    have h6 : ∑ j ∈ Finset.range L, renew L (m - L + L - j) = ∑ j ∈ Finset.range L, renew L (m - j) :=
      Finset.sum_congr rfl fun j _ => by congr 1; omega
    rw [h6] at h5
    have h7 : (L : ℝ) * lo ≤ ∑ j ∈ Finset.range L, renew L (m - j) := by
      have := Finset.card_nsmul_le_sum (Finset.range L) (fun j => renew L (m - j)) lo
        fun j hj => (h2 j (by have := Finset.mem_range.mp hj; omega)).1
      simpa using this
    have h8 : ∑ j ∈ Finset.range L, renew L (m - j) ≤ (L : ℝ) * hi := by
      have := Finset.sum_le_card_nsmul (Finset.range L) (fun j => renew L (m - j)) hi
        fun j hj => (h2 j (by have := Finset.mem_range.mp hj; omega)).2
      simpa using this
    have h9 := h2 L le_rfl
    have h10 : lo ≤ 2 / (2 * L + 1) := by
      rw [le_div_iff₀ hLpos]; linarith [h9.1]
    have h11 : 2 / (2 * L + 1) ≤ hi := by
      rw [div_le_iff₀ hLpos]; linarith [h9.2]
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hpow : Tendsto (fun j : ℕ => (1 - ε) ^ j * C) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hεle)
      (by linarith : 1 - ε < 1)).mul_const C
    simpa using this
  obtain ⟨j, hj⟩ := (hpow.eventually (gt_mem_nhds hδ)).exists
  exact ⟨L + j * (K + L), fun n hn => by
    rw [Real.dist_eq]; exact lt_of_le_of_lt (hclose j n hn) hj⟩

end SpinLiquid
