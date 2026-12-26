-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.LinAlg

/-! # A ring of blocks joined by nearly normalized bonds has gap `49/50` -/

@[expose] public section
open scoped Matrix ComplexOrder
set_option linter.unusedSectionVars false
namespace SpinLiquid

section hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Two projections `p1`, `p2`: if each zero of `p1` has the same overlaps with the zeros of `p2`
as a common zero, up to a small error, then the two projections nearly commute. -/
theorem bond_two_projections {p1 p2 : E →ₗ[ℂ] E} (h1 : p1.IsSymmetric) (h2 : p2.IsSymmetric)
    (h11 : ∀ x, p1 (p1 x) = p1 x) (h22 : ∀ x, p2 (p2 x) = p2 x) {ε : ℝ} (hε : 0 ≤ ε)
    (near : ∀ u, p1 u = 0 → ∃ t, p1 t = 0 ∧ p2 t = 0 ∧
      ∀ v, p2 v = 0 → ‖inner ℂ v (u - t)‖ ≤ ε * (‖u‖ * ‖v‖)) (x : E) :
    -(ε * (‖p1 x‖ ^ 2 + ‖p2 x‖ ^ 2)) ≤ 2 * RCLike.re (inner ℂ (p1 x) (p2 x)) := by
  obtain ⟨k, hk, y, hy, rfl⟩ :=
    (LinearMap.ker p1 ⊓ LinearMap.ker p2).exists_add_mem_mem_orthogonal x
  obtain ⟨hk1, hk2⟩ := hk
  have hk1' : p1 k = 0 := hk1
  have hk2' : p2 k = 0 := hk2
  have hy' : ∀ k', p1 k' = 0 → p2 k' = 0 → inner ℂ k' y = 0 := fun k' h h' =>
    (Submodule.mem_orthogonal _ _).1 hy k' ⟨h, h'⟩
  simp only [map_add, hk1', hk2', zero_add]
  obtain ⟨u, hu⟩ : ∃ u, u = y - p1 y := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y - p2 y := ⟨_, rfl⟩
  have hu0 : p1 u = 0 := by rw [hu, map_sub, h11, sub_self]
  have hv0 : p2 v = 0 := by rw [hv, map_sub, h22, sub_self]
  -- the overlap of `v` and `u` is small
  have huv : ‖inner ℂ v u‖ ≤ ε * (‖u‖ * ‖v‖) := by
    obtain ⟨t, ht1, ht2, ht⟩ := near u hu0
    have hut : inner ℂ t u = 0 := by
      rw [hu, inner_sub_right, hy' t ht1 ht2, ← h1 t y, ht1, inner_zero_left, sub_zero]
    obtain ⟨z, hz⟩ : ∃ z, z = u - p2 u := ⟨_, rfl⟩
    have hz0 : p2 z = 0 := by rw [hz, map_sub, h22, sub_self]
    have hzt : inner ℂ z t = 0 := by
      rw [hz, inner_sub_left, h2 u t, ht2, inner_zero_right, sub_zero, ← inner_conj_symm, hut,
        map_zero]
    have hzz : inner ℂ z z = inner ℂ z (u - t) := by
      rw [inner_sub_right, hzt, sub_zero]
      nth_rewrite 2 [hz]
      rw [inner_sub_right, ← h2 z u, hz0, inner_zero_left, sub_zero]
    have hzn : ‖z‖ ≤ ε * ‖u‖ := by
      have h3 := ht z hz0
      rw [← hzz, inner_self_eq_norm_sq_to_K] at h3
      have h4 : ‖z‖ ^ 2 ≤ ε * (‖u‖ * ‖z‖) := by simpa using h3
      by_cases h5 : ‖z‖ = 0
      · rw [h5]; positivity
      · have h6 : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h5)
        nlinarith
    have hvz : inner ℂ v u = inner ℂ v z := by
      rw [hz, inner_sub_right, ← h2 v u, hv0, inner_zero_left, sub_zero]
    rw [hvz]
    calc ‖inner ℂ v z‖ ≤ ‖v‖ * ‖z‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (ε * ‖u‖) := by gcongr
      _ = _ := by ring
  have hure : |RCLike.re (inner ℂ v u)| ≤ ε * (‖u‖ * ‖v‖) := (RCLike.abs_re_le_norm _).trans huv
  -- norms of the parts of `y`
  have ha : ‖p1 y‖ ^ 2 = RCLike.re (inner ℂ y (p1 y)) := by
    rw [← h11 y, ← h1 y (p1 y), h11 y, inner_self_eq_norm_sq]
  have hb : ‖p2 y‖ ^ 2 = RCLike.re (inner ℂ y (p2 y)) := by
    rw [← h22 y, ← h2 y (p2 y), h22 y, inner_self_eq_norm_sq]
  have hu2 : ‖u‖ ^ 2 = ‖y‖ ^ 2 - ‖p1 y‖ ^ 2 := by
    rw [hu, norm_sub_sq (𝕜 := ℂ), ← ha]; ring
  have hv2 : ‖v‖ ^ 2 = ‖y‖ ^ 2 - ‖p2 y‖ ^ 2 := by
    rw [hv, norm_sub_sq (𝕜 := ℂ), ← hb]; ring
  have hs : ‖v + u‖ ^ 2 = ‖v‖ ^ 2 + 2 * RCLike.re (inner ℂ v u) + ‖u‖ ^ 2 :=
    norm_add_sq (𝕜 := ℂ) _ _
  have hab : ‖p1 y + p2 y‖ ^ 2 =
      ‖p1 y‖ ^ 2 + 2 * RCLike.re (inner ℂ (p1 y) (p2 y)) + ‖p2 y‖ ^ 2 :=
    norm_add_sq (𝕜 := ℂ) _ _
  have hs2 : ‖v‖ ^ 2 + ‖u‖ ^ 2 ≤ ‖y‖ * ‖v + u‖ := by
    have : ‖v‖ ^ 2 + ‖u‖ ^ 2 = RCLike.re (inner ℂ y (v + u)) := by
      rw [hu2, hv2, hu, hv]
      simp only [inner_add_right, inner_sub_right, map_add, map_sub, ← ha, ← hb,
        inner_self_eq_norm_sq]
    rw [this]; exact re_inner_le_norm _ _
  have hab2 : ‖p1 y‖ ^ 2 + ‖p2 y‖ ^ 2 ≤ ‖y‖ * ‖p1 y + p2 y‖ := by
    have : ‖p1 y‖ ^ 2 + ‖p2 y‖ ^ 2 = RCLike.re (inner ℂ y (p1 y + p2 y)) := by
      rw [ha, hb, inner_add_right, map_add]
    rw [this]; exact re_inner_le_norm _ _
  obtain ⟨s, hsdef⟩ : ∃ s, s = ‖v‖ ^ 2 + ‖u‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = ‖p1 y‖ ^ 2 + ‖p2 y‖ ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  have hσ0 : 0 ≤ σ := by rw [hσdef]; positivity
  have e1 : ‖v + u‖ ^ 2 ≤ (1 + ε) * s := by
    have h3 := (abs_le.1 hure).2
    have h4 : 2 * (‖u‖ * ‖v‖) ≤ s := by rw [hsdef]; nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    rw [hs]; nlinarith
  have e2 : s ≤ (1 + ε) * ‖y‖ ^ 2 := by
    by_cases h3 : s = 0
    · rw [h3]; positivity
    · have h4 : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h3)
      have h5 : s ^ 2 ≤ ‖y‖ ^ 2 * ‖v + u‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hs0 (by rw [hsdef]; exact hs2) 2
      have h6 : s ^ 2 ≤ ‖y‖ ^ 2 * ((1 + ε) * s) := h5.trans (by gcongr)
      nlinarith
  have e3 : (1 - ε) * ‖y‖ ^ 2 ≤ σ := by
    have : σ = 2 * ‖y‖ ^ 2 - s := by rw [hσdef, hsdef, hu2, hv2]; ring
    linarith
  have e4 : σ ^ 2 ≤ ‖y‖ ^ 2 * ‖p1 y + p2 y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hσ0 (by rw [hσdef]; exact hab2) 2
  have e5 : (1 - ε) * σ ≤ ‖p1 y + p2 y‖ ^ 2 := by
    by_cases h3 : ‖y‖ = 0
    · have h4 : σ ^ 2 ≤ 0 := by rw [h3] at e4; simpa using e4
      have h5 : σ = 0 := by nlinarith
      rw [h5]; simp
    · have h4 : 0 < ‖y‖ ^ 2 := by positivity
      have h5 : ‖y‖ ^ 2 * ((1 - ε) * σ) ≤ ‖y‖ ^ 2 * ‖p1 y + p2 y‖ ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left h5 h4
  rw [hab] at e5
  rw [← hσdef]
  linarith

/-- If `c B ≤ B²` for a positive `B`, then `B` is at least `c` off its kernel. -/
theorem bond_off_kernel {B : E →ₗ[ℂ] E} (hB : B.IsSymmetric)
    (hpos : ∀ x, 0 ≤ RCLike.re (inner ℂ x (B x))) {c : ℝ}
    (h : ∀ x, c * RCLike.re (inner ℂ x (B x)) ≤ ‖B x‖ ^ 2) {y : E}
    (hy : ∀ k, B k = 0 → inner ℂ k y = 0) : c * ‖y‖ ^ 2 ≤ RCLike.re (inner ℂ y (B y)) := by
  obtain ⟨b, hb⟩ : ∃ b, b = hB.eigenvectorBasis rfl := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = hB.eigenvalues rfl := ⟨_, rfl⟩
  have hBb : ∀ i, B (b i) = (l i : ℂ) • b i := by
    intro i; rw [hb, hl]; exact hB.apply_eigenvectorBasis rfl i
  have e1 : RCLike.re (inner ℂ y (B y)) = ∑ i, l i * ‖inner ℂ (b i) y‖ ^ 2 := by
    rw [← b.sum_inner_mul_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hB (b i) y, hBb, inner_smul_left, ← inner_conj_symm y (b i)]
    have : (starRingEnd ℂ) (inner ℂ (b i) y) * ((starRingEnd ℂ) (l i : ℂ) * inner ℂ (b i) y) =
        ((l i * ‖inner ℂ (b i) y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal, mul_left_comm, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [this]; exact Complex.ofReal_re _
  rw [e1, ← b.sum_sq_norm_inner_right y, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn : ‖b i‖ = 1 := b.orthonormal.1 i
  have h2 : RCLike.re (inner ℂ (b i) (B (b i))) = l i := by
    rw [hBb, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]; simp
  have h3 := hpos (b i)
  have h4 := h (b i)
  rw [h2] at h3 h4
  rw [hBb, norm_smul, hn, mul_one] at h4
  have h5 : c * l i ≤ l i ^ 2 := by simpa using h4
  by_cases h6 : l i = 0
  · have : inner ℂ (b i) y = 0 := hy _ (by rw [hBb, h6]; simp)
    rw [this]; simp
  · have h7 : 0 < l i := lt_of_le_of_ne h3 (Ne.symm h6)
    have h8 : c ≤ l i := by nlinarith
    gcongr
end hilbert

/-- A function that does not change under allowed changes of one coordinate is constant on the
allowed points. -/
theorem bond_sweep {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*} {β : Type*}
    (A : ∀ i, Set (Y i)) (φ : (∀ i, Y i) → β)
    (h : ∀ w i x, (∀ j, w j ∈ A j) → x ∈ A i → φ (Function.update w i x) = φ w)
    {w w' : ∀ i, Y i} (hw : ∀ j, w j ∈ A j) (hw' : ∀ j, w' j ∈ A j) : φ w = φ w' := by
  have key : ∀ s : Finset ι, φ (s.piecewise w' w) = φ w := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.piecewise_insert, h _ _ _ _ (hw' j), ih]
      intro k
      by_cases hk : k ∈ s <;> simp [hk, hw, hw']
  have := key Finset.univ
  rw [Finset.piecewise_univ] at this
  exact this.symm

section threeBlocks
variable {X V : Type*} [Fintype X] [Fintype V] [DecidableEq V]

/-- A sum over words of a function of the labels, class by class. -/
theorem bond_class_sum (wt : X → ℝ) (l r : X → V) (φ : V → V → ℝ) :
    ∑ x, wt x ^ 2 * φ (l x) (r x) =
      ∑ a, ∑ b, (∑ x, if l x = a ∧ r x = b then wt x ^ 2 else 0) * φ a b := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (l x), Finset.sum_eq_single (r x)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro a _ ha; simp [Ne.symm ha]
  · simp

/-- The same for complex values. -/
theorem bond_class_sum' (wt : X → ℝ) (l r : X → V) (φ : V → V → ℂ) :
    ∑ x, ((wt x ^ 2 : ℝ) : ℂ) * φ (l x) (r x) =
      ∑ a, ∑ b, ((∑ x, if l x = a ∧ r x = b then wt x ^ 2 else 0 : ℝ) : ℂ) * φ a b := by
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (l x), Finset.sum_eq_single (r x)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro a _ ha; simp [Ne.symm ha]
  · simp

theorem bond_class_le {wt : X → ℝ} {l r : X → V}
    (near : ∀ a b, |∑ x, (if l x = a ∧ r x = b then wt x ^ 2 else 0) - 1| ≤ 1 / 1000)
    {φ : V → V → ℝ} (hφ : ∀ a b, 0 ≤ φ a b) :
    ∑ x, wt x ^ 2 * φ (l x) (r x) ≤ 1001 / 1000 * ∑ a, ∑ b, φ a b := by
  rw [bond_class_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (hφ a b)
  linarith [(abs_le.1 (near a b)).2]

theorem bond_class_ge {wt : X → ℝ} {l r : X → V}
    (near : ∀ a b, |∑ x, (if l x = a ∧ r x = b then wt x ^ 2 else 0) - 1| ≤ 1 / 1000)
    {φ : V → V → ℝ} (hφ : ∀ a b, 0 ≤ φ a b) :
    999 / 1000 * ∑ a, ∑ b, φ a b ≤ ∑ x, wt x ^ 2 * φ (l x) (r x) := by
  rw [bond_class_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (hφ a b)
  linarith [(abs_le.1 (near a b)).1]

theorem bond_norm_sq (r : ℝ) (z : ℂ) : ‖(r : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Cauchy's inequality for finite sums of complex numbers. -/
theorem bond_cauchy {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    ‖∑ i ∈ s, f i * g i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖ ^ 2) * ∑ i ∈ s, ‖g i‖ ^ 2 := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) fun i => ‖g i‖)
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
  exact Finset.sum_congr rfl fun i _ => norm_mul _ _
end threeBlocks

section threeBlocks
variable {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V] [DecidableEq V]

/-- A lower bound for the norm of a joined pair. -/
theorem bond_pair_ge {wx : X → ℝ} {lx rx : X → V} {wy : Y → ℝ} {ly ry : Y → V}
    {amp : V → V → ℝ} (amp_norm : ∑ a, ∑ b, amp a b ^ 2 = 1)
    (nx : ∀ a b, |∑ x, (if lx x = a ∧ rx x = b then wx x ^ 2 else 0) - 1| ≤ 1 / 1000)
    (ny : ∀ a b, |∑ x, (if ly x = a ∧ ry x = b then wy x ^ 2 else 0) - 1| ≤ 1 / 1000)
    {ψ : V → V → ℝ} (hψ : ∀ a b, 0 ≤ ψ a b) :
    (999 / 1000) ^ 2 * ∑ a, ∑ b, ψ a b ≤
      ∑ x, ∑ y, (wx x * wy y * amp (rx x) (ly y)) ^ 2 * ψ (lx x) (ry y) := by
  have h1 : ∀ x, 999 / 1000 * (wx x ^ 2 * ∑ a', ∑ b', amp (rx x) a' ^ 2 * ψ (lx x) b') ≤
      ∑ y, (wx x * wy y * amp (rx x) (ly y)) ^ 2 * ψ (lx x) (ry y) := by
    intro x
    have h2 := bond_class_ge ny (φ := fun a' b' => amp (rx x) a' ^ 2 * ψ (lx x) b')
      fun a b => mul_nonneg (sq_nonneg _) (hψ _ _)
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (wx x))
    refine le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq ?_))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h4 := bond_class_ge nx (φ := fun a b => ∑ a', ∑ b', amp b a' ^ 2 * ψ a b')
    fun a b => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ =>
      mul_nonneg (sq_nonneg _) (hψ _ _)
  have h5 : ∑ a, ∑ b, ∑ a', ∑ b', amp b a' ^ 2 * ψ a b' = ∑ a, ∑ b, ψ a b := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul, amp_norm, one_mul]
  rw [h5] at h4
  calc (999 / 1000) ^ 2 * ∑ a, ∑ b, ψ a b = 999 / 1000 * (999 / 1000 * ∑ a, ∑ b, ψ a b) := by ring
    _ ≤ 999 / 1000 * ∑ x, wx x ^ 2 * ∑ a', ∑ b', amp (rx x) a' ^ 2 * ψ (lx x) b' := by gcongr
    _ = ∑ x, 999 / 1000 * (wx x ^ 2 * ∑ a', ∑ b', amp (rx x) a' ^ 2 * ψ (lx x) b') := by
        rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun x _ => h1 x

/-- The overlap estimate on three blocks: replacing the class norms of the middle block by one
changes the overlap of two joined pairs only a little. -/
theorem bond_three_blocks {wx : X → ℝ} {lx rx : X → V} {wy : Y → ℝ} {ly ry : Y → V}
    {wz : Z → ℝ} {lz rz : Z → V} {amp : V → V → ℝ} (amp_norm : ∑ a, ∑ b, amp a b ^ 2 = 1)
    (nx : ∀ a b, |∑ x, (if lx x = a ∧ rx x = b then wx x ^ 2 else 0) - 1| ≤ 1 / 1000)
    (ny : ∀ a b, |∑ x, (if ly x = a ∧ ry x = b then wy x ^ 2 else 0) - 1| ≤ 1 / 1000)
    (nz : ∀ a b, |∑ x, (if lz x = a ∧ rz x = b then wz x ^ 2 else 0) - 1| ≤ 1 / 1000)
    (F : V → V → Z → ℂ) (G : X → V → V → ℂ) :
    ‖∑ x, ∑ y, ∑ z,
      starRingEnd ℂ (((wy y * wz z * amp (ry y) (lz z) : ℝ) : ℂ) * G x (ly y) (rz z)) *
        (((wx x * wy y * amp (rx x) (ly y) : ℝ) : ℂ) * F (lx x) (ry y) z -
          ((wx x * wy y * amp (rx x) (ly y) * (wz z * amp (ry y) (lz z)) : ℝ) : ℂ) *
            ∑ b, ∑ z', if rz z' = rz z then ((wz z' * amp b (lz z') : ℝ) : ℂ) * F (lx x) b z' else 0)‖
      ≤ 1 / 100 *
      (√(∑ x, ∑ y, ∑ z, ‖((wx x * wy y * amp (rx x) (ly y) : ℝ) : ℂ) * F (lx x) (ry y) z‖ ^ 2) *
       √(∑ x, ∑ y, ∑ z, ‖((wy y * wz z * amp (ry y) (lz z) : ℝ) : ℂ) * G x (ly y) (rz z)‖ ^ 2)) := by
  obtain ⟨D, hD⟩ : ∃ D : V → V → ℝ,
    D = fun a b => ∑ y, if ly y = a ∧ ry y = b then wy y ^ 2 else 0 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : V → V → ℂ, A = fun a c => ∑ b, ∑ z',
    if rz z' = c then ((wz z' * amp b (lz z') : ℝ) : ℂ) * F a b z' else 0 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : V → V → ℝ, M = fun a c => ∑ b, ∑ z,
    if rz z = c then D a b * (wz z * amp b (lz z)) ^ 2 else 0 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : V → V → ℝ, Φ = fun a c => ∑ b, ∑ z,
    if rz z = c then ‖F a b z‖ ^ 2 else 0 := ⟨_, rfl⟩
  have hD1 : ∀ a b, |D a b - 1| ≤ 1 / 1000 := by rw [hD]; exact ny
  -- the total weight at a given outer label of the third block
  have hη : ∀ c, |∑ b, ∑ z, (if rz z = c then (wz z * amp b (lz z)) ^ 2 else 0) - 1| ≤ 1 / 1000 := by
    intro c
    have h1 : ∀ b, ∑ z, (if rz z = c then (wz z * amp b (lz z)) ^ 2 else 0) =
        ∑ a, (∑ z, if lz z = a ∧ rz z = c then wz z ^ 2 else 0) * amp b a ^ 2 := by
      intro b
      have h2 := bond_class_sum wz lz rz fun a c' => if c' = c then amp b a ^ 2 else 0
      rw [show (∑ z, if rz z = c then (wz z * amp b (lz z)) ^ 2 else 0) =
        ∑ z, wz z ^ 2 * (if rz z = c then amp b (lz z) ^ 2 else 0) from
          Finset.sum_congr rfl fun z _ => by split_ifs <;> ring, h2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single c]
      · simp
      · intro b' _ hb'; simp [hb']
      · simp
    have h3 : ∑ b, ∑ z, (if rz z = c then (wz z * amp b (lz z)) ^ 2 else 0) - 1 =
        ∑ b, ∑ a, ((∑ z, if lz z = a ∧ rz z = c then wz z ^ 2 else 0) - 1) * amp b a ^ 2 := by
      simp only [h1, sub_mul, one_mul, Finset.sum_sub_distrib, amp_norm]
    rw [h3]
    calc _ ≤ ∑ b, ∑ a, 1 / 1000 * amp b a ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul, abs_of_nonneg (sq_nonneg (amp b a))]
          exact mul_le_mul_of_nonneg_right (nz a c) (sq_nonneg _)
      _ = 1 / 1000 := by simp only [← Finset.mul_sum, amp_norm, mul_one]
  have hM1 : ∀ a c, |M a c - 1| ≤ 21 / 10000 := by
    intro a c
    have h1 : |M a c - ∑ b, ∑ z, (if rz z = c then (wz z * amp b (lz z)) ^ 2 else 0)| ≤
        1 / 1000 * ∑ b, ∑ z, (if rz z = c then (wz z * amp b (lz z)) ^ 2 else 0) := by
      rw [hM]
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      split_ifs
      · rw [← sub_one_mul, abs_mul, abs_of_nonneg (sq_nonneg (wz z * amp b (lz z)))]
        exact mul_le_mul_of_nonneg_right (hD1 a b) (sq_nonneg _)
      · simp
    have h2 := abs_le.1 (hη c)
    have h3 := abs_le.1 h1
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  -- the remaining error at given labels
  obtain ⟨R, hR⟩ : ∃ R : V → V → V → ℂ, R = fun a b' c => ∑ b, ∑ z, if rz z = c then
    (((D b' b - M b' c) * (wz z * amp b (lz z)) : ℝ) : ℂ) * F a b z else 0 := ⟨_, rfl⟩
  have hR1 : ∀ a b' c, ‖R a b' c‖ ^ 2 ≤ (32 / 10000) ^ 2 * Φ a c := by
    intro a b' c
    have h1 := bond_cauchy (Finset.univ : Finset (V × Z))
      (fun p => if rz p.2 = c then
        (((D b' p.1 - M b' c) * (wz p.2 * amp p.1 (lz p.2)) : ℝ) : ℂ) else 0)
      fun p => if rz p.2 = c then F a p.1 p.2 else 0
    simp only [Fintype.sum_prod_type] at h1
    have h2 : ∑ b, ∑ z, (if rz z = c then
        (((D b' b - M b' c) * (wz z * amp b (lz z)) : ℝ) : ℂ) else 0) *
          (if rz z = c then F a b z else 0) = R a b' c := by
      rw [hR]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
    have h3 : ∑ b, ∑ z, ‖if rz z = c then F a b z else 0‖ ^ 2 = Φ a c := by
      rw [hΦ]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
    have h4 : ∑ b, ∑ z, ‖if rz z = c then
        (((D b' b - M b' c) * (wz z * amp b (lz z)) : ℝ) : ℂ) else 0‖ ^ 2 ≤
        (31 / 10000) ^ 2 * ∑ b, ∑ z, (if rz z = c then (wz z * amp b (lz z)) ^ 2 else 0) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun z _ => ?_
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (sq_nonneg _) <;>
        linarith [(abs_le.1 (hD1 b' b)).1, (abs_le.1 (hD1 b' b)).2, (abs_le.1 (hM1 b' c)).1,
          (abs_le.1 (hM1 b' c)).2]
      · simp
    have h5 : 0 ≤ Φ a c := by rw [← h3]; positivity
    rw [h2, h3] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (h4.trans ?_) h5)
    nlinarith [(abs_le.1 (hη c)).2]
  have hsum : ∑ x, ∑ y, ∑ z,
      starRingEnd ℂ (((wy y * wz z * amp (ry y) (lz z) : ℝ) : ℂ) * G x (ly y) (rz z)) *
        (((wx x * wy y * amp (rx x) (ly y) : ℝ) : ℂ) * F (lx x) (ry y) z -
          ((wx x * wy y * amp (rx x) (ly y) * (wz z * amp (ry y) (lz z)) : ℝ) : ℂ) *
            ∑ b, ∑ z', if rz z' = rz z then ((wz z' * amp b (lz z') : ℝ) : ℂ) * F (lx x) b z' else 0)
      = ∑ x, ∑ b, ∑ c, starRingEnd ℂ (G x b c) *
        (((wx x * amp (rx x) b : ℝ) : ℂ) * R (lx x) b c) := by
    have hinner : ∀ a b' c, ∑ b, ∑ z, (if rz z = c then (D b' b : ℂ) *
        (((wz z * amp b (lz z) : ℝ) : ℂ) * (F a b z - ((wz z * amp b (lz z) : ℝ) : ℂ) * A a c))
          else 0) = R a b' c := by
      intro a b' c
      have h1 : R a b' c = (∑ b, ∑ z, if rz z = c then
          (D b' b : ℂ) * (((wz z * amp b (lz z) : ℝ) : ℂ) * F a b z) else 0) - (M b' c : ℂ) * A a c := by
        rw [hR, hA]
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
        split_ifs
        · push_cast; ring
        · simp
      rw [h1, hM]
      push_cast
      simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
      split_ifs
      · push_cast; ring
      · simp
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := bond_class_sum' wy ly ry fun a b => ∑ z, starRingEnd ℂ (G x a (rz z)) *
      (((wx x * amp (rx x) a : ℝ) : ℂ) * (((wz z * amp b (lz z) : ℝ) : ℂ) *
        (F (lx x) b z - ((wz z * amp b (lz z) : ℝ) : ℂ) * A (lx x) (rz z))))
    have h2 : ∀ a b, ((∑ y, if ly y = a ∧ ry y = b then wy y ^ 2 else 0 : ℝ) : ℂ) = (D a b : ℂ) := by
      intro a b; rw [hD]
    simp only [h2] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hA, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    · refine Finset.sum_congr rfl fun b' _ => ?_
      simp only [← hinner, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single (rz z)]
      · rw [ite_eq_left rfl]; ring
      · intro c _ hc; rw [ite_eq_right (Ne.symm hc)]; simp
      · simp
  have hF : (999 / 1000) ^ 2 * ∑ a, ∑ c, Φ a c ≤
      ∑ x, ∑ y, ∑ z, ‖((wx x * wy y * amp (rx x) (ly y) : ℝ) : ℂ) * F (lx x) (ry y) z‖ ^ 2 := by
    refine (bond_pair_ge amp_norm nx ny (ψ := fun a b => ∑ z, ‖F a b z‖ ^ 2)
      fun a b => by positivity).trans' (le_of_eq ?_) |>.trans (le_of_eq ?_)
    · rw [hΦ]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by simp
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [bond_norm_sq]
  have hG : (999 / 1000) ^ 2 * ∑ x, ∑ b, ∑ c, ‖G x b c‖ ^ 2 ≤
      ∑ x, ∑ y, ∑ z, ‖((wy y * wz z * amp (ry y) (lz z) : ℝ) : ℂ) * G x (ly y) (rz z)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    refine (bond_pair_ge amp_norm ny nz (ψ := fun b c => ‖G x b c‖ ^ 2)
      fun a b => by positivity).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [bond_norm_sq]
  have hE : ∑ x, ∑ b, ∑ c, ‖((wx x * amp (rx x) b : ℝ) : ℂ) * R (lx x) b c‖ ^ 2 ≤
      1001 / 1000 * (32 / 10000) ^ 2 * ∑ a, ∑ c, Φ a c := by
    have hΦ1 : ∀ a c, 0 ≤ Φ a c := by
      intro a c
      rw [hΦ]
      refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun z _ => ?_
      split_ifs <;> positivity
    have h1 := bond_class_le nx (φ := fun a r => ∑ b, ∑ c, amp r b ^ 2 * Φ a c)
      fun a r => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
        mul_nonneg (sq_nonneg _) (hΦ1 _ _)
    have h2 : ∑ a, ∑ r, ∑ b, ∑ c, amp r b ^ 2 * Φ a c = ∑ a, ∑ c, Φ a c := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [← Finset.mul_sum, ← Finset.sum_mul, amp_norm, one_mul]
    rw [h2] at h1
    calc _ ≤ ∑ x, (32 / 10000) ^ 2 * (wx x ^ 2 * ∑ b, ∑ c, amp (rx x) b ^ 2 * Φ (lx x) c) := by
          refine Finset.sum_le_sum fun x _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
          rw [bond_norm_sq]
          calc _ ≤ (wx x * amp (rx x) b) ^ 2 * ((32 / 10000) ^ 2 * Φ (lx x) c) := by
                gcongr; exact hR1 _ _ _
            _ = _ := by ring
      _ ≤ (32 / 10000) ^ 2 * (1001 / 1000 * ∑ a, ∑ c, Φ a c) := by
          rw [← Finset.mul_sum]; gcongr
      _ = _ := by ring
  have hΦ0 : 0 ≤ ∑ a, ∑ c, Φ a c := by
    rw [hΦ]
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun z _ => ?_
    split_ifs <;> positivity
  have hG0 : 0 ≤ ∑ x, ∑ b, ∑ c, ‖G x b c‖ ^ 2 := by positivity
  rw [hsum]
  have hcs : ‖∑ x, ∑ b, ∑ c, starRingEnd ℂ (G x b c) *
        (((wx x * amp (rx x) b : ℝ) : ℂ) * R (lx x) b c)‖ ^ 2 ≤
      (∑ x, ∑ b, ∑ c, ‖G x b c‖ ^ 2) *
        ∑ x, ∑ b, ∑ c, ‖((wx x * amp (rx x) b : ℝ) : ℂ) * R (lx x) b c‖ ^ 2 := by
    have := bond_cauchy (Finset.univ : Finset (X × V × V)) (fun p => starRingEnd ℂ (G p.1 p.2.1 p.2.2))
      fun p => (((wx p.1 * amp (rx p.1) p.2.1 : ℝ) : ℂ) * R (lx p.1) p.2.1 p.2.2)
    simpa only [Fintype.sum_prod_type, RCLike.norm_conj] using this
  rw [← Real.sqrt_mul (by positivity)]
  refine le_of_sq_le_sq (a := _) ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine hcs.trans ?_
  calc _ ≤ (∑ x, ∑ b, ∑ c, ‖G x b c‖ ^ 2) * (1001 / 1000 * (32 / 10000) ^ 2 * ∑ a, ∑ c, Φ a c) := by
        gcongr
    _ ≤ (1 / 100) ^ 2 * (((999 / 1000) ^ 2 * ∑ a, ∑ c, Φ a c) *
          ((999 / 1000) ^ 2 * ∑ x, ∑ b, ∑ c, ‖G x b c‖ ^ 2)) := by
        have := mul_nonneg hΦ0 hG0
        nlinarith
    _ ≤ _ := by gcongr
end threeBlocks

section glue
variable {ι : Type*} [DecidableEq ι] {Y : ι → Type*} {a b c : ι}

/-- Put together three coordinates and all the other coordinates. -/
def bondGlue (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((Y a × Y b × Y c) × ∀ j : {j // j ≠ a ∧ j ≠ b ∧ j ≠ c}, Y j) ≃ ∀ i, Y i where
  toFun p := fun j =>
    if h : j = a then h.symm ▸ p.1.1 else if h' : j = b then h'.symm ▸ p.1.2.1 else
      if h'' : j = c then h''.symm ▸ p.1.2.2 else p.2 ⟨j, h, h', h''⟩
  invFun w := ((w a, w b, w c), fun j => w j.1)
  left_inv := by
    rintro ⟨⟨x, y, z⟩, r⟩
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · simp
    · simp [hab.symm]
    · simp [hac.symm, hbc.symm]
    · funext ⟨j, h1, h2, h3⟩
      simp [h1, h2, h3]
  right_inv := by
    intro w
    funext j
    by_cases h1 : j = a
    · subst h1; simp
    by_cases h2 : j = b
    · subst h2; simp [h1]
    by_cases h3 : j = c
    · subst h3; simp [h1, h2]
    simp [h1, h2, h3]

variable (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
  (p : (Y a × Y b × Y c) × ∀ j : {j // j ≠ a ∧ j ≠ b ∧ j ≠ c}, Y j)

theorem bondGlue_fst : bondGlue hab hac hbc p a = p.1.1 := by simp [bondGlue]
theorem bondGlue_snd : bondGlue hab hac hbc p b = p.1.2.1 := by simp [bondGlue, hab.symm]
theorem bondGlue_thd : bondGlue hab hac hbc p c = p.1.2.2 := by
  simp [bondGlue, hac.symm, hbc.symm]
theorem bondGlue_off {j : ι} (h1 : j ≠ a) (h2 : j ≠ b) (h3 : j ≠ c) :
    bondGlue hab hac hbc p j = p.2 ⟨j, h1, h2, h3⟩ := by simp [bondGlue, h1, h2, h3]

theorem bondGlue_sum [Fintype ι] [∀ i, Fintype (Y i)] {M : Type*} [AddCommMonoid M]
    (H : (∀ i, Y i) → M) : ∑ w, H w = ∑ r, ∑ x, ∑ y, ∑ z, H (bondGlue hab hac hbc ((x, y, z), r)) := by
  rw [← Equiv.sum_comp (bondGlue hab hac hbc) H, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
end glue

/-- Blocks `i` with finitely many words `X i`, weights, a left and a right label for each word,
and one amplitude for each pair of neighboring labels. -/
structure BondData (q : ℕ) (X : ZMod q → Type) [∀ i, Fintype (X i)] (V : Type) [Fintype V]
    [DecidableEq V] where
  wt : ∀ i, X i → ℝ
  lab : ∀ i, X i → V
  rab : ∀ i, X i → V
  amp : V → V → ℝ
  wt_nonneg : ∀ i x, 0 ≤ wt i x
  amp_nonneg : ∀ a b, 0 ≤ amp a b
  amp_norm : ∑ a, ∑ b, amp a b ^ 2 = 1
  /-- each class of words with given labels has nearly total weight one -/
  near : ∀ i a b, |∑ x, (if lab i x = a ∧ rab i x = b then wt i x ^ 2 else 0) - 1| ≤ 1 / 1000

variable {q : ℕ} [NeZero q] {X : ZMod q → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {V : Type} [Fintype V] [DecidableEq V]

/-- The vectors that have the form of a joined pair on the blocks `i, i + 1`. -/
def BondData.Coherent (B : BondData q X V) (i : ZMod q) (v : (∀ i, X i) → ℂ) : Prop :=
  ∃ f : V → V → (∀ i, X i) → ℂ,
    (∀ a b w w', (∀ j, j ≠ i → j ≠ i + 1 → w j = w' j) → f a b w = f a b w') ∧
    ∀ w, v w = ((B.wt i (w i) * B.wt (i + 1) (w (i + 1)) *
      B.amp (B.rab i (w i)) (B.lab (i + 1) (w (i + 1))) : ℝ) : ℂ) *
        f (B.lab i (w i)) (B.rab (i + 1) (w (i + 1))) w

/-- The joined ring state before normalization. -/
noncomputable def BondData.ring (B : BondData q X V) : (∀ i, X i) → ℂ := fun w =>
  ((∏ i, (B.wt i (w i) * B.amp (B.rab i (w i)) (B.lab (i + 1) (w (i + 1)))) : ℝ) : ℂ)

namespace BondData
variable (B : BondData q X V)

/-- Equal off the blocks `i, i + 1`, with the same outer labels on these two blocks. -/
def Rel (i : ZMod q) (w w' : ∀ i, X i) : Prop :=
  (∀ j, j ≠ i → j ≠ i + 1 → w j = w' j) ∧ B.lab i (w i) = B.lab i (w' i) ∧
    B.rab (i + 1) (w (i + 1)) = B.rab (i + 1) (w' (i + 1))

/-- The factors of the ring weight that belong to the blocks `i, i + 1` and their bond. -/
def fac (i : ZMod q) (w : ∀ i, X i) : ℝ :=
  B.wt i (w i) * B.wt (i + 1) (w (i + 1)) * B.amp (B.rab i (w i)) (B.lab (i + 1) (w (i + 1)))

variable {B}

theorem Rel.refl (i : ZMod q) (w : ∀ i, X i) : B.Rel i w w := ⟨fun _ _ _ => rfl, rfl, rfl⟩
theorem Rel.symm {i : ZMod q} {w w' : ∀ i, X i} (h : B.Rel i w w') : B.Rel i w' w :=
  ⟨fun j h1 h2 => (h.1 j h1 h2).symm, h.2.1.symm, h.2.2.symm⟩
theorem Rel.trans {i : ZMod q} {w w' w'' : ∀ i, X i} (h : B.Rel i w w') (h' : B.Rel i w' w'') :
    B.Rel i w w'' :=
  ⟨fun j h1 h2 => (h.1 j h1 h2).trans (h'.1 j h1 h2), h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

/-- A joined pair is the pair weight times a function of the outer labels and the other blocks. -/
theorem coherent_iff {i : ZMod q} {v : (∀ i, X i) → ℂ} : B.Coherent i v ↔
    ∃ F : (∀ i, X i) → ℂ, (∀ w w', B.Rel i w w' → F w = F w') ∧ ∀ w, v w = (B.fac i w : ℂ) * F w := by
  constructor
  · rintro ⟨f, hf, hv⟩
    refine ⟨fun w => f (B.lab i (w i)) (B.rab (i + 1) (w (i + 1))) w, fun w w' h => ?_, hv⟩
    simp only [h.2.1, h.2.2]
    exact hf _ _ _ _ h.1
  · rintro ⟨F, hF, hv⟩
    classical
    let S : V → V → (∀ i, X i) → (∀ i, X i) → Prop := fun a b w w' =>
      (∀ j, j ≠ i → j ≠ i + 1 → w j = w' j) ∧ B.lab i (w' i) = a ∧ B.rab (i + 1) (w' (i + 1)) = b
    refine ⟨fun a b w => if h : ∃ w', S a b w w' then F h.choose else 0, ?_, ?_⟩
    · intro a b w w' h
      have : S a b w = S a b w' := by
        funext w''
        exact propext ⟨fun h' => ⟨fun j h1 h2 => (h j h1 h2).symm.trans (h'.1 j h1 h2), h'.2⟩,
          fun h' => ⟨fun j h1 h2 => (h j h1 h2).trans (h'.1 j h1 h2), h'.2⟩⟩
      simp only [this]
    · intro w
      have h : ∃ w', S (B.lab i (w i)) (B.rab (i + 1) (w (i + 1))) w w' :=
        ⟨w, fun _ _ _ => rfl, rfl, rfl⟩
      have h2 := h.choose_spec
      simp only [dite_eq_left h]
      rw [hv w, hF w h.choose ⟨h2.1, h2.2.1.symm, h2.2.2.symm⟩]
      rfl

variable (B) in
/-- The factors of the ring weight that do not belong to the blocks `i, i + 1` and their bond. -/
def rest (i : ZMod q) (w : ∀ i, X i) : ℝ :=
  (∏ j ∈ (Finset.univ.erase i).erase (i + 1), B.wt j (w j)) *
    ∏ j ∈ Finset.univ.erase i, B.amp (B.rab j (w j)) (B.lab (j + 1) (w (j + 1)))

theorem ring_eq (h1 : (1 : ZMod q) ≠ 0) (i : ZMod q) (w : ∀ i, X i) :
    B.ring w = ((B.fac i w * B.rest i w : ℝ) : ℂ) := by
  have h2 : i + 1 ∈ Finset.univ.erase i := by simp [h1]
  unfold ring rest fac
  congr 1
  rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ h2,
    ← Finset.mul_prod_erase Finset.univ (fun j => B.amp (B.rab j (w j)) _) (Finset.mem_univ i)]
  ring

theorem rest_rel {i : ZMod q} {w w' : ∀ i, X i} (h : B.Rel i w w') : B.rest i w = B.rest i w' := by
  unfold rest
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    rw [h.1 j hj.2.1 hj.1]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_erase] at hj
    have e1 : B.rab j (w j) = B.rab j (w' j) := by
      by_cases h3 : j = i + 1
      · subst h3; exact h.2.2
      · rw [h.1 j hj.1 h3]
    have e2 : B.lab (j + 1) (w (j + 1)) = B.lab (j + 1) (w' (j + 1)) := by
      by_cases h3 : j + 1 = i
      · rw [h3]; exact h.2.1
      · rw [h.1 (j + 1) h3 (fun h4 => hj.1 (add_right_cancel h4))]
    rw [e1, e2]

theorem ring_coherent (h1 : (1 : ZMod q) ≠ 0) (i : ZMod q) : B.Coherent i B.ring :=
  coherent_iff.2 ⟨fun w => (B.rest i w : ℂ), fun w w' h => by simp only [rest_rel h],
    fun w => by rw [ring_eq h1 i]; push_cast; rfl⟩

variable (B) in
/-- Each class contains a word of positive weight. -/
theorem exists_word (i : ZMod q) (a b : V) : ∃ x, B.lab i x = a ∧ B.rab i x = b ∧ B.wt i x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := B.near i a b
  have h2 : ∑ x, (if B.lab i x = a ∧ B.rab i x = b then B.wt i x ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h
    · rw [hcon x h.1 h.2]; simp
    · rfl
  rw [h2] at h1
  norm_num at h1

theorem ring_ne_zero_iff {w : ∀ i, X i} : B.ring w ≠ 0 ↔ (∀ i, B.wt i (w i) ≠ 0) ∧
    ∀ i, B.amp (B.rab i (w i)) (B.lab (i + 1) (w (i + 1))) ≠ 0 := by
  unfold ring
  rw [Complex.ofReal_ne_zero, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, mul_ne_zero_iff, forall_and]

variable (B) in
/-- A choice of a word for each class. -/
noncomputable def word (i : ZMod q) (a b : V) : X i := (B.exists_word i a b).choose
theorem word_spec (i : ZMod q) (a b : V) : B.lab i (B.word i a b) = a ∧
    B.rab i (B.word i a b) = b ∧ B.wt i (B.word i a b) ≠ 0 := (B.exists_word i a b).choose_spec

variable (B) in
/-- The ring configuration of chosen words with prescribed bonds. -/
noncomputable def words (e : ZMod q → V × V) : ∀ i, X i := fun i =>
  B.word i (e (i - 1)).2 (e i).1

theorem ring_words {e : ZMod q → V × V} (he : ∀ i, B.amp (e i).1 (e i).2 ≠ 0) :
    B.ring (B.words e) ≠ 0 := by
  rw [ring_ne_zero_iff]
  refine ⟨fun i => (word_spec _ _ _).2.2, fun i => ?_⟩
  unfold words
  rw [(word_spec _ _ _).2.1, (word_spec _ _ _).1, add_sub_cancel_right]
  exact he i

variable (B) in
theorem exists_amp : ∃ e : V × V, B.amp e.1 e.2 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := B.amp_norm
  simp [fun a b => hcon (a, b)] at h1

theorem ring_ne_zero : B.ring ≠ 0 := by
  obtain ⟨e, he⟩ := B.exists_amp
  intro h
  exact ring_words (B := B) (e := fun _ => e) (fun _ => he) (by rw [h]; rfl)

/-- The ring state is the only common zero. -/
theorem coherent_all (h1 : (1 : ZMod q) ≠ 0) {v : (∀ i, X i) → ℂ} (hv : ∀ i, B.Coherent i v) :
    ∃ c : ℂ, v = c • B.ring := by
  have hzero : ∀ w, B.ring w = 0 → v w = 0 := by
    intro w hw
    have h2 : ¬ ((∀ i, B.wt i (w i) ≠ 0) ∧
      ∀ i, B.amp (B.rab i (w i)) (B.lab (i + 1) (w (i + 1))) ≠ 0) :=
        fun h => ring_ne_zero_iff.2 h hw
    obtain ⟨i, hi⟩ : ∃ i, B.fac i w = 0 := by
      by_contra hcon
      push Not at hcon
      unfold fac at hcon
      simp only [mul_ne_zero_iff] at hcon
      exact h2 ⟨fun i => (hcon i).1.1, fun i => (hcon i).2⟩
    obtain ⟨F, -, hF⟩ := coherent_iff.1 (hv i)
    rw [hF w, hi]; simp
  have hrel : ∀ i w w', B.Rel i w w' → B.ring w ≠ 0 → B.ring w' ≠ 0 →
      v w / B.ring w = v w' / B.ring w' := by
    intro i w w' h hw hw'
    obtain ⟨F, hF1, hF⟩ := coherent_iff.1 (hv i)
    rw [ring_eq h1 i] at hw hw' ⊢
    rw [ring_eq h1 i w', hF w, hF w', hF1 w w' h, ← rest_rel h]
    rw [← rest_rel h] at hw'
    push_cast at hw hw' ⊢
    rw [mul_div_mul_left _ _ (left_ne_zero_of_mul hw), mul_div_mul_left _ _ (left_ne_zero_of_mul hw')]
  have hwords : ∀ w, B.ring w ≠ 0 → v w / B.ring w =
      v (B.words fun i => (B.rab i (w i), B.lab (i + 1) (w (i + 1)))) /
        B.ring (B.words fun i => (B.rab i (w i), B.lab (i + 1) (w (i + 1)))) := by
    intro w hw
    have hw2 := ring_ne_zero_iff.1 hw
    have good : ∀ w', (∀ j, w' j ∈ {x | B.lab j x = B.lab j (w j) ∧ B.rab j x = B.rab j (w j) ∧
        B.wt j x ≠ 0}) → B.ring w' ≠ 0 := by
      intro w' h
      refine ring_ne_zero_iff.2 ⟨fun i => (h i).2.2, fun i => ?_⟩
      rw [(h i).2.1, (h (i + 1)).1]
      exact hw2.2 i
    refine bond_sweep (fun j => {x | B.lab j x = B.lab j (w j) ∧ B.rab j x = B.rab j (w j) ∧
      B.wt j x ≠ 0}) (fun w => v w / B.ring w) ?_ (fun j => ⟨rfl, rfl, hw2.1 j⟩) ?_
    · intro w' i x hw' hx
      have hup : ∀ j, Function.update w' i x j ∈ {x | B.lab j x = B.lab j (w j) ∧
          B.rab j x = B.rab j (w j) ∧ B.wt j x ≠ 0} := by
        intro j
        by_cases h : j = i
        · subst h; rw [Function.update_self]; exact hx
        · rw [Function.update_of_ne h]; exact hw' j
      refine hrel i _ _ ⟨fun j h _ => Function.update_of_ne h _ _, ?_, ?_⟩ (good _ hup) (good _ hw')
      · rw [(hup i).1, (hw' i).1]
      · rw [(hup (i + 1)).2.1, (hw' (i + 1)).2.1]
    · intro j
      unfold words
      have h := word_spec (B := B) j (B.lab (j - 1 + 1) (w (j - 1 + 1))) (B.rab j (w j))
      refine ⟨h.1.trans ?_, h.2.1, h.2.2⟩
      rw [sub_add_cancel]
  have hbonds : ∀ e e' : ZMod q → V × V, (∀ i, B.amp (e i).1 (e i).2 ≠ 0) →
      (∀ i, B.amp (e' i).1 (e' i).2 ≠ 0) →
      v (B.words e) / B.ring (B.words e) = v (B.words e') / B.ring (B.words e') := by
    intro e e' he he'
    refine bond_sweep (fun _ => {e | B.amp e.1 e.2 ≠ 0})
      (fun e => v (B.words e) / B.ring (B.words e)) ?_ he he'
    intro e i x he hx
    have hup : ∀ j, B.amp (Function.update e i x j).1 (Function.update e i x j).2 ≠ 0 := by
      intro j
      by_cases h : j = i
      · subst h; rw [Function.update_self]; exact hx
      · rw [Function.update_of_ne h]; exact he j
    refine hrel i _ _ ⟨fun j h h' => ?_, ?_, ?_⟩ (ring_words hup) (ring_words he)
    · unfold words
      rw [Function.update_of_ne h, Function.update_of_ne (fun h3 => h' (by rw [← h3]; ring))]
    · unfold words
      rw [(word_spec _ _ _).1, (word_spec _ _ _).1,
        Function.update_of_ne (fun h3 => h1 (by simpa using h3))]
    · unfold words
      rw [(word_spec _ _ _).2.1, (word_spec _ _ _).2.1,
        Function.update_of_ne (fun h3 => h1 (by simpa using h3))]
  obtain ⟨e, he⟩ := B.exists_amp
  refine ⟨v (B.words fun _ => e) / B.ring (B.words fun _ => e), ?_⟩
  funext w
  by_cases hw : B.ring w = 0
  · simp [hw, hzero w hw]
  · rw [Pi.smul_apply, smul_eq_mul, ← hbonds (fun i => (B.rab i (w i), B.lab (i + 1) (w (i + 1)))) _
      (ring_ne_zero_iff.1 hw).2 (fun _ => he), ← hwords w hw, div_mul_cancel₀ _ hw]

/-- The overlap estimate for two neighboring pairs of blocks. -/
theorem near_neighbor (h1 : (1 : ZMod q) ≠ 0) (h2 : (1 : ZMod q) + 1 ≠ 0) {i : ZMod q}
    {u : (∀ i, X i) → ℂ} (hu : B.Coherent i u) :
    ∃ t, B.Coherent i t ∧ B.Coherent (i + 1) t ∧ ∀ v, B.Coherent (i + 1) v →
      ‖∑ w, starRingEnd ℂ (v w) * (u w - t w)‖ ≤
        1 / 100 * (√(∑ w, ‖u w‖ ^ 2) * √(∑ w, ‖v w‖ ^ 2)) := by
  have hab : i ≠ i + 1 := by simpa using h1
  have hbc : i + 1 ≠ i + 1 + 1 := by simpa using h1
  have hac : i ≠ i + 1 + 1 := by rw [add_assoc]; simpa using h2
  obtain ⟨f, hf, hu⟩ := hu
  obtain ⟨A, hA⟩ : ∃ A : (∀ i, X i) → V → V → ℂ, A = fun w l r => ∑ b, ∑ z,
    if B.rab (i + 1 + 1) z = r then ((B.wt (i + 1 + 1) z * B.amp b (B.lab (i + 1 + 1) z) : ℝ) : ℂ) *
      f l b (Function.update w (i + 1 + 1) z) else 0 := ⟨_, rfl⟩
  have hA1 : ∀ w w', (∀ j, j ≠ i → j ≠ i + 1 → j ≠ i + 1 + 1 → w j = w' j) → A w = A w' := by
    intro w w' h
    rw [hA]
    funext l r
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hf l b (Function.update w (i + 1 + 1) z) (Function.update w' (i + 1 + 1) z)]
    intro j hj1 hj2
    by_cases hj3 : j = i + 1 + 1
    · subst hj3; simp
    · rw [Function.update_of_ne hj3, Function.update_of_ne hj3]; exact h j hj1 hj2 hj3
  refine ⟨fun w => ((B.wt i (w i) * B.wt (i + 1) (w (i + 1)) *
    B.amp (B.rab i (w i)) (B.lab (i + 1) (w (i + 1))) * (B.wt (i + 1 + 1) (w (i + 1 + 1)) *
      B.amp (B.rab (i + 1) (w (i + 1))) (B.lab (i + 1 + 1) (w (i + 1 + 1)))) : ℝ) : ℂ) *
        A w (B.lab i (w i)) (B.rab (i + 1 + 1) (w (i + 1 + 1))), ?_, ?_, ?_⟩
  · refine ⟨fun l r w => ((B.wt (i + 1 + 1) (w (i + 1 + 1)) *
      B.amp r (B.lab (i + 1 + 1) (w (i + 1 + 1))) : ℝ) : ℂ) *
        A w l (B.rab (i + 1 + 1) (w (i + 1 + 1))), ?_, ?_⟩
    · intro l r w w' h
      beta_reduce
      rw [hA1 w w' fun j a b _ => h j a b, h _ hac.symm hbc.symm]
    · intro w; push_cast; ring
  · refine ⟨fun l r w => ((B.wt i (w i) * B.amp (B.rab i (w i)) l : ℝ) : ℂ) *
        A w (B.lab i (w i)) r, ?_, ?_⟩
    · intro l r w w' h
      beta_reduce
      rw [hA1 w w' fun j _ b c => h j b c, h _ hab hac]
    · intro w; push_cast; ring
  · rintro v ⟨g, hg, hv⟩
    obtain ⟨a₀, -⟩ := B.exists_amp
    obtain ⟨W₀, hW₀⟩ : ∃ W₀ : (∀ j : {j // j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i + 1 + 1}, X j) → ∀ i, X i,
      W₀ = fun r => bondGlue hab hac hbc ((B.word _ a₀.1 a₀.1, B.word _ a₀.1 a₀.1,
        B.word _ a₀.1 a₀.1), r) := ⟨_, rfl⟩
    have hW : ∀ x y z r j, j ≠ i → j ≠ i + 1 → j ≠ i + 1 + 1 →
        bondGlue hab hac hbc ((x, y, z), r) j = W₀ r j := by
      intro x y z r j a b c
      rw [hW₀, bondGlue_off _ _ _ _ a b c]
      simp only
      rw [bondGlue_off _ _ _ _ a b c]
    -- the values on one slice
    have hu' : ∀ x y z r, u (bondGlue hab hac hbc ((x, y, z), r)) =
        ((B.wt i x * B.wt (i + 1) y * B.amp (B.rab i x) (B.lab (i + 1) y) : ℝ) : ℂ) *
          f (B.lab i x) (B.rab (i + 1) y) (Function.update (W₀ r) (i + 1 + 1) z) := by
      intro x y z r
      rw [hu, bondGlue_fst, bondGlue_snd]
      congr 1
      refine hf _ _ _ _ fun j a b => ?_
      by_cases c : j = i + 1 + 1
      · subst c; rw [bondGlue_thd, Function.update_self]
      · rw [hW _ _ _ _ j a b c, Function.update_of_ne c]
    have hv' : ∀ x y z r, v (bondGlue hab hac hbc ((x, y, z), r)) =
        ((B.wt (i + 1) y * B.wt (i + 1 + 1) z *
          B.amp (B.rab (i + 1) y) (B.lab (i + 1 + 1) z) : ℝ) : ℂ) *
          g (B.lab (i + 1) y) (B.rab (i + 1 + 1) z) (Function.update (W₀ r) i x) := by
      intro x y z r
      rw [hv, bondGlue_thd, bondGlue_snd]
      congr 1
      refine hg _ _ _ _ fun j b c => ?_
      by_cases a : j = i
      · subst a; rw [bondGlue_fst, Function.update_self]
      · rw [hW _ _ _ _ j a b c, Function.update_of_ne a]
    have hA' : ∀ x y z r, A (bondGlue hab hac hbc ((x, y, z), r)) = A (W₀ r) :=
      fun x y z r => hA1 _ _ fun j a b c => hW _ _ _ _ j a b c
    simp only [bondGlue_sum hab hac hbc, hu', hv', hA', bondGlue_fst, bondGlue_snd, bondGlue_thd]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => ?_).trans
      ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left
        (Real.sum_sqrt_mul_sqrt_le _ (fun r => ?_) fun r => ?_) (by norm_num))))
    · have := bond_three_blocks B.amp_norm (B.near i) (B.near (i + 1)) (B.near (i + 1 + 1))
        (fun l b z => f l b (Function.update (W₀ r) (i + 1 + 1) z))
        (fun x l b => g l b (Function.update (W₀ r) i x))
      rw [hA]
      exact this
    · positivity
    · positivity

open Classical in
variable (B) in
/-- The total squared pair weight of the class of `w`. -/
noncomputable def nrm (i : ZMod q) (w : ∀ i, X i) : ℝ :=
  ∑ w', if B.Rel i w w' then B.fac i w' ^ 2 else 0

open Classical in
variable (B) in
/-- The orthogonal projection onto the joined pairs, as a formula. -/
noncomputable def avg (i : ZMod q) (v : (∀ i, X i) → ℂ) : (∀ i, X i) → ℂ := fun w =>
  ∑ w', if B.Rel i w w' then ((B.fac i w * B.fac i w' / B.nrm i w : ℝ) : ℂ) * v w' else 0

theorem rel_congr {i : ZMod q} {w w1 : ∀ i, X i} (h : B.Rel i w w1) (w' : ∀ i, X i) :
    B.Rel i w w' ↔ B.Rel i w1 w' := ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

theorem nrm_congr {i : ZMod q} {w w1 : ∀ i, X i} (h : B.Rel i w w1) : B.nrm i w = B.nrm i w1 := by
  classical
  unfold nrm
  exact Finset.sum_congr rfl fun w' _ => ite_congr (propext (rel_congr h w')) (fun _ => rfl) fun _ => rfl

theorem avg_coherent (i : ZMod q) (v : (∀ i, X i) → ℂ) : B.Coherent i (B.avg i v) := by
  classical
  refine coherent_iff.2 ⟨fun w => ∑ w', if B.Rel i w w' then
    ((B.fac i w' / B.nrm i w : ℝ) : ℂ) * v w' else 0, ?_, ?_⟩
  · intro w w1 h
    simp only [rel_congr h, nrm_congr h]
  · intro w
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    split_ifs
    · push_cast; ring
    · simp

theorem avg_inner {i : ZMod q} {v : (∀ i, X i) → ℂ} (hv : B.Coherent i v) (u : (∀ i, X i) → ℂ) :
    ∑ w, starRingEnd ℂ (v w) * (u w - B.avg i u w) = 0 := by
  classical
  obtain ⟨G, hG, hv⟩ := coherent_iff.1 hv
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  unfold avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : ∀ w', starRingEnd ℂ (v w') * (if B.Rel i w' w then
      ((B.fac i w' * B.fac i w / B.nrm i w' : ℝ) : ℂ) * u w else 0) =
      ((if B.Rel i w w' then B.fac i w' ^ 2 else 0 : ℝ) : ℂ) *
        (starRingEnd ℂ (G w) * ((B.fac i w / B.nrm i w : ℝ) : ℂ) * u w) := by
    intro w'
    by_cases h : B.Rel i w w'
    · rw [ite_eq_left h, ite_eq_left h.symm, hv, map_mul, Complex.conj_ofReal, hG w w' h,
        nrm_congr h]
      push_cast; ring
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]; simp
  simp only [h1]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  change _ = ((B.nrm i w : ℝ) : ℂ) * _
  rw [hv, map_mul, Complex.conj_ofReal]
  by_cases h : B.nrm i w = 0
  · have h2 : B.fac i w = 0 := by
      have h3 : B.fac i w ^ 2 ≤ B.nrm i w := by
        unfold nrm
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun w' _ => ?_) (Finset.mem_univ w))
        · rw [ite_eq_left (Rel.refl i w)]
        · split_ifs <;> positivity
      nlinarith [sq_nonneg (B.fac i w)]
    rw [h2]; simp
  · have h' : ((B.nrm i w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
    push_cast
    field_simp

/-- Projecting one pair of blocks keeps the joined form on a far pair. -/
theorem avg_far {i j : ZMod q} (hij : i ≠ j) (hij1 : i ≠ j + 1) (hji : j ≠ i + 1)
    {u : (∀ i, X i) → ℂ} (hu : B.Coherent i u) : B.Coherent i (B.avg j u) := by
  classical
  obtain ⟨F, hF, hu⟩ := coherent_iff.1 hu
  have hij2 : i + 1 ≠ j + 1 := fun h => hij (add_right_cancel h)
  refine coherent_iff.2 ⟨fun w => ∑ w', if B.Rel j w w' then
    ((B.fac j w * B.fac j w' / B.nrm j w : ℝ) : ℂ) * F w' else 0, ?_, ?_⟩
  · intro w w1 h
    let τ : (∀ i, X i) ≃ ∀ i, X i := Equiv.piCongrRight fun k => Equiv.swap (w k) (w1 k)
    have t1 : ∀ w' k, k ≠ i → k ≠ i + 1 → τ w' k = w' k := by
      intro w' k a b
      change Equiv.swap (w k) (w1 k) (w' k) = w' k
      rw [h.1 k a b, Equiv.swap_self]; rfl
    have t2 : ∀ w' k, w1 k = τ w' k ↔ w k = w' k := by
      intro w' k
      change w1 k = Equiv.swap (w k) (w1 k) (w' k) ↔ _
      conv_lhs => lhs; rw [← Equiv.swap_apply_left (w k) (w1 k)]
      exact (Equiv.swap (w k) (w1 k)).apply_eq_iff_eq
    have t3 : ∀ w', B.fac j (τ w') = B.fac j w' := by
      intro w'
      unfold fac
      rw [t1 w' j hij.symm hji, t1 w' (j + 1) hij1.symm hij2.symm]
    have t4 : B.fac j w = B.fac j w1 := by
      unfold fac
      rw [h.1 j hij.symm hji, h.1 (j + 1) hij1.symm hij2.symm]
    have t5 : ∀ w', B.Rel j w1 (τ w') ↔ B.Rel j w w' := by
      intro w'
      unfold Rel
      simp only [t2]
      rw [t1 w' j hij.symm hji, t1 w' (j + 1) hij1.symm hij2.symm, h.1 j hij.symm hji,
        h.1 (j + 1) hij1.symm hij2.symm]
    have t6 : B.nrm j w = B.nrm j w1 := by
      unfold nrm
      refine Fintype.sum_equiv τ _ _ fun w' => ?_
      simp only [t5, t3]
    refine Fintype.sum_equiv τ _ _ fun w' => ?_
    simp only [t5, t3, t4, t6]
    by_cases h' : B.Rel j w w'
    · rw [ite_eq_left h', ite_eq_left h', hF w' (τ w')]
      refine ⟨fun k a b => (t1 w' k a b).symm, ?_, ?_⟩
      · rw [← (t2 w' i).2 (h'.1 i hij hij1), ← h'.1 i hij hij1]; exact h.2.1
      · rw [← (t2 w' (i + 1)).2 (h'.1 (i + 1) hji.symm hij2), ← h'.1 (i + 1) hji.symm hij2]
        exact h.2.2
    · rw [ite_eq_right h', ite_eq_right h']
  · intro w
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    split_ifs with h
    · have : B.fac i w' = B.fac i w := by
        unfold fac
        rw [h.1 i hij hij1, h.1 (i + 1) hji.symm hij2]
      rw [hu, this]; ring
    · simp

end BondData
section assembly

/-- The three nonzero small steps on a ring of at least four blocks. -/
theorem bond_steps (hq : 4 ≤ q) : (1 : ZMod q) ≠ 0 ∧ (1 : ZMod q) + 1 ≠ 0 := by
  have h : ∀ k : ℕ, 0 < k → k < 4 → ((k : ℕ) : ZMod q) ≠ 0 := by
    intro k h0 h4 h
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff k q).1 h)
    omega
  refine ⟨by simpa using h 1 (by norm_num) (by norm_num), ?_⟩
  have := h 2 (by norm_num) (by norm_num)
  push_cast at this
  rwa [one_add_one_eq_two]

/-- A sum of vectors with small negative overlaps between ring neighbors only. -/
theorem bond_ring_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (h1 : (1 : ZMod q) ≠ 0) (a : ZMod q → E)
    (hnear : ∀ i, -(1 / 100 * (‖a i‖ ^ 2 + ‖a (i + 1)‖ ^ 2)) ≤
      2 * RCLike.re (inner ℂ (a i) (a (i + 1))))
    (hfar : ∀ i j, i ≠ j → i ≠ j + 1 → j ≠ i + 1 → 0 ≤ RCLike.re (inner ℂ (a i) (a j))) :
    49 / 50 * ∑ i, ‖a i‖ ^ 2 ≤ ‖∑ i, a i‖ ^ 2 := by
  classical
  have e1 : ‖∑ i, a i‖ ^ 2 = ∑ i, ∑ j, RCLike.re (inner ℂ (a i) (a j)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, map_sum]
  have e2 : ∀ i j, (if i = j then ‖a i‖ ^ 2 else 0) -
      1 / 200 * ((if j = i + 1 then ‖a i‖ ^ 2 + ‖a j‖ ^ 2 else 0) +
        if i = j + 1 then ‖a i‖ ^ 2 + ‖a j‖ ^ 2 else 0) ≤ RCLike.re (inner ℂ (a i) (a j)) := by
    intro i j
    have p1 : 0 ≤ ‖a i‖ ^ 2 := by positivity
    have p2 : 0 ≤ ‖a j‖ ^ 2 := by positivity
    by_cases c1 : i = j
    · subst c1
      have : i ≠ i + 1 := by simpa using h1
      simp only [ite_true, this, ite_false]
      rw [inner_self_eq_norm_sq]; linarith
    · by_cases c2 : j = i + 1
      · have h3 := hnear i
        rw [← c2] at h3
        simp only [c2, ite_true]
        rw [← c2]
        split_ifs <;> linarith
      · by_cases c3 : i = j + 1
        · have h3 := hnear j
          rw [← c3, inner_re_symm] at h3
          simp only [c1, ite_false, c2]
          rw [ite_eq_left c3]
          linarith
        · simp only [c1, c2, c3, ite_false]
          have := hfar i j c1 c3 c2
          linarith
  have e3 : ∑ i, ‖a (i + 1)‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) fun i => ‖a i‖ ^ 2
  have e4 : ∑ i, ∑ j, (if j = i + 1 then ‖a i‖ ^ 2 + ‖a j‖ ^ 2 else 0) = 2 * ∑ i, ‖a i‖ ^ 2 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_add_distrib, e3]
    ring
  have e5 : ∑ i, ∑ j, (if i = j + 1 then ‖a i‖ ^ 2 + ‖a j‖ ^ 2 else 0) = 2 * ∑ i, ‖a i‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_add_distrib, e3]
    ring
  have e6 : ∑ i, ∑ j, (if i = j then ‖a i‖ ^ 2 else 0) = ∑ i, ‖a i‖ ^ 2 := by simp
  rw [e1]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => e2 i j)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, e6] at e4 e5 ⊢
  rw [e4, e5]; ring
end assembly

/-- The projections `p i` off the joined pairs have the ring state as only common zero, and
their sum is at least `49/50` off that state. -/
theorem bond_gap (hq : 4 ≤ q) (B : BondData q X V)
    (p : ZMod q → Matrix (∀ i, X i) (∀ i, X i) ℂ) (hp : ∀ i, (p i).IsHermitian)
    (hp2 : ∀ i, p i * p i = p i) (hker : ∀ i v, p i *ᵥ v = 0 ↔ B.Coherent i v) :
    B.ring ≠ 0 ∧ (∀ i, p i *ᵥ B.ring = 0) ∧
    ((∑ i, p i) - ((49 / 50 : ℝ) : ℂ) • (1 - (star B.ring ⬝ᵥ B.ring)⁻¹ •
      Matrix.vecMulVec B.ring (star B.ring))).PosSemidef := by
  classical
  obtain ⟨h1, h2⟩ := bond_steps hq
  have hr0 : B.ring ≠ 0 := BondData.ring_ne_zero
  have hpr : ∀ i, p i *ᵥ B.ring = 0 := fun i => (hker i _).2 (BondData.ring_coherent h1 i)
  refine ⟨hr0, hpr, ?_⟩
  -- the projections as maps of the Hilbert space
  obtain ⟨P, hP⟩ : ∃ P : ZMod q → EuclideanSpace ℂ (∀ i, X i) →ₗ[ℂ] EuclideanSpace ℂ (∀ i, X i),
    P = fun i => (p i).toEuclideanLin := ⟨_, rfl⟩
  have hPv : ∀ i x, P i x = WithLp.toLp 2 (p i *ᵥ x.ofLp) := by
    intro i x; rw [hP]; rfl
  have hPs : ∀ i, (P i).IsSymmetric := by
    intro i; rw [hP]; exact Matrix.isSymmetric_toEuclideanLin_iff.2 (hp i)
  have hPP : ∀ i x, P i (P i x) = P i x := by
    intro i x; simp only [hPv, Matrix.mulVec_mulVec, hp2]
  have hP0 : ∀ i x, P i x = 0 ↔ B.Coherent i x.ofLp := by
    intro i x
    rw [hPv, ← hker i, WithLp.toLp_eq_zero]
  have hin : ∀ x y : EuclideanSpace ℂ (∀ i, X i), inner ℂ x y =
      ∑ w, starRingEnd ℂ (x.ofLp w) * y.ofLp w := by
    intro x y
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun w _ => by rw [RCLike.inner_apply, mul_comm]
  have hnear : ∀ x i, -(1 / 100 * (‖P i x‖ ^ 2 + ‖P (i + 1) x‖ ^ 2)) ≤
      2 * RCLike.re (inner ℂ (P i x) (P (i + 1) x)) := by
    intro x i
    refine bond_two_projections (hPs i) (hPs (i + 1)) (hPP i) (hPP (i + 1)) (by norm_num) ?_ x
    intro u hu
    obtain ⟨t, ht1, ht2, ht⟩ := BondData.near_neighbor h1 h2 ((hP0 i u).1 hu)
    refine ⟨WithLp.toLp 2 t, (hP0 _ _).2 ht1, (hP0 _ _).2 ht2, fun v hv => ?_⟩
    have := ht v.ofLp ((hP0 _ _).1 hv)
    rw [hin, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact this
  have hfar : ∀ x i j, i ≠ j → i ≠ j + 1 → j ≠ i + 1 →
      0 ≤ RCLike.re (inner ℂ (P i x) (P j x)) := by
    intro x i j c1 c2 c3
    have := bond_two_projections (hPs i) (hPs j) (hPP i) (hPP j) le_rfl ?_ x
    · linarith
    intro u hu
    have hu' := (hP0 i u).1 hu
    refine ⟨WithLp.toLp 2 (B.avg j u.ofLp), (hP0 _ _).2 (BondData.avg_far c1 c2 c3 hu'),
      (hP0 _ _).2 (BondData.avg_coherent j _), fun v hv => ?_⟩
    have := BondData.avg_inner ((hP0 _ _).1 hv) u.ofLp
    rw [hin]
    refine le_of_eq ?_
    rw [zero_mul, norm_eq_zero]
    exact this
  -- the sum of the projections
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, P i := ⟨_, rfl⟩
  have hSx : ∀ x, S x = ∑ i, P i x := by intro x; rw [hS, LinearMap.sum_apply]
  have hSs : S.IsSymmetric := by
    intro x y
    rw [hSx, hSx, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ => hPs i x y
  have hSn : ∀ x, RCLike.re (inner ℂ x (S x)) = ∑ i, ‖P i x‖ ^ 2 := by
    intro x
    rw [hSx, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hPP i x, ← hPs i x (P i x), hPP i x, inner_self_eq_norm_sq]
  have hSk : ∀ k, S k = 0 → ∃ c : ℂ, k = c • WithLp.toLp 2 B.ring := by
    intro k hk
    have h3 := hSn k
    rw [hk, inner_zero_right, map_zero] at h3
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖P i k‖).1 h3.symm
    obtain ⟨c, hc⟩ := BondData.coherent_all h1 (B := B) (v := k.ofLp) fun i =>
      (hP0 i k).1 (by simpa using h4 i (Finset.mem_univ i))
    exact ⟨c, by rw [← WithLp.toLp_smul, ← hc]⟩
  have hSr : S (WithLp.toLp 2 B.ring) = 0 := by
    rw [hSx]
    exact Finset.sum_eq_zero fun i _ => by rw [hPv, hpr i]; rfl
  have hgap : ∀ y, inner ℂ (WithLp.toLp 2 B.ring) y = 0 →
      49 / 50 * ‖y‖ ^ 2 ≤ RCLike.re (inner ℂ y (S y)) := by
    intro y hy
    refine bond_off_kernel hSs (fun x => ?_) (fun x => ?_) ?_
    · rw [hSn]; positivity
    · rw [hSn, hSx]; exact bond_ring_sum h1 _ (hnear x) (hfar x)
    · intro k hk
      obtain ⟨c, rfl⟩ := hSk k hk
      rw [inner_smul_left, hy, mul_zero]
  -- back to matrices
  obtain ⟨n, hn⟩ : ∃ n, n = star B.ring ⬝ᵥ B.ring := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := by rw [hn]; exact fun h => hr0 (dotProduct_star_self_eq_zero.1 h)
  have hns : star n = n := by rw [hn, ← Matrix.star_dotProduct_star, star_star, dotProduct_comm]
  rw [← hn]
  have hherm : ((∑ i, p i) - ((49 / 50 : ℝ) : ℂ) • (1 - n⁻¹ •
      Matrix.vecMulVec B.ring (star B.ring))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_vecMulVec, star_star, star_inv₀, hns]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => hp i
    · congr 1; exact Complex.conj_ofReal _
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
  have him := hherm.im_star_dotProduct_mulVec_self x
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n⁻¹ * (star B.ring ⬝ᵥ x) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x - m • B.ring := ⟨_, rfl⟩
  have hry : star B.ring ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_sub, dotProduct_smul, ← hn, hm, smul_eq_mul]
    field_simp; simp
  have hpS : ∀ z, (∑ i, p i) *ᵥ z = (S (WithLp.toLp 2 z)).ofLp := by
    intro z
    rw [hSx, Matrix.sum_mulVec, WithLp.ofLp_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hPv]
  have hx : ((∑ i, p i) - ((49 / 50 : ℝ) : ℂ) • (1 - n⁻¹ •
      Matrix.vecMulVec B.ring (star B.ring))) *ᵥ x =
      (∑ i, p i) *ᵥ y - ((49 / 50 : ℝ) : ℂ) • y := by
    have h3 : (∑ i, p i) *ᵥ y = (∑ i, p i) *ᵥ x := by
      rw [hy, Matrix.mulVec_sub, Matrix.mulVec_smul, hpS B.ring, hSr]; simp
    rw [h3, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hy, hm]
    congr 3
    ext w
    simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  have hxy : star x = star y + star m • star B.ring := by
    rw [hy]; simp
  have hrS : star B.ring ⬝ᵥ ((∑ i, p i) *ᵥ y) = 0 := by
    have h3 := hSs (WithLp.toLp 2 B.ring) (WithLp.toLp 2 y)
    rw [hSr, inner_zero_left, hin, ← hpS y] at h3
    exact h3.symm
  have hfin := hgap (WithLp.toLp 2 y) (by rw [hin]; exact hry)
  have e1 : star x ⬝ᵥ (((∑ i, p i) - ((49 / 50 : ℝ) : ℂ) • (1 - n⁻¹ •
      Matrix.vecMulVec B.ring (star B.ring))) *ᵥ x) =
      inner ℂ (WithLp.toLp 2 y) (S (WithLp.toLp 2 y)) - ((49 / 50 : ℝ) : ℂ) *
        inner ℂ (WithLp.toLp 2 y) (WithLp.toLp 2 y) := by
    rw [hx, hxy, add_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_sub, hrS,
      dotProduct_smul, dotProduct_smul, hry, hin, hin, ← hpS y]
    simp [dotProduct]
  rw [e1, Complex.sub_re, Complex.re_ofReal_mul]
  have e2 : (inner ℂ (WithLp.toLp 2 y) (WithLp.toLp 2 y) : ℂ).re = ‖WithLp.toLp 2 y‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [e2]
  exact sub_nonneg.2 hfin

end SpinLiquid
