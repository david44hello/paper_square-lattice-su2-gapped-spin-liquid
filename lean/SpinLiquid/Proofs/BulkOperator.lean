-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Plane
public import SpinLiquid.Proofs.Ops

/-! # The bulk Hamiltonian: self-adjointness and spectrum from the form inequality -/

@[expose] public section
open scoped Matrix ComplexOrder InnerProductSpace
namespace SpinLiquid

/-! ### Symmetric operators with uniformly analytic vectors

`S` is a symmetric operator that maps a dense subspace `V` into itself, and the powers of `S` grow
at most like `K ^ n * n!` on every vector of `V`. Then `∑ (i t) ^ n / n! • S ^ n v` has the norm of
`v` for small `t`, and this excludes eigenvectors of the adjoint with eigenvalue `± i`. -/

section analytic
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem bulkOp_coeff_sum (t : ℝ) {k : ℕ} (hk : k ≠ 0) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, starRingEnd ℂ ((Complex.I * t) ^ p.1 / (p.1.factorial : ℂ)) *
      ((Complex.I * t) ^ p.2 / (p.2.factorial : ℂ)) = 0 := by
  have h1 := add_pow' (-(Complex.I * t)) (Complex.I * t) k
  rw [neg_add_cancel, zero_pow hk] at h1
  have h2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  refine (mul_eq_zero_iff_left h2).mp ?_
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h3 : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h4 : p.1 ≤ k := by omega
  have h5 : k - p.1 = p.2 := by omega
  have h6 := Nat.choose_mul_factorial_mul_factorial h4
  rw [h5] at h6
  have h7 : (p.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.factorial_ne_zero
  have h8 : (p.2.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.factorial_ne_zero
  rw [← h6, map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast,
    nsmul_eq_mul]
  push_cast
  field_simp

/-- The exponential series conserves the norm. -/
theorem bulkOp_exp_norm [CompleteSpace E] {F : ℕ → E} {μ : ℕ → ℂ}
    (hF : ∀ m n, ⟪F m, F n⟫_ℂ = μ (m + n)) (t : ℝ)
    (hs : Summable fun n => ‖((Complex.I * t) ^ n / (n.factorial : ℂ)) • F n‖) :
    ‖∑' n, ((Complex.I * t) ^ n / (n.factorial : ℂ)) • F n‖ = ‖F 0‖ := by
  set G : ℕ → E := fun n => ((Complex.I * t) ^ n / (n.factorial : ℂ)) • F n with hG
  have hsum : Summable G := hs.of_norm
  have hprod : Summable fun p : ℕ × ℕ => ⟪G p.1, G p.2⟫_ℂ := by
    refine Summable.of_norm_bounded (hs.mul_of_nonneg hs (fun _ => norm_nonneg _)
      fun _ => norm_nonneg _) fun p => norm_inner_le_norm _ _
  have h1 : ⟪∑' n, G n, ∑' n, G n⟫_ℂ = ∑' p : ℕ × ℕ, ⟪G p.1, G p.2⟫_ℂ := by
    rw [hprod.tsum_prod]
    have h2 : ∀ x : E, ⟪x, ∑' n, G n⟫_ℂ = ∑' n, ⟪x, G n⟫_ℂ := fun x =>
      (innerSL ℂ x).map_tsum hsum
    rw [← inner_conj_symm, h2, Complex.conj_tsum]
    refine tsum_congr fun m => ?_
    rw [inner_conj_symm, h2]
  have h3 : ∑' p : ℕ × ℕ, ⟪G p.1, G p.2⟫_ℂ = μ 0 := by
    have hsig : Summable fun q : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) => ⟪G q.2.1.1, G q.2.1.2⟫_ℂ :=
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hprod
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq fun p : ℕ × ℕ => ⟪G p.1, G p.2⟫_ℂ]
    have h4 := hsig.tsum_sigma' fun k => (hasSum_fintype _).summable
    refine h4.trans ?_
    have h5 : ∀ k : ℕ, ∑' q : Finset.HasAntidiagonal.antidiagonal k, ⟪G q.1.1, G q.1.2⟫_ℂ =
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, starRingEnd ℂ ((Complex.I * t) ^ p.1 / (p.1.factorial : ℂ)) *
          ((Complex.I * t) ^ p.2 / (p.2.factorial : ℂ))) * μ k := by
      intro k
      rw [tsum_fintype, Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k) fun p => ⟪G p.1, G p.2⟫_ℂ,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hG]
      simp only
      rw [inner_smul_left, inner_smul_right, hF, Finset.HasAntidiagonal.mem_antidiagonal.mp hp, mul_assoc]
    refine (tsum_congr h5).trans ?_
    rw [tsum_eq_single 0 fun k hk => by rw [bulkOp_coeff_sum t hk, zero_mul]]
    simp
  have h6 : ((‖∑' n, G n‖ ^ 2 : ℝ) : ℂ) = ((‖F 0‖ ^ 2 : ℝ) : ℂ) := by
    have h7 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑' n, G n)
    have h8 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (F 0)
    rw [h1, h3] at h7
    rw [hF] at h8
    have h9 := h7.symm.trans h8
    push_cast
    exact h9
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective h6)

theorem bulkOp_moment {V : Submodule ℂ E} (S : Module.End ℂ V)
    (hsym : ∀ v w : V, ⟪(S v : E), (w : E)⟫_ℂ = ⟪(v : E), (S w : E)⟫_ℂ) (v : V) (m n : ℕ) :
    ⟪((S ^ m) v : E), ((S ^ n) v : E)⟫_ℂ = ⟪(v : E), ((S ^ (m + n)) v : E)⟫_ℂ := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, hsym, ← mul_apply_eq_comp, ← pow_succ', ih]
    congr 4
    omega

theorem bulkOp_deficiency [CompleteSpace E] {V : Submodule ℂ E} (hV : Dense (V : Set E))
    (S : Module.End ℂ V)
    (hsym : ∀ v w : V, ⟪(S v : E), (w : E)⟫_ℂ = ⟪(v : E), (S w : E)⟫_ℂ) {K : ℝ} (hK : 0 < K)
    (hgrow : ∀ v : V, ∃ M : ℝ, ∀ n : ℕ, ‖((S ^ n) v : E)‖ ≤ M * K ^ n * n.factorial)
    {ε : ℝ} (hε : ε * ε = 1) {y : E}
    (hy : ∀ v : V, ⟪y, (S v : E)⟫_ℂ = (ε * Complex.I) * ⟪y, (v : E)⟫_ℂ) : y = 0 := by
  have hpow : ∀ (n : ℕ) (v : V), ⟪y, ((S ^ n) v : E)⟫_ℂ = (ε * Complex.I) ^ n * ⟪y, (v : E)⟫_ℂ := by
    intro n v
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, hy, ih, pow_succ']; ring
  set τ : ℝ := 1 / (2 * K) with hτ
  have hτ0 : 0 < τ := by positivity
  set t : ℝ := -(ε * τ) with ht
  have hεabs : |ε| = 1 := by
    have : |ε| * |ε| = 1 := by rw [abs_mul_abs_self, hε]
    nlinarith [abs_nonneg ε]
  have htabs : |t| = τ := by rw [ht, abs_neg, abs_mul, hεabs, one_mul, abs_of_pos hτ0]
  have hbound : ∀ v : V, Real.exp τ * ‖⟪y, (v : E)⟫_ℂ‖ ≤ ‖y‖ * ‖(v : E)‖ := by
    intro v
    obtain ⟨M, hM⟩ := hgrow v
    have hs : Summable fun n : ℕ =>
        ‖((Complex.I * t) ^ n / (n.factorial : ℂ)) • ((S ^ n) v : E)‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((summable_geometric_two).mul_left M)
      rw [norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, htabs, Complex.norm_natCast]
      have hn : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
      calc τ ^ n / n.factorial * ‖((S ^ n) v : E)‖
          ≤ τ ^ n / n.factorial * (M * K ^ n * n.factorial) :=
            mul_le_mul_of_nonneg_left (hM n) (by positivity)
        _ = M * (τ * K) ^ n := by rw [mul_pow]; field_simp
        _ = M * (1 / 2) ^ n := by
            congr 2
            rw [hτ]; field_simp
    have hnorm := bulkOp_exp_norm (μ := fun n => ⟪(v : E), ((S ^ n) v : E)⟫_ℂ)
      (bulkOp_moment S hsym v) t hs
    rw [pow_zero, one_apply_eq_self] at hnorm
    have h1 : ⟪y, ∑' n : ℕ, ((Complex.I * t) ^ n / (n.factorial : ℂ)) • ((S ^ n) v : E)⟫_ℂ =
        NormedSpace.exp ((τ : ℝ) : ℂ) * ⟪y, (v : E)⟫_ℂ := by
      rw [← (NormedSpace.expSeries_div_hasSum_exp ((τ : ℝ) : ℂ)).tsum_eq, ← tsum_mul_right]
      refine ((innerSL ℂ y).map_tsum hs.of_norm).trans (tsum_congr fun n => ?_)
      rw [innerSL_apply_apply, inner_smul_right, hpow, ← mul_assoc, div_mul_eq_mul_div, ← mul_pow]
      congr 3
      have hεc : (ε : ℂ) * ε = 1 := by exact_mod_cast hε
      rw [ht]
      push_cast
      linear_combination (-(τ : ℂ) * ε * ε) * Complex.I_mul_I + (τ : ℂ) * hεc
    have h2 := norm_inner_le_norm (𝕜 := ℂ) y
      (∑' n : ℕ, ((Complex.I * t) ^ n / (n.factorial : ℂ)) • ((S ^ n) v : E))
    rw [h1, hnorm, norm_mul, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h2
    exact h2
  have hall : ∀ x : E, Real.exp τ * ‖⟪y, x⟫_ℂ‖ ≤ ‖y‖ * ‖x‖ :=
    isClosed_property (e := (Subtype.val : V → E)) (hV.denseRange_subtypeVal)
      (isClosed_le (by fun_prop) (by fun_prop)) hbound
  have h3 := hall y
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h3
  have h4 : 1 < Real.exp τ := Real.one_lt_exp_iff.mpr hτ0
  by_contra hne
  have h5 : 0 < ‖y‖ := norm_pos_iff.mpr hne
  nlinarith [mul_pos h5 h5]

end analytic

/-! ### Closed operators that are bounded below -/

section closed
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A closed operator `A` for which `A - z` is bounded below and has dense range has `z` in its
resolvent set. -/
theorem bulkOp_resolvent [CompleteSpace E] {A : E →ₗ.[ℂ] E} (hA : A.IsClosed) {z : ℂ} {c : ℝ}
    (hc : 0 < c) (hb : ∀ x : A.domain, c * ‖(x : E)‖ ≤ ‖A x - z • (x : E)‖)
    (hd : ∀ y : E, (∀ x : A.domain, ⟪y, A x - z • (x : E)⟫_ℂ = 0) → y = 0) :
    InResolventSet A z := by
  have hcomplete : CompleteSpace A.graph := (show IsClosed (A.graph : Set (E × E)) from hA).completeSpace_coe
  let φ : A.graph →L[ℂ] E :=
    (ContinuousLinearMap.snd ℂ E E - z • ContinuousLinearMap.fst ℂ E E).comp A.graph.subtypeL
  have hφ : ∀ p : A.graph, φ p = p.1.2 - z • p.1.1 := fun p => rfl
  have hgr : ∀ p : A.graph, ∃ h : p.1.1 ∈ A.domain, A ⟨p.1.1, h⟩ = p.1.2 := by
    rintro ⟨⟨x, y⟩, hp⟩
    have h := LinearPMap.mem_domain_of_mem_graph hp
    exact ⟨h, ((LinearPMap.image_iff h).mpr hp).symm⟩
  have hbound : ∀ p : A.graph, ‖p‖ ≤ (1 / c + (1 + ‖z‖ / c)) * ‖φ p‖ := by
    intro p
    obtain ⟨h, hAp⟩ := hgr p
    have h1 := hb ⟨p.1.1, h⟩
    rw [hAp, ← hφ] at h1
    simp only at h1
    have h2 : ‖p.1.1‖ ≤ 1 / c * ‖φ p‖ := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]; linarith
    have h3 : ‖p.1.2‖ ≤ (1 + ‖z‖ / c) * ‖φ p‖ := by
      have h4 : p.1.2 = φ p + z • p.1.1 := by rw [hφ]; abel
      calc ‖p.1.2‖ ≤ ‖φ p‖ + ‖z • p.1.1‖ := by rw [h4]; exact norm_add_le _ _
        _ ≤ ‖φ p‖ + ‖z‖ * (1 / c * ‖φ p‖) := by
          rw [norm_smul]; gcongr
        _ = _ := by ring
    have h5 : ‖p‖ = max ‖p.1.1‖ ‖p.1.2‖ := rfl
    rw [h5, max_le_iff]
    have h6 : 0 ≤ 1 / c * ‖φ p‖ := by positivity
    have h7 : 0 ≤ (1 + ‖z‖ / c) * ‖φ p‖ := by positivity
    constructor <;> nlinarith
  have hanti := φ.antilipschitz_of_bound (K := ⟨1 / c + (1 + ‖z‖ / c), by positivity⟩) hbound
  have hker : φ.ker = ⊥ := LinearMap.ker_eq_bot.mpr hanti.injective
  have hclosed : IsClosed (φ.range : Set E) := hanti.isClosed_range φ.uniformContinuous
  have hrange : φ.range = ⊤ := by
    have h1 : φ.range.topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro y hy
      refine hd y fun x => ?_
      have h2 := (Submodule.mem_orthogonal' _ _).mp hy (φ ⟨((x : E), A x), A.mem_graph x⟩) ⟨_, rfl⟩
      rwa [hφ] at h2
    rwa [hclosed.submodule_topologicalClosure_eq] at h1
  let e := ContinuousLinearEquiv.ofBijective φ hker hrange
  have he : ∀ p, e p = φ p := fun p => rfl
  refine ⟨((ContinuousLinearMap.fst ℂ E E).comp A.graph.subtypeL).comp (e.symm : E →L[ℂ] A.graph),
    fun y => ?_, fun x => ?_⟩
  · obtain ⟨h, hAp⟩ := hgr (e.symm y)
    refine ⟨h, ?_⟩
    change A ⟨(e.symm y).1.1, h⟩ - z • (e.symm y).1.1 = y
    rw [hAp, ← hφ, ← he, e.apply_symm_apply]
  · change (e.symm (A x - z • (x : E))).1.1 = x
    have h1 : A x - z • (x : E) = e ⟨((x : E), A x), A.mem_graph x⟩ := rfl
    rw [h1, e.symm_apply_apply]

/-- A closed condition on pairs passes from the graph of an operator to its closure. -/
theorem bulkOp_closure_ind {T : E →ₗ.[ℂ] E} (hT : T.IsClosable) {p : E → E → Prop}
    (hp : IsClosed {q : E × E | p q.1 q.2}) (h : ∀ x : T.domain, p x (T x)) (x : T.closure.domain) :
    p x (T.closure x) := by
  have h1 : ((x : E), T.closure x) ∈ T.graph.topologicalClosure := by
    rw [hT.graph_closure_eq_closure_graph]; exact T.closure.mem_graph x
  refine closure_minimal (s := (T.graph : Set (E × E))) (t := {q : E × E | p q.1 q.2}) ?_ hp h1
  rintro ⟨a, b⟩ hab
  have h2 := LinearPMap.mem_domain_of_mem_graph hab
  have h3 := (LinearPMap.image_iff h2).mpr hab
  subst h3
  exact h ⟨a, h2⟩

/-- A symmetric closed operator whose shifts by `± i` have dense range is self-adjoint. -/
theorem bulkOp_selfAdjoint [CompleteSpace E] {A : E →ₗ.[ℂ] E} (hdense : Dense (A.domain : Set E))
    (hsym : A.IsFormalAdjoint A) (hR : InResolventSet A Complex.I)
    (hd : ∀ y : E, (∀ x : A.domain, ⟪y, A x - (-Complex.I) • (x : E)⟫_ℂ = 0) → y = 0) :
    IsSelfAdjoint A := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hle := LinearPMap.IsFormalAdjoint.le_adjoint hdense hsym
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun y hy => ?_)).symm
  obtain ⟨R, hR1, -⟩ := hR
  obtain ⟨h, hx⟩ := hR1 (A.adjoint ⟨y, hy⟩ - Complex.I • y)
  generalize R (A.adjoint ⟨y, hy⟩ - Complex.I • y) = x at h hx
  have h1 : y - x = 0 := by
    refine hd _ fun u => ?_
    have h2 : ⟪A.adjoint ⟨y, hy⟩, (u : E)⟫_ℂ = ⟪y, A u⟫_ℂ :=
      LinearPMap.adjoint_isFormalAdjoint hdense ⟨y, hy⟩ u
    have h3 : ⟪A ⟨x, h⟩, (u : E)⟫_ℂ = ⟪x, A u⟫_ℂ := hsym ⟨x, h⟩ u
    have h4 := congrArg (fun w => ⟪w, (u : E)⟫_ℂ) hx
    simp only [inner_sub_left, inner_smul_left, h2, h3, Complex.conj_I] at h4
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right]
    linear_combination -h4
  rw [sub_eq_zero.mp h1]
  exact h

end closed

/-! ### The spectrum above a simple ground state -/

section spectrum
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The form inequality bounds `y - z x` from below, for `y = A x`. -/
theorem bulkOp_below {vac : E} (hvac : ‖vac‖ = 1) {g : ℝ} {z : ℂ} {δ : ℝ}
    (hδ : ∀ s : ℝ, g ≤ s → δ ≤ ‖(s : ℂ) - z‖) (hδ0 : 0 ≤ δ) {x y : E}
    (hreal : (⟪x, y⟫_ℂ).im = 0) (hy : ⟪vac, y⟫_ℂ = 0)
    (hform : g * (‖x‖ ^ 2 - ‖⟪vac, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re) :
    min ‖z‖ δ * ‖x‖ ≤ ‖y - z • x‖ := by
  set α : ℂ := ⟪vac, x⟫_ℂ with hα
  set w : E := x - α • vac with hw
  have hxw : x = α • vac + w := by rw [hw]; abel
  have hvv : ⟪vac, vac⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hvac]; simp
  have hvw : ⟪vac, w⟫_ℂ = 0 := by rw [hw, inner_sub_right, inner_smul_right, hvv, mul_one, ← hα, sub_self]
  have hpyth : ∀ (β : ℂ) (u : E), ⟪vac, u⟫_ℂ = 0 → ‖β • vac + u‖ ^ 2 = ‖β‖ ^ 2 + ‖u‖ ^ 2 := by
    intro β u hu
    have h1 : ⟪β • vac, u⟫_ℂ = 0 := by rw [inner_smul_left, hu, mul_zero]
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
    rw [sq, h2, norm_smul, hvac, mul_one, sq, sq]
  have hx2 : ‖x‖ ^ 2 = ‖α‖ ^ 2 + ‖w‖ ^ 2 := by
    conv_lhs => rw [hxw]
    exact hpyth α w hvw
  have hyz : y - z • x = (-(z * α)) • vac + (y - z • w) := by
    conv_lhs => rw [hxw]
    module
  have hyz2 : ‖y - z • x‖ ^ 2 = (‖z‖ * ‖α‖) ^ 2 + ‖y - z • w‖ ^ 2 := by
    rw [hyz, hpyth _ _ (by rw [inner_sub_right, inner_smul_right, hy, hvw, mul_zero, sub_zero]),
      norm_neg, norm_mul]
  have hwy : ⟪w, y⟫_ℂ = (((⟪x, y⟫_ℂ).re : ℝ) : ℂ) := by
    rw [hw, inner_sub_left, inner_smul_left, hy, mul_zero, sub_zero]
    exact Complex.ext rfl (by rw [hreal, Complex.ofReal_im])
  have hlow : δ * ‖w‖ ≤ ‖y - z • w‖ := by
    rcases eq_or_ne w 0 with h0 | h0
    · rw [h0, norm_zero, mul_zero]; exact norm_nonneg _
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
    have hw2 : 0 < ‖w‖ ^ 2 := by positivity
    have h1 : g ≤ (⟪x, y⟫_ℂ).re / ‖w‖ ^ 2 := by
      rw [le_div_iff₀ hw2]
      have : ‖x‖ ^ 2 - ‖α‖ ^ 2 = ‖w‖ ^ 2 := by rw [hx2]; ring
      rwa [this] at hform
    have h2 := hδ _ h1
    have h3 : ⟪w, y - z • w⟫_ℂ = ((((⟪x, y⟫_ℂ).re / ‖w‖ ^ 2 : ℝ) : ℂ) - z) * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_sub_right, inner_smul_right, hwy, inner_self_eq_norm_sq_to_K, sub_mul,
        ← Complex.ofReal_mul, div_mul_cancel₀ _ hw2.ne']
      norm_cast
    have h4 := norm_inner_le_norm (𝕜 := ℂ) w (y - z • w)
    rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw2] at h4
    have h5 : δ * ‖w‖ * ‖w‖ ≤ ‖y - z • w‖ * ‖w‖ := by nlinarith
    exact le_of_mul_le_mul_right h5 hwpos
  have hm0 : 0 ≤ min ‖z‖ δ := le_min (norm_nonneg _) hδ0
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hyz2, mul_pow, hx2, mul_add, ← mul_pow, ← mul_pow]
  have h6 : min ‖z‖ δ * ‖α‖ ≤ ‖z‖ * ‖α‖ :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
  have h7 : min ‖z‖ δ * ‖w‖ ≤ ‖y - z • w‖ :=
    le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)) hlow
  exact add_le_add (pow_le_pow_left₀ (by positivity) h6 2) (pow_le_pow_left₀ (by positivity) h7 2)

theorem bulkOp_dist {g : ℝ} {z : ℂ} (hz : ¬ ∃ s : ℝ, g ≤ s ∧ z = s) :
    ∃ δ > 0, ∀ s : ℝ, g ≤ s → δ ≤ ‖(s : ℂ) - z‖ := by
  have h1 : IsClosed ((fun s : ℝ => (s : ℂ)) '' Set.Ici g) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  have h2 : z ∈ ((fun s : ℝ => (s : ℂ)) '' Set.Ici g)ᶜ := by
    rintro ⟨s, hs, rfl⟩
    exact hz ⟨s, hs, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp h1.isOpen_compl z h2
  refine ⟨δ, hδ, fun s hs => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hball (show (s : ℂ) ∈ Metric.ball z δ by rwa [Metric.mem_ball, dist_eq_norm]) ⟨s, hs, rfl⟩

end spectrum

/-! ### The closure of a symmetric operator with a gap -/

section gap
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A linear map of a subspace into itself as a partially defined operator. -/
def bulkOpPMap {V : Submodule ℂ E} (S : Module.End ℂ V) : E →ₗ.[ℂ] E := ⟨V, V.subtype ∘ₗ S⟩

theorem bulkOp_main [CompleteSpace E] {V : Submodule ℂ E} (hV : Dense (V : Set E))
    (S : Module.End ℂ V)
    (hsym : ∀ v w : V, ⟪(S v : E), (w : E)⟫_ℂ = ⟪(v : E), (S w : E)⟫_ℂ) {K : ℝ} (hK : 0 < K)
    (hgrow : ∀ v : V, ∃ M : ℝ, ∀ n : ℕ, ‖((S ^ n) v : E)‖ ≤ M * K ^ n * n.factorial)
    {vac : E} (hvac : ‖vac‖ = 1) (hvV : vac ∈ V) (hS0 : (S ⟨vac, hvV⟩ : E) = 0) {g : ℝ} (hg : 0 < g)
    (hform : ∀ v : V, g * (‖(v : E)‖ ^ 2 - ‖⟪vac, (v : E)⟫_ℂ‖ ^ 2) ≤ (⟪(v : E), (S v : E)⟫_ℂ).re) :
    (bulkOpPMap S).IsClosable ∧ IsSelfAdjoint (bulkOpPMap S).closure ∧
      (∀ x : (bulkOpPMap S).closure.domain,
        (bulkOpPMap S).closure x = 0 ↔ (x : E) ∈ Submodule.span ℂ {vac}) ∧
      ∀ z : ℂ, ¬ InResolventSet (bulkOpPMap S).closure z → z = 0 ∨ ∃ s : ℝ, g ≤ s ∧ z = s := by
  obtain ⟨T, hT⟩ : ∃ T, T = bulkOpPMap S := ⟨_, rfl⟩
  have hdT : Dense (T.domain : Set E) := by rw [hT]; exact hV
  have hfa : T.IsFormalAdjoint T := by rw [hT]; exact hsym
  have hcl : T.IsClosable :=
    (LinearPMap.adjoint_isClosed hdT).isClosable.leIsClosable (hfa.le_adjoint hdT)
  have hval : ∀ v : V, ∃ h : (v : E) ∈ T.closure.domain, T.closure ⟨v, h⟩ = S v := by
    intro v
    have h1 : (v : E) ∈ T.domain := by rw [hT]; exact v.2
    have h2 : T ⟨v, h1⟩ = S v := by subst hT; rfl
    exact ⟨T.le_closure.1 h1, by rw [← h2]; exact (T.le_closure.2 rfl).symm⟩
  have hformT : ∀ v : T.domain,
      g * (‖(v : E)‖ ^ 2 - ‖⟪vac, (v : E)⟫_ℂ‖ ^ 2) ≤ (⟪(v : E), T v⟫_ℂ).re := by
    subst hT; exact hform
  rw [← hT]
  have hsymA : T.closure.IsFormalAdjoint T.closure := by
    have h1 : ∀ (x : T.closure.domain) (w : T.domain), ⟪T.closure x, (w : E)⟫_ℂ = ⟪(x : E), T w⟫_ℂ :=
      fun x w => bulkOp_closure_ind hcl (p := fun a b => ⟪b, (w : E)⟫_ℂ = ⟪a, T w⟫_ℂ)
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun v => hfa v w) x
    exact fun x x' => bulkOp_closure_ind hcl (p := fun a b => ⟪T.closure x, a⟫_ℂ = ⟪(x : E), b⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun w => h1 x w) x'
  have hformA : ∀ x : T.closure.domain,
      g * (‖(x : E)‖ ^ 2 - ‖⟪vac, (x : E)⟫_ℂ‖ ^ 2) ≤ (⟪(x : E), T.closure x⟫_ℂ).re :=
    bulkOp_closure_ind hcl (p := fun a b => g * (‖a‖ ^ 2 - ‖⟪vac, a⟫_ℂ‖ ^ 2) ≤ (⟪a, b⟫_ℂ).re)
      (isClosed_le (by fun_prop) (Complex.continuous_re.comp (by fun_prop))) hformT
  have hclosed := hcl.closure_isClosed
  have hdA : Dense (T.closure.domain : Set E) := hdT.mono T.le_closure.1
  obtain ⟨hvA, hA0⟩ := hval ⟨vac, hvV⟩
  rw [hS0] at hA0
  have hreal : ∀ x : T.closure.domain, (⟪(x : E), T.closure x⟫_ℂ).im = 0 := fun x =>
    Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm]; exact hsymA x x)
  have hperp : ∀ x : T.closure.domain, ⟪vac, T.closure x⟫_ℂ = 0 := fun x => by
    have h1 := hsymA ⟨vac, hvA⟩ x
    rw [hA0, inner_zero_left] at h1
    exact h1.symm
  have hbelow : ∀ z : ℂ, z ≠ 0 → (¬ ∃ s : ℝ, g ≤ s ∧ z = s) →
      ∃ c > 0, ∀ x : T.closure.domain, c * ‖(x : E)‖ ≤ ‖T.closure x - z • (x : E)‖ := by
    intro z hz0 hz
    obtain ⟨δ, hδ, hdist⟩ := bulkOp_dist hz
    exact ⟨min ‖z‖ δ, lt_min (norm_pos_iff.mpr hz0) hδ, fun x =>
      bulkOp_below hvac hdist hδ.le (hreal x) (hperp x) (hformA x)⟩
  have hdef : ∀ ε : ℝ, ε * ε = 1 → ∀ y : E,
      (∀ x : T.closure.domain, ⟪y, T.closure x - (ε * Complex.I) • (x : E)⟫_ℂ = 0) → y = 0 := by
    intro ε hε y hy
    refine bulkOp_deficiency hV S hsym hK hgrow hε fun v => ?_
    obtain ⟨h1, h2⟩ := hval v
    have h3 := hy ⟨v, h1⟩
    rwa [h2, inner_sub_right, inner_smul_right, sub_eq_zero] at h3
  have hI : InResolventSet T.closure Complex.I := by
    obtain ⟨c, hc, hb⟩ := hbelow Complex.I Complex.I_ne_zero (by
      rintro ⟨s, -, hs⟩
      have := congrArg Complex.im hs
      simp at this)
    refine bulkOp_resolvent hclosed hc hb fun y hy => hdef 1 (by norm_num) y ?_
    simpa using hy
  have hsa : IsSelfAdjoint T.closure := by
    refine bulkOp_selfAdjoint hdA hsymA hI fun y hy => hdef (-1) (by norm_num) y ?_
    simpa using hy
  refine ⟨hcl, hsa, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun z hz => ?_⟩
  · -- a zero vector has no part orthogonal to the ground state
    have h1 := bulkOp_below hvac (z := (-1 : ℂ)) (δ := 0) (fun _ _ => norm_nonneg _) le_rfl
      (hreal x) (hperp x) (hformA x)
    have h2 := hformA x
    rw [hx, inner_zero_right, Complex.zero_re] at h2
    have h3 : ‖(x : E)‖ ^ 2 - ‖⟪vac, (x : E)⟫_ℂ‖ ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hg hc]
    have hvv : ⟪vac, vac⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hvac]; simp
    have h4 : ‖(x : E) - ⟪vac, (x : E)⟫_ℂ • vac‖ ^ 2 = ‖(x : E)‖ ^ 2 - ‖⟪vac, (x : E)⟫_ℂ‖ ^ 2 := by
      have h5 : ⟪⟪vac, (x : E)⟫_ℂ • vac, (x : E) - ⟪vac, (x : E)⟫_ℂ • vac⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_sub_right, inner_smul_right, hvv, mul_one, sub_self, mul_zero]
      have h6 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h5
      rw [add_sub_cancel, norm_smul, hvac, mul_one] at h6
      nlinarith
    have h7 : (x : E) - ⟪vac, (x : E)⟫_ℂ • vac = 0 := by
      rw [← norm_eq_zero]
      have h8 := norm_nonneg ((x : E) - ⟪vac, (x : E)⟫_ℂ • vac)
      nlinarith
    exact Submodule.mem_span_singleton.mpr ⟨_, (sub_eq_zero.mp h7).symm⟩
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    have h1 : x = c • (⟨vac, hvA⟩ : T.closure.domain) := Subtype.ext hc.symm
    rw [h1, LinearPMap.map_smul, hA0, smul_zero]
  · by_contra hne
    push Not at hne
    have hz1 : ¬ ∃ s : ℝ, g ≤ s ∧ z = s := by
      rintro ⟨s, hs, h⟩
      exact hne.2 s hs h
    obtain ⟨c, hc, hb⟩ := hbelow z hne.1 hz1
    obtain ⟨c', hc', hb'⟩ := hbelow (starRingEnd ℂ z)
      (fun h => hne.1 (by simpa using congrArg (starRingEnd ℂ) h)) (by
        rintro ⟨s, hs, h⟩
        exact hz1 ⟨s, hs, by simpa using congrArg (starRingEnd ℂ) h⟩)
    refine hz (bulkOp_resolvent hclosed hc hb fun y hy => ?_)
    have h1 : ∀ x : T.closure.domain, ⟪starRingEnd ℂ z • y, (x : E)⟫_ℂ = ⟪y, T.closure x⟫_ℂ := by
      intro x
      have h2 := hy x
      rw [inner_sub_right, inner_smul_right, sub_eq_zero] at h2
      rw [inner_smul_left, Complex.conj_conj, h2]
    have h3 : y ∈ T.closure.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists y ⟨_, h1⟩
    have h4 : T.closure.adjoint ⟨y, h3⟩ = starRingEnd ℂ z • y := LinearPMap.adjoint_apply_eq hdA _ h1
    have h5 : (y, starRingEnd ℂ z • y) ∈ T.closure.graph := by
      have h6 : (y, starRingEnd ℂ z • y) ∈ T.closure.adjoint.graph := by
        rw [← h4]; exact T.closure.adjoint.mem_graph ⟨y, h3⟩
      rwa [LinearPMap.isSelfAdjoint_def.mp hsa] at h6
    have h7 := LinearPMap.mem_domain_of_mem_graph h5
    have h8 := (LinearPMap.image_iff h7).mpr h5
    have h9 := hb' ⟨y, h7⟩
    rw [← h8, sub_self, norm_zero] at h9
    have h10 : ‖y‖ ≤ 0 := by
      by_contra hc0
      push Not at hc0
      nlinarith [mul_pos hc' hc0]
    exact norm_le_zero_iff.mp h10

end gap

/-! ### Terms and local operators in the representation -/

section local_part

theorem bulkOp_incl_injective {X Y : Finset Plane} (h : X ⊆ Y) : Function.Injective (incl h) :=
  fun _ _ hab => Subtype.ext (congrArg (fun p : Y => (p : Plane)) hab)

theorem bulkOp_shift_injective (X : Finset Plane) (a : Plane) : Function.Injective
    fun x : X => (⟨x + a, Finset.mem_map_of_mem _ x.2⟩ : shiftSet X a) := fun _ _ h =>
  Subtype.ext (add_right_cancel (congrArg (fun p : shiftSet X a => (p : Plane)) h))

theorem bulkOp_anchors_mono (h : LocalTerm) {X Y : Finset Plane} (hXY : X ⊆ Y) :
    anchors h X ⊆ anchors h Y :=
  Finset.image_subset_image (Finset.product_subset_product_left hXY)

theorem bulkOp_anchors_card (h : LocalTerm) (X : Finset Plane) :
    (anchors h X).card ≤ X.card * h.supp.card :=
  Finset.card_image_le.trans (Finset.card_product _ _).le

theorem bulkOp_disjoint {h : LocalTerm} {X : Finset Plane} {a : Plane} (ha : a ∉ anchors h X) :
    Disjoint X (shiftSet h.supp a) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp hx'
  refine ha (Finset.mem_image.mpr ⟨(x, z), Finset.mem_product.mpr ⟨hx, hz⟩, ?_⟩)
  rw [← hzx]
  exact add_sub_cancel_left z a

variable {f : PlaneState} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (r : CyclicRep f E)

/-- The translated term as an operator of the representation. -/
noncomputable def bulkOpTerm (h : LocalTerm) (a : Plane) : E →L[ℂ] E := r.act _ (shiftOp a h.op)

theorem bulkOpTerm_proj {h : LocalTerm} (hh : h.IsSymmetricProjection) (a : Plane) :
    IsStarProjection (bulkOpTerm r h a) := by
  have h1 : IsStarProjection (shiftOp a h.op) := by
    refine ⟨?_, ?_⟩
    · change shiftOp a h.op * shiftOp a h.op = shiftOp a h.op
      rw [shiftOp, ← push_mul (bulkOp_shift_injective _ _), hh.idempotent]
    · exact push_isHermitian _ hh.selfAdjoint
  exact h1.map (r.act _)

theorem bulkOp_vac_norm : ‖r.vac‖ = 1 := by
  have h1 := r.ev_eq ∅ 1
  rw [map_one, f.one, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((‖r.vac‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; exact h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (Complex.ofReal_injective h2)

/-- Every term kills the cyclic vector. -/
theorem bulkOpTerm_vac {terms : List LocalTerm} (ht : ∀ h ∈ terms, h.IsSymmetricProjection)
    (hff : FrustrationFree terms f) {h : LocalTerm} (hh : h ∈ terms) (a : Plane) :
    bulkOpTerm r h a r.vac = 0 := by
  have hP := bulkOpTerm_proj r (ht h hh) a
  have h1 : ⟪bulkOpTerm r h a r.vac, bulkOpTerm r h a r.vac⟫_ℂ = 0 := by
    have h2 := ContinuousLinearMap.adjoint_inner_left (bulkOpTerm r h a) (bulkOpTerm r h a r.vac) r.vac
    rw [← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq] at h2
    rw [h2, ← mul_apply_eq_comp, hP.isIdempotentElem.eq]
    exact (r.ev_eq _ _).trans (hff h hh a)
  exact inner_self_eq_zero.mp h1

theorem bulkOpTerm_commute {h : LocalTerm} {X : Finset Plane} {a : Plane} (ha : a ∉ anchors h X)
    (A : Op X) : bulkOpTerm r h a * r.act X A = r.act X A * bulkOpTerm r h a := by
  have h1 := bulkOp_disjoint ha
  rw [bulkOpTerm, ← r.compat X (X ∪ shiftSet h.supp a) Finset.subset_union_left A,
    ← r.compat _ (X ∪ shiftSet h.supp a) Finset.subset_union_right (shiftOp a h.op), ← map_mul, ← map_mul,
    push_commute (bulkOp_incl_injective _) (bulkOp_incl_injective _)]
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have h2 : (y : Plane) = x := congrArg Subtype.val hy
  exact Finset.disjoint_left.mp h1 y.2 (h2 ▸ x.2)

/-- The commutator of a term with a local operator is a local operator. -/
theorem bulkOp_comm_local (h : LocalTerm) (X : Finset Plane) (a : Plane) (A : Op X) :
    ∃ B : Op ↥(X ∪ shiftSet h.supp a), r.act _ B =
      bulkOpTerm r h a * r.act X A - r.act X A * bulkOpTerm r h a := by
  refine ⟨push (incl Finset.subset_union_right) (shiftOp a h.op) * push (incl Finset.subset_union_left) A -
    push (incl Finset.subset_union_left) A * push (incl Finset.subset_union_right) (shiftOp a h.op), ?_⟩
  rw [map_sub, map_mul, map_mul, r.compat, r.compat]
  rfl

theorem bulkOp_comm_card (h : LocalTerm) (X : Finset Plane) (a : Plane) :
    (X ∪ shiftSet h.supp a).card ≤ X.card + h.supp.card :=
  (Finset.card_union_le _ _).trans (by rw [shiftSet, Finset.card_map])

theorem bulkOp_comm_norm {h : LocalTerm} (hh : h.IsSymmetricProjection) (a : Plane) (B : E →L[ℂ] E) :
    ‖bulkOpTerm r h a * B - B * bulkOpTerm r h a‖ ≤ 2 * ‖B‖ := by
  have h1 := (bulkOpTerm_proj r hh a).norm_le
  have h2 := norm_sub_le (bulkOpTerm r h a * B) (B * bulkOpTerm r h a)
  have h3 := norm_mul_le (bulkOpTerm r h a) B
  have h4 := norm_mul_le B (bulkOpTerm r h a)
  have h5 := norm_nonneg B
  nlinarith

/-! ### The space of local vectors and the generator -/

/-- The space of all local vectors. -/
def bulkOpDomain : Submodule ℂ E where
  carrier := {v | ∃ (X : Finset Plane) (A : Op X), r.act X A r.vac = v}
  zero_mem' := ⟨∅, 0, by rw [map_zero]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨X, A, rfl⟩ ⟨Y, B, rfl⟩
    refine ⟨X ∪ Y, push (incl Finset.subset_union_left) A + push (incl Finset.subset_union_right) B, ?_⟩
    rw [map_add, r.compat, r.compat]
    rfl
  smul_mem' := by
    rintro c _ ⟨X, A, rfl⟩
    refine ⟨X, c • A, ?_⟩
    rw [map_smul]
    rfl

theorem bulkOp_mem (X : Finset Plane) (A : Op X) : r.act X A r.vac ∈ bulkOpDomain r := ⟨X, A, rfl⟩

/-- The terms that meet the region `Y`, added up. -/
noncomputable def bulkOpHam (terms : List LocalTerm) (Y : Finset Plane) : E →L[ℂ] E :=
  (terms.map fun h => ∑ a ∈ anchors h Y, bulkOpTerm r h a).sum

theorem bulkOpHam_apply (terms : List LocalTerm) (Y : Finset Plane) (v : E) :
    bulkOpHam r terms Y v = (terms.map fun h => ∑ a ∈ anchors h Y, bulkOpTerm r h a v).sum := by
  have h1 : bulkOpHam r terms Y v = ContinuousLinearMap.apply ℂ E v (bulkOpHam r terms Y) := rfl
  rw [h1, bulkOpHam, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun h _ => ?_
  rw [Function.comp_apply, map_sum]
  rfl

theorem bulkOpHam_selfAdjoint {terms : List LocalTerm} (ht : ∀ h ∈ terms, h.IsSymmetricProjection)
    (Y : Finset Plane) : IsSelfAdjoint (bulkOpHam r terms Y) := by
  refine list_sum_mem (S := selfAdjoint (E →L[ℂ] E)) fun B hB => ?_
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hB
  exact sum_mem fun a _ => (bulkOpTerm_proj r (ht h hh) a).isSelfAdjoint

variable {terms : List LocalTerm} (ht : ∀ h ∈ terms, h.IsSymmetricProjection)
  (hff : FrustrationFree terms f)

include ht hff in
/-- The commutator vector is the action of all terms that meet a sufficiently large region. -/
theorem bulkOp_commVec {X Y : Finset Plane} (hXY : X ⊆ Y) (A : Op X) :
    commVec terms r X A = bulkOpHam r terms Y (r.act X A r.vac) := by
  rw [bulkOpHam_apply, commVec]
  congr 1
  refine List.map_congr_left fun h hh => ?_
  rw [← Finset.sum_subset (bulkOp_anchors_mono h hXY) fun a _ ha => ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : r.act _ (shiftOp a h.op) r.vac = 0 := bulkOpTerm_vac r ht hff hh a
    rw [h1, map_zero, sub_zero]
    rfl
  · rw [← mul_apply_eq_comp, bulkOpTerm_commute r ha, mul_apply_eq_comp,
      bulkOpTerm_vac r ht hff hh, map_zero]

theorem bulkOp_term_mem (h : LocalTerm) (X : Finset Plane) (A : Op X) (a : Plane) :
    (bulkOpTerm r h a * r.act X A - r.act X A * bulkOpTerm r h a) r.vac ∈ bulkOpDomain r := by
  obtain ⟨B, hB⟩ := bulkOp_comm_local r h X a A
  rw [← hB]
  exact bulkOp_mem r _ B

theorem bulkOp_commVec_sum (terms : List LocalTerm) (X : Finset Plane) (A : Op X) :
    commVec terms r X A = (((terms.map fun h => ∑ a ∈ anchors h X,
      (⟨_, bulkOp_term_mem r h X A a⟩ : bulkOpDomain r)).sum : bulkOpDomain r) : E) := by
  have h1 : ∀ v : bulkOpDomain r, (v : E) = (bulkOpDomain r).subtype v := fun _ => rfl
  rw [h1, map_list_sum, List.map_map, commVec]
  congr 1
  refine List.map_congr_left fun h _ => ?_
  rw [Function.comp_apply, map_sum]
  rfl

theorem bulkOp_commVec_mem (terms : List LocalTerm) (X : Finset Plane) (A : Op X) :
    commVec terms r X A ∈ bulkOpDomain r := by
  rw [bulkOp_commVec_sum]
  exact Subtype.property _

/-- The region of a chosen representation of a local vector. -/
noncomputable def bulkOpRegion (v : bulkOpDomain r) : Finset Plane := v.2.choose

/-- The operator of a chosen representation of a local vector. -/
noncomputable def bulkOpChoice (v : bulkOpDomain r) : Op (bulkOpRegion r v) := v.2.choose_spec.choose

theorem bulkOpChoice_spec (v : bulkOpDomain r) :
    r.act (bulkOpRegion r v) (bulkOpChoice r v) r.vac = v := v.2.choose_spec.choose_spec

include ht hff in
theorem bulkOp_choice_ham {v : bulkOpDomain r} {Y : Finset Plane} (hY : bulkOpRegion r v ⊆ Y) :
    commVec terms r (bulkOpRegion r v) (bulkOpChoice r v) = bulkOpHam r terms Y v := by
  rw [bulkOp_commVec r ht hff hY, bulkOpChoice_spec]

/-- The map `A Ω ↦ [H, A] Ω` on the space of local vectors. -/
noncomputable def bulkOpGen : Module.End ℂ (bulkOpDomain r) where
  toFun v := ⟨commVec terms r (bulkOpRegion r v) (bulkOpChoice r v), bulkOp_commVec_mem r _ _ _⟩
  map_add' v w := by
    refine Subtype.ext ?_
    let Y := bulkOpRegion r (v + w) ∪ (bulkOpRegion r v ∪ bulkOpRegion r w)
    have h1 : bulkOpRegion r (v + w) ⊆ Y := Finset.subset_union_left
    have h2 : bulkOpRegion r v ⊆ Y := Finset.subset_union_left.trans Finset.subset_union_right
    have h3 : bulkOpRegion r w ⊆ Y := Finset.subset_union_right.trans Finset.subset_union_right
    change commVec _ _ _ _ = commVec _ _ _ _ + commVec _ _ _ _
    rw [bulkOp_choice_ham r ht hff h1, bulkOp_choice_ham r ht hff h2, bulkOp_choice_ham r ht hff h3,
      ← map_add]
    rfl
  map_smul' c v := by
    refine Subtype.ext ?_
    let Y := bulkOpRegion r (c • v) ∪ bulkOpRegion r v
    have h1 : bulkOpRegion r (c • v) ⊆ Y := Finset.subset_union_left
    have h2 : bulkOpRegion r v ⊆ Y := Finset.subset_union_right
    change commVec _ _ _ _ = c • commVec _ _ _ _
    rw [bulkOp_choice_ham r ht hff h1, bulkOp_choice_ham r ht hff h2, ← map_smul]
    rfl

theorem bulkOpGen_apply {v : bulkOpDomain r} {X : Finset Plane} {A : Op X} (hv : r.act X A r.vac = v) :
    (bulkOpGen r ht hff v : E) = commVec terms r X A := by
  change commVec _ _ _ _ = _
  rw [bulkOp_choice_ham r ht hff (Finset.subset_union_left (s₂ := X)),
    bulkOp_commVec r ht hff (Finset.subset_union_right (s₁ := bulkOpRegion r v)), hv]

theorem bulkOpGen_symm (v w : bulkOpDomain r) :
    ⟪(bulkOpGen r ht hff v : E), (w : E)⟫_ℂ = ⟪(v : E), (bulkOpGen r ht hff w : E)⟫_ℂ := by
  have h1 : (bulkOpGen r ht hff v : E) = bulkOpHam r terms (bulkOpRegion r v ∪ bulkOpRegion r w) v :=
    bulkOp_choice_ham r ht hff Finset.subset_union_left
  have h2 : (bulkOpGen r ht hff w : E) = bulkOpHam r terms (bulkOpRegion r v ∪ bulkOpRegion r w) w :=
    bulkOp_choice_ham r ht hff Finset.subset_union_right
  rw [h1, h2, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    (bulkOpHam_selfAdjoint r ht _).star_eq]

/-! ### Growth of the powers of the generator -/

theorem bulkOp_list_norm {V F ι : Type*} [AddCommMonoid V] [SeminormedAddCommGroup F] (G : V →+ F)
    (l : List ι) (u : ι → V) (c : ι → ℝ) (h : ∀ i ∈ l, ‖G (u i)‖ ≤ c i) :
    ‖G (l.map u).sum‖ ≤ (l.map c).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add]
    exact (norm_add_le _ _).trans (add_le_add (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- The total number of sites of all supports. -/
def bulkOpSize (terms : List LocalTerm) : ℕ := (terms.map fun h => h.supp.card).sum

theorem bulkOp_growth_step (n : ℕ) : ∀ (k : ℕ) (X : Finset Plane) (A : Op X) (v : bulkOpDomain r),
    X.card ≤ k * (bulkOpSize terms + 1) → r.act X A r.vac = v →
    ‖((bulkOpGen r ht hff ^ n) v : E)‖ ≤
      ‖r.act X A‖ * (2 * bulkOpSize terms * (bulkOpSize terms + 1)) ^ n * k.ascFactorial n := by
  induction n with
  | zero =>
    intro k X A v _ hv
    rw [pow_zero, one_apply_eq_self, pow_zero, Nat.ascFactorial_zero, Nat.cast_one, mul_one, mul_one,
      ← hv]
    have h1 := (r.act X A).le_opNorm r.vac
    rwa [bulkOp_vac_norm, mul_one] at h1
  | succ n ih =>
    intro k X A v hX hv
    set b : ℝ := 2 * ‖r.act X A‖ * (2 * bulkOpSize terms * (bulkOpSize terms + 1)) ^ n *
      (k + 1).ascFactorial n with hb
    have hb0 : 0 ≤ b := by positivity
    have h1 : bulkOpGen r ht hff v = (terms.map fun h => ∑ a ∈ anchors h X,
        (⟨_, bulkOp_term_mem r h X A a⟩ : bulkOpDomain r)).sum :=
      Subtype.ext ((bulkOpGen_apply r ht hff hv).trans (bulkOp_commVec_sum r terms X A))
    let G : bulkOpDomain r →+ E :=
      ((bulkOpDomain r).subtype ∘ₗ (bulkOpGen r ht hff ^ n)).toAddMonoidHom
    have h2 : ((bulkOpGen r ht hff ^ (n + 1)) v : E) = G (bulkOpGen r ht hff v) := by
      rw [pow_succ, mul_apply_eq_comp]; rfl
    rw [h2, h1]
    refine (bulkOp_list_norm G terms _ (fun h => (X.card * b) * h.supp.card) fun h hh => ?_).trans ?_
    · rw [map_sum]
      have h3 : ∀ a ∈ anchors h X, ‖G ⟨_, bulkOp_term_mem r h X A a⟩‖ ≤ b := by
        intro a _
        obtain ⟨B, hB⟩ := bulkOp_comm_local r h X a A
        have h4 : h.supp.card ≤ bulkOpSize terms :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨h, hh, rfl⟩)
        have h5 : (X ∪ shiftSet h.supp a).card ≤ (k + 1) * (bulkOpSize terms + 1) := by
          have := bulkOp_comm_card h X a
          rw [add_mul, one_mul]
          omega
        refine (ih (k + 1) _ B ⟨_, bulkOp_term_mem r h X A a⟩ h5 (by rw [hB])).trans ?_
        rw [hB, hb]
        have h6 := bulkOp_comm_norm r (ht h hh) a (r.act X A)
        gcongr
      refine (norm_sum_le_of_le _ h3).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h7 : ((anchors h X).card : ℝ) ≤ X.card * h.supp.card := by
        exact_mod_cast bulkOp_anchors_card h X
      calc ((anchors h X).card : ℝ) * b ≤ (X.card * h.supp.card) * b := by gcongr
        _ = X.card * b * h.supp.card := by ring
    · rw [List.sum_map_mul_left]
      have h8 : (terms.map fun h => (h.supp.card : ℝ)).sum = bulkOpSize terms := by
        rw [bulkOpSize, Nat.cast_list_sum, List.map_map]; rfl
      rw [h8]
      have h9 : (X.card : ℝ) ≤ k * (bulkOpSize terms + 1) := by exact_mod_cast hX
      have h10 : (k : ℝ) * (k + 1).ascFactorial n = k.ascFactorial (n + 1) := by
        rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
        push_cast; rfl
      calc (X.card : ℝ) * b * bulkOpSize terms
          ≤ (k * (bulkOpSize terms + 1)) * b * bulkOpSize terms := by gcongr
        _ = ‖r.act X A‖ * (2 * bulkOpSize terms * (bulkOpSize terms + 1)) ^ (n + 1) *
            (k * (k + 1).ascFactorial n) := by rw [hb]; ring
        _ = _ := by rw [h10]

theorem bulkOp_ascFactorial_le (k n : ℕ) : k.ascFactorial n ≤ 2 ^ k * 2 ^ n * n.factorial := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose', mul_comm, ← pow_add]
  refine Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans ?_)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

/-- The powers of the generator grow at most like `K ^ n * n!`, with the same `K` for all local
vectors. -/
theorem bulkOp_growth : ∃ K : ℝ, 0 < K ∧ ∀ v : bulkOpDomain r, ∃ M : ℝ, ∀ n : ℕ,
    ‖((bulkOpGen r ht hff ^ n) v : E)‖ ≤ M * K ^ n * n.factorial := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * bulkOpSize terms * (bulkOpSize terms + 1) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨2 * D + 1, by positivity, fun v => ?_⟩
  obtain ⟨X, A, hv⟩ := v.2
  refine ⟨‖r.act X A‖ * 2 ^ X.card, fun n => ?_⟩
  refine (bulkOp_growth_step r ht hff n X.card X A v (by nlinarith) hv).trans ?_
  rw [← hD]
  have h1 : (X.card.ascFactorial n : ℝ) ≤ 2 ^ X.card * 2 ^ n * n.factorial := by
    exact_mod_cast bulkOp_ascFactorial_le X.card n
  calc ‖r.act X A‖ * D ^ n * X.card.ascFactorial n
      ≤ ‖r.act X A‖ * D ^ n * (2 ^ X.card * 2 ^ n * n.factorial) := by gcongr
    _ = ‖r.act X A‖ * 2 ^ X.card * (2 * D) ^ n * n.factorial := by rw [mul_pow]; ring
    _ ≤ ‖r.act X A‖ * 2 ^ X.card * (2 * D + 1) ^ n * n.factorial := by
      gcongr
      linarith

end local_part

/-! ### The gap of the bulk Hamiltonian -/

theorem bulkGap_of_form {terms : List LocalTerm} (ht : ∀ h ∈ terms, h.IsSymmetricProjection)
    {f : PlaneState} (hff : FrustrationFree terms f) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (r : CyclicRep f E) {g : ℝ} (hg : 0 < g)
    (hform : ∀ (X : Finset Plane) (A : Op X),
      g * (‖r.act X A r.vac‖ ^ 2 - ‖⟪r.vac, r.act X A r.vac⟫_ℂ‖ ^ 2) ≤
        (⟪r.act X A r.vac, commVec terms r X A⟫_ℂ).re) :
    BulkGap terms r g := by
  have hvac : r.act ∅ 1 r.vac = r.vac := by rw [map_one, one_apply_eq_self]
  have hvV : r.vac ∈ bulkOpDomain r := ⟨∅, 1, hvac⟩
  have hS0 : (bulkOpGen r ht hff ⟨r.vac, hvV⟩ : E) = 0 := by
    rw [bulkOpGen_apply r ht hff (X := ∅) (A := 1) hvac, bulkOp_commVec r ht hff subset_rfl, hvac,
      bulkOpHam_apply]
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hv
    exact Finset.sum_eq_zero fun a _ => bulkOpTerm_vac r ht hff hh a
  have hformS : ∀ v : bulkOpDomain r, g * (‖(v : E)‖ ^ 2 - ‖⟪r.vac, (v : E)⟫_ℂ‖ ^ 2) ≤
      (⟪(v : E), (bulkOpGen r ht hff v : E)⟫_ℂ).re := by
    intro v
    have h1 := hform (bulkOpRegion r v) (bulkOpChoice r v)
    rwa [← bulkOpGen_apply r ht hff (bulkOpChoice_spec r v), bulkOpChoice_spec] at h1
  obtain ⟨K, hK, hgrow⟩ := bulkOp_growth r ht hff
  exact ⟨bulkOpPMap (bulkOpGen r ht hff), ⟨fun _ => Iff.rfl, fun _ _ _ => bulkOpGen_apply r ht hff rfl⟩,
    bulkOp_main r.cyclic _ (bulkOpGen_symm r ht hff) hK hgrow (bulkOp_vac_norm r) hvV hS0 hg hformS⟩

end SpinLiquid
