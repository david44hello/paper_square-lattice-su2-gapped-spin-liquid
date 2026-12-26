-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.RowDefs
public import SpinLiquid.Proofs.RowClass
public import SpinLiquid.Proofs.Renewal
public import SpinLiquid.Proofs.BondModel
public import SpinLiquid.Proofs.RowBlocks

/-! # The gap of the row Hamiltonian -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

/-! ### Shorter windows have weaker penalties -/

/-- A vector killed by the penalty of a window is killed by the penalty of a shorter window with
the same first site. -/
theorem gapWin_ker {n s r : ℕ} [NeZero n] (hs : 142 ≤ s) (hn : s + r ≤ n) (x : ZMod n)
    {f : Vec (ZMod n)} (h : ringTerm (rowPen (s + r)) x *ᵥ f = 0) :
    ringTerm (rowPen s) x *ᵥ f = 0 := by
  have hf := ringEmb_injective hn x
  have hf' := ringEmb_injective (show s ≤ n by omega) x
  rw [ringTerm, push_mulVec_eq_zero hf] at h
  rw [ringTerm, push_mulVec_eq_zero hf']
  intro c
  have h1 := ((rowPen_spec (s + r)).2.2 _).1 (h c)
  refine ((rowPen_spec s).2.2 _).2 ?_
  have h2 := windowSpace_prefix hs h1 fun j : Fin r => c (x + ((s + j : ℕ) : ZMod n))
  convert h2 using 2 with v
  congr 1
  -- both words agree on the long window and outside of it
  have h3 : (glue (fun i : Fin s => x + ((i : ℕ) : ZMod n)) c v) ∘
      (fun i : Fin (s + r) => x + ((i : ℕ) : ZMod n)) =
      Fin.append v fun j : Fin r => c (x + ((s + j : ℕ) : ZMod n)) := by
    funext k
    induction k using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact glue_apply hf' c v i
    | right j =>
      rw [Fin.append_right, Function.comp_apply, glue_of_notMem]
      · rfl
      · rintro ⟨i, hi⟩
        have h4 := hf (a₁ := Fin.castAdd r i) (a₂ := Fin.natAdd s j) hi
        have h5 := congrArg Fin.val h4
        have h6 := i.2
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h5
        omega
  rw [← h3]
  refine (glue_eq hf fun y hy => ?_).symm
  refine (glue_of_notMem c v ?_).symm
  rintro ⟨i, hi⟩
  exact hy ⟨Fin.castAdd r i, hi⟩

theorem gapTerm_projection {n w : ℕ} [NeZero n] (hw : w ≤ n) (x : ZMod n) :
    (ringTerm (rowPen w) x).IsHermitian ∧
      ringTerm (rowPen w) x * ringTerm (rowPen w) x = ringTerm (rowPen w) x := by
  obtain ⟨h1, h2, -⟩ := rowPen_spec w
  refine ⟨push_isHermitian _ h1, ?_⟩
  unfold ringTerm
  rw [← push_mul (ringEmb_injective hw x), h2]

/-- A projection dominates each projection with a larger kernel. -/
theorem gapProj_le {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n ℂ}
    (hP : P.IsHermitian) (hP2 : P * P = P) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (h : ∀ v, Q *ᵥ v = 0 → P *ᵥ v = 0) : (Q - P).PosSemidef := by
  have h1 : P * Q = P := ext_mulVec fun v => by
    have h2 : Q *ᵥ (v - Q *ᵥ v) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ2, sub_self]
    have h3 := h _ h2
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at h3
    exact h3.symm
  have h2 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, hP.eq, hQ.eq] at h2
  obtain ⟨h3, h4⟩ := one_sub_projection hP hP2
  refine contraction_le_projection (projection_posSemidef hP hP2) (projection_posSemidef h3 h4)
    hQ hQ2 fun v => ?_
  rw [Matrix.mulVec_mulVec, h2]

theorem gapWin_le {n s w : ℕ} [NeZero n] (hs : 142 ≤ s) (hsw : s ≤ w) (hn : w ≤ n) (x : ZMod n) :
    (ringTerm (rowPen w) x - ringTerm (rowPen s) x).PosSemidef := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hsw
  obtain ⟨h1, h2⟩ := gapTerm_projection (hsw.trans hn) x
  obtain ⟨h3, h4⟩ := gapTerm_projection hn x
  exact gapProj_le h1 h2 h3 h4 fun v hv => gapWin_ker hs hn x hv

/-- Two neighboring blocks have at most `4 b` sites. -/
theorem gapLen_le {b n i j : ℕ} (hb : 0 < b) : blockLen b n i + blockLen b n j ≤ 4 * b := by
  have h1 := Nat.mod_lt n hb
  unfold blockLen
  split_ifs <;> omega

/-- The sum of all window penalties dominates the pair penalties of the blocks. -/
theorem ringPairs_le {b₀ w n : ℕ} [NeZero n] (hb : GoodBlock b₀) (hw : 4 * b₀ ≤ w) (hn : w ≤ n) :
    ((∑ x, ringTerm (rowPen w) x) - ringPairs b₀ n rowAmp).PosSemidef := by
  classical
  have hb5 := hb.1
  have hq : 4 ≤ n / b₀ := (Nat.le_div_iff_mul_le (by omega)).2 (hw.trans hn)
  have : NeZero (n / b₀) := ⟨by omega⟩
  let g : ℕ → ZMod n := fun i => ((i * b₀ : ℕ) : ZMod n)
  have hg : Set.InjOn g (Finset.range (n / b₀)) := by
    intro i hi j hj hij
    have h0 : ∀ k, k ∈ (Finset.range (n / b₀) : Set ℕ) → (g k).val = k * b₀ := by
      intro k hk
      have h1 : k < n / b₀ := Finset.mem_range.1 hk
      have h2 := blockRing_le_n (b := b₀) (n := n) h1
      have h3 := blockLen_ge b₀ n k
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h1 := congrArg ZMod.val hij
    rw [h0 i hi, h0 j hj] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  have h1 : (∑ x, ringTerm (rowPen w) x) - ringPairs b₀ n rowAmp =
      (∑ i ∈ Finset.range (n / b₀), (ringTerm (rowPen w) (g i) -
        ringTerm (rowPen (blockLen b₀ n i + blockLen b₀ n ((i + 1) % (n / b₀)))) (g i))) +
      ∑ x ∈ Finset.univ \ (Finset.range (n / b₀)).image g, ringTerm (rowPen w) x := by
    rw [← Finset.sum_sdiff (Finset.subset_univ ((Finset.range (n / b₀)).image g)),
      Finset.sum_image hg, Finset.sum_sub_distrib, ringPairs]
    simp only [pairPen_rowAmp hb (blockLen_ge b₀ n _) (blockLen_ge b₀ n _)]
    abel
  rw [h1]
  refine (Matrix.posSemidef_sum _ fun i _ => ?_).add (Matrix.posSemidef_sum _ fun x _ => ?_)
  · have h2 := gapLen_le (n := n) (i := i) (j := (i + 1) % (n / b₀)) (by omega : 0 < b₀)
    have h3 := blockLen_ge b₀ n i
    exact gapWin_le (by omega) (h2.trans hw) hn _
  · obtain ⟨h2, h3⟩ := gapTerm_projection hn x
    exact projection_posSemidef h2 h3

/-! ### The row state is a zero of all window penalties -/

/-- The word on the ring that is `v` on the window at `x` and `c` elsewhere: values inside. -/
theorem gapGlue_in {n w : ℕ} [NeZero n] (hw : w ≤ n) (x : ZMod n) (c : Cfg (ZMod n))
    (v : Cfg (Fin w)) {k : ℕ} (hk : k < w) :
    glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c v (x + (k : ZMod n)) = v ⟨k, hk⟩ :=
  glue_apply (ringEmb_injective hw x) c v ⟨k, hk⟩

/-- The same word: values outside the window. -/
theorem gapGlue_out {n w : ℕ} [NeZero n] (x : ZMod n) (c : Cfg (ZMod n))
    (v : Cfg (Fin w)) {k : ℕ} (hk : w ≤ k) (hkn : k < n) :
    glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c v (x + (k : ZMod n)) = c (x + (k : ZMod n)) := by
  refine glue_of_notMem c v ?_
  rintro ⟨i, hi⟩
  have h1 := congrArg ZMod.val (add_left_cancel hi)
  have h2 := i.2
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hkn] at h1
  omega

theorem gapSite {n : ℕ} [NeZero n] (x y : ZMod n) : ∃ k < n, y = x + (k : ZMod n) :=
  ⟨(y - x).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩

theorem gapSite_wrap {n : ℕ} (x : ZMod n) {k : ℕ} (hk : n ≤ k) :
    x + (k : ZMod n) = x + ((k - n : ℕ) : ZMod n) := by
  rw [Nat.cast_sub hk, ZMod.natCast_self, sub_zero]

/-- The windows of a legal ring word are legal. -/
theorem gapWord_window {n w : ℕ} [NeZero n] (hw : w ≤ n) (x : ZMod n) {c : Cfg (ZMod n)}
    {v : Cfg (Fin w)}
    (h : LegalWord 70 (glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c v)) : WinLegal v := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i j hi hij hj => ?_, fun i hi => ?_⟩
  · have h3 := h1 (x + ((i : ℕ) : ZMod n)) (by rw [gapGlue_in hw x c v i.2]; exact hi)
      ((j : ℕ) - i) (by omega) (by omega)
    rw [add_assoc, ← Nat.cast_add, show (i : ℕ) + (j - i) = j by omega,
      gapGlue_in hw x c v j.2] at h3
    exact h3
  · obtain ⟨j, hj, hj'⟩ := h2 (x + (i : ZMod n))
    rw [add_assoc, ← Nat.cast_add, gapGlue_in hw x c v (by omega : i + j < w)] at hj'
    exact ⟨⟨i + j, by omega⟩, by simp, by simp only; omega, hj'⟩

/-- Legality of the ring word depends on the window only through the first and the last one. -/
theorem gapWord_transfer {n w : ℕ} [NeZero n] (hw : 142 ≤ w) (hn : w + 200 ≤ n) (x : ZMod n)
    {c : Cfg (ZMod n)} {v v' : Cfg (Fin w)} (hv : WinLegal v) (hv' : WinLegal v')
    (hl : lead v = lead v') (ht : trail v = trail v')
    (h : LegalWord 70 (glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c v)) :
    LegalWord 70 (glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c v') := by
  have hwn : w ≤ n := by omega
  obtain ⟨h1, h2⟩ := h
  -- the first one is at `a`, the last one at `e`
  obtain ⟨ha, ha1⟩ := rowc_first (rowc_exists (by omega) hv)
  obtain ⟨ha', ha1'⟩ := rowc_first (rowc_exists (by omega) hv')
  obtain ⟨e, he, he1, he2⟩ := rowc_last (rowc_exists (by omega) hv)
  obtain ⟨e', he', he1', he2'⟩ := rowc_last (rowc_exists (by omega) hv')
  have hee : e' = e := by
    have := rowcOn_lt he
    have := rowcOn_lt he'
    omega
  subst hee
  rw [← hl] at ha' ha1'
  have hle := lead_le (by omega) hv
  have hte := trail_le (by omega) hv
  generalize lead v = a at *
  have hew := rowcOn_lt he
  have haw := rowcOn_lt ha
  -- values of both ring words
  have hin : ∀ (u : Cfg (Fin w)) k, k < w →
      (glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c u (x + (k : ZMod n)) = 1 ↔ rowcOn u k) := by
    intro u k hk
    rw [gapGlue_in hwn x c u hk]
    exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
  have hout : ∀ (u : Cfg (Fin w)) k, w ≤ k → k < n →
      glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c u (x + (k : ZMod n)) =
        c (x + (k : ZMod n)) := fun u k hk hk' => gapGlue_out x c u hk hk'
  obtain ⟨hv1, hv2⟩ := rowc_legal_iff.1 hv'
  refine ⟨fun y hy j hj hj' => ?_, fun y => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := gapSite x y
    rw [add_assoc, ← Nat.cast_add]
    by_contra hcon
    have hcon : glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c v' (x + ((k + j : ℕ) : ZMod n)) = 1 := by
      omega
    by_cases hkw : k < w
    · have hy1 := (hin v' k hkw).1 hy
      by_cases hkj : k + j < w
      · have h3 := hv1 k (k + j) hy1 ((hin v' _ hkj).1 hcon) (by omega)
        omega
      · -- the last one of `v` is also close to `k + j`
        have h3 := he1' k hy1
        have h4 := h1 _ ((hin v e' hew).2 he) (k + j - e') (by omega) (by omega)
        rw [add_assoc, ← Nat.cast_add, show e' + (k + j - e') = k + j by omega,
          hout v _ (by omega) (by omega)] at h4
        rw [hout v' _ (by omega) (by omega), h4] at hcon
        exact absurd hcon (by decide)
    · have hy1 : glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c v (x + (k : ZMod n)) = 1 := by
        rw [hout v k (by omega) hk, ← hout v' k (by omega) hk]; exact hy
      by_cases hkj : k + j < n
      · have h3 := h1 _ hy1 j hj hj'
        rw [add_assoc, ← Nat.cast_add, hout v _ (by omega) hkj, ← hout v' _ (by omega) hkj,
          hcon] at h3
        exact absurd h3 (by decide)
      · -- around the ring: the first one of `v` is also close to `k`
        rw [gapSite_wrap x (by omega : n ≤ k + j), hin v' _ (by omega)] at hcon
        have h3 := ha1' _ hcon
        have h4 := h1 _ hy1 (n + a - k) (by omega) (by omega)
        rw [add_assoc, ← Nat.cast_add, show k + (n + a - k) = n + a by omega,
          gapSite_wrap x (by omega : n ≤ n + a), show n + a - n = a by omega,
          (hin v a haw).2 ha] at h4
        exact absurd h4 (by decide)
  · obtain ⟨k, hk, rfl⟩ := gapSite x y
    have hcl : ∀ p, k ≤ p → p ≤ k + 70 →
        glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c v' (x + (p : ZMod n)) = 1 →
        ∃ j : ℕ, j ≤ 70 ∧ glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c v' (x + (k : ZMod n) + (j : ZMod n)) = 1 := by
      intro p hp hp' hp1
      refine ⟨p - k, by omega, ?_⟩
      rw [add_assoc, ← Nat.cast_add, show k + (p - k) = p by omega]
      exact hp1
    by_cases hkw : k + 70 < w
    · obtain ⟨p, hp, hp', hp1⟩ := hv2 k hkw
      exact hcl p hp hp' ((hin v' p (rowcOn_lt hp1)).2 hp1)
    by_cases hke : k ≤ e'
    · exact hcl e' hke (by omega) ((hin v' e' hew).2 he')
    by_cases hkw' : k < w
    · obtain ⟨j, hj, hj1⟩ := h2 (x + ((e' + 1 : ℕ) : ZMod n))
      rw [add_assoc, ← Nat.cast_add] at hj1
      have hjw : w ≤ e' + 1 + j := by
        by_contra hc
        have := he1 _ ((hin v _ (by omega)).1 hj1)
        omega
      refine hcl (e' + 1 + j) (by omega) (by omega) ?_
      rw [hout v' _ hjw (by omega), ← hout v _ hjw (by omega)]
      exact hj1
    · obtain ⟨j, hj, hj1⟩ := h2 (x + (k : ZMod n))
      rw [add_assoc, ← Nat.cast_add] at hj1
      by_cases hkj : k + j < n
      · refine hcl (k + j) (by omega) (by omega) ?_
        rw [hout v' _ (by omega) hkj, ← hout v _ (by omega) hkj]
        exact hj1
      · rw [gapSite_wrap x (by omega : n ≤ k + j), hin v _ (by omega)] at hj1
        have h3 := ha1 _ hj1
        refine hcl (n + a) (by omega) (by omega) ?_
        rw [gapSite_wrap x (by omega : n ≤ n + a), show n + a - n = a by omega]
        exact (hin v' a haw).2 ha'

/-- The weight of a ring word is the weight of the window times a factor from outside. -/
theorem gapWord_weight {n w : ℕ} [NeZero n] (hw : w ≤ n) (x : ZMod n) (c : Cfg (ZMod n)) :
    ∃ q : ℝ, ∀ v : Cfg (Fin w), (Real.sqrt 2)⁻¹ ^ (Finset.univ.filter fun y =>
      glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c v y = 1).card = winWeight v * q := by
  classical
  have hf := ringEmb_injective hw x
  refine ⟨∏ y ∈ (Finset.univ.image fun i : Fin w => x + ((i : ℕ) : ZMod n))ᶜ,
    if c y = 1 then (Real.sqrt 2)⁻¹ else 1, fun v => ?_⟩
  rw [← Finset.prod_const, Finset.prod_filter,
    ← Finset.prod_mul_prod_compl (Finset.univ.image fun i : Fin w => x + ((i : ℕ) : ZMod n)),
    Finset.prod_image fun i _ j _ h => hf h, rowc_weight_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [glue_apply hf c v i]
  · refine Finset.prod_congr rfl fun y hy => ?_
    rw [glue_of_notMem c v (notMem_range_of_compl hy)]

/-- The row state has no window penalty. -/
theorem gapRow_zero {n w : ℕ} [NeZero n] (hw : 142 ≤ w) (hn : w + 200 ≤ n) (x : ZMod n) :
    ringTerm (rowPen w) x *ᵥ rowVec n 70 = 0 := by
  classical
  have hwn : w ≤ n := by omega
  rw [ringTerm, push_mulVec_eq_zero (ringEmb_injective hwn x)]
  intro c
  refine ((rowPen_spec w).2.2 _).2 (rowc_mem_iff.2 ⟨fun v hv => ?_, fun v v' hv hv' hl ht => ?_⟩)
  · rw [rowVec, wordAmp, ite_eq_right fun h => hv (gapWord_window hwn x h)]
    simp
  · obtain ⟨q, hq⟩ := gapWord_weight hwn x c
    rw [rowVec, rowVec, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    unfold wordAmp
    by_cases h : LegalWord 70 (glue (fun i : Fin w => x + ((i : ℕ) : ZMod n)) c v)
    · rw [ite_eq_left h, ite_eq_left (gapWord_transfer hw hn x hv hv' hl ht h), hq, hq]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h' => h
        (gapWord_transfer hw hn x hv' hv hl.symm ht.symm h')]
      ring

/-! ### Normalization, and the gap -/

/-- On long rings there is a legal word. -/
theorem gapRow_pos {b₀ n : ℕ} [NeZero n] (hb : GoodBlock b₀) (hn : 4 * b₀ ≤ n) :
    0 < ∑ s : Cfg (ZMod n), wordAmp 70 s ^ 2 := by
  have h1 := (ringPairs_gap hb hn rowAmp_isBondAmp).1
  rw [ringJoin_rowAmp hb hn] at h1
  obtain ⟨s, hs⟩ := Function.ne_iff.1 h1
  have h2 : wordAmp 70 s ≠ 0 := fun h => hs (by rw [h]; simp)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨s, Finset.mem_univ _, by positivity⟩

theorem gapRow_dot (n : ℕ) [NeZero n] :
    star (fun s : Cfg (ZMod n) => ((wordAmp 70 s : ℝ) : ℂ)) ⬝ᵥ
      (fun s : Cfg (ZMod n) => ((wordAmp 70 s : ℝ) : ℂ)) =
      ((∑ s : Cfg (ZMod n), wordAmp 70 s ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, pow_two]

theorem gapRow_proj {n : ℕ} [NeZero n] (h : 0 < ∑ s : Cfg (ZMod n), wordAmp 70 s ^ 2) :
    Matrix.vecMulVec (rowVec n 70) (star (rowVec n 70)) =
      ((∑ s : Cfg (ZMod n), wordAmp 70 s ^ 2 : ℝ) : ℂ)⁻¹ •
        Matrix.vecMulVec (fun s : Cfg (ZMod n) => ((wordAmp 70 s : ℝ) : ℂ))
          (star fun s : Cfg (ZMod n) => ((wordAmp 70 s : ℝ) : ℂ)) := by
  ext s t
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Pi.star_apply, rowVec, rowVec, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt h.le,
    smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [div_eq_inv_mul]

theorem rowVec_norm : ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
    star (rowVec n 70) ⬝ᵥ rowVec n 70 = 1 := by
  obtain ⟨b₀, hb⟩ := exists_blockLen
  refine ⟨4 * b₀, fun n _ hn => ?_⟩
  have h1 := gapRow_pos hb hn
  have h2 : ∀ s, star (rowVec n 70) s * rowVec n 70 s =
      ((wordAmp 70 s ^ 2 / ∑ s : Cfg (ZMod n), wordAmp 70 s ^ 2 : ℝ) : ℂ) := by
    intro s
    rw [Pi.star_apply, rowVec, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      div_mul_div_comm, Real.mul_self_sqrt h1.le, pow_two]
  rw [dotProduct]
  simp only [h2]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, div_self h1.ne', Complex.ofReal_one]

theorem row_gap : ∃ w₀ : ℕ, ∀ w, w₀ ≤ w → ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      (∀ x, ringTerm (rowPen w) x *ᵥ rowVec n 70 = 0) ∧
      ((∑ x, ringTerm (rowPen w) x) -
        ((49 / 50 : ℝ) : ℂ) • (1 - Matrix.vecMulVec (rowVec n 70) (star (rowVec n 70)))).PosSemidef := by
  obtain ⟨b₀, hb⟩ := exists_blockLen
  have hb' : GoodBlock b₀ := hb
  have hb5 := hb'.1
  refine ⟨4 * b₀, fun w hw => ⟨w + 200, fun n _ hn => ⟨gapRow_zero (by omega) hn, ?_⟩⟩⟩
  have hn4 : 4 * b₀ ≤ n := by omega
  have h1 := ringPairs_le hb' hw (by omega : w ≤ n)
  have h2 := (ringPairs_gap hb' hn4 rowAmp_isBondAmp).2.2
  rw [ringJoin_rowAmp hb' hn4, gapRow_dot, ← gapRow_proj (gapRow_pos hb' hn4)] at h2
  have h3 := h1.add h2
  rwa [sub_add_sub_cancel] at h3

end SpinLiquid
