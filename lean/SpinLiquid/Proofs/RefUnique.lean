-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.TorusCase
public import SpinLiquid.Proofs.EdgeUnique

/-! # Positive operators without penalty in a large box look like the reference state inside

The matrix units of a box are products of matrix units on the start bits of single rows and of one
matrix unit on spins and edge bits. The last factor is exact: the expectation is a constant that
depends on the box only. The rows follow from the uniqueness statement for one row, one row after
the other, with a polarization identity for the factors that stand already there. -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

/-! ### Positive operators, traces and polarization -/

section general
variable {W X : Type*} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

/-- A positive operator without expectation in a projection is killed by it on both sides. -/
theorem refu_kill {n : Type*} [Fintype n] [DecidableEq n] {D P : Matrix n n ℂ} (hD : D.PosSemidef)
    (hP : P.IsHermitian ∧ P * P = P) (h : (D * P).trace = 0) : D * P = 0 ∧ P * D = 0 := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix n n ℂ, D = Bᴴ * B := by
    open scoped MatrixOrder in exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  have h1 : ((B * P)ᴴ * (B * P)).trace = 0 := by
    rw [Matrix.conjTranspose_mul, hP.1.eq, Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [hB] at h
    simpa only [Matrix.mul_assoc, hP.2] using h
  have h2 : B * P = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h1
  have h3 : D * P = 0 := by rw [hB, Matrix.mul_assoc, h2, Matrix.mul_zero]
  refine ⟨h3, ?_⟩
  have h4 := congrArg Matrix.conjTranspose h3
  rwa [Matrix.conjTranspose_mul, hP.1.eq, hD.1.eq, Matrix.conjTranspose_zero] at h4

/-- The trace of a product of two positive matrices is not negative. -/
theorem refu_trace_nonneg {n : Type*} [Fintype n] [DecidableEq n] {D C : Matrix n n ℂ}
    (hD : D.PosSemidef) (hC : C.PosSemidef) : 0 ≤ (D * C).trace := by
  obtain ⟨B, rfl⟩ : ∃ B : Matrix n n ℂ, D = Bᴴ * B := by
    open scoped MatrixOrder in exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  rw [mul_assoc, Matrix.trace_mul_comm]
  exact (hC.mul_mul_conjTranspose_same B).trace_nonneg

theorem refu_norm {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp h
  have h3 : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h2])
  rw [h3, Complex.norm_real, Real.norm_of_nonneg h1, Complex.ofReal_re]

/-- Polarization: an estimate for all positive operators `C D Cᴴ` with `C = E + c` gives the
estimate with the factor `E`. -/
theorem refu_polar {D E A : Op W} (hD : D.PosSemidef) (hE : (1 - Eᴴ * E).PosSemidef) {a : ℂ}
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ c : ℂ, ‖((E + c • 1) * D * (E + c • 1)ᴴ * A).trace -
      a * ((E + c • 1) * D * (E + c • 1)ᴴ).trace‖ ≤ ε * ‖((E + c • 1) * D * (E + c • 1)ᴴ).trace‖) :
    ‖(D * (A * E)).trace - a * (D * E).trace‖ ≤ 2 * ε * ‖D.trace‖ := by
  let T : ℂ → Op W := fun c => (E + c • 1) * D * (E + c • 1)ᴴ
  have hT : ∀ c, T c = E * D * Eᴴ + c • (D * Eᴴ) + (star c) • (E * D) + (c * star c) • D := by
    intro c
    simp only [T, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    rw [smul_add, smul_smul, mul_comm (star c) c]
    abel
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h1 : T 1 + Complex.I • T Complex.I + (-1 : ℂ) • T (-1) + (-Complex.I) • T (-Complex.I) =
      (4 : ℂ) • (E * D) := by
    ext s t
    simp only [hT, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_one, star_neg,
      Complex.star_def, Complex.conj_I]
    linear_combination ((D * Eᴴ) s t * 2 - (E * D) s t * 2) * hI
  have h2 : T 1 + T Complex.I + T (-1) + T (-Complex.I) = (4 : ℂ) • (E * D * Eᴴ + D) := by
    ext s t
    simp only [hT, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_one, star_neg,
      Complex.star_def, Complex.conj_I]
    linear_combination (-2 * D s t) * hI
  have hpos : ∀ c, 0 ≤ (T c).trace := fun c => (hD.mul_mul_conjTranspose_same _).trace_nonneg
  have h3 : ‖(T 1).trace‖ + ‖(T Complex.I).trace‖ + ‖(T (-1)).trace‖ + ‖(T (-Complex.I)).trace‖ ≤
      8 * ‖D.trace‖ := by
    have h4 := congrArg (fun B : Op W => B.trace.re) h2
    simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul] at h4
    have h5 := refu_trace_nonneg hD hE
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc] at h5
    have h6 := (Complex.nonneg_iff.mp h5).1
    rw [Complex.sub_re] at h6
    simp only [refu_norm (hpos _), refu_norm hD.trace_nonneg]
    rw [h4]
    simp only [Complex.mul_re, Complex.add_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  let G : Op W → ℂ := fun B => (B * A).trace - a * B.trace
  have hG : (4 : ℂ) * ((D * (A * E)).trace - a * (D * E).trace) =
      G (T 1) + Complex.I * G (T Complex.I) + (-1 : ℂ) * G (T (-1)) +
        (-Complex.I) * G (T (-Complex.I)) := by
    have h4 := congrArg G h1
    simp only [G, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul] at h4 ⊢
    have h5 : (D * (A * E)).trace = (E * D * A).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [h5, Matrix.trace_mul_comm D E]
    linear_combination -h4
  have hb : ∀ c, ‖G (T c)‖ ≤ ε * ‖(T c).trace‖ := h
  have h7 : ‖(4 : ℂ) * ((D * (A * E)).trace - a * (D * E).trace)‖ ≤ ε * (8 * ‖D.trace‖) := by
    rw [hG]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
    simp only [norm_mul, norm_neg, Complex.norm_I, norm_one, one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hε)
    have := hb 1
    have := hb Complex.I
    have := hb (-1)
    have := hb (-Complex.I)
    linarith
  rw [norm_mul, Complex.norm_ofNat] at h7
  linarith

/-- The partial trace: all sites off the range of `e` are traced out. -/
noncomputable def refuPart (e : X → W) (D : Op W) : Op X := fun v v' =>
  (D * push e (Matrix.single v' v 1)).trace

theorem refuPart_trace (e : X → W) (D : Op W) (A : Op X) :
    (refuPart e D * A).trace = (D * push e A).trace := by
  have h1 : A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    simp
  conv_rhs => rw [h1]
  simp only [push_sum, push_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun v' _ => mul_comm _ _

theorem refuPart_pos {e : X → W} (he : Function.Injective e) {D : Op W} (hD : D.PosSemidef) :
    (refuPart e D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext v v'
    rw [Matrix.conjTranspose_apply, refuPart, refuPart, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul, ← push_conjTranspose, hD.1.eq, Matrix.trace_mul_comm]
    simp
  · have h1 := refuPart_trace e D (Matrix.vecMulVec x (star x))
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at h1
    rw [h1]
    exact refu_trace_nonneg hD (push_posSemidef he (Matrix.posSemidef_vecMulVec_self_star x))

theorem refuLocal_push {f : X → W} (hf : Function.Injective f) {S : Set X} {A : Op X}
    (hA : IsLocal S A) : IsLocal (f '' S) (push f A) := by
  classical
  obtain ⟨B, rfl⟩ := hA
  rw [push_push Subtype.val_injective hf]
  refine (isLocal_push (hf.comp Subtype.val_injective) B).mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨v, v.2, rfl⟩

end general

/-! ### Matrix units on a part of the sites -/

section unit
set_option linter.unusedSectionVars false
variable {W : Type*}

/-- `u` is `s` and `v` is `t` on `S`, and `u` and `v` agree on all other sites. -/
def RefuAgree (S : Set W) (s t u v : Cfg W) : Prop :=
  (∀ p ∈ S, u p = s p ∧ v p = t p) ∧ ∀ p, p ∉ S → u p = v p

open Classical in
/-- The matrix unit on the sites `S`, the identity on all other sites. -/
noncomputable def refuUnit (S : Set W) (s t : Cfg W) : Op W := fun u v =>
  if RefuAgree S s t u v then 1 else 0

theorem refuUnit_pos {S : Set W} {s t u v : Cfg W} (h : RefuAgree S s t u v) :
    refuUnit S s t u v = 1 := by rw [refuUnit, ite_eq_left h]

theorem refuUnit_neg {S : Set W} {s t u v : Cfg W} (h : ¬ RefuAgree S s t u v) :
    refuUnit S s t u v = 0 := by rw [refuUnit, ite_eq_right h]

/-- Entries of a matrix unit from an equivalence of the conditions. -/
theorem refuUnit_congr {V : Type*} {S : Set W} {S' : Set V} {s t u v : Cfg W} {s' t' u' v' : Cfg V}
    (h : RefuAgree S s t u v ↔ RefuAgree S' s' t' u' v') :
    refuUnit S s t u v = refuUnit S' s' t' u' v' := by
  by_cases h1 : RefuAgree S s t u v
  · rw [refuUnit_pos h1, refuUnit_pos (h.mp h1)]
  · rw [refuUnit_neg h1, refuUnit_neg fun h2 => h1 (h.mpr h2)]

theorem refuUnit_star (S : Set W) (s t : Cfg W) : (refuUnit S s t)ᴴ = refuUnit S t s := by
  ext u v
  have h : RefuAgree S s t v u ↔ RefuAgree S t s u v :=
    ⟨fun h => ⟨fun p hp => (h.1 p hp).symm, fun p hp => (h.2 p hp).symm⟩,
      fun h => ⟨fun p hp => (h.1 p hp).symm, fun p hp => (h.2 p hp).symm⟩⟩
  rw [Matrix.conjTranspose_apply]
  by_cases h1 : RefuAgree S s t v u
  · rw [refuUnit_pos h1, refuUnit_pos (h.mp h1), star_one]
  · rw [refuUnit_neg h1, refuUnit_neg fun h2 => h1 (h.mpr h2), star_zero]

theorem refuUnit_local [Fintype W] [DecidableEq W] (S : Set W) (s t : Cfg W) :
    IsLocal S (refuUnit S s t) := by
  refine isLocal_iff.mpr ⟨fun u v ⟨p, hp, hn⟩ => refuUnit_neg fun h => hn (h.2 p hp), ?_⟩
  intro u v u' v' h1 h2
  refine refuUnit_congr ⟨fun h => ⟨fun p hp => ?_, fun p hp => (h2 p hp).2⟩,
    fun h => ⟨fun p hp => ?_, fun p hp => (h2 p hp).1⟩⟩
  · rw [← (h1 p hp).1, ← (h1 p hp).2]; exact h.1 p hp
  · rw [(h1 p hp).1, (h1 p hp).2]; exact h.1 p hp

variable [Fintype W] [DecidableEq W]

theorem refuUnit_univ (s t : Cfg W) : refuUnit Set.univ s t = Matrix.single s t 1 := by
  ext u v
  rw [Matrix.single_apply]
  by_cases h : s = u ∧ t = v
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact refuUnit_pos ⟨fun p _ => ⟨rfl, rfl⟩, fun p hp => absurd trivial hp⟩
  · rw [ite_eq_right h]
    exact refuUnit_neg fun h1 => h ⟨funext fun p => ((h1.1 p trivial).1).symm,
      funext fun p => ((h1.1 p trivial).2).symm⟩

theorem refuUnit_empty (s t : Cfg W) : refuUnit ∅ s t = 1 := by
  ext u v
  rw [Matrix.one_apply]
  by_cases h : u = v
  · subst h
    rw [ite_eq_left rfl]
    exact refuUnit_pos ⟨fun p hp => absurd hp (Set.notMem_empty p), fun _ _ => rfl⟩
  · rw [ite_eq_right h]
    exact refuUnit_neg fun h1 => h (funext fun p => h1.2 p (Set.notMem_empty p))

open Classical in
/-- In a product with a matrix unit on the left only one intermediate word counts. -/
theorem refuUnit_mul_apply (S : Set W) (s t : Cfg W) (B : Op W) (u v : Cfg W) :
    (refuUnit S s t * B) u v =
      if ∀ p ∈ S, u p = s p then B (fun p => if p ∈ S then t p else u p) v else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single fun p => if p ∈ S then t p else u p]
  · by_cases h : ∀ p ∈ S, u p = s p
    · rw [ite_eq_left h, refuUnit_pos, one_mul]
      exact ⟨fun p hp => ⟨h p hp, by simp [hp]⟩, fun p hp => by simp [hp]⟩
    · rw [ite_eq_right h, refuUnit_neg fun h1 => h fun p hp => (h1.1 p hp).1, zero_mul]
  · intro r _ hr
    rw [refuUnit_neg, zero_mul]
    rintro ⟨h1, h2⟩
    refine hr (funext fun p => ?_)
    split_ifs with hp
    · exact (h1 p hp).2
    · exact (h2 p hp).symm
  · intro hc
    exact absurd (Finset.mem_univ _) hc

theorem refuUnit_union {S S' : Set W} (h : Disjoint S S') (s t : Cfg W) :
    refuUnit S s t * refuUnit S' s t = refuUnit (S ∪ S') s t := by
  classical
  have hd : ∀ p, p ∈ S → p ∉ S' := fun p h1 h2 => Set.disjoint_left.mp h h1 h2
  ext u v
  rw [refuUnit_mul_apply]
  by_cases h2 : ∀ p ∈ S, u p = s p
  · rw [ite_eq_left h2]
    refine refuUnit_congr ⟨?_, ?_⟩
    · rintro ⟨h3, h4⟩
      beta_reduce at h3 h4
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · rcases hp with hp | hp
        · have := h4 p (hd p hp)
          rw [ite_eq_left hp] at this
          exact ⟨h2 p hp, this.symm⟩
        · have := h3 p hp
          rw [ite_eq_right fun h => hd p h hp] at this
          exact this
      · have := h4 p fun h => hp (Or.inr h)
        rwa [ite_eq_right fun h => hp (Or.inl h)] at this
    · rintro ⟨h3, h4⟩
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> beta_reduce
      · rw [ite_eq_right fun h => hd p h hp]
        exact h3 p (Or.inr hp)
      · split_ifs with hS
        · exact ((h3 p (Or.inl hS)).2).symm
        · exact h4 p fun h => h.elim hS hp
  · rw [ite_eq_right h2, refuUnit_neg fun h3 => h2 fun p hp => (h3.1 p (Or.inl hp)).1]

theorem refuUnit_comp (S : Set W) (s t r : Cfg W) :
    refuUnit S s t * refuUnit S t r = refuUnit S s r := by
  classical
  ext u v
  rw [refuUnit_mul_apply]
  by_cases h2 : ∀ p ∈ S, u p = s p
  · rw [ite_eq_left h2]
    refine refuUnit_congr ⟨?_, ?_⟩
    · rintro ⟨h3, h4⟩
      beta_reduce at h3 h4
      refine ⟨fun p hp => ⟨h2 p hp, (h3 p hp).2⟩, fun p hp => ?_⟩
      have := h4 p hp
      rwa [ite_eq_right hp] at this
    · rintro ⟨h3, h4⟩
      exact ⟨fun p hp => ⟨by simp [hp], (h3 p hp).2⟩, fun p hp => by simp [hp, h4 p hp]⟩
  · rw [ite_eq_right h2, refuUnit_neg fun h3 => h2 fun p hp => (h3.1 p hp).1]

theorem refuUnit_push_contraction {Y : Type*} [Fintype Y] [DecidableEq Y] {f : W → Y}
    (hf : Function.Injective f) (S : Set W) (s t : Cfg W) :
    (1 - (push f (refuUnit S s t))ᴴ * push f (refuUnit S s t)).PosSemidef := by
  have h1 : (refuUnit S t t).IsHermitian ∧ refuUnit S t t * refuUnit S t t = refuUnit S t t :=
    ⟨refuUnit_star S t t, refuUnit_comp S t t t⟩
  rw [← push_conjTranspose, ← push_mul hf, refuUnit_star, refuUnit_comp]
  obtain ⟨h2, h3⟩ := push_projection hf h1
  obtain ⟨h4, h5⟩ := one_sub_projection h2 h3
  exact projection_posSemidef h4 h5

end unit

/-! ### Closed chains on a planar box -/

theorem refu_sum_step (g : ℤ → Fin 2) {a j : ℤ} (h : a ≤ j) :
    ∑ i ∈ Finset.Icc a j, g i = (∑ i ∈ Finset.Icc a (j - 1), g i) + g j := by
  have h1 : Finset.Icc a j = insert j (Finset.Icc a (j - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp), add_comm]

/-- A closed chain with support in a box is a sum of faces of this box. -/
theorem refu_potential_closed {H V : ℤ → ℤ → Fin 2} {ρ : ℤ}
    (hH : ∀ i j, H i j ≠ 0 → (-ρ ≤ i ∧ i ≤ ρ) ∧ (-ρ ≤ j ∧ j ≤ ρ))
    (hV : ∀ i j, V i j ≠ 0 → (-ρ ≤ i ∧ i ≤ ρ) ∧ (-ρ ≤ j ∧ j ≤ ρ))
    (h : ∀ i j, H i j + H (i - 1) j + V i j + V i (j - 1) = 0) :
    ∃ f : ℤ → ℤ → Fin 2, (∀ i j, f i j ≠ 0 → (-ρ ≤ i ∧ i ≤ ρ) ∧ (-ρ ≤ j ∧ j ≤ ρ)) ∧
      ∀ i j, H i j = f i j + f i (j - 1) ∧ V i j = f i j + f (i - 1) j := by
  let f : ℤ → ℤ → Fin 2 := fun i j => ∑ k ∈ Finset.Icc (-ρ) j, H i k
  have f0 : ∀ i j, j < -ρ → f i j = 0 := fun i j hj => by
    simp only [f]; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hs : ∀ i j, -ρ ≤ j → f i j = f i (j - 1) + H i j := fun i j hj => refu_sum_step (H i) hj
  have h1 : ∀ i j, H i j = f i j + f i (j - 1) := by
    intro i j
    by_cases hj : -ρ ≤ j
    · rw [hs i j hj]
      have key : ∀ a b : Fin 2, a = b + a + b := by decide
      exact key _ _
    · rw [f0 i j (by omega), f0 i (j - 1) (by omega)]
      by_contra hc
      exact hj (hH i j hc).2.1
  have h2 : ∀ i j, V i j = f i j + f (i - 1) j := by
    intro i j
    by_cases hj : -ρ - 1 ≤ j
    · induction j, hj using Int.leInduction with
      | base =>
        rw [f0 _ _ (by omega), f0 _ _ (by omega)]
        by_contra hc
        have := (hV _ _ hc).2.1
        omega
      | succ j hj ih =>
        have h3 := h i (j + 1)
        have h4 := hs i (j + 1) (by omega)
        have h5 := hs (i - 1) (j + 1) (by omega)
        rw [add_sub_cancel_right] at h3 h4 h5
        rw [h4, h5]
        have key : ∀ a b c d e e' : Fin 2, a + b + c + d = 0 → d = e + e' → c = e + a + (e' + b) := by
          decide
        exact key _ _ _ _ _ _ h3 ih
    · rw [f0 _ _ (by omega), f0 _ _ (by omega)]
      by_contra hc
      have := (hV _ _ hc).2.1
      omega
  refine ⟨f, fun i j hf => ?_, fun i j => ⟨h1 i j, h2 i j⟩⟩
  have hi : -ρ ≤ i ∧ i ≤ ρ := by
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
    exact (hH i k hk).1
  refine ⟨hi, ?_⟩
  by_contra hj
  have hj' : j < -ρ ∨ ρ < j := by omega
  rcases hj' with hj | hj
  · exact hf (f0 i j hj)
  -- above the box the potential does not depend on the column
  have h3 : ∀ i, f i j = f (i - 1) j := by
    intro i
    have h4 : V i j = 0 := by
      by_contra hc
      have := (hV i j hc).2.2
      omega
    have key : ∀ a b : Fin 2, 0 = a + b → a = b := by decide
    exact key _ _ (h4 ▸ h2 i j)
  have h5 : ∀ i, -ρ - 1 ≤ i → f i j = 0 := by
    intro i hi
    induction i, hi using Int.leInduction with
    | base =>
      refine Finset.sum_eq_zero fun k _ => ?_
      by_contra hc
      have := (hH _ _ hc).1.1
      omega
    | succ i hi ih => rw [h3, add_sub_cancel_right, ih]
  exact hf (h5 i (by omega))

/-- A chain that is closed at the inner sites of a box is a sum of faces on this box. -/
theorem refu_potential_open {H V : ℤ → ℤ → Fin 2} {ρ : ℤ}
    (h : ∀ i j, -ρ < i → i ≤ ρ → -ρ < j → j ≤ ρ → H i j + H (i - 1) j + V i j + V i (j - 1) = 0) :
    ∃ f : ℤ → ℤ → Fin 2, ∀ i j, -ρ ≤ i → i ≤ ρ → -ρ ≤ j → j ≤ ρ →
      H i j = f i j + f i (j - 1) ∧ V i j = f i j + f (i - 1) j := by
  -- the potential inside, summed along the lowest row and then along the columns
  let g : ℤ → ℤ → Fin 2 := fun i j =>
    ∑ k ∈ Finset.Icc (-ρ + 1) i, V k (-ρ) + ∑ k ∈ Finset.Icc (-ρ + 1) j, H i k
  have g1 : ∀ i j, -ρ < j → g i j = g i (j - 1) + H i j := fun i j hj => by
    simp only [g]; rw [refu_sum_step (H i) (by omega), add_assoc]
  have g2 : ∀ i j, -ρ < i → i ≤ ρ → -ρ ≤ j → j ≤ ρ → V i j = g i j + g (i - 1) j := by
    intro i j hi hi' hj
    induction j, hj using Int.leInduction with
    | base =>
      intro _
      simp only [g]
      rw [Finset.Icc_eq_empty (a := -ρ + 1) (b := -ρ) (by omega), Finset.sum_empty, Finset.sum_empty,
        add_zero, add_zero, refu_sum_step (fun k => V k (-ρ)) (by omega)]
      have key : ∀ a b : Fin 2, a = b + a + b := by decide
      exact key _ _
    | succ j hj ih =>
      intro hj'
      have h3 := h i (j + 1) hi hi' (by omega) hj'
      have h4 := g1 i (j + 1) (by omega)
      have h5 := g1 (i - 1) (j + 1) (by omega)
      rw [add_sub_cancel_right] at h3 h4 h5
      rw [h4, h5]
      have key : ∀ a b c d e e' : Fin 2, a + b + c + d = 0 → d = e + e' → c = e + a + (e' + b) := by
        decide
      exact key _ _ _ _ _ _ h3 (ih (by omega))
  have key : ∀ a b : Fin 2, a = b + (b + a) := by decide
  have key' : ∀ a b : Fin 2, a = b + a + b := by decide
  refine ⟨fun i j => if i < -ρ then g (-ρ) j + V (-ρ) j else
    if j < -ρ then g i (-ρ) + H i (-ρ) else g i j, fun i j hi hi' hj hj' => ⟨?_, ?_⟩⟩
  · simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hj0 : j = -ρ
    · subst hj0
      rw [ite_eq_left (by omega)]
      exact key _ _
    · rw [ite_eq_right (by omega), g1 i j (by omega)]
      exact key' _ _
  · simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hi0 : i = -ρ
    · subst hi0
      rw [ite_eq_left (by omega)]
      exact key _ _
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact g2 i j (by omega) hi' hj hj'

/-! ### Operators with a fixed expectation -/

/-- In all positive operators without penalty in a large box, `A` has the same expectation up to a
small relative error. -/
def RefuDet (w ρ : ℕ) (A : Op (Box ρ × Fin 4)) : Prop :=
  ∃ a : ℂ, ∀ ε > 0, ∃ m n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
    ∀ (x : Torus N M) (D : Op (Reg N M)), D.PosSemidef →
      (∀ k, ∀ z ∈ Box m, (D * refTerm (rowPen w) k (toTorus x z)).trace = 0) →
      ‖(D * push (place ρ x) A).trace - a * D.trace‖ ≤ ε * ‖D.trace‖

theorem refu_box_mono {m m' : ℕ} (h : m ≤ m') {z : Plane} (hz : z ∈ Box m) : z ∈ Box m' := by
  rw [mem_box] at hz ⊢; omega

theorem RefuDet.add {w ρ : ℕ} {A B : Op (Box ρ × Fin 4)} (hA : RefuDet w ρ A) (hB : RefuDet w ρ B) :
    RefuDet w ρ (A + B) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨a + b, fun ε hε => ?_⟩
  obtain ⟨m, n, h⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨m', n', h'⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨max m m', max n n', fun N M _ _ hN hM x D hD hz => ?_⟩
  have h1 := h N M (le_of_max_le_left hN) (le_of_max_le_left hM) x D hD
    fun k z hzm => hz k z (refu_box_mono (le_max_left _ _) hzm)
  have h2 := h' N M (le_of_max_le_right hN) (le_of_max_le_right hM) x D hD
    fun k z hzm => hz k z (refu_box_mono (le_max_right _ _) hzm)
  have h3 : (D * push (place ρ x) (A + B)).trace - (a + b) * D.trace =
      ((D * push (place ρ x) A).trace - a * D.trace) + ((D * push (place ρ x) B).trace - b * D.trace) := by
    rw [push_add, Matrix.mul_add, Matrix.trace_add]; ring
  rw [h3]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 * ‖D.trace‖ + ε / 2 * ‖D.trace‖ := add_le_add h1 h2
    _ = _ := by ring

theorem RefuDet.smul {w ρ : ℕ} {A : Op (Box ρ × Fin 4)} (c : ℂ) (hA : RefuDet w ρ A) :
    RefuDet w ρ (c • A) := by
  obtain ⟨a, ha⟩ := hA
  refine ⟨c * a, fun ε hε => ?_⟩
  have hc : 0 < ‖c‖ + 1 := by positivity
  obtain ⟨m, n, h⟩ := ha (ε / (‖c‖ + 1)) (div_pos hε hc)
  refine ⟨m, n, fun N M _ _ hN hM x D hD hz => ?_⟩
  have h1 := h N M hN hM x D hD hz
  have h3 : (D * push (place ρ x) (c • A)).trace - c * a * D.trace =
      c * ((D * push (place ρ x) A).trace - a * D.trace) := by
    rw [push_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  rw [h3, norm_mul]
  calc ‖c‖ * _ ≤ (‖c‖ + 1) * (ε / (‖c‖ + 1) * ‖D.trace‖) :=
        mul_le_mul (by linarith) h1 (norm_nonneg _) hc.le
    _ = _ := by field_simp

theorem RefuDet.zero (w ρ : ℕ) : RefuDet w ρ 0 :=
  ⟨0, fun ε hε => ⟨0, 0, fun N M _ _ _ _ x D _ _ => by
    rw [push_zero, Matrix.mul_zero, Matrix.trace_zero, zero_mul, sub_zero, norm_zero]
    positivity⟩⟩

/-! ### Matrix units on the range of a map -/

theorem refuUnit_range {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    (f : X → W) (s t : Cfg W) :
    push f (Matrix.single (s ∘ f) (t ∘ f) (1 : ℂ)) = refuUnit (Set.range f) s t := by
  classical
  ext u v
  rw [edge_unit_apply]
  by_cases h : RefuAgree (Set.range f) s t u v
  · rw [refuUnit_pos h, ite_eq_left]
    exact ⟨⟨funext fun x => (h.1 _ ⟨x, rfl⟩).1, funext fun x => (h.1 _ ⟨x, rfl⟩).2⟩, h.2⟩
  · rw [refuUnit_neg h, ite_eq_right]
    rintro ⟨⟨h1, h2⟩, h3⟩
    refine h ⟨?_, h3⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨congrFun h1 x, congrFun h2 x⟩

/-! ### Spins and edge bits: the exact factor -/

/-- All registers of the box except the start bits. -/
def refuBase (ρ : ℕ) : Set (Box ρ × Fin 4) := {p | p.2 ≠ 1}

/-- The registers of the edges, inside the box. -/
def refuEdge (ρ : ℕ) : Box ρ × Fin 2 → Box ρ × Fin 4 := fun p => (p.1, if p.2 = 0 then 2 else 3)

theorem refuEdge_range {ρ : ℕ} (p : Box ρ × Fin 4) : p ∈ Set.range (refuEdge ρ) ↔ p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  obtain ⟨z, i⟩ := p
  constructor
  · rintro ⟨⟨y, k⟩, h⟩
    have h1 : (if k = 0 then (2 : Fin 4) else 3) = i := congrArg Prod.snd h
    simp only
    subst h1
    exact (by decide : ∀ k : Fin 2, (if k = 0 then (2 : Fin 4) else 3) ≠ 0 ∧
      (if k = 0 then (2 : Fin 4) else 3) ≠ 1) k
  · rintro ⟨h0, h1⟩
    obtain ⟨k, hk⟩ := (by decide : ∀ i : Fin 4, i ≠ 0 → i ≠ 1 → ∃ k : Fin 2, (if k = 0 then (2 : Fin 4) else 3) = i)
      i h0 h1
    exact ⟨(z, k), Prod.ext rfl hk⟩

/-- No reset penalty: only configurations with this spin zero occur. -/
theorem refu_reset {N M : ℕ} [NeZero N] [NeZero M] {D : Op (Reg N M)} (hD : D.PosSemidef) {y : Torus N M}
    (h : (D * resetTerm y).trace = 0) (u v : Cfg (Reg N M)) (huv : u (y, 0) = 1 ∨ v (y, 0) = 1) :
    D u v = 0 := by
  obtain ⟨h1, h2⟩ := edge_kill hD (diagPen_projection fun s => s (y, 0) = 1) h
  rcases huv with hu | hv
  · have h3 := congrFun (congrFun h2 u) v
    rwa [diagPen, Matrix.diagonal_mul, ite_eq_left hu, one_mul] at h3
  · have h3 := congrFun (congrFun h1 u) v
    rwa [diagPen, Matrix.mul_diagonal, ite_eq_left hv, mul_one] at h3

theorem refu_base (w ρ : ℕ) (s t : Cfg (Box ρ × Fin 4)) : RefuDet w ρ (refuUnit (refuBase ρ) s t) := by
  classical
  obtain ⟨c, hc⟩ := edge_unique ρ (s ∘ refuEdge ρ) (t ∘ refuEdge ρ)
  refine ⟨if ∀ z, s (z, 0) = 0 ∧ t (z, 0) = 0 then c else 0, fun ε hε => ⟨ρ + 1, 2 * (ρ + 2) + 1, ?_⟩⟩
  intro N M _ _ hN hM x D hD hz
  have hP := place_injective ρ (N := N) (M := M) (by omega) (by omega) x
  have hspin : ∀ z : Box ρ, ∀ u v, (u (place ρ x (z, 0)) = 1 ∨ v (place ρ x (z, 0)) = 1) → D u v = 0 :=
    fun z u v h => refu_reset hD (hz 3 z.1 (refu_box_mono (Nat.le_succ ρ) z.2)) u v h
  suffices h : (D * push (place ρ x) (refuUnit (refuBase ρ) s t)).trace =
      (if ∀ z, s (z, 0) = 0 ∧ t (z, 0) = 0 then c else 0) * D.trace by
    rw [h, sub_self, norm_zero]; positivity
  have hone : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
  by_cases h0 : ∀ z, s (z, 0) = 0 ∧ t (z, 0) = 0
  · rw [ite_eq_left h0, ← hc N M hN hM x D hD (fun z hzb => hz 1 z hzb) (fun z hzb => hz 2 z hzb)]
    have h1 : push (edgePos ρ x) (Matrix.single (s ∘ refuEdge ρ) (t ∘ refuEdge ρ) (1 : ℂ)) =
        push (place ρ x) (refuUnit (Set.range (refuEdge ρ)) s t) := by
      have hinj : Function.Injective (refuEdge ρ) := by
        rintro ⟨y, k⟩ ⟨y', k'⟩ h
        have h2 : (if k = 0 then (2 : Fin 4) else 3) = if k' = 0 then 2 else 3 := congrArg Prod.snd h
        have h3 : y = y' := congrArg (fun p : Box ρ × Fin 4 => p.1) h
        exact Prod.ext h3 ((by decide : ∀ k k' : Fin 2,
          ((if k = 0 then (2 : Fin 4) else 3) = if k' = 0 then 2 else 3) → k = k') k k' h2)
      rw [← refuUnit_range, push_push hinj hP]
      rfl
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    by_cases hD0 : D v u = 0
    · rw [hD0, zero_mul, zero_mul]
    congr 1
    by_cases hag : ∀ q, q ∉ Set.range (place ρ x) → u q = v q
    swap
    · push Not at hag
      rw [push_of_not_agree _ hag, push_of_not_agree _ hag]
    rw [push_of_agree _ hag, push_of_agree _ hag]
    have hsp : ∀ z : Box ρ, u (place ρ x (z, 0)) = 0 ∧ v (place ρ x (z, 0)) = 0 := fun z =>
      ⟨by_contra fun h => hD0 (hspin z v u (Or.inr (hone _ h))),
        by_contra fun h => hD0 (hspin z v u (Or.inl (hone _ h)))⟩
    refine refuUnit_congr ⟨fun h => ⟨fun p hp => ?_, fun p hp => ?_⟩, fun h => ⟨fun p hp => ?_, fun p hp => ?_⟩⟩
    · exact h.1 p ((refuEdge_range p).mp hp).2
    · by_cases hp1 : p.2 = 1
      · exact h.2 p fun h => h hp1
      · have hp0 : p.2 = 0 := by_contra fun h => hp ((refuEdge_range p).mpr ⟨h, hp1⟩)
        obtain ⟨z, i⟩ := p
        simp only at hp0
        subst hp0
        exact (hsp z).1.trans (hsp z).2.symm
    · by_cases hp0 : p.2 = 0
      · obtain ⟨z, i⟩ := p
        simp only at hp0
        subst hp0
        exact ⟨(hsp z).1.trans (h0 z).1.symm, (hsp z).2.trans (h0 z).2.symm⟩
      · exact h.1 p ((refuEdge_range p).mpr ⟨hp0, hp⟩)
    · have hp1 : p.2 = 1 := by_contra fun h => hp h
      exact h.2 p fun h => ((refuEdge_range p).mp h).2 hp1
  · rw [ite_eq_right h0, zero_mul, Matrix.trace]
    push Not at h0
    obtain ⟨z, hz0⟩ := h0
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hag : ∀ q, q ∉ Set.range (place ρ x) → u q = v q
    swap
    · push Not at hag
      rw [push_of_not_agree _ hag, mul_zero]
    rw [push_of_agree _ hag]
    by_cases hA : RefuAgree (refuBase ρ) s t (u ∘ place ρ x) (v ∘ place ρ x)
    · have h2 := hA.1 (z, 0) (by simp [refuBase])
      rw [hspin z v u ?_, zero_mul]
      by_cases hs : s (z, 0) = 0
      · exact Or.inl (h2.2.trans (hone _ (hz0 hs)))
      · exact Or.inr (h2.1.trans (hone _ hs))
    · rw [refuUnit_neg hA, mul_zero]

/-! ### Rows of start bits, one after the other -/

/-- The start bits of the box in the row `j`. -/
def refuRow (ρ : ℕ) (j : ℤ) : Set (Box ρ × Fin 4) := {p | p.2 = 1 ∧ (p.1 : Plane).2 = j}

/-- Spins, edge bits, and the start bits in the rows of `Θ`. -/
def refuSet (ρ : ℕ) (Θ : Finset ℤ) : Set (Box ρ × Fin 4) := {p | p.2 = 1 → (p.1 : Plane).2 ∈ Θ}

/-- The sites of a row of the box. -/
def refuSite (ρ : ℕ) {j : ℤ} (hj : -(ρ : ℤ) ≤ j ∧ j ≤ ρ) (i : Fin (2 * ρ + 1)) : Box ρ × Fin 4 :=
  (⟨(-(ρ : ℤ) + (i : ℕ), j), by have := i.2; rw [mem_box]; simp only; omega⟩, 1)

theorem refuSite_range {ρ : ℕ} {j : ℤ} (hj : -(ρ : ℤ) ≤ j ∧ j ≤ ρ) :
    Set.range (refuSite ρ hj) = refuRow ρ j := by
  ext ⟨⟨⟨a, b⟩, hz⟩, i⟩
  constructor
  · rintro ⟨k, h⟩
    rw [← h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    have := mem_box.mp hz
    simp only at this
    refine ⟨⟨(a + ρ).toNat, by omega⟩, ?_⟩
    refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl
    simp only [refuSite]
    omega

theorem refuSite_injective {ρ : ℕ} {j : ℤ} (hj : -(ρ : ℤ) ≤ j ∧ j ≤ ρ) :
    Function.Injective (refuSite ρ hj) := by
  intro a b h
  have h1 : (-(ρ : ℤ) + (a : ℕ) : ℤ) = -(ρ : ℤ) + (b : ℕ) :=
    congrArg (fun p : Box ρ × Fin 4 => (p.1 : Plane).1) h
  exact Fin.ext (by omega)

theorem refu_row {w : ℕ} (hw : RowUnique w) {ρ : ℕ} {j : ℤ} (hj : -(ρ : ℤ) ≤ j ∧ j ≤ ρ)
    (s t : Cfg (Box ρ × Fin 4)) : ∃ a : ℂ, ∀ ε > 0, ∃ m n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M],
      n₀ ≤ N → n₀ ≤ M → ∀ (x : Torus N M) (D : Op (Reg N M)), D.PosSemidef →
      (∀ i : ℤ, |i| ≤ m → (D * refTerm (rowPen w) 0 (toTorus x (i, j))).trace = 0) →
      ‖(D * push (place ρ x) (refuUnit (refuRow ρ j) s t)).trace - a * D.trace‖ ≤ ε * ‖D.trace‖ := by
  obtain ⟨a, ha⟩ := hw (2 * ρ + 1) (Matrix.single (s ∘ refuSite ρ hj) (t ∘ refuSite ρ hj) 1)
  refine ⟨a, fun ε hε => ?_⟩
  obtain ⟨m, n₀, h⟩ := ha ε hε
  refine ⟨m + ρ, n₀ + 2 * ρ + 1 + w, fun N M _ _ hN hM x D hD hz => ?_⟩
  let y : ZMod M := x.2 + (j : ZMod M)
  let x' : ZMod N := x.1 + ((-(ρ : ℤ) : ℤ) : ZMod N)
  have hrow : ∀ {k : ℕ} (A : Op (Fin k)), k ≤ N → ∀ i : ZMod N,
      (refuPart (embRow y) D * ringTerm A i).trace = (D * rowTerm A ((i, y) : Torus N M)).trace := by
    intro k A hk i
    rw [refuPart_trace, rowTerm_eq A hk]
  have htr : (refuPart (embRow (N := N) y) D).trace = D.trace := by
    have h1 := refuPart_trace (embRow (N := N) y) D 1
    rwa [push_one (embRow_injective y), Matrix.mul_one, Matrix.mul_one] at h1
  have h2 := h N (by omega) x' (refuPart (embRow y) D) (refuPart_pos (embRow_injective y) hD) fun i hi => by
    rw [hrow _ (by omega)]
    have h3 := hz (-(ρ : ℤ) + i) (by
      rw [abs_le] at hi ⊢; push_cast; omega)
    have h4 : toTorus x (-(ρ : ℤ) + i, j) = ((x' + (i : ZMod N), y) : Torus N M) := by
      simp only [toTorus, x', y]; push_cast; rw [add_assoc]
    rw [h4] at h3
    exact h3
  rw [hrow _ (by omega), htr] at h2
  have h5 : push (place ρ x) (refuUnit (refuRow ρ j) s t) =
      rowTerm (Matrix.single (s ∘ refuSite ρ hj) (t ∘ refuSite ρ hj) (1 : ℂ)) ((x', y) : Torus N M) := by
    rw [← refuSite_range hj, ← refuUnit_range, push_push (refuSite_injective hj)
      (place_injective ρ (by omega) (by omega) x), rowTerm]
    congr 1
    funext i
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    simp only [Function.comp_apply, place, refuSite, toTorus, right, x']
    push_cast
    rw [add_assoc]
  rw [h5]
  exact h2

theorem refu_insert {w : ℕ} (hw : RowUnique w) {ρ : ℕ} {Θ : Finset ℤ} {j : ℤ}
    (hj : -(ρ : ℤ) ≤ j ∧ j ≤ ρ) (hjΘ : j ∉ Θ) (hΘ : ∀ i ∈ Θ, -(ρ : ℤ) ≤ i ∧ i ≤ ρ)
    (s t : Cfg (Box ρ × Fin 4)) (h : RefuDet w ρ (refuUnit (refuSet ρ Θ) s t)) :
    RefuDet w ρ (refuUnit (refuSet ρ (insert j Θ)) s t) := by
  obtain ⟨a, ha⟩ := refu_row hw hj s t
  obtain ⟨b, hb⟩ := h
  refine ⟨a * b, fun ε hε => ?_⟩
  have hc : 0 < ‖a‖ + 1 := by positivity
  obtain ⟨m, n, h1⟩ := ha (ε / 4) (by positivity)
  obtain ⟨m', n', h2⟩ := hb (ε / 2 / (‖a‖ + 1)) (by positivity)
  refine ⟨m + m' + ρ, n + n' + 2 * ρ + 1 + w, fun N M _ _ hN hM x D hD hz => ?_⟩
  have hP := place_injective ρ (N := N) (M := M) (by omega) (by omega) x
  have hset : refuUnit (refuSet ρ (insert j Θ)) s t =
      refuUnit (refuRow ρ j) s t * refuUnit (refuSet ρ Θ) s t := by
    rw [refuUnit_union]
    · congr 1
      ext p
      simp only [refuSet, refuRow, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert]
      tauto
    · rw [Set.disjoint_left]
      rintro p ⟨hp1, hp2⟩ hp3
      exact hjΘ (hp2 ▸ hp3 hp1)
  let E := push (place ρ x) (refuUnit (refuSet ρ Θ) s t)
  have hEloc : IsLocal (place ρ x '' refuSet ρ Θ) E := refuLocal_push hP (refuUnit_local _ s t)
  have h3 := refu_polar (A := push (place ρ x) (refuUnit (refuRow ρ j) s t)) (a := a) hD
    (refuUnit_push_contraction hP (refuSet ρ Θ) s t) (by positivity : (0 : ℝ) ≤ ε / 4) fun c =>
      h1 N M (by omega) (by omega) x _ (hD.mul_mul_conjTranspose_same _) fun i hi => by
        have hi' := abs_le.mp hi
        have h4 := hz 0 (i, j) (by rw [mem_box]; push_cast; omega)
        have hTproj : (refTerm (rowPen w) 0 (toTorus x (i, j))).IsHermitian ∧
            refTerm (rowPen w) 0 (toTorus x (i, j)) * refTerm (rowPen w) 0 (toTorus x (i, j)) =
              refTerm (rowPen w) 0 (toTorus x (i, j)) := by
          obtain ⟨hh, hh2, -⟩ := rowPen_spec w
          change (rowTerm (rowPen w) ((toTorus x (i, j)).1, (toTorus x (i, j)).2)).IsHermitian ∧
            rowTerm (rowPen w) ((toTorus x (i, j)).1, (toTorus x (i, j)).2) *
              rowTerm (rowPen w) ((toTorus x (i, j)).1, (toTorus x (i, j)).2) =
            rowTerm (rowPen w) ((toTorus x (i, j)).1, (toTorus x (i, j)).2)
          rw [rowTerm_eq _ (by omega)]
          exact push_projection (embRow_injective _)
            (push_projection (ringEmb_injective (by omega) _) ⟨hh, hh2⟩)
        have hTloc : IsLocal (Set.range (embRow (N := N) (toTorus x (i, j)).2))
            (refTerm (rowPen w) 0 (toTorus x (i, j))) := by
          change IsLocal _ (rowTerm (rowPen w) ((toTorus x (i, j)).1, (toTorus x (i, j)).2))
          rw [rowTerm_eq _ (by omega)]
          exact isLocal_push (embRow_injective _) _
        have hdis : Disjoint (place ρ x '' refuSet ρ Θ) (Set.range (embRow (N := N) (toTorus x (i, j)).2)) := by
          rw [Set.disjoint_left]
          rintro _ ⟨p, hp, rfl⟩ ⟨k, hk⟩
          have h5 : p.2 = 1 := (congrArg Prod.snd hk).symm
          have h6 := hp h5
          have h7 : x.2 + (j : ZMod M) = x.2 + ((p.1 : Plane).2 : ZMod M) :=
            congrArg (fun q : Reg N M => q.1.2) hk
          have h8 := hΘ _ h6
          have h9 : j = (p.1 : Plane).2 := intCast_inj_of_lt (add_left_cancel h7) (by rw [abs_lt]; omega)
          exact hjΘ (h9 ▸ h6)
        have hcomm := IsLocal.commute hdis hEloc.conjTranspose hTloc
        have h10 := (refu_kill hD hTproj h4).1
        have h11 : (E + c • 1)ᴴ * refTerm (rowPen w) 0 (toTorus x (i, j)) =
            refTerm (rowPen w) 0 (toTorus x (i, j)) * (E + c • 1)ᴴ := by
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, add_mul,
            mul_add, hcomm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        have h12 : (E + c • 1) * D * (E + c • 1)ᴴ * refTerm (rowPen w) 0 (toTorus x (i, j)) = 0 := by
          rw [mul_assoc, h11, ← mul_assoc, mul_assoc (E + c • 1) D, h10, mul_zero, zero_mul]
        exact (congrArg Matrix.trace h12).trans (Matrix.trace_zero _ _)
  have h4 := h2 N M (by omega) (by omega) x D hD fun k z hzm => hz k z (refu_box_mono (by omega) hzm)
  rw [hset, push_mul hP]
  have h5 : (D * (push (place ρ x) (refuUnit (refuRow ρ j) s t) * E)).trace - a * b * D.trace =
      ((D * (push (place ρ x) (refuUnit (refuRow ρ j) s t) * E)).trace - a * (D * E).trace) +
        a * ((D * E).trace - b * D.trace) := by ring
  change ‖(D * (push (place ρ x) (refuUnit (refuRow ρ j) s t) * E)).trace - a * b * D.trace‖ ≤ _
  rw [h5]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * (ε / 4) * ‖D.trace‖ + (‖a‖ + 1) * (ε / 2 / (‖a‖ + 1) * ‖D.trace‖) := by
      refine add_le_add h3 ?_
      rw [norm_mul]
      exact mul_le_mul (by linarith) h4 (norm_nonneg _) hc.le
    _ = _ := by field_simp; ring

theorem refu_unit {w : ℕ} (hw : RowUnique w) {ρ : ℕ} (s t : Cfg (Box ρ × Fin 4)) :
    RefuDet w ρ (Matrix.single s t 1) := by
  have key : ∀ Θ : Finset ℤ, (∀ i ∈ Θ, -(ρ : ℤ) ≤ i ∧ i ≤ ρ) → RefuDet w ρ (refuUnit (refuSet ρ Θ) s t) := by
    intro Θ
    induction Θ using Finset.induction_on with
    | empty =>
      intro _
      have h : refuSet ρ ∅ = refuBase ρ := by
        ext p; simp [refuSet, refuBase]
      rw [h]
      exact refu_base w ρ s t
    | insert j Θ hj ih =>
      intro h
      have h1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
      exact refu_insert hw (h j (Finset.mem_insert_self _ _)) hj h1 s t (ih h1)
  have h := key (Finset.Icc (-(ρ : ℤ)) ρ) fun i hi => Finset.mem_Icc.mp hi
  have h1 : refuSet ρ (Finset.Icc (-(ρ : ℤ)) ρ) = Set.univ := by
    ext p
    simp only [refuSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact fun _ => Finset.mem_Icc.mpr (mem_box.mp p.1.2).2
  rwa [h1, refuUnit_univ] at h

/-- Local uniqueness of the reference system. -/
theorem ref_unique {w : ℕ} (hw : RowUnique w) (ρ : ℕ) (A : Op (Box ρ × Fin 4)) :
    ∃ a : ℂ, ∀ ε > 0, ∃ m n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
      ∀ (x : Torus N M) (D : Op (Reg N M)), D.PosSemidef →
        (∀ k, ∀ z ∈ Box m, (D * refTerm (rowPen w) k (toTorus x z)).trace = 0) →
        ‖(D * push (place ρ x) A).trace - a * D.trace‖ ≤ ε * ‖D.trace‖ := by
  change RefuDet w ρ A
  have h1 : A = ∑ s, ∑ t, A s t • Matrix.single s t (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    simp
  rw [h1]
  exact Finset.sum_induction _ (RefuDet w ρ) (fun _ _ => RefuDet.add) (RefuDet.zero w ρ) fun s _ =>
    Finset.sum_induction _ (RefuDet w ρ) (fun _ _ => RefuDet.add) (RefuDet.zero w ρ) fun t _ =>
      (refu_unit hw s t).smul _

end SpinLiquid
