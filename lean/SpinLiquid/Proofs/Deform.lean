-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.TorusCase
public import SpinLiquid.Defs.Path

/-! # Uniform families of gapped paths, given by a finite local rule -/

@[expose] public section
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator ContDiff
namespace SpinLiquid

/-- Labels at the sites: a color for the gates, the start of a block, and two matching bits. -/
abbrev Label (K : ℕ) := Fin K × Fin 2 × Fin 2 × Fin 2

/-- The chain of the matching bits. -/
def matching {K N M : ℕ} (l : Torus N M → Label K) : Cfg (Edge N M) := fun e =>
  if e.2 = 0 then (l e.1).2.2.1 else (l e.1).2.2.2

/-- Admissible labels: large even area, a proper coloring, blocks of length `b₀` in each row, and
a legal chain of matching bits. -/
structure GoodLabel (K b₀ n₀ : ℕ) {N M : ℕ} (l : Torus N M → Label K) : Prop where
  large_fst : n₀ ≤ N
  large_snd : n₀ ≤ M
  even_area : Even (N * M)
  coloring : Proper 80 fun x => (l x).1
  blocks : ∀ x, (l x).2.1 = 1 ↔ ∃ i < N / b₀, x.1.val = i * b₀
  legal : Legal (matching l)

/-- A Hamiltonian for every torus and every choice of labels. -/
abbrev Family (K : ℕ) := ∀ (N M : ℕ) [NeZero N] [NeZero M], (Torus N M → Label K) → Op (Reg N M)

/-- Two families are connected by gapped paths that come from one local rule for all large tori:
the terms at `x` depend only on the labels in a box around `x`. -/
def Connected {K : ℕ} (b₀ : ℕ) (H₀ H₁ : Family K) : Prop :=
  ∃ (R k n : ℕ) (C g : ℝ) (n₀ : ℕ) (rule : (Box R → Label K) → Fin k → ℝ → Op (Box R × Fin 4)),
    0 < n ∧ 0 < g ∧ ∀ (N M : ℕ) [NeZero N] [NeZero M] (l : Torus N M → Label K), GoodLabel K b₀ n₀ l →
      GappedPath R k n C g (H₀ N M l) (H₁ N M l) fun x j t =>
        push (spot R x) (rule (fun z => l (toTorus x z)) j t)

/-! ### Smooth pieces of functions on the unit interval -/

section pieces
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth on the interval `[a, b]` with a derivative of norm at most `C`. -/
def deformPiece (f : ℝ → E) (a b C : ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b, ‖derivWithin f (Set.Icc a b) t‖ ≤ C

/-- Smooth with derivative at most `C` on each of `n` equal pieces of the unit interval. -/
def deformPieces (f : ℝ → E) (n : ℕ) (C : ℝ) : Prop :=
  ∀ i < n, deformPiece f ((i : ℝ) / n) (((i : ℝ) + 1) / n) C

theorem deformPiece_congr {f f' : ℝ → E} {a b C : ℝ} (h : deformPiece f a b C)
    (he : ∀ t ∈ Set.Icc a b, f' t = f t) : deformPiece f' a b C := by
  refine ⟨h.1.congr he, fun t ht => ?_⟩
  rw [derivWithin_congr he (he t ht)]
  exact h.2 t ht

/-- An affine change of time that maps an interval into a smooth piece. -/
theorem deformPiece_comp {f : ℝ → E} {a b C : ℝ} (h : deformPiece f a b C) {m c a' b' D : ℝ}
    (hab : a' < b') (hmaps : ∀ t ∈ Set.Icc a' b', m * t + c ∈ Set.Icc a b) (hD : |m| * C ≤ D) :
    deformPiece (fun t => f (m * t + c)) a' b' D := by
  have hL : ContDiff ℝ ∞ fun t : ℝ => m * t + c := by fun_prop
  refine ⟨h.1.comp hL.contDiffOn hmaps, fun t ht => ?_⟩
  have h1 : HasDerivWithinAt f (derivWithin f (Set.Icc a b) (m * t + c)) (Set.Icc a b) (m * t + c) :=
    ((h.1.differentiableOn (by simp)) _ (hmaps t ht)).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t : ℝ => m * t + c) m (Set.Icc a' b') t := by
    simpa using (((hasDerivAt_id t).const_mul m).add_const c).hasDerivWithinAt
  have h3 : derivWithin (fun t => f (m * t + c)) (Set.Icc a' b') t =
      m • derivWithin f (Set.Icc a b) (m * t + c) :=
    (h1.scomp t h2 hmaps).derivWithin (uniqueDiffOn_Icc hab t ht)
  rw [h3, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (h.2 _ (hmaps t ht)) (abs_nonneg m)).trans hD

/-- An affine weight times a constant. -/
theorem deformPiece_weight (A : E) {m c a b D : ℝ} (hab : a < b) (hD : |m| * ‖A‖ ≤ D) :
    deformPiece (fun t => (m * t + c) • A) a b D := by
  refine ⟨ContDiff.contDiffOn (by fun_prop), fun t ht => ?_⟩
  have h2 : HasDerivWithinAt (fun t : ℝ => m * t + c) m (Set.Icc a b) t := by
    simpa using (((hasDerivAt_id t).const_mul m).add_const c).hasDerivWithinAt
  rw [(h2.smul_const A).derivWithin (uniqueDiffOn_Icc hab t ht), norm_smul, Real.norm_eq_abs]
  exact hD

theorem deform_piece_lt {n : ℕ} (hn : 0 < n) (i : ℕ) : (i : ℝ) / n < ((i : ℝ) + 1) / n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact div_lt_div_of_pos_right (by linarith) this

/-- Cut each piece into `m` equal pieces. -/
theorem deformPieces_refine {f : ℝ → E} {n m : ℕ} {C : ℝ} (hn : 0 < n) (hm : 0 < m)
    (h : deformPieces f n C) : deformPieces f (n * m) C := by
  intro i hi
  have h1 : i / m < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hi)
  have h2 : ((i / m : ℕ) : ℝ) * m ≤ i := by exact_mod_cast Nat.div_mul_le_self i m
  have h3 : (i : ℝ) + 1 ≤ (((i / m : ℕ) : ℝ) + 1) * m := by
    have := Nat.lt_div_mul_add (a := i) hm
    have h4 : i + 1 ≤ (i / m + 1) * m := by rw [add_mul, one_mul]; omega
    exact_mod_cast h4
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h5 := deformPiece_comp (h _ h1) (m := 1) (c := 0) (D := C)
    (deform_piece_lt (Nat.mul_pos hn hm) i) (fun t ht => ?_) (by simp)
  · simpa using h5
  · push_cast at ht
    rw [Set.mem_Icc, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)] at ht
    rw [Set.mem_Icc, div_le_iff₀ hn', le_div_iff₀ hn']
    constructor
    · refine le_of_mul_le_mul_right ?_ hm'
      nlinarith [ht.1]
    · refine le_of_mul_le_mul_right ?_ hm'
      nlinarith [ht.2]

/-- Reversal of time. -/
theorem deformPieces_reverse {f : ℝ → E} {n : ℕ} {C : ℝ} (h : deformPieces f n C) :
    deformPieces (fun t => f (1 - t)) n C := by
  intro i hi
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((n - 1 - i : ℕ) : ℝ) = n - 1 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have h5 := deformPiece_comp (h (n - 1 - i) (by omega)) (m := -1) (c := 1) (D := C)
    (deform_piece_lt hn i) (fun t ht => ?_) (by simp)
  · refine deformPiece_congr h5 fun t _ => ?_
    congr 1; ring
  · rw [Set.mem_Icc, div_le_iff₀ hn', le_div_iff₀ hn'] at ht
    rw [Set.mem_Icc, div_le_iff₀ hn', le_div_iff₀ hn', h1]
    constructor <;> nlinarith [ht.1, ht.2]

/-- The first path: it runs in the first third, is switched off in the second third. -/
def deformFst (f : ℝ → E) (t : ℝ) : E := max 0 (min 1 (2 - 3 * t)) • f (min 1 (3 * t))

/-- The second path: it is switched on in the second third and runs in the last third. -/
def deformSnd (f : ℝ → E) (t : ℝ) : E := max 0 (min 1 (3 * t - 1)) • f (max 0 (3 * t - 2))

theorem deformFst_first (f : ℝ → E) {t : ℝ} (h : 3 * t ≤ 1) : deformFst f t = f (3 * t) := by
  rw [deformFst, min_eq_left (by linarith : (1 : ℝ) ≤ 2 - 3 * t), max_eq_right zero_le_one, one_smul,
    min_eq_right h]

theorem deformFst_middle (f : ℝ → E) {t : ℝ} (h : 1 ≤ 3 * t) (h' : 3 * t ≤ 2) :
    deformFst f t = (2 - 3 * t) • f 1 := by
  rw [deformFst, min_eq_right (by linarith : 2 - 3 * t ≤ (1 : ℝ)), max_eq_right (by linarith),
    min_eq_left h]

theorem deformFst_last (f : ℝ → E) {t : ℝ} (h : 2 ≤ 3 * t) : deformFst f t = 0 := by
  rw [deformFst, min_eq_right (by linarith : 2 - 3 * t ≤ (1 : ℝ)), max_eq_left (by linarith), zero_smul]

theorem deformSnd_first (f : ℝ → E) {t : ℝ} (h : 3 * t ≤ 1) : deformSnd f t = 0 := by
  rw [deformSnd, min_eq_right (by linarith : 3 * t - 1 ≤ (1 : ℝ)), max_eq_left (by linarith), zero_smul]

theorem deformSnd_middle (f : ℝ → E) {t : ℝ} (h : 1 ≤ 3 * t) (h' : 3 * t ≤ 2) :
    deformSnd f t = (3 * t - 1) • f 0 := by
  rw [deformSnd, min_eq_right (by linarith : 3 * t - 1 ≤ (1 : ℝ)), max_eq_right (by linarith),
    max_eq_left (by linarith)]

theorem deformSnd_last (f : ℝ → E) {t : ℝ} (h : 2 ≤ 3 * t) : deformSnd f t = f (3 * t - 2) := by
  rw [deformSnd, min_eq_left (by linarith : (1 : ℝ) ≤ 3 * t - 1), max_eq_right zero_le_one, one_smul,
    max_eq_right (by linarith)]

theorem deform_weight_le (a : ℝ) : ‖max 0 (min 1 a)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem deform_time_fst {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : min 1 (3 * t) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩

theorem deform_time_snd {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    max 0 (3 * t - 2) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩

theorem deformFst_norm {f : ℝ → E} {C : ℝ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ C) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖deformFst f t‖ ≤ C := by
  rw [deformFst, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (deform_weight_le _)).trans (h _ (deform_time_fst ht))

theorem deformSnd_norm {f : ℝ → E} {C : ℝ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ C) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖deformSnd f t‖ ≤ C := by
  rw [deformSnd, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (deform_weight_le _)).trans (h _ (deform_time_snd ht))

theorem deformFst_continuousOn {f : ℝ → E} (h : ContinuousOn f (Set.Icc 0 1)) :
    ContinuousOn (deformFst f) (Set.Icc 0 1) :=
  ContinuousOn.smul (Continuous.continuousOn (by fun_prop))
    (h.comp (Continuous.continuousOn (by fun_prop)) fun _ ht => deform_time_fst ht)

theorem deformSnd_continuousOn {f : ℝ → E} (h : ContinuousOn f (Set.Icc 0 1)) :
    ContinuousOn (deformSnd f) (Set.Icc 0 1) :=
  ContinuousOn.smul (Continuous.continuousOn (by fun_prop))
    (h.comp (Continuous.continuousOn (by fun_prop)) fun _ ht => deform_time_snd ht)

/-- Bounds for the times in a piece, multiplied out. -/
theorem deform_mem_piece {L i : ℕ} (hL : 0 < L) {t : ℝ}
    (ht : t ∈ Set.Icc ((i : ℝ) / (3 * L : ℕ)) (((i : ℝ) + 1) / (3 * L : ℕ))) :
    (i : ℝ) ≤ 3 * t * L ∧ 3 * t * L ≤ i + 1 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  push_cast at ht
  rw [Set.mem_Icc, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)] at ht
  constructor <;> nlinarith [ht.1, ht.2]

theorem deformFst_pieces {f : ℝ → E} {L : ℕ} {C : ℝ} (hL : 0 < L) (h : deformPieces f L C)
    (h1 : ‖f 1‖ ≤ C) : deformPieces (deformFst f) (3 * L) (3 * C) := by
  intro i hi
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlt := deform_piece_lt (by omega : 0 < 3 * L) i
  have hC : 0 ≤ C := (norm_nonneg _).trans h1
  rcases lt_or_ge i L with h2 | h2
  · have h3 : (i : ℝ) + 1 ≤ L := by exact_mod_cast h2
    refine deformPiece_congr (deformPiece_comp (h i h2) (m := 3) (c := 0) hlt (fun t ht => ?_)
      (by norm_num)) fun t ht => ?_
    · obtain ⟨h4, h5⟩ := deform_mem_piece hL ht
      rw [Set.mem_Icc, div_le_iff₀ hL', le_div_iff₀ hL', add_zero]
      exact ⟨h4, h5⟩
    · obtain ⟨-, h5⟩ := deform_mem_piece hL ht
      rw [deformFst_first f (le_of_mul_le_mul_right (by linarith) hL'), add_zero]
  rcases lt_or_ge i (2 * L) with h2' | h2'
  · have h3 : (i : ℝ) + 1 ≤ 2 * L := by exact_mod_cast h2'
    have h3' : (L : ℝ) ≤ i := by exact_mod_cast h2
    refine deformPiece_congr (deformPiece_weight (f 1) (m := -3) (c := 2) hlt ?_) fun t ht => ?_
    · rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    · obtain ⟨h4, h5⟩ := deform_mem_piece hL ht
      rw [deformFst_middle f (le_of_mul_le_mul_right (by linarith) hL')
        (le_of_mul_le_mul_right (by linarith) hL')]
      congr 1; ring
  · have h3' : 2 * (L : ℝ) ≤ i := by exact_mod_cast h2'
    refine deformPiece_congr (deformPiece_weight (0 : E) (m := 0) (c := 0) hlt (by simpa using hC))
      fun t ht => ?_
    obtain ⟨h4, -⟩ := deform_mem_piece hL ht
    rw [deformFst_last f (le_of_mul_le_mul_right (by linarith) hL'), smul_zero]

theorem deformSnd_pieces {f : ℝ → E} {L : ℕ} {C : ℝ} (hL : 0 < L) (h : deformPieces f L C)
    (h1 : ‖f 0‖ ≤ C) : deformPieces (deformSnd f) (3 * L) (3 * C) := by
  intro i hi
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlt := deform_piece_lt (by omega : 0 < 3 * L) i
  have hC : 0 ≤ C := (norm_nonneg _).trans h1
  rcases lt_or_ge i L with h2 | h2
  · have h3 : (i : ℝ) + 1 ≤ L := by exact_mod_cast h2
    refine deformPiece_congr (deformPiece_weight (0 : E) (m := 0) (c := 0) hlt (by simpa using hC))
      fun t ht => ?_
    obtain ⟨-, h5⟩ := deform_mem_piece hL ht
    rw [deformSnd_first f (le_of_mul_le_mul_right (by linarith) hL'), smul_zero]
  rcases lt_or_ge i (2 * L) with h2' | h2'
  · have h3 : (i : ℝ) + 1 ≤ 2 * L := by exact_mod_cast h2'
    have h3' : (L : ℝ) ≤ i := by exact_mod_cast h2
    refine deformPiece_congr (deformPiece_weight (f 0) (m := 3) (c := -1) hlt ?_) fun t ht => ?_
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    · obtain ⟨h4, h5⟩ := deform_mem_piece hL ht
      rw [deformSnd_middle f (le_of_mul_le_mul_right (by linarith) hL')
        (le_of_mul_le_mul_right (by linarith) hL')]
      congr 1
  · have h3' : 2 * (L : ℝ) ≤ i := by exact_mod_cast h2'
    have h6 : ((i - 2 * L : ℕ) : ℝ) = i - 2 * L := by
      rw [Nat.cast_sub h2']; push_cast; ring
    refine deformPiece_congr (deformPiece_comp (h (i - 2 * L) (by omega)) (m := 3) (c := -2) hlt
      (fun t ht => ?_) (by norm_num)) fun t ht => ?_
    · obtain ⟨h4, h5⟩ := deform_mem_piece hL ht
      rw [Set.mem_Icc, div_le_iff₀ hL', le_div_iff₀ hL', h6]
      constructor <;> linarith
    · obtain ⟨h4, -⟩ := deform_mem_piece hL ht
      rw [deformSnd_last f (le_of_mul_le_mul_right (by linarith) hL')]
      congr 1
end pieces

/-! ### The map `push` and norms -/

section push
variable {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- `push` does not increase the norm. -/
theorem deform_push_norm_le {f : X → W} (hf : Function.Injective f) (A : Op X) :
    ‖push f A‖ ≤ ‖A‖ := by
  let φ : Op X →⋆ₐ[ℂ] Op W :=
    { toFun := push f
      map_one' := push_one hf
      map_mul' := push_mul hf
      map_zero' := push_zero f
      map_add' := push_add f
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, push_smul, push_one hf, Algebra.algebraMap_eq_smul_one]
      map_star' := push_conjTranspose f }
  exact NonUnitalStarAlgHom.norm_apply_le φ A

omit [DecidableEq X] in
theorem deform_push_smul (f : X → W) (a : ℝ) (A : Op X) : push f (a • A) = a • push f A := by
  ext s t
  simp only [push, Matrix.smul_apply]
  split_ifs <;> simp

omit [Fintype X] [DecidableEq X] in
theorem deform_smul_isHermitian {A : Op X} (hA : A.IsHermitian) (a : ℝ) : (a • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, star_trivial]

/-- `push` as a continuous real linear map. -/
noncomputable def deformPush {f : X → W} (hf : Function.Injective f) : Op X →L[ℝ] Op W :=
  LinearMap.mkContinuous
    { toFun := push f
      map_add' := push_add f
      map_smul' := deform_push_smul f } 1 fun A => by
        rw [one_mul]; exact deform_push_norm_le hf A

theorem deformPush_apply {f : X → W} (hf : Function.Injective f) (A : Op X) :
    deformPush hf A = push f A := rfl
end push

/-- The inclusion of boxes with all registers. -/
def deformIncl {R R' : ℕ} (h : R ≤ R') (p : Box R × Fin 4) : Box R' × Fin 4 :=
  (⟨p.1, by have := p.1.2; rw [mem_box] at this ⊢; omega⟩, p.2)

theorem deformIncl_injective {R R' : ℕ} (h : R ≤ R') : Function.Injective (deformIncl h) := by
  rintro ⟨⟨z, hz⟩, i⟩ ⟨⟨z', hz'⟩, i'⟩ he
  simp only [deformIncl, Prod.mk.injEq, Subtype.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rfl

/-- The part of a label pattern in a smaller box. -/
def deformRestrict {α : Type*} {R R' : ℕ} (h : R ≤ R') (q : Box R' → α) : Box R → α := fun z =>
  q ⟨z, by have := z.2; rw [mem_box] at this ⊢; omega⟩

theorem deform_spot_injective {R N M : ℕ} (hN : 2 * R + 1 ≤ N) (hM : 2 * R + 1 ≤ M)
    (x : Torus N M) : Function.Injective (spot R x) := place_injective R hN hM x

/-- A term on a small box, seen as a term on a larger box. -/
theorem deform_push_incl {R R' N M : ℕ} [NeZero N] [NeZero M] (h : R ≤ R')
    (hN : 2 * R' + 1 ≤ N) (hM : 2 * R' + 1 ≤ M) (x : Torus N M) (A : Op (Box R × Fin 4)) :
    push (spot R' x) (push (deformIncl h) A) = push (spot R x) A := by
  classical
  exact push_push (deformIncl_injective h) (deform_spot_injective hN hM x) A

theorem deform_goodLabel_mono {K b₀ n₀ n₁ N M : ℕ} {l : Torus N M → Label K} (h : GoodLabel K b₀ n₁ l)
    (hn : n₀ ≤ n₁) : GoodLabel K b₀ n₀ l :=
  ⟨hn.trans h.large_fst, hn.trans h.large_snd, h.even_area, h.coloring, h.blocks, h.legal⟩

/-! ### Operations on one path -/

section path
variable {N M : ℕ} [NeZero N] [NeZero M]

theorem deform_path_pieces {R k n : ℕ} {C g : ℝ} {H₀ H₁ : Op (Sites4 N M)}
    {p : Torus N M → Fin k → ℝ → Op (Sites4 N M)} (h : GappedPath R k n C g H₀ H₁ p)
    (x : Torus N M) (j : Fin k) : deformPieces (p x j) n C :=
  fun i hi => ⟨h.smooth x j i hi, h.deriv_bound x j i hi⟩

/-- The path in a larger box. -/
theorem deform_path_mono {R R' k n : ℕ} {C g : ℝ} {H₀ H₁ : Op (Sites4 N M)}
    {p : Torus N M → Fin k → ℝ → Op (Sites4 N M)} (h : GappedPath R k n C g H₀ H₁ p)
    (hR : R ≤ R') (hN : 2 * R' + 1 ≤ N) (hM : 2 * R' + 1 ≤ M) :
    GappedPath R' k n C g H₀ H₁ p :=
  { h with
    local_term := fun x j t ht => by
      obtain ⟨A, hA⟩ := h.local_term x j t ht
      exact ⟨push (deformIncl hR) A, by rw [hA, deform_push_incl hR hN hM]⟩ }

/-- The reversed path. -/
theorem deform_path_reverse {R k n : ℕ} {C g : ℝ} {H₀ H₁ : Op (Sites4 N M)}
    {p : Torus N M → Fin k → ℝ → Op (Sites4 N M)} (h : GappedPath R k n C g H₀ H₁ p) :
    GappedPath R k n C g H₁ H₀ fun x j t => p x j (1 - t) := by
  have hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact
    { local_term := fun x j t ht => h.local_term x j _ (hm t ht)
      selfAdjoint := fun x j t ht => h.selfAdjoint x j _ (hm t ht)
      bound := fun x j t ht => h.bound x j _ (hm t ht)
      continuous := fun x j => (h.continuous x j).comp (Continuous.continuousOn (by fun_prop)) hm
      smooth := fun x j i hi => (deformPieces_reverse (deform_path_pieces h x j) i hi).1
      deriv_bound := fun x j i hi => (deformPieces_reverse (deform_path_pieces h x j) i hi).2
      start_eq := by simpa using h.end_eq
      end_eq := by simpa using h.start_eq
      dim_kernel := fun t ht => h.dim_kernel _ (hm t ht)
      gap := fun t ht => h.gap _ (hm t ht) }

/-- The terms of two paths side by side. -/
noncomputable def deformJoin {k k' : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin k → ℝ → E) (p' : Fin k' → ℝ → E) (j : Fin (k + k')) : ℝ → E :=
  Fin.addCases (motive := fun _ => ℝ → E) (fun j => deformFst (p j)) (fun j => deformSnd (p' j)) j

theorem deformJoin_all {k k' : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Fin k → ℝ → E} {p' : Fin k' → ℝ → E} {Q : (ℝ → E) → Prop} (h : ∀ j, Q (deformFst (p j)))
    (h' : ∀ j, Q (deformSnd (p' j))) (j : Fin (k + k')) : Q (deformJoin p p' j) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [deformJoin, Fin.addCases_left]; exact h j
  · rw [deformJoin, Fin.addCases_right]; exact h' j

theorem deformJoin_sum {k k' : ℕ} (p : Torus N M → Fin k → ℝ → Op (Sites4 N M))
    (p' : Torus N M → Fin k' → ℝ → Op (Sites4 N M)) (t : ℝ) :
    ∑ x, ∑ j, deformJoin (p x) (p' x) j t =
      deformFst (fun s => ∑ x, ∑ j, p x j s) t + deformSnd (fun s => ∑ x, ∑ j, p' x j s) t := by
  simp only [Fin.sum_univ_add, Finset.sum_add_distrib, deformJoin, Fin.addCases_left,
    Fin.addCases_right, deformFst, deformSnd, Finset.smul_sum]

/-- Two paths, one after the other, with an interpolation between the two decompositions of the
Hamiltonian in the middle. -/
theorem deform_path_join {R k k' n n' : ℕ} {C C' g g' : ℝ} {H₀ H₁ H₂ : Op (Sites4 N M)}
    {p : Torus N M → Fin k → ℝ → Op (Sites4 N M)} {p' : Torus N M → Fin k' → ℝ → Op (Sites4 N M)}
    (hn : 0 < n) (hn' : 0 < n') (h : GappedPath R k n C g H₀ H₁ p)
    (h' : GappedPath R k' n' C' g' H₁ H₂ p') :
    GappedPath R (k + k') (3 * (n * n')) (3 * (|C| + |C'|)) (min g g') H₀ H₂
      fun x => deformJoin (p x) (p' x) := by
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hC : C ≤ |C| + |C'| := (le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hC' : C' ≤ |C| + |C'| := (le_abs_self C').trans (le_add_of_nonneg_left (abs_nonneg _))
  have h0 : 0 ≤ |C| + |C'| := by positivity
  have hpieces : ∀ x j, deformPieces (deformJoin (p x) (p' x) j) (3 * (n * n')) (3 * (|C| + |C'|)) := by
    intro x
    refine deformJoin_all (Q := fun f => deformPieces f (3 * (n * n')) (3 * (|C| + |C'|)))
      (fun j i hi => ?_) fun j i hi => ?_
    · have h1 := deformFst_pieces (Nat.mul_pos hn hn')
        (deformPieces_refine hn hn' (deform_path_pieces h x j)) (h.bound x j 1 hone) i hi
      exact ⟨h1.1, fun t ht => (h1.2 t ht).trans (by linarith)⟩
    · have h1 := deformSnd_pieces (Nat.mul_pos hn hn')
        (mul_comm n' n ▸ deformPieces_refine hn' hn (deform_path_pieces h' x j))
        (h'.bound x j 0 hzero) i hi
      exact ⟨h1.1, fun t ht => (h1.2 t ht).trans (by linarith)⟩
  -- at each time the sum is a Hamiltonian of one of the two paths
  have hsum : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      ∑ x, ∑ j, deformJoin (p x) (p' x) j t = ∑ x, ∑ j, p x j s ∨
      ∑ x, ∑ j, deformJoin (p x) (p' x) j t = ∑ x, ∑ j, p' x j s := by
    intro t ht
    rw [deformJoin_sum]
    rcases le_total (3 * t) 1 with h1 | h1
    · refine ⟨3 * t, ⟨by linarith [ht.1], h1⟩, Or.inl ?_⟩
      rw [deformFst_first _ h1, deformSnd_first _ h1, add_zero]
    rcases le_total (3 * t) 2 with h2 | h2
    · refine ⟨1, hone, Or.inl ?_⟩
      rw [deformFst_middle _ h1 h2, deformSnd_middle _ h1 h2, h.end_eq, h'.start_eq, ← add_smul]
      convert one_smul ℝ H₁ using 2
      ring
    · refine ⟨3 * t - 2, ⟨by linarith, by linarith [ht.2]⟩, Or.inr ?_⟩
      rw [deformFst_last _ h2, deformSnd_last _ h2, zero_add]
  exact
    { local_term := fun x j t ht => by
        refine deformJoin_all (Q := fun f => ∃ A, f t = push (spot R x) A) (fun j => ?_) (fun j => ?_) j
        · obtain ⟨A, hA⟩ := h.local_term x j _ (deform_time_fst ht)
          exact ⟨_, by rw [deformFst, hA, ← deform_push_smul]⟩
        · obtain ⟨A, hA⟩ := h'.local_term x j _ (deform_time_snd ht)
          exact ⟨_, by rw [deformSnd, hA, ← deform_push_smul]⟩
      selfAdjoint := fun x j t ht =>
        deformJoin_all (Q := fun f => Matrix.IsHermitian (f t))
          (fun j => deform_smul_isHermitian (h.selfAdjoint x j _ (deform_time_fst ht)) _)
          (fun j => deform_smul_isHermitian (h'.selfAdjoint x j _ (deform_time_snd ht)) _) j
      bound := fun x j t ht =>
        deformJoin_all (Q := fun f => ‖f t‖ ≤ 3 * (|C| + |C'|))
          (fun j => (deformFst_norm (h.bound x j) ht).trans (by linarith))
          (fun j => (deformSnd_norm (h'.bound x j) ht).trans (by linarith)) j
      continuous := fun x j =>
        deformJoin_all (Q := fun f => ContinuousOn f (Set.Icc 0 1))
          (fun j => deformFst_continuousOn (h.continuous x j))
          (fun j => deformSnd_continuousOn (h'.continuous x j)) j
      smooth := fun x j i hi => (hpieces x j i hi).1
      deriv_bound := fun x j i hi => (hpieces x j i hi).2
      start_eq := by
        rw [deformJoin_sum, deformFst_first _ (by norm_num), deformSnd_first _ (by norm_num), add_zero,
          mul_zero]
        exact h.start_eq
      end_eq := by
        rw [deformJoin_sum, deformFst_last _ (by norm_num), deformSnd_last _ (by norm_num), zero_add,
          show (3 * 1 - 2 : ℝ) = 1 by norm_num]
        exact h'.end_eq
      dim_kernel := fun t ht => by
        obtain ⟨s, hs, he | he⟩ := hsum t ht
        · rw [he]; exact h.dim_kernel s hs
        · rw [he]; exact h'.dim_kernel s hs
      gap := fun t ht r hr => by
        obtain ⟨s, hs, he | he⟩ := hsum t ht
        · rw [he] at hr
          exact (h.gap s hs r hr).imp_right (min_le_left _ _).trans
        · rw [he] at hr
          exact (h'.gap s hs r hr).imp_right (min_le_right _ _).trans }
end path

/-- Paths can be joined: run the first one, interpolate between the two decompositions of the
Hamiltonian in the middle, run the second one. -/
theorem Connected.trans {K b₀ : ℕ} {H₀ H₁ H₂ : Family K} (h : Connected b₀ H₀ H₁)
    (h' : Connected b₀ H₁ H₂) : Connected b₀ H₀ H₂ := by
  obtain ⟨R, k, n, C, g, n₀, rule, hn, hg, h⟩ := h
  obtain ⟨R', k', n', C', g', n₀', rule', hn', hg', h'⟩ := h'
  have hR : R ≤ max R R' := le_max_left _ _
  have hR' : R' ≤ max R R' := le_max_right _ _
  refine ⟨max R R', k + k', 3 * (n * n'), 3 * (|C| + |C'|), min g g',
    max (max n₀ n₀') (2 * max R R' + 1), fun q j t =>
      deformJoin (fun j s => push (deformIncl hR) (rule (deformRestrict hR q) j s))
        (fun j s => push (deformIncl hR') (rule' (deformRestrict hR' q) j s)) j t,
    by positivity, lt_min hg hg', fun N M _ _ l hl => ?_⟩
  have hN : 2 * max R R' + 1 ≤ N := (le_max_right _ _).trans hl.large_fst
  have hM : 2 * max R R' + 1 ≤ M := (le_max_right _ _).trans hl.large_snd
  have h1 := deform_path_mono (h N M l (deform_goodLabel_mono hl
    ((le_max_left _ _).trans (le_max_left _ _)))) hR hN hM
  have h2 := deform_path_mono (h' N M l (deform_goodLabel_mono hl
    ((le_max_right _ _).trans (le_max_left _ _)))) hR' hN hM
  convert deform_path_join hn hn' h1 h2 using 1
  funext x j t
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [deformJoin, Fin.addCases_left, deformFst]
    rw [deform_push_smul, deform_push_incl hR hN hM]
    rfl
  · simp only [deformJoin, Fin.addCases_right, deformSnd]
    rw [deform_push_smul, deform_push_incl hR' hN hM]
    rfl

theorem Connected.symm {K b₀ : ℕ} {H₀ H₁ : Family K} (h : Connected b₀ H₀ H₁) :
    Connected b₀ H₁ H₀ := by
  obtain ⟨R, k, n, C, g, n₀, rule, hn, hg, h⟩ := h
  exact ⟨R, k, n, C, g, n₀, fun q j t => rule q j (1 - t), hn, hg, fun N M _ _ l hl =>
    deform_path_reverse (h N M l hl)⟩

/-- A family of sums of local terms: the term at `x` is given by the labels near `x`. -/
def LocalSum {K : ℕ} (b₀ : ℕ) (H : Family K) : Prop :=
  ∃ (R n₀ : ℕ) (rule : (Box R → Label K) → Op (Box R × Fin 4)), (∀ q, (rule q).IsHermitian) ∧
    ∀ (N M : ℕ) [NeZero N] [NeZero M] (l : Torus N M → Label K), GoodLabel K b₀ n₀ l →
      H N M l = ∑ x, push (spot R x) (rule fun z => l (toTorus x z))

/-- `H ≥ g (1 - P)` and `H P = 0` for a projection `P` of rank four. -/
def FourGap {W : Type*} [Fintype W] [DecidableEq W] (g : ℝ) (H P : Op W) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ Module.finrank ℂ (LinearMap.range P.mulVecLin) = 4 ∧ H * P = 0 ∧
    (H - (g : ℂ) • (1 - P)).PosSemidef

/-- `FourGap` gives the dimension of the zero space and the gap. -/
theorem deform_fourGap_dim {W : Type*} [Fintype W] [DecidableEq W] {g : ℝ} {H P : Op W} (hg : 0 < g)
    (hH : H.IsHermitian) (h : FourGap g H P) :
    Module.finrank ℂ (zeroSpace H) = 4 ∧ ∀ r ∈ spectrum ℝ H, r = 0 ∨ g ≤ r := by
  obtain ⟨hP, hP2, hdim, hHP, hb⟩ := h
  obtain ⟨h1, h2⟩ := gap_of_bound hg hH hP hP2 hHP hb
  refine ⟨?_, h2⟩
  have he : zeroSpace H = LinearMap.range P.mulVecLin := by
    ext v
    rw [zeroSpace, LinearMap.mem_ker, Matrix.mulVecLin_apply, h1, LinearMap.mem_range]
    refine ⟨fun hv => ⟨v, hv⟩, ?_⟩
    rintro ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP2]
  rw [he, hdim]

/-- The bound survives convex combinations. -/
theorem deform_fourGap_convex {W : Type*} [Fintype W] [DecidableEq W] {g : ℝ} {H₀ H₁ P : Op W}
    (h₀ : FourGap g H₀ P) (h₁ : FourGap g H₁ P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    FourGap g ((1 - t) • H₀ + t • H₁) P := by
  obtain ⟨hP, hP2, hdim, h2, h3⟩ := h₀
  obtain ⟨-, -, -, h2', h3'⟩ := h₁
  refine ⟨hP, hP2, hdim, ?_, ?_⟩
  · rw [add_mul, smul_mul_assoc, smul_mul_assoc, h2, h2', smul_zero, smul_zero, add_zero]
  · have he : (1 - t) • H₀ + t • H₁ - (g : ℂ) • (1 - P) =
        (1 - t) • (H₀ - (g : ℂ) • (1 - P)) + t • (H₁ - (g : ℂ) • (1 - P)) := by
      generalize (g : ℂ) • (1 - P) = B
      rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
    rw [he]
    exact (h3.smul (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)).add (h3'.smul ht.1)

/-- A family that is smooth in time and given by one local rule is a gapped path, if it has a
uniform gap above a four-dimensional kernel at each time. -/
theorem connected_of_smooth {K b₀ : ℕ} {F : ℝ → Family K} {R n₀ : ℕ}
    {rule : (Box R → Label K) → ℝ → Op (Box R × Fin 4)}
    (hh : ∀ q t, (rule q t).IsHermitian) (hs : ∀ q, ContDiff ℝ ∞ (rule q)) {g : ℝ} (hg : 0 < g)
    (hF : ∀ (N M : ℕ) [NeZero N] [NeZero M] (l : Torus N M → Label K), GoodLabel K b₀ n₀ l →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        F t N M l = ∑ x, push (spot R x) (rule (fun z => l (toTorus x z)) t) ∧
        ∃ P, FourGap g (F t N M l) P) : Connected b₀ (F 0) (F 1) := by
  classical
  -- there are finitely many label patterns, so one constant bounds all terms
  have hC : ∃ C : ℝ, ∀ q, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖rule q t‖ ≤ C ∧ ‖deriv (rule q) t‖ ≤ C := by
    have h1 : ∀ q, ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖rule q t‖ ≤ C ∧ ‖deriv (rule q) t‖ ≤ C := by
      intro q
      obtain ⟨C₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ) 1) (hs q).continuous.continuousOn
      obtain ⟨C₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ) 1) ((hs q).continuous_deriv (by simp)).continuousOn
      exact ⟨max C₁ C₂, fun t ht =>
        ⟨(h₁ t ht).trans (le_max_left _ _), (h₂ t ht).trans (le_max_right _ _)⟩⟩
    choose C hC using h1
    obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
    exact ⟨D, fun q t ht => ⟨(hC q t ht).1.trans (hD ⟨q, rfl⟩), (hC q t ht).2.trans (hD ⟨q, rfl⟩)⟩⟩
  obtain ⟨C, hC⟩ := hC
  refine ⟨R, 1, 1, C, g, max n₀ (2 * R + 1), fun q _ => rule q, one_pos, hg, fun N M _ _ l hl => ?_⟩
  have hN : 2 * R + 1 ≤ N := (le_max_right _ _).trans hl.large_fst
  have hM : 2 * R + 1 ≤ M := (le_max_right _ _).trans hl.large_snd
  have hinj := deform_spot_injective hN hM
  have hF' := hF N M l (deform_goodLabel_mono hl (le_max_left _ _))
  have hsum : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ x, ∑ _j : Fin 1,
      push (spot R x) (rule (fun z => l (toTorus x z)) t) = F t N M l := fun t ht => by
    simp only [Fin.sum_univ_one]
    exact (hF' t ht).1.symm
  have hherm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (F t N M l).IsHermitian := fun t ht => by
    rw [(hF' t ht).1, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun x _ => (push_isHermitian (spot R x) (hh _ t)).eq
  have hsmooth : ∀ x, ContDiff ℝ ∞ fun t => push (spot R x) (rule (fun z => l (toTorus x z)) t) :=
    fun x => (deformPush (hinj x)).contDiff.comp (hs _)
  have hderiv : ∀ x t, HasDerivAt (fun t => push (spot R x) (rule (fun z => l (toTorus x z)) t))
      (push (spot R x) (deriv (rule fun z => l (toTorus x z)) t)) t := fun x t =>
    (deformPush (hinj x)).hasFDerivAt.comp_hasDerivAt t
      (((hs _).differentiable (by simp)) t).hasDerivAt
  have hpiece : Set.Icc (((0 : ℕ) : ℝ) / (1 : ℕ)) ((((0 : ℕ) : ℝ) + 1) / (1 : ℕ)) =
      Set.Icc (0 : ℝ) 1 := by norm_num
  exact
    { local_term := fun x _ t _ => ⟨_, rfl⟩
      selfAdjoint := fun x _ t _ => push_isHermitian _ (hh _ t)
      bound := fun x _ t ht => (deform_push_norm_le (hinj x) _).trans (hC _ t ht).1
      continuous := fun x _ => (hsmooth x).continuous.continuousOn
      smooth := fun x _ i _ => (hsmooth x).contDiffOn
      deriv_bound := fun x _ i hi t ht => by
        obtain rfl : i = 0 := by omega
        rw [hpiece] at ht ⊢
        rw [(hderiv x t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        exact (deform_push_norm_le (hinj x) _).trans (hC _ t ht).2
      start_eq := hsum 0 ⟨le_rfl, zero_le_one⟩
      end_eq := hsum 1 ⟨zero_le_one, le_rfl⟩
      dim_kernel := fun t ht => by
        obtain ⟨P, hP⟩ := (hF' t ht).2
        rw [hsum t ht]
        exact (deform_fourGap_dim hg (hherm t ht) hP).1
      gap := fun t ht => by
        obtain ⟨P, hP⟩ := (hF' t ht).2
        rw [hsum t ht]
        exact (deform_fourGap_dim hg (hherm t ht) hP).2 }

/-- Two local families with the same four-dimensional kernel and a common gap are connected by
the straight path. -/
theorem connected_of_common_kernel {K b₀ : ℕ} {H₀ H₁ : Family K} (h₀ : LocalSum b₀ H₀)
    (h₁ : LocalSum b₀ H₁) {g : ℝ} (hg : 0 < g) {n₀ : ℕ}
    (hP : ∀ (N M : ℕ) [NeZero N] [NeZero M] (l : Torus N M → Label K), GoodLabel K b₀ n₀ l →
      ∃ P, FourGap g (H₀ N M l) P ∧ FourGap g (H₁ N M l) P) : Connected b₀ H₀ H₁ := by
  classical
  obtain ⟨R, m, rule, hh, h⟩ := h₀
  obtain ⟨R', m', rule', hh', h'⟩ := h₁
  have hR : R ≤ max R R' := le_max_left _ _
  have hR' : R' ≤ max R R' := le_max_right _ _
  have key := connected_of_smooth (K := K) (b₀ := b₀) (R := max R R')
    (n₀ := max (max n₀ (2 * max R R' + 1)) (max m m')) (g := g)
    (F := fun t N M _ _ l => (1 - t) • H₀ N M l + t • H₁ N M l)
    (rule := fun q t => (1 - t) • push (deformIncl hR) (rule (deformRestrict hR q)) +
      t • push (deformIncl hR') (rule' (deformRestrict hR' q)))
    (fun q t => (deform_smul_isHermitian (push_isHermitian _ (hh _)) _).add
      (deform_smul_isHermitian (push_isHermitian _ (hh' _)) _))
    (fun q => by fun_prop) hg fun N M _ _ l hl t ht => by
      have hbig := (le_max_left _ _).trans hl.large_fst
      have hbig' := (le_max_left _ _).trans hl.large_snd
      have hN : 2 * max R R' + 1 ≤ N := (le_max_right _ _).trans hbig
      have hM : 2 * max R R' + 1 ≤ M := (le_max_right _ _).trans hbig'
      constructor
      · rw [h N M l (deform_goodLabel_mono hl ((le_max_left _ _).trans (le_max_right _ _))),
          h' N M l (deform_goodLabel_mono hl ((le_max_right _ _).trans (le_max_right _ _))),
          Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [push_add, deform_push_smul, deform_push_smul, deform_push_incl hR hN hM,
          deform_push_incl hR' hN hM]
        rfl
      · obtain ⟨P, hP₀, hP₁⟩ := hP N M l
          (deform_goodLabel_mono hl ((le_max_left _ _).trans (le_max_left _ _)))
        exact ⟨P, deform_fourGap_convex hP₀ hP₁ ht⟩
  convert key using 1
  · funext N M _ _ l
    simp
  · funext N M _ _ l
    simp

/-! ### Labels -/

/-- The image of a site in a smaller torus whose periods divide the given ones. -/
def deformCast {P N M : ℕ} (hN : P ∣ N) (hM : P ∣ M) (x : Torus N M) : Torus P P :=
  (ZMod.castHom hN (ZMod P) x.1, ZMod.castHom hM (ZMod P) x.2)

theorem deformCast_toTorus {P N M : ℕ} (hN : P ∣ N) (hM : P ∣ M) (x : Torus N M) (z : Plane) :
    deformCast hN hM (toTorus x z) = toTorus (deformCast hN hM x) z := by
  simp only [deformCast, toTorus, map_add, map_intCast]

theorem deform_castHom_castHom {P Q N : ℕ} (hQ : P ∣ Q) (hN : Q ∣ N) (hP : P ∣ N) (a : ZMod N) :
    ZMod.castHom hQ (ZMod P) (ZMod.castHom hN (ZMod Q) a) = ZMod.castHom hP (ZMod P) a :=
  RingHom.congr_fun (Subsingleton.elim
    ((ZMod.castHom hQ (ZMod P)).comp (ZMod.castHom hN (ZMod Q))) (ZMod.castHom hP (ZMod P))) a

/-- A proper coloring of a torus that is not too small lifts to a proper coloring of its covers. -/
theorem deform_proper_lift {P N M K r : ℕ} (hP : 2 * r < P) (hN : P ∣ N) (hM : P ∣ M)
    {c : Torus P P → Fin K} (hc : Proper r c) : Proper r fun x : Torus N M => c (deformCast hN hM x) := by
  rw [proper_iff] at hc ⊢
  rintro x y ⟨hxy, z, hz, z', hz', he⟩
  refine hc _ _ ⟨fun h => hxy ?_, z, hz, z', hz', ?_⟩
  · have h1 := toTorus_sub he
    rw [h1, deformCast_toTorus] at h
    have h2 : toTorus (deformCast hN hM x) 0 = toTorus (deformCast hN hM x) (z - z') := by
      rw [← h]; simp [toTorus]
    rw [mem_box] at hz hz'
    have h3 : 0 = z - z' := by
      refine toTorus_inj_of_lt h2 ?_ ?_ <;> rw [abs_lt] <;> constructor <;>
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] <;> omega
    rw [h1, ← h3]; simp [toTorus]
  · rw [← deformCast_toTorus, ← deformCast_toTorus, he]

/-- The periodic labels: a pulled back coloring, blocks at the multiples of `b₀`, and the
horizontal edges that start at even sites. -/
def deformLabel {K b₀ P Q : ℕ} (hP : P ∣ Q) (hb : b₀ ∣ Q) (h2 : 2 ∣ Q) (c : Torus P P → Fin K)
    (y : Torus Q Q) : Label K :=
  (c (deformCast hP hP y), if ZMod.castHom hb (ZMod b₀) y.1 = 0 then 1 else 0,
    if ZMod.castHom h2 (ZMod 2) y.1 = 0 then 1 else 0, 0)

theorem deform_alternate (a : ZMod 2) :
    (if a = 0 then 1 else 0) + (if a - 1 = 0 then 1 else 0) + 0 + 0 = (1 : Fin 2) := by
  revert a; decide

theorem deformLabel_good {K b₀ P Q n₀ N M : ℕ} [NeZero N] [NeZero M] (hP : P ∣ Q)
    (hb : b₀ ∣ Q) (h2 : 2 ∣ Q) {c : Torus P P → Fin K} (hc : Proper 80 c) (hP' : 160 < P)
    (hN : Q ∣ N) (hM : Q ∣ M) (hn : n₀ ≤ N) (hm : n₀ ≤ M) (he : Even (N * M)) :
    GoodLabel K b₀ n₀ fun x : Torus N M => deformLabel hP hb h2 c (deformCast hN hM x) := by
  refine ⟨hn, hm, he, ?_, fun x => ?_, fun x => ?_⟩
  · have h1 := deform_proper_lift (r := 80) (by omega) (hP.trans hN) (hP.trans hM) hc
    convert h1 using 3 with x
    simp only [deformLabel, deformCast, deform_castHom_castHom hP hN (hP.trans hN),
      deform_castHom_castHom hP hM (hP.trans hM)]
  · have h1 : ZMod.castHom hb (ZMod b₀) (deformCast hN hM x).1 = 0 ↔ b₀ ∣ x.1.val := by
      rw [deformCast, deform_castHom_castHom hb hN (hb.trans hN), ZMod.castHom_apply,
        ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff]
    simp only [deformLabel, h1]
    have h3 : x.1.val < N := ZMod.val_lt x.1
    constructor
    · intro h
      have h4 : b₀ ∣ x.1.val := by
        by_contra h5
        rw [ite_eq_right h5] at h
        exact absurd h (by decide)
      exact ⟨x.1.val / b₀, Nat.div_lt_div_of_lt_of_dvd (hb.trans hN) h3, (Nat.div_mul_cancel h4).symm⟩
    · rintro ⟨i, -, hi⟩
      rw [ite_eq_left (hi ▸ Dvd.intro_left i rfl)]
  · have h1 : ZMod.castHom h2 (ZMod 2) (deformCast hN hM (left x 1)).1 =
        ZMod.castHom h2 (ZMod 2) (deformCast hN hM x).1 - 1 := by
      simp only [deformCast, left, Nat.cast_one, map_sub, map_one]
    simp only [inc, matching, deformLabel, h1]
    exact deform_alternate _

/-- Good labels on each large torus of even area. -/
theorem deform_exists_label {K b₀ n₀ N M : ℕ} [NeZero N] [NeZero M] (hn : n₀ ≤ N) (hm : n₀ ≤ M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (he : Even (N * M)) {c : Torus N M → Fin K} (hc : Proper 80 c) :
    ∃ l : Torus N M → Label K, GoodLabel K b₀ n₀ l := by
  classical
  obtain ⟨z, hz⟩ := sector_nonempty hN hM he 0
  refine ⟨fun x => (c x, if ∃ i < N / b₀, x.1.val = i * b₀ then 1 else 0, z (x, 0), z (x, 1)),
    hn, hm, he, hc, fun x => ?_, ?_⟩
  · by_cases h : ∃ i < N / b₀, x.1.val = i * b₀ <;> simp [h]
  · have h1 : matching (fun x => ((c x, if ∃ i < N / b₀, x.1.val = i * b₀ then 1 else 0,
        z (x, 0), z (x, 1)) : Label K)) = z := by
      funext ⟨x, i⟩
      fin_cases i <;> simp [matching]
    rw [h1]
    exact (mem_sector_iff.mp hz).1

/-- From connected families to item 3 of the theorem. -/
theorem pathToToricCode_of_connected {K b₀ : ℕ} (hb : 0 < b₀) (hK : ∃ n₀ : ℕ,
      ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → Even (N * M) →
        ∃ c : Torus N M → Fin K, Proper 80 c)
    (hext : ∀ R : ℕ, ∃ n₁ : ℕ, ∀ (N M N' M' : ℕ) [NeZero N] [NeZero M] [NeZero N'] [NeZero M'],
      n₁ ≤ N → n₁ ≤ M → n₁ ≤ N' → n₁ ≤ M' → ∀ (x : Torus N M) (x' : Torus N' M')
      (c' : Torus N' M' → Fin K), Proper 80 c' →
      ∃ c : Torus N M → Fin K, Proper 80 c ∧ ∀ z ∈ Box R, c (toTorus x z) = c' (toTorus x' z))
    {terms : List LocalTerm}
    (h : Connected (K := K) b₀ (fun N M _ _ _ => stabilized terms N M) fun N M _ _ _ => toricCode N M) :
    PathToToricCode terms := by
  obtain ⟨R, k, n, C, g, n₀, rule, hn, hg, h⟩ := h
  obtain ⟨m, hm⟩ := hK
  refine ⟨R, k, n, C, g, max n₀ (max m 3), hn, hg, fun N M _ _ hN hM he => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hm N M (by omega) (by omega) he
    obtain ⟨l, hl⟩ := deform_exists_label (b₀ := b₀) (n₀ := n₀) (by omega) (by omega)
      (by omega) (by omega) he hc
    exact ⟨_, h N M l hl⟩
  · -- one coloring of a fixed square torus with even periods
    let P := 2 * (m + 100)
    have : NeZero P := ⟨by omega⟩
    obtain ⟨c, hc⟩ := hm P P (by omega) (by omega) ((even_two_mul _).mul_right _)
    have hP : P ∣ b₀ * P := Dvd.intro_left _ rfl
    have hb' : b₀ ∣ b₀ * P := Dvd.intro _ rfl
    have h2 : 2 ∣ b₀ * P := (Dvd.intro _ rfl : 2 ∣ P).trans hP
    refine ⟨b₀ * P, fun y => rule fun z => deformLabel hP hb' h2 c (toTorus y z),
      Nat.mul_pos hb (by omega), fun N M _ _ hN hM hQN hQM he => ?_⟩
    have hl := deformLabel_good (n₀ := n₀) hP hb' h2 hc (by omega) hQN hQM (by omega) (by omega) he
    convert h N M _ hl using 6 with x j t
    funext z
    rw [deformCast_toTorus]
    rfl

end SpinLiquid
