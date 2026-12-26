-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Model

/-! # Algebra of `push`, local operators, and adjoining clean bits -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
set_option linter.unusedSectionVars false

/-- `A` acts as the identity off the set `S`. -/
def IsLocal {W : Type*} (S : Set W) (A : Op W) : Prop := ∃ B : Op S, A = push (Subtype.val) B

open Classical in
/-- Put the word `v` on the sites `f x` and keep `s` on all other sites. -/
noncomputable def glue {X W : Type*} (f : X → W) (s : Cfg W) (v : Cfg X) : Cfg W :=
  fun w => if h : ∃ x, f x = w then v h.choose else s w

section glue
variable {X W : Type*} {f : X → W}

theorem glue_apply (hf : Function.Injective f) (s : Cfg W) (v : Cfg X) (x : X) :
    glue f s v (f x) = v x := by
  have h : ∃ y, f y = f x := ⟨x, rfl⟩
  simp only [glue, dite_eq_left h]
  exact congrArg v (hf h.choose_spec)

theorem glue_comp (hf : Function.Injective f) (s : Cfg W) (v : Cfg X) : glue f s v ∘ f = v :=
  funext fun x => glue_apply hf s v x

theorem glue_of_notMem (s : Cfg W) (v : Cfg X) {w : W} (h : w ∉ Set.range f) :
    glue f s v w = s w := by
  have : ¬ ∃ x, f x = w := h
  simp only [glue, dite_eq_right this]

theorem glue_eq (hf : Function.Injective f) {s t : Cfg W} (h : ∀ w, w ∉ Set.range f → s w = t w) :
    glue f s (t ∘ f) = t := by
  funext w
  by_cases hw : w ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hw
    rw [glue_apply hf]; rfl
  · rw [glue_of_notMem _ _ hw, h w hw]

theorem glue_self (hf : Function.Injective f) (s : Cfg W) : glue f s (s ∘ f) = s :=
  glue_eq hf fun _ _ => rfl

theorem glue_injective (hf : Function.Injective f) (s : Cfg W) : Function.Injective (glue f s) :=
  fun v v' h => by rw [← glue_comp hf s v, h, glue_comp hf]

/-- A sum over configurations that vanishes unless they agree with `s` off the range. -/
theorem sum_glue [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] {M : Type*}
    [AddCommMonoid M] (hf : Function.Injective f) (s : Cfg W) (F : Cfg W → M)
    (h : ∀ t, (∃ w, w ∉ Set.range f ∧ s w ≠ t w) → F t = 0) :
    ∑ t, F t = ∑ v, F (glue f s v) := by
  refine (Fintype.sum_of_injective (glue f s) (glue_injective hf s) _ F (fun t ht => h t ?_)
    fun _ => rfl).symm
  by_contra hc
  push Not at hc
  exact ht ⟨t ∘ f, glue_eq hf hc⟩

theorem push_of_agree (A : Op X) {s t : Cfg W} (h : ∀ w, w ∉ Set.range f → s w = t w) :
    push f A s t = A (s ∘ f) (t ∘ f) := by
  unfold push; rw [ite_eq_left h]

theorem push_of_not_agree (A : Op X) {s t : Cfg W} (h : ∃ w, w ∉ Set.range f ∧ s w ≠ t w) :
    push f A s t = 0 := by
  unfold push; rw [ite_eq_right]
  intro hc
  obtain ⟨w, hw, hn⟩ := h
  exact hn (hc w hw)

theorem push_glue_right (hf : Function.Injective f) (A : Op X) (s : Cfg W) (v : Cfg X) :
    push f A s (glue f s v) = A (s ∘ f) v := by
  rw [push_of_agree A fun w hw => (glue_of_notMem s v hw).symm, glue_comp hf]

end glue

section
variable {X Y W : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype W] [DecidableEq W]

/-- Action of a pushed operator on a vector. -/
theorem push_mulVec {f : X → W} (hf : Function.Injective f) (A : Op X) (F : Vec W) (s : Cfg W) :
    (push f A *ᵥ F) s = ∑ v, A (s ∘ f) v * F (glue f s v) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_glue hf s _ fun t ht => by rw [push_of_not_agree A ht, zero_mul]]
  exact Finset.sum_congr rfl fun v _ => by rw [push_glue_right hf]

theorem glue_glue {X W : Type*} {f : X → W} (hf : Function.Injective f) (s : Cfg W) (v v' : Cfg X) :
    glue f (glue f s v') v = glue f s v := by
  funext y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hy
    rw [glue_apply hf, glue_apply hf]
  · rw [glue_of_notMem _ _ hy, glue_of_notMem _ _ hy, glue_of_notMem _ _ hy]

/-- A pushed operator kills a vector exactly if it kills all slices. -/
theorem push_mulVec_eq_zero {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    {f : X → W} (hf : Function.Injective f) (A : Op X) (F : Vec W) :
    push f A *ᵥ F = 0 ↔ ∀ s : Cfg W, A *ᵥ (fun v => F (glue f s v)) = 0 := by
  constructor
  · intro h s
    funext v
    have h1 := congrFun h (glue f s v)
    rw [push_mulVec hf, glue_comp hf] at h1
    simp only [glue_glue hf] at h1
    exact h1
  · intro h
    funext s
    rw [push_mulVec hf]
    exact congrFun (h s) (s ∘ f)

theorem push_one {f : X → W} (hf : Function.Injective f) : push f (1 : Op X) = 1 := by
  ext s t
  by_cases h : ∀ w, w ∉ Set.range f → s w = t w
  · rw [push_of_agree _ h, Matrix.one_apply, Matrix.one_apply]
    refine if_congr ⟨fun hs => ?_, fun hs => by rw [hs]⟩ rfl rfl
    rw [← glue_self hf s, hs, glue_eq hf h]
  · push Not at h
    rw [push_of_not_agree _ h, Matrix.one_apply, ite_eq_right]
    rintro rfl
    obtain ⟨w, _, hn⟩ := h
    exact hn rfl

theorem push_mul {f : X → W} (hf : Function.Injective f) (A B : Op X) :
    push f (A * B) = push f A * push f B := by
  ext s t
  rw [Matrix.mul_apply, sum_glue hf s _ fun r hr => by rw [push_of_not_agree A hr, zero_mul]]
  by_cases h : ∀ w, w ∉ Set.range f → s w = t w
  · rw [push_of_agree _ h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [push_glue_right hf, push_of_agree B, glue_comp hf]
    intro w hw
    rw [glue_of_notMem _ _ hw, h w hw]
  · push Not at h
    rw [push_of_not_agree _ h]
    symm
    refine Finset.sum_eq_zero fun v _ => ?_
    obtain ⟨w, hw, hn⟩ := h
    rw [push_of_not_agree B ⟨w, hw, by rwa [glue_of_notMem _ _ hw]⟩, mul_zero]

omit [Fintype W] [DecidableEq W] in
theorem push_add (f : X → W) (A B : Op X) : push f (A + B) = push f A + push f B := by
  ext s t
  simp only [push, Matrix.add_apply]
  split_ifs <;> simp

theorem push_sub (f : X → W) (A B : Op X) : push f (A - B) = push f A - push f B := by
  ext s t
  simp only [push, Matrix.sub_apply]
  split_ifs <;> simp

omit [Fintype W] [DecidableEq W] in
theorem push_smul (f : X → W) (a : ℂ) (A : Op X) : push f (a • A) = a • push f A := by
  ext s t
  simp only [push, Matrix.smul_apply]
  split_ifs <;> simp

omit [Fintype W] [DecidableEq W] in
theorem push_zero (f : X → W) : push f (0 : Op X) = 0 := by
  ext s t
  simp only [push, Matrix.zero_apply, ite_self]

theorem push_sum {ι : Type*} (f : X → W) (s : Finset ι) (A : ι → Op X) :
    push f (∑ i ∈ s, A i) = ∑ i ∈ s, push f (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [push_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, push_add, ih]

theorem push_conjTranspose (f : X → W) (A : Op X) : push f Aᴴ = (push f A)ᴴ := by
  ext s t
  rw [Matrix.conjTranspose_apply]
  by_cases h : ∀ w, w ∉ Set.range f → s w = t w
  · rw [push_of_agree _ h, push_of_agree _ fun w hw => (h w hw).symm, Matrix.conjTranspose_apply]
  · push Not at h
    obtain ⟨w, hw, hn⟩ := h
    rw [push_of_not_agree _ ⟨w, hw, hn⟩, push_of_not_agree _ ⟨w, hw, hn.symm⟩, star_zero]

omit [Fintype W] [DecidableEq W] in
theorem push_push {f : X → Y} {g : Y → W} (hf : Function.Injective f) (hg : Function.Injective g)
    (A : Op X) : push g (push f A) = push (g ∘ f) A := by
  ext s t
  by_cases h : ∀ w, w ∉ Set.range (g ∘ f) → s w = t w
  · rw [push_of_agree _ h, push_of_agree, push_of_agree]
    · rfl
    · intro y hy
      refine h (g y) fun ⟨x, hx⟩ => hy ⟨x, hg hx⟩
    · intro w hw
      exact h w fun ⟨x, hx⟩ => hw ⟨f x, hx⟩
  · push Not at h
    rw [push_of_not_agree _ h]
    obtain ⟨w, hw, hn⟩ := h
    by_cases hwg : w ∈ Set.range g
    · obtain ⟨y, rfl⟩ := hwg
      by_cases h2 : ∀ w, w ∉ Set.range g → s w = t w
      · rw [push_of_agree _ h2, push_of_not_agree]
        exact ⟨y, fun ⟨x, hx⟩ => hw ⟨x, congrArg g hx⟩, hn⟩
      · push Not at h2
        rw [push_of_not_agree _ h2]
    · rw [push_of_not_agree _ ⟨w, hwg, hn⟩]

omit [Fintype W] [DecidableEq W] in
theorem push_injective {f : X → W} (hf : Function.Injective f) :
    Function.Injective (push f : Op X → Op W) := by
  intro A B h
  ext v v'
  have := congrFun (congrFun h (glue f 0 v)) (glue f 0 v')
  rwa [push_of_agree, push_of_agree, glue_comp hf, glue_comp hf] at this <;>
  · intro w hw
    rw [glue_of_notMem _ _ hw, glue_of_notMem _ _ hw]

open scoped MatrixOrder in
/-- Every positive matrix is `Bᴴ B`. -/
theorem exists_factor {A : Op X} (hA : A.PosSemidef) : ∃ B : Op X, A = Bᴴ * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg

theorem push_posSemidef {f : X → W} (hf : Function.Injective f) {A : Op X} (hA : A.PosSemidef) :
    (push f A).PosSemidef := by
  obtain ⟨B, rfl⟩ := exists_factor hA
  rw [push_mul hf, push_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem push_isHermitian (f : X → W) {A : Op X} (hA : A.IsHermitian) :
    (push f A).IsHermitian := by
  rw [Matrix.IsHermitian, ← push_conjTranspose, hA.eq]

/-- A product over all sites splits into the range and the rest. -/
theorem prod_range_mul {f : X → W} (hf : Function.Injective f) (F : W → ℂ) :
    ∏ w, F w = (∏ x, F (f x)) * ∏ w ∈ (Finset.univ.image f)ᶜ, F w := by
  rw [← Finset.prod_mul_prod_compl (Finset.univ.image f) F, Finset.prod_image fun a _ b _ h => hf h]

theorem notMem_range_of_compl {f : X → W} {w : W} (hw : w ∈ (Finset.univ.image f)ᶜ) :
    w ∉ Set.range f := by
  rintro ⟨x, hx⟩
  simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and] at hw
  exact hw ⟨x, hx⟩

theorem spinRot_mul_push_apply {f : X → W} (hf : Function.Injective f) (A : Op X)
    (u : Matrix (Fin 2) (Fin 2) ℂ) (s t : Cfg W) : (spinRot u * push f A : Op W) s t =
      (∏ w ∈ (Finset.univ.image f)ᶜ, u (s w) (t w)) * (spinRot u * A : Op X) (s ∘ f) (t ∘ f) := by
  rw [Matrix.mul_apply, sum_glue hf t _ fun r hr => ?_, Matrix.mul_apply, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [push_of_agree A fun w hw => glue_of_notMem t v hw, glue_comp hf, ← mul_assoc]
    congr 1
    simp only [spinRot]
    rw [prod_range_mul hf, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun w hw => by rw [glue_of_notMem _ _ (notMem_range_of_compl hw)]
    · exact Finset.prod_congr rfl fun x _ => by rw [glue_apply hf]; rfl
  · obtain ⟨w, hw, hn⟩ := hr
    rw [push_of_not_agree A ⟨w, hw, hn.symm⟩, mul_zero]

theorem push_mul_spinRot_apply {f : X → W} (hf : Function.Injective f) (A : Op X)
    (u : Matrix (Fin 2) (Fin 2) ℂ) (s t : Cfg W) : (push f A * spinRot u : Op W) s t =
      (∏ w ∈ (Finset.univ.image f)ᶜ, u (s w) (t w)) * (A * spinRot u : Op X) (s ∘ f) (t ∘ f) := by
  rw [Matrix.mul_apply, sum_glue hf s _ fun r hr => ?_, Matrix.mul_apply, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [push_glue_right hf, mul_left_comm]
    congr 1
    simp only [spinRot]
    rw [prod_range_mul hf, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun w hw => by rw [glue_of_notMem _ _ (notMem_range_of_compl hw)]
    · exact Finset.prod_congr rfl fun x _ => by rw [glue_apply hf]; rfl
  · rw [push_of_not_agree A hr, zero_mul]

theorem push_spinRot_comm {f : X → W} (hf : Function.Injective f) {A : Op X}
    {u : Matrix (Fin 2) (Fin 2) ℂ} (_ : u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (h : spinRot u * A = A * spinRot u) : spinRot u * push f A = push f A * spinRot u := by
  ext s t
  rw [spinRot_mul_push_apply hf, push_mul_spinRot_apply hf, h]

theorem spinRot_mul (u v : Matrix (Fin 2) (Fin 2) ℂ) :
    (spinRot (u * v) : Op X) = spinRot u * spinRot v := by
  ext s t
  simp only [spinRot, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib

theorem spinRot_one : (spinRot 1 : Op X) = 1 := by
  ext s t
  rw [spinRot, Matrix.one_apply]
  split_ifs with h
  · subst h; simp
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (Matrix.one_apply_ne hx)

theorem spinRot_conjTranspose (u : Matrix (Fin 2) (Fin 2) ℂ) :
    (spinRot uᴴ : Op X) = (spinRot u)ᴴ := by
  ext s t
  simp only [spinRot, Matrix.conjTranspose_apply, star_prod]

theorem spinRot_unitary {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (spinRot u : Op X)ᴴ * spinRot u = 1 ∧ (spinRot u : Op X) * (spinRot u)ᴴ = 1 := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.mp hu).1
  rw [← spinRot_conjTranspose, ← spinRot_mul, ← spinRot_mul]
  have h1 : uᴴ * u = 1 := Matrix.mem_unitaryGroup_iff'.mp h
  have h2 : u * uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp h
  rw [h1, h2, spinRot_one]
  exact ⟨rfl, rfl⟩

/-- A global rotation carries a local operator to the rotated local operator. -/
theorem spinRot_mul_push {f : X → W} (hf : Function.Injective f) (A : Op X)
    {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    spinRot u * push f A = push f (spinRot u * A * (spinRot u)ᴴ) * spinRot u := by
  ext s t
  rw [spinRot_mul_push_apply hf, push_mul_spinRot_apply hf, mul_assoc (spinRot u * A),
    (spinRot_unitary hu).1, mul_one]

theorem isLocal_push {f : X → W} (hf : Function.Injective f) (A : Op X) :
    IsLocal (Set.range f) (push f A) := by
  classical
  refine ⟨push (fun x => (⟨f x, x, rfl⟩ : Set.range f)) A, ?_⟩
  rw [push_push (fun a b h => hf (congrArg Subtype.val h)) Subtype.val_injective]
  rfl

theorem IsLocal.exists_push {f : X → W} (hf : Function.Injective f) {S : Set W}
    (hS : S ⊆ Set.range f) {A : Op W} (hA : IsLocal S A) : ∃ B : Op X, A = push f B := by
  classical
  obtain ⟨B, rfl⟩ := hA
  choose g hg using fun w : S => hS w.2
  refine ⟨push g B, ?_⟩
  have hgi : Function.Injective g := fun a b h => Subtype.ext (by rw [← hg a, ← hg b, h])
  rw [push_push hgi hf]
  congr 1
  funext w
  exact (hg w).symm

theorem IsLocal.mono {S S' : Set W} (h : S ⊆ S') {A : Op W} (hA : IsLocal S A) :
    IsLocal S' A := by
  classical
  exact hA.exists_push (f := (Subtype.val : S' → W)) Subtype.val_injective (by simpa using h)

theorem isLocal_one (S : Set W) : IsLocal S (1 : Op W) := by
  classical
  exact ⟨1, (push_one Subtype.val_injective).symm⟩

theorem IsLocal.mul {S : Set W} {A B : Op W} (hA : IsLocal S A) (hB : IsLocal S B) :
    IsLocal S (A * B) := by
  classical
  obtain ⟨A, rfl⟩ := hA
  obtain ⟨B, rfl⟩ := hB
  exact ⟨A * B, (push_mul Subtype.val_injective A B).symm⟩

theorem IsLocal.add {S : Set W} {A B : Op W} (hA : IsLocal S A) (hB : IsLocal S B) :
    IsLocal S (A + B) := by
  classical
  obtain ⟨A, rfl⟩ := hA
  obtain ⟨B, rfl⟩ := hB
  exact ⟨A + B, (push_add _ A B).symm⟩

theorem IsLocal.sub {S : Set W} {A B : Op W} (hA : IsLocal S A) (hB : IsLocal S B) :
    IsLocal S (A - B) := by
  classical
  obtain ⟨A, rfl⟩ := hA
  obtain ⟨B, rfl⟩ := hB
  exact ⟨A - B, (push_sub _ A B).symm⟩

theorem IsLocal.smul {S : Set W} {A : Op W} (a : ℂ) (hA : IsLocal S A) : IsLocal S (a • A) := by
  classical
  obtain ⟨A, rfl⟩ := hA
  exact ⟨a • A, (push_smul _ a A).symm⟩

theorem IsLocal.conjTranspose {S : Set W} {A : Op W} (hA : IsLocal S A) : IsLocal S Aᴴ := by
  classical
  obtain ⟨A, rfl⟩ := hA
  exact ⟨Aᴴ, (push_conjTranspose _ A).symm⟩

/-- The product of two operators on disjoint sets of sites, entry by entry. -/
theorem push_mul_push_of_disjoint {f : X → W} {g : Y → W} (hf : Function.Injective f)
    (h : Disjoint (Set.range f) (Set.range g)) (A : Op X) (B : Op Y) (s t : Cfg W) :
    (push f A * push g B) s t = open Classical in
      if ∀ w, w ∉ Set.range f → w ∉ Set.range g → s w = t w then
        A (s ∘ f) (t ∘ f) * B (s ∘ g) (t ∘ g) else 0 := by
  classical
  have hfg : ∀ x, f x ∉ Set.range g := fun x hx => Set.disjoint_left.mp h ⟨x, rfl⟩ hx
  have hgf : ∀ y, g y ∉ Set.range f := fun y hy => Set.disjoint_left.mp h hy ⟨y, rfl⟩
  rw [Matrix.mul_apply, sum_glue hf s _ fun r hr => by rw [push_of_not_agree A hr, zero_mul],
    Finset.sum_eq_single (t ∘ f)]
  · rw [push_glue_right hf]
    have hg : glue f s (t ∘ f) ∘ g = s ∘ g := funext fun y => glue_of_notMem _ _ (hgf y)
    by_cases hc : ∀ w, w ∉ Set.range f → w ∉ Set.range g → s w = t w
    · rw [ite_eq_left hc, push_of_agree, hg]
      intro w hw
      by_cases hwf : w ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hwf
        rw [glue_apply hf]; rfl
      · rw [glue_of_notMem _ _ hwf, hc w hwf hw]
    · rw [ite_eq_right hc]
      push Not at hc
      obtain ⟨w, hw, hw', hn⟩ := hc
      rw [push_of_not_agree B ⟨w, hw', by rwa [glue_of_notMem _ _ hw]⟩, mul_zero]
  · intro v _ hv
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
    rw [push_of_not_agree B ⟨f x, hfg x, by rwa [glue_apply hf]⟩, mul_zero]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

/-- Operators on disjoint sets of sites commute. -/
theorem push_commute {f : X → W} {g : Y → W} (hf : Function.Injective f)
    (hg : Function.Injective g) (h : Disjoint (Set.range f) (Set.range g)) (A : Op X) (B : Op Y) :
    push f A * push g B = push g B * push f A := by
  classical
  ext s t
  rw [push_mul_push_of_disjoint hf h, push_mul_push_of_disjoint hg h.symm, mul_comm]
  exact if_congr ⟨fun hc w h1 h2 => hc w h2 h1, fun hc w h1 h2 => hc w h2 h1⟩ rfl rfl

/-- Operators on disjoint sets of sites commute. -/
theorem IsLocal.commute {S S' : Set W} (h : Disjoint S S') {A B : Op W} (hA : IsLocal S A)
    (hB : IsLocal S' B) : A * B = B * A := by
  classical
  obtain ⟨A, rfl⟩ := hA
  obtain ⟨B, rfl⟩ := hB
  exact push_commute Subtype.val_injective Subtype.val_injective (by simpa using h) A B

/-- The entry criterion for locality. -/
theorem isLocal_iff {S : Set W} {A : Op W} : IsLocal S A ↔
    (∀ s t, (∃ w, w ∉ S ∧ s w ≠ t w) → A s t = 0) ∧
    ∀ s t s' t', (∀ w ∈ S, s w = s' w ∧ t w = t' w) → (∀ w, w ∉ S → s w = t w ∧ s' w = t' w) →
      A s t = A s' t' := by
  classical
  have hr : ∀ w, w ∉ Set.range (Subtype.val : S → W) ↔ w ∉ S := by simp
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨fun s t ⟨w, hw, hn⟩ => push_of_not_agree B ⟨w, (hr w).mpr hw, hn⟩, ?_⟩
    intro s t s' t' h1 h2
    rw [push_of_agree B fun w hw => (h2 w ((hr w).mp hw)).1,
      push_of_agree B fun w hw => (h2 w ((hr w).mp hw)).2]
    have e1 : s ∘ (Subtype.val : S → W) = s' ∘ Subtype.val := funext fun w => (h1 w w.2).1
    have e2 : t ∘ (Subtype.val : S → W) = t' ∘ Subtype.val := funext fun w => (h1 w w.2).2
    rw [e1, e2]
  · rintro ⟨h1, h2⟩
    let B : Op S := fun v v' => A (glue Subtype.val 0 v) (glue Subtype.val 0 v')
    refine ⟨B, ?_⟩
    ext s t
    by_cases h : ∀ w, w ∉ Set.range (Subtype.val : S → W) → s w = t w
    · rw [push_of_agree B h]
      refine h2 _ _ _ _ (fun w hw => ?_) fun w hw => ?_
      · have e1 := glue_apply (f := (Subtype.val : S → W)) Subtype.val_injective 0 (s ∘ Subtype.val) ⟨w, hw⟩
        have e2 := glue_apply (f := (Subtype.val : S → W)) Subtype.val_injective 0 (t ∘ Subtype.val) ⟨w, hw⟩
        exact ⟨e1.symm, e2.symm⟩
      · have hw' := (hr w).mpr hw
        rw [glue_of_notMem _ _ hw', glue_of_notMem _ _ hw']
        exact ⟨h w hw', rfl⟩
    · push Not at h
      rw [push_of_not_agree B h]
      obtain ⟨w, hw, hn⟩ := h
      exact h1 s t ⟨w, (hr w).mp hw, hn⟩
end

section
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- The configuration `t` on register `0` with clean bits on the other registers. -/
def lift4 (t : Cfg V) : Cfg (V × Fin 4) := fun p => if p.2 = 0 then t p.1 else 0

theorem lift4_spin (t : Cfg V) : (fun x => lift4 t (x, 0)) = t := by
  funext x; simp [lift4]

theorem lift4_injective : Function.Injective (lift4 : Cfg V → Cfg (V × Fin 4)) := fun a b h => by
  rw [← lift4_spin a, h, lift4_spin]

theorem adjoin_apply (s : Cfg (V × Fin 4)) (t : Cfg V) :
    adjoin V s t = if s = lift4 t then 1 else 0 := by
  by_cases h : s = lift4 t
  · rw [ite_eq_left h]
    unfold adjoin
    refine ite_eq_left ?_
    subst h
    exact ⟨fun v => by simp [lift4], fun v i hi => by simp [lift4, hi]⟩
  · rw [ite_eq_right h]
    unfold adjoin
    refine ite_eq_right fun ⟨h1, h2⟩ => h ?_
    funext ⟨v, i⟩
    by_cases hi : i = 0
    · subst hi; simp [lift4, h1]
    · simp [lift4, hi, h2 v i hi]

theorem adjoin_mulVec (v : Vec V) (s : Cfg (V × Fin 4)) :
    (adjoin V *ᵥ v) s = if ∀ x i, i ≠ 0 → s (x, i) = 0 then v (fun x => s (x, 0)) else 0 := by
  simp only [Matrix.mulVec, dotProduct, adjoin_apply, ite_mul, one_mul, zero_mul]
  by_cases h : ∀ x i, i ≠ 0 → s (x, i) = 0
  · have hs : s = lift4 fun x => s (x, 0) := by
      funext ⟨x, i⟩
      by_cases hi : i = 0
      · subst hi; simp [lift4]
      · simp [lift4, hi, h x i hi]
    rw [ite_eq_left h, Finset.sum_eq_single fun x => s (x, 0)]
    · rw [ite_eq_left hs]
    · intro t _ ht
      rw [ite_eq_right]
      rintro rfl
      exact ht (lift4_spin t).symm
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun t _ => ite_eq_right ?_
    rintro rfl
    exact h fun x i hi => by simp [lift4, hi]

/-- Compression to clean auxiliary bits, entry by entry. -/
theorem compress_apply (B : Op (V × Fin 4)) (t t' : Cfg V) :
    ((adjoin V)ᴴ * B * adjoin V) t t' = B (lift4 t) (lift4 t') := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (lift4 t')]
  · rw [adjoin_apply, ite_eq_left rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single (lift4 t)]
    · rw [Matrix.conjTranspose_apply, adjoin_apply, ite_eq_left rfl, star_one, one_mul]
    · intro s _ hs
      rw [Matrix.conjTranspose_apply, adjoin_apply, ite_eq_right hs, star_zero, zero_mul]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  · intro s _ hs
    rw [adjoin_apply, ite_eq_right hs, mul_zero]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

theorem adjoin_isometry : (adjoin V)ᴴ * adjoin V = 1 := by
  have h := compress_apply (V := V) 1
  ext t t'
  have h' := h t t'
  rw [Matrix.mul_one] at h'
  rw [h', Matrix.one_apply, Matrix.one_apply]
  exact if_congr lift4_injective.eq_iff rfl rfl

theorem adjoin_push {f : X → V} (_ : Function.Injective f) (B : Op (X × Fin 4)) :
    (adjoin V)ᴴ * push (Prod.map f id) B * adjoin V = push f ((adjoin X)ᴴ * B * adjoin X) := by
  ext t t'
  have hl : ∀ r : Cfg V, lift4 r ∘ Prod.map f id = lift4 (r ∘ f) := fun r => by
    funext ⟨x, i⟩; simp [lift4]
  rw [compress_apply]
  by_cases h : ∀ v, v ∉ Set.range f → t v = t' v
  · rw [push_of_agree _ h, compress_apply, push_of_agree, hl, hl]
    rintro ⟨v, i⟩ hv
    by_cases hi : i = 0
    · subst hi
      have : v ∉ Set.range f := fun ⟨x, hx⟩ => hv ⟨(x, 0), by simp [hx]⟩
      simp [lift4, h v this]
    · simp [lift4, hi]
  · push Not at h
    rw [push_of_not_agree _ h, push_of_not_agree]
    obtain ⟨v, hv, hn⟩ := h
    refine ⟨(v, 0), ?_, by simpa [lift4] using hn⟩
    rintro ⟨⟨x, i⟩, hx⟩
    exact hv ⟨x, (Prod.ext_iff.mp hx).1⟩

theorem push_spin_adjoin (A : Op V) :
    push (fun v : V => (v, (0 : Fin 4))) A * adjoin V = adjoin V * A := by
  ext s t
  have hr : ∀ p : V × Fin 4, p ∉ Set.range (fun v : V => (v, (0 : Fin 4))) ↔ p.2 ≠ 0 := by
    rintro ⟨v, i⟩
    simp only [Set.mem_range, Prod.mk.injEq, not_exists, not_and, ne_eq]
    exact ⟨fun h hi => h v rfl hi.symm, fun h v' _ hi => h hi.symm⟩
  have h1 : (push (fun v : V => (v, (0 : Fin 4))) A * adjoin V) s t =
      push (fun v : V => (v, (0 : Fin 4))) A s (lift4 t) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (lift4 t)]
    · rw [adjoin_apply, ite_eq_left rfl, mul_one]
    · intro r _ hr
      rw [adjoin_apply, ite_eq_right hr, mul_zero]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  have h2 : (adjoin V * A) s t = (adjoin V *ᵥ fun r => A r t) s := rfl
  rw [h1, h2, adjoin_mulVec]
  by_cases h : ∀ x i, i ≠ 0 → s (x, i) = 0
  · rw [ite_eq_left h, push_of_agree]
    · congr 1
    · rintro ⟨v, i⟩ hp
      have hi := (hr _).mp hp
      simp only at hi
      rw [h v i hi]; simp [lift4, hi]
  · rw [ite_eq_right h, push_of_not_agree]
    push Not at h
    obtain ⟨v, i, hi, hn⟩ := h
    exact ⟨(v, i), (hr _).mpr hi, by simpa [lift4, hi] using hn⟩
end

end SpinLiquid
