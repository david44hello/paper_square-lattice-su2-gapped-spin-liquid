-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Tilings

/-! # The four ground states are real singlets -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
variable {N M : ℕ} [NeZero N] [NeZero M]

/-! ### Product operators -/

section Products
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The product operator with the matrix `U w` at the site `w`. -/
def singletOp (U : W → Matrix (Fin 2) (Fin 2) ℂ) : Op W := fun s t => ∏ w, U w (s w) (t w)

theorem singletOp_mul (U V : W → Matrix (Fin 2) (Fin 2) ℂ) :
    singletOp U * singletOp V = singletOp fun w => U w * V w := by
  funext s t
  simp only [Matrix.mul_apply, singletOp, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun w a => U w (s w) a * V w a (t w)).symm

/-- The rotation `u` on the sites of `A`, the identity elsewhere. -/
def singletRot (u : Matrix (Fin 2) (Fin 2) ℂ) (A : Finset W) : Op W :=
  singletOp fun w => if w ∈ A then u else 1

variable {u : Matrix (Fin 2) (Fin 2) ℂ}

theorem singletRot_univ : singletRot u (Finset.univ : Finset W) = spinRot u := by
  funext s t
  simp [singletRot, singletOp, spinRot]

theorem singletRot_empty : singletRot u (∅ : Finset W) = 1 := by
  funext s t
  simp only [singletRot, singletOp, Finset.notMem_empty, ite_false, Matrix.one_apply]
  by_cases h : s = t
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨w, hw⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ w) (ite_eq_right hw)

theorem singletRot_union {A B : Finset W} (h : Disjoint A B) :
    singletRot u (A ∪ B) = singletRot u A * singletRot u B := by
  unfold singletRot
  rw [singletOp_mul]
  congr 1
  funext w
  by_cases hA : w ∈ A
  · simp [hA, Finset.disjoint_left.1 h hA]
  · simp [hA]

theorem singletRot_off {A : Finset W} {s t : Cfg W} {w : W} (hw : w ∉ A) (h : s w ≠ t w) :
    singletRot u A s t = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
  simp [hw, h]

/-- A function of the spins in `A` that is invariant under the rotation `u` of these spins. -/
structure SingletOn (u : Matrix (Fin 2) (Fin 2) ℂ) (A : Finset W) (F : Cfg W → ℝ) : Prop where
  dep : ∀ s t, (∀ w ∈ A, s w = t w) → F s = F t
  rot : singletRot u A *ᵥ (fun s => (F s : ℂ)) = fun s => (F s : ℂ)

theorem singlet_const (c : ℝ) : SingletOn u (∅ : Finset W) fun _ => c :=
  ⟨fun _ _ _ => rfl, by rw [singletRot_empty, Matrix.one_mulVec]⟩

theorem singlet_smul {A : Finset W} {F : Cfg W → ℝ} (h : SingletOn u A F) (c : ℝ) :
    SingletOn u A fun s => c * F s := by
  refine ⟨fun s t hst => by simp only [h.dep s t hst], ?_⟩
  have h1 : (fun s => ((c * F s : ℝ) : ℂ)) = (c : ℂ) • fun s => (F s : ℂ) := by
    funext s; simp
  rw [h1, Matrix.mulVec_smul, h.rot]

theorem singlet_div {A : Finset W} {F : Cfg W → ℝ} (h : SingletOn u A F) (c : ℝ) :
    SingletOn u A fun s => F s / c := by
  simpa only [div_eq_inv_mul] using singlet_smul h c⁻¹

theorem singlet_sum {ι : Type*} (I : Finset ι) {A : Finset W} {F : ι → Cfg W → ℝ}
    (h : ∀ i ∈ I, SingletOn u A (F i)) : SingletOn u A fun s => ∑ i ∈ I, F i s := by
  refine ⟨fun s t hst => Finset.sum_congr rfl fun i hi => (h i hi).dep s t hst, ?_⟩
  have h1 : (fun s => ((∑ i ∈ I, F i s : ℝ) : ℂ)) = ∑ i ∈ I, fun s => (F i s : ℂ) := by
    funext s; simp
  rw [h1, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).rot

theorem singlet_add {A : Finset W} {F G : Cfg W → ℝ} (hF : SingletOn u A F)
    (hG : SingletOn u A G) : SingletOn u A fun s => F s + G s := by
  refine ⟨fun s t hst => by simp only [hF.dep s t hst, hG.dep s t hst], ?_⟩
  have h1 : (fun s => ((F s + G s : ℝ) : ℂ)) = (fun s => (F s : ℂ)) + fun s => (G s : ℂ) := by
    funext s; simp
  rw [h1, Matrix.mulVec_add, hF.rot, hG.rot]

/-- A factor that does not see the rotated spins can be taken out. -/
theorem singlet_pull {A B : Finset W} (h : Disjoint A B) {F G : Cfg W → ℝ}
    (hF : ∀ s t, (∀ w ∈ A, s w = t w) → F s = F t) :
    singletRot u B *ᵥ (fun s => ((F s * G s : ℝ) : ℂ)) =
      fun s => (F s : ℂ) * (singletRot u B *ᵥ fun s => (G s : ℂ)) s := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hst : ∀ w ∈ A, s w = t w
  · rw [hF s t hst]; push_cast; ring
  · push Not at hst
    obtain ⟨w, hw, hne⟩ := hst
    rw [singletRot_off (Finset.disjoint_left.1 h hw) hne]; ring

theorem singlet_mul {A B : Finset W} (h : Disjoint A B) {F G : Cfg W → ℝ}
    (hF : SingletOn u A F) (hG : SingletOn u B G) : SingletOn u (A ∪ B) fun s => F s * G s := by
  constructor
  · intro s t hst
    simp only [hF.dep s t fun w hw => hst w (Finset.mem_union_left _ hw),
      hG.dep s t fun w hw => hst w (Finset.mem_union_right _ hw)]
  · rw [singletRot_union h, ← Matrix.mulVec_mulVec, singlet_pull h hF.dep, hG.rot]
    have h1 : (fun s => (F s : ℂ) * (G s : ℂ)) = fun s => ((G s * F s : ℝ) : ℂ) := by
      funext s; push_cast; ring
    rw [h1, singlet_pull h.symm hG.dep, hF.rot]
    funext s; push_cast; ring

theorem singlet_prod {ι : Type*} [DecidableEq ι] (I : Finset ι) {A : ι → Finset W}
    {F : ι → Cfg W → ℝ} (hd : (I : Set ι).PairwiseDisjoint A)
    (h : ∀ i ∈ I, SingletOn u (A i) (F i)) :
    SingletOn u (I.biUnion A) fun s => ∏ i ∈ I, F i s := by
  induction I using Finset.induction_on with
  | empty => simpa using singlet_const 1
  | insert i I hi ih =>
    rw [Finset.biUnion_insert]
    simp only [Finset.prod_insert hi]
    refine singlet_mul ?_ (h i (Finset.mem_insert_self i I))
      (ih (hd.subset (by simp)) fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    exact hd (by simp) (by simp [hj]) (fun hij => hi (hij ▸ hj))

/-- The rotation of one spin. -/
theorem singletRot_one (a : W) (F : Cfg W → ℂ) (s : Cfg W) :
    (singletRot u {a} *ᵥ F) s = ∑ x, u (s a) x * F (Function.update s a x) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Function.update s a)))]
  · rw [Finset.sum_image (Function.update_injective s a).injOn]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    unfold singletRot singletOp
    rw [Finset.prod_eq_single a]
    · simp
    · intro w _ hw
      simp [hw, Matrix.one_apply]
    · simp
  · intro t _ ht
    have h1 : ∃ w, w ≠ a ∧ s w ≠ t w := by
      by_contra hc
      push Not at hc
      refine ht (Finset.mem_image.2 ⟨t a, Finset.mem_univ _, ?_⟩)
      funext w
      by_cases hw : w = a
      · subst hw; simp
      · simp [hw, hc w hw]
    obtain ⟨w, hw, hne⟩ := h1
    rw [singletRot_off (by simpa using hw) hne, zero_mul]

/-- Two spins in the alternating state do not change under a rotation of determinant one. -/
theorem singlet_eps (hu : u.det = 1) {a b : W} (hab : a ≠ b) :
    SingletOn u {a, b} fun s => eps (s a) (s b) := by
  constructor
  · intro s t hst
    simp only [hst a (by simp), hst b (by simp)]
  · have h1 : ({a, b} : Finset W) = {a} ∪ {b} := rfl
    rw [h1, singletRot_union (by simpa using hab), ← Matrix.mulVec_mulVec]
    funext s
    rw [singletRot_one]
    simp only [singletRot_one, Fin.sum_univ_two, Function.update_self,
      Function.update_of_ne hab, Function.update_of_ne hab.symm]
    rw [Matrix.det_fin_two] at hu
    have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases two (s a) with h2 | h2 <;> rcases two (s b) with h3 | h3 <;>
      simp [h2, h3, eps] <;>
      first | ring1 | linear_combination hu | linear_combination -hu
end Products

/-! ### One tile -/

section Tile
variable {W : Type*} [Fintype W] [DecidableEq W] {u : Matrix (Fin 2) (Fin 2) ℂ} {f : ℕ → W}

/-- As `SingletOn`, for the sites `f i` with positions `i` in `P`, all of them below 71. -/
def SingletPos (u : Matrix (Fin 2) (Fin 2) ℂ) (f : ℕ → W) (P : Finset ℕ) (F : Cfg W → ℝ) : Prop :=
  (∀ i ∈ P, i < 71) ∧ SingletOn u (P.image f) F

theorem singletPos_mul (hf : ∀ i < 71, ∀ j < 71, f i = f j → i = j) {P Q : Finset ℕ}
    (h : Disjoint P Q) {F G : Cfg W → ℝ} (hF : SingletPos u f P F) (hG : SingletPos u f Q G) :
    SingletPos u f (P ∪ Q) fun s => F s * G s := by
  refine ⟨fun i hi => (Finset.mem_union.1 hi).elim (hF.1 i) (hG.1 i), ?_⟩
  rw [Finset.image_union]
  refine singlet_mul ?_ hF.2 hG.2
  rw [Finset.disjoint_left]
  intro w h1 h2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 h2
  have h3 := hf j (hG.1 j hj) i (hF.1 i hi) hij
  subst h3
  exact Finset.disjoint_left.1 h hi hj

theorem singletPos_prod (hf : ∀ i < 71, ∀ j < 71, f i = f j → i = j) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {P : ι → Finset ℕ} {F : ι → Cfg W → ℝ}
    (hd : (I : Set ι).PairwiseDisjoint P) (h : ∀ i ∈ I, SingletPos u f (P i) (F i)) :
    SingletPos u f (I.biUnion P) fun s => ∏ i ∈ I, F i s := by
  induction I using Finset.induction_on with
  | empty => exact ⟨by simp, by simpa using singlet_const 1⟩
  | insert i I hi ih =>
    rw [Finset.biUnion_insert]
    simp only [Finset.prod_insert hi]
    refine singletPos_mul hf ?_ (h i (Finset.mem_insert_self i I))
      (ih (hd.subset (by simp)) fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    exact hd (by simp) (by simp [hj]) (fun hij => hi (hij ▸ hj))

theorem singletPos_eps (hu : u.det = 1) (hf : ∀ i < 71, ∀ j < 71, f i = f j → i = j) {i j : ℕ}
    (hi : i < 71) (hj : j < 71) (hij : i ≠ j) :
    SingletPos u f {i, j} fun s => eps (s (f i)) (s (f j)) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hi
    · rwa [Finset.mem_singleton.1 hk]
  · rw [Finset.image_insert, Finset.image_singleton]
    exact singlet_eps hu fun h => hij (hf i hi j hj h)

theorem singlet_evenPos_lt (i : Fin 18) : evenPos i < 40 := by
  have := i.2
  unfold evenPos; omega

theorem singlet_oddPos_lt (i : Fin 18) : oddPos i < 40 := by
  have := i.2
  unfold oddPos; split_ifs <;> omega

theorem singlet_even_ne_odd (i j : Fin 18) : evenPos i ≠ oddPos j := by
  unfold evenPos oddPos; split_ifs <;> omega

theorem singlet_evenPos_inj {i j : Fin 18} (h : evenPos i = evenPos j) : i = j := by
  unfold evenPos at h
  exact Fin.ext (by omega)

theorem singlet_oddPos_inj {i j : Fin 18} (h : oddPos i = oddPos j) : i = j := by
  unfold oddPos at h
  refine Fin.ext ?_
  split_ifs at h <;> omega

/-- The marker is a singlet on the first 40 sites. -/
theorem singletPos_marker (hu : u.det = 1) (hf : ∀ i < 71, ∀ j < 71, f i = f j → i = j) :
    SingletPos u f (Finset.range 40) fun s => marker fun i => s (f i) := by
  have h1 : SingletPos u f ({0, 2} ∪ {5, 9}) fun s =>
      eps (s (f 0)) (s (f 2)) * eps (s (f 5)) (s (f 9)) :=
    singletPos_mul hf (by decide) (singletPos_eps hu hf (by omega) (by omega) (by omega))
      (singletPos_eps hu hf (by omega) (by omega) (by omega))
  have h2 : ∀ p : Equiv.Perm (Fin 18), SingletPos u f
      (Finset.univ.image evenPos ∪ Finset.univ.image oddPos) fun s =>
        ∏ i, eps (s (f (evenPos (p i)))) (s (f (oddPos i))) := by
    intro p
    have h3 := singletPos_prod (u := u) hf Finset.univ
      (P := fun i : Fin 18 => {evenPos (p i), oddPos i})
      (F := fun i s => eps (s (f (evenPos (p i)))) (s (f (oddPos i)))) (by
        intro i _ j _ hij
        refine Finset.disjoint_left.2 fun k hk hk' => hij ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk hk'
        rcases hk with hk | hk <;> rcases hk' with hk' | hk'
        · exact p.injective (singlet_evenPos_inj (hk.symm.trans hk'))
        · exact absurd (hk.symm.trans hk') (singlet_even_ne_odd _ _)
        · exact absurd (hk'.symm.trans hk) (singlet_even_ne_odd _ _)
        · exact singlet_oddPos_inj (hk.symm.trans hk')) fun i _ =>
      singletPos_eps hu hf (by have := singlet_evenPos_lt (p i); omega)
        (by have := singlet_oddPos_lt i; omega) (singlet_even_ne_odd _ _)
    have h4 : (Finset.univ.image evenPos ∪ Finset.univ.image oddPos : Finset ℕ) =
        Finset.univ.biUnion fun i : Fin 18 => {evenPos (p i), oddPos i} := by
      ext k
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨p.symm i, Or.inl (by rw [Equiv.apply_symm_apply])⟩
        · exact ⟨i, Or.inr rfl⟩
      · rintro ⟨i, rfl | rfl⟩
        · exact Or.inl ⟨p i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
    rw [h4]
    exact h3
  have h5 : ({0, 2} ∪ {5, 9}) ∪ (Finset.univ.image evenPos ∪ Finset.univ.image oddPos) =
      Finset.range 40 := by decide
  have h6 : SingletPos u f (Finset.univ.image evenPos ∪ Finset.univ.image oddPos) fun s =>
      ∑ p : Equiv.Perm (Fin 18), ∏ i, eps (s (f (evenPos (p i)))) (s (f (oddPos i))) :=
    ⟨(h2 1).1, singlet_sum _ fun p _ => (h2 p).2⟩
  have h7 := singletPos_mul hf (by decide) h1 h6
  rw [h5] at h7
  exact ⟨h7.1, singlet_div h7.2 _⟩

/-- Each tag is a singlet on its four sites. -/
theorem singletPos_tag (hu : u.det = 1) (hf : ∀ i < 71, ∀ j < 71, f i = f j → i = j) (o : Fin 2)
    {b : ℕ} (hb : b + 4 ≤ 71) :
    SingletPos u f {b, b + 1, b + 2, b + 3} fun s => tag o fun k => s (f (b + k)) := by
  have key : ∀ i j k l : ℕ, i < 4 → j < 4 → k < 4 → l < 4 → i ≠ j → k ≠ l → i ≠ k → i ≠ l →
      j ≠ k → j ≠ l → SingletPos u f {b, b + 1, b + 2, b + 3} fun s =>
        eps (s (f (b + i))) (s (f (b + j))) * eps (s (f (b + k))) (s (f (b + l))) := by
    intro i j k l hi hj hk hl h1 h2 h3 h4 h5 h6
    have h7 := singletPos_mul hf (P := {b + i, b + j}) (Q := {b + k, b + l}) (by
        rw [Finset.disjoint_left]
        intro n hn hn'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn hn'
        omega)
      (singletPos_eps hu hf (by omega) (by omega) (by omega))
      (singletPos_eps hu hf (by omega) (by omega) (by omega))
    have h8 : ({b, b + 1, b + 2, b + 3} : Finset ℕ) = {b + i, b + j} ∪ {b + k, b + l} := by
      ext n
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      omega
    rw [h8]
    exact h7
  unfold tag
  split_ifs
  · have h := key 0 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨h.1, singlet_div h.2 _⟩
  · have h := key 0 2 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have h' := key 0 3 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨h.1, singlet_div (singlet_add h.2 h'.2) _⟩

/-- The six tags. -/
theorem singletPos_tags (hu : u.det = 1) (hf : ∀ i < 71, ∀ j < 71, f i = f j → i = j)
    (S : Cfg (Fin 6)) : SingletPos u f (Finset.Ico 40 64) fun s =>
      ∏ j : Fin 6, tag (S j) fun k => s (f (40 + 4 * j + k)) := by
  have h1 := singletPos_prod (u := u) hf Finset.univ
    (P := fun j : Fin 6 => ({40 + 4 * (j : ℕ), 40 + 4 * (j : ℕ) + 1, 40 + 4 * (j : ℕ) + 2,
      40 + 4 * (j : ℕ) + 3} : Finset ℕ))
    (F := fun j s => tag (S j) fun k => s (f (40 + 4 * j + k))) (by
      intro i _ j _ hij
      refine Finset.disjoint_left.2 fun k hk hk' => hij (Fin.ext ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk hk'
      omega) fun j _ => singletPos_tag hu hf (S j) (by have := j.2; omega)
  have h2 : Finset.Ico 40 64 = Finset.univ.biUnion fun j : Fin 6 =>
      ({40 + 4 * (j : ℕ), 40 + 4 * (j : ℕ) + 1, 40 + 4 * (j : ℕ) + 2,
        40 + 4 * (j : ℕ) + 3} : Finset ℕ) := by decide
  rw [h2]
  exact h1

/-- Singlets on successive pairs of a list of positions of even length. -/
theorem singletPos_pairs (hu : u.det = 1) (hf : ∀ i < 71, ∀ j < 71, f i = f j → i = j) :
    ∀ l : List ℕ, l.Nodup → (∀ i ∈ l, i < 71) → l.length % 2 = 0 →
      SingletPos u f l.toFinset fun s => pairs (l.map fun i => s (f i))
  | [], _, _, _ => ⟨by simp, by simpa [pairs] using singlet_const 1⟩
  | [_], _, _, h => by simp at h
  | a :: b :: l, hd, hl, h => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    have h1 := singletPos_pairs hu hf l hd.2.2 (fun i hi => hl i (by simp [hi])) (by
      simp only [List.length_cons] at h; omega)
    have h2 := singletPos_eps hu hf (hl a (by simp)) (hl b (by simp)) hd.1.1
    have h3 := singletPos_mul hf (P := {a, b}) (Q := l.toFinset) (by
      simp [hd.1.2, hd.2.1]) ⟨h2.1, singlet_div h2.2 (Real.sqrt 2)⟩ h1
    have h4 : (a :: b :: l).toFinset = {a, b} ∪ l.toFinset := by
      ext n
      simp
    rw [h4]
    exact h3

theorem singlet_empty_nodup (n : ℕ) (S : Cfg (Fin 6)) : (emptyPos n S).Nodup :=
  (List.nodup_range.filter _).map fun a b h => by simpa using h

theorem singlet_empty_mem {n : ℕ} {S : Cfg (Fin 6)} {i : ℕ} : i ∈ emptyPos n S ↔
    64 ≤ i ∧ i < n ∧ ∀ j : Fin 6, S j = 1 → i ≠ 64 + j := by
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  simp only [emptyPos, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    refine ⟨by omega, by omega, fun j hj hk => ?_⟩
    have h3 : k = j := by omega
    subst h3
    rw [h2 j.2] at hj
    exact absurd hj (by decide)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨i - 64, ⟨by omega, fun h => ?_⟩, by omega⟩
    rcases two (S ⟨i - 64, h⟩) with h4 | h4
    · exact h4
    · exact absurd (h3 _ h4) (by simp only [not_not]; omega)

theorem singlet_empty_even {n : ℕ} (hn : n = 70 ∨ n = 71) (S : Cfg (Fin 6))
    (h : ((∑ j, ((S j : Fin 2) : ℕ)) + n) % 2 = 0) : (emptyPos n S).length % 2 = 0 := by
  unfold emptyPos
  rw [List.length_map]
  obtain rfl | rfl := hn
  · revert S; decide +kernel
  · revert S; decide +kernel

/-- The positions of a tile without its occupied slots. -/
noncomputable def singletFree (n : ℕ) (S : Cfg (Fin 6)) : Finset ℕ :=
  (Finset.range 40 ∪ Finset.Ico 40 64) ∪ (emptyPos n S).toFinset

theorem singletFree_mem {n : ℕ} (hn : n = 70 ∨ n = 71) {S : Cfg (Fin 6)} {i : ℕ} :
    i ∈ singletFree n S ↔ i < n ∧ ∀ j : Fin 6, S j = 1 → i ≠ 64 + j := by
  simp only [singletFree, Finset.mem_union, Finset.mem_range, Finset.mem_Ico, List.mem_toFinset,
    singlet_empty_mem]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨by omega, fun j _ => by omega⟩
    · exact ⟨by omega, fun j _ => by omega⟩
    · exact h.2
  · intro h
    by_cases h1 : 64 ≤ i
    · exact Or.inr ⟨h1, h⟩
    · exact Or.inl (by omega)

/-- A tile state is a singlet on the sites outside the occupied slots. -/
theorem singletPos_tile (hu : u.det = 1) (hf : ∀ i < 71, ∀ j < 71, f i = f j → i = j) {n : ℕ}
    (hn : n = 70 ∨ n = 71) (S : Cfg (Fin 6)) (h : ((∑ j, ((S j : Fin 2) : ℕ)) + n) % 2 = 0) :
    SingletPos u f (singletFree n S) fun s => tileAmp n S fun i => s (f i) := by
  refine singletPos_mul hf ?_ (singletPos_mul hf ?_ (singletPos_marker hu hf)
    (singletPos_tags hu hf S)) (singletPos_pairs hu hf (emptyPos n S) (singlet_empty_nodup n S)
      (fun i hi => ?_) (singlet_empty_even hn S h))
  · rw [Finset.disjoint_left]
    intro i h1 h2
    rw [List.mem_toFinset, singlet_empty_mem] at h2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1
    omega
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  · rw [singlet_empty_mem] at hi
    omega
end Tile

/-! ### The torus -/

omit [NeZero N] [NeZero M] in
theorem singlet_right_inj (hN : 1000 ≤ N) (x : Torus N M) :
    ∀ i < 71, ∀ j < 71, right x i = right x j → i = j := by
  intro i hi j hj h
  have h1 : (i : ZMod N) = j := add_left_cancel (congrArg Prod.fst h)
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1

/-- The slot site of a tile lies in this tile, at the position of the slot. -/
theorem singlet_valSite (hN : 1000 ≤ N) {T : Cfg (Torus N M)} (hT : Tiling T)
    {p : Torus N M × Fin 6} (hp : T p.1 = 1) :
    p.1 = start T (valSite p) ∧ 64 + (p.2 : ℕ) = back T (valSite p) :=
  (site_unique hN hT (valSite p)).2 p.1 (64 + p.2) hp
    (by have := tiling_tlen_bounds T p.1; have := p.2.2; omega) rfl

theorem tileState_singlet (hN : 1000 ≤ N) (hM : 1000 ≤ M) {T : Cfg (Torus N M)} (hT : Tiling T)
    {z : Cfg (Edge N M)} (hz : Legal z) {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    spinRot u *ᵥ tileState T (coarse T z) = tileState T (coarse T z) := by
  classical
  have hdet : u.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 hu).2
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have hpar := fun x (hx : T x = 1) => occ_parity hN hM hT hz hx
  obtain ⟨e0, e1, e2, e3⟩ := ends_spec hN hM hT
  have hval := (sites_injective hN hT).1
  generalize coarse T z = a at hpar ⊢
  have hn : ∀ x, tlen T x = 70 ∨ tlen T x = 71 := fun x => by
    have := tiling_tlen_bounds T x; omega
  -- the blocks: one for each tile and one for each occupied edge
  obtain ⟨A, hA⟩ : ∃ A : Torus N M → Finset (Torus N M), ∀ x, A x =
      if T x = 1 then (singletFree (tlen T x) (occ T a x)).image (right x) else ∅ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Edge N M → Finset (Torus N M), ∀ e, B e =
      if Active T e ∧ a e = 1 then {valSite (end1 T e), valSite (end2 T e)} else ∅ :=
    ⟨_, fun _ => rfl⟩
  have memA : ∀ x v, v ∈ A x ↔ T x = 1 ∧ x = start T v ∧
      ∀ j, occ T a x j = 1 → back T v ≠ 64 + j := by
    intro x v
    rw [hA]
    split_ifs with hx
    · rw [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [singletFree_mem (hn x)] at hi
        obtain ⟨h1, h2⟩ := (site_unique hN hT (right x i)).2 x i hx hi.1 rfl
        exact ⟨hx, h1, by rw [← h2]; exact hi.2⟩
      · rintro ⟨-, h1, h2⟩
        obtain ⟨-, h3, h4⟩ := (site_unique hN hT v).1
        exact ⟨back T v, (singletFree_mem (hn x)).2 ⟨by rw [h1]; exact h3, h2⟩, by rw [h1]; exact h4⟩
    · simp [hx]
  have memB : ∀ e v, v ∈ B e ↔ (Active T e ∧ a e = 1) ∧
      (v = valSite (end1 T e) ∨ v = valSite (end2 T e)) := by
    intro e v
    rw [hB]
    split_ifs with he
    · simp [he]
    · simp [he]
  have h1 := singlet_prod (u := u) Finset.univ (A := A) (F := fun x s =>
      if T x = 1 then tileAmp (tlen T x) (occ T a x) fun i => s (right x i) else 1) (by
    intro x _ y _ hxy
    refine Finset.disjoint_left.2 fun v hx hy => hxy ?_
    exact ((memA x v).1 hx).2.1.trans ((memA y v).1 hy).2.1.symm) (by
    intro x _
    rw [hA]
    split_ifs with hx
    · exact (singletPos_tile hdet (singlet_right_inj hN x) (hn x) _ (hpar x hx)).2
    · exact singlet_const 1)
  have h2 := singlet_prod (u := u) Finset.univ (A := B) (F := fun e s =>
      if Active T e ∧ a e = 1 then
        eps (s (valSite (end1 T e))) (s (valSite (end2 T e))) / Real.sqrt 2 else 1) (by
    intro e _ e' _ hee
    refine Finset.disjoint_left.2 fun v he he' => hee ?_
    obtain ⟨⟨h3, -⟩, h4⟩ := (memB e v).1 he
    obtain ⟨⟨h5, -⟩, h6⟩ := (memB e' v).1 he'
    obtain ⟨k1, k2⟩ := e0 e h3
    obtain ⟨k3, k4⟩ := e0 e' h5
    rcases h4 with h4 | h4 <;> rcases h6 with h6 | h6
    · exact e1 _ _ h3 h5 (hval _ _ k1 k3 (h4.symm.trans h6))
    · exact absurd (hval _ _ k1 k4 (h4.symm.trans h6)) (e3 _ _ h3 h5)
    · exact absurd (hval _ _ k3 k2 (h6.symm.trans h4)) (e3 _ _ h5 h3)
    · exact e2 _ _ h3 h5 (hval _ _ k2 k4 (h4.symm.trans h6))) (by
    intro e _
    rw [hB]
    split_ifs with he
    · exact singlet_div (singlet_eps hdet fun h => e3 e e he.1 he.1
        (hval _ _ (e0 e he.1).1 (e0 e he.1).2 h)) _
    · exact singlet_const 1)
  -- a slot site is in an edge block exactly if the slot is occupied
  have h3 : Disjoint (Finset.univ.biUnion A) (Finset.univ.biUnion B) := by
    refine Finset.disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 hv'
    obtain ⟨-, h4, h5⟩ := (memA x v).1 hx
    obtain ⟨⟨h6, h7⟩, h8⟩ := (memB e v).1 he
    obtain ⟨p, hp, hpv, hpe⟩ : ∃ p : Torus N M × Fin 6, T p.1 = 1 ∧ v = valSite p ∧
        (end1 T e = p ∨ end2 T e = p) := by
      rcases h8 with h8 | h8
      · exact ⟨_, (e0 e h6).1, h8, Or.inl rfl⟩
      · exact ⟨_, (e0 e h6).2, h8, Or.inr rfl⟩
    obtain ⟨k1, k2⟩ := singlet_valSite hN hT hp
    rw [← hpv] at k1 k2
    refine h5 p.2 ?_ k2.symm
    rw [h4, ← k1, tiling_occ_edge hN hM hT a h6 hpe, h7]
  have h4 : Finset.univ.biUnion A ∪ Finset.univ.biUnion B = Finset.univ := by
    refine Finset.eq_univ_of_forall fun v => ?_
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    obtain ⟨k1, k2, k3⟩ := (site_unique hN hT v).1
    by_cases h5 : ∃ j, occ T a (start T v) j = 1 ∧ back T v = 64 + j
    · obtain ⟨j, h6, h7⟩ := h5
      have h8 : v = valSite (start T v, j) := by
        unfold valSite
        rw [← h7, k3]
      right
      by_cases h9 : ∃ e, Active T e ∧ a e = 1 ∧
          (end1 T e = (start T v, j) ∨ end2 T e = (start T v, j))
      · obtain ⟨e, h10, h11, h12⟩ := h9
        refine ⟨e, Finset.mem_univ e, (memB e v).2 ⟨⟨h10, h11⟩, ?_⟩⟩
        rcases h12 with h12 | h12
        · exact Or.inl (by rw [h12]; exact h8)
        · exact Or.inr (by rw [h12]; exact h8)
      · simp [occ, h9] at h6
    · push Not at h5
      exact Or.inl ⟨start T v, Finset.mem_univ _, (memA _ v).2 ⟨k1, rfl, h5⟩⟩
  have h5 := (singlet_mul h3 h1 h2).rot
  rw [h4, singletRot_univ] at h5
  exact h5

theorem psi_singlet (hN : 1000 ≤ N) (hM : 1000 ≤ M) (h : Fin 2 × Fin 2)
    {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    spinRot u *ᵥ psi N M h = psi N M h := by
  classical
  unfold psi
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hT : Tiling T
  · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 2
    refine Finset.sum_congr rfl fun z hz => ?_
    exact tileState_singlet hN hM hT (Finset.mem_filter.1 hz).2.1 hu
  · unfold Tiling at hT
    push Not at hT
    obtain ⟨y, hy⟩ := hT
    have h0 : (∏ y, rowVec N 70 fun x => T (x, y)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ y) (by simp [rowVec, wordAmp, hy])
    rw [h0, zero_smul, Matrix.mulVec_zero]

theorem psi_real (h : Fin 2 × Fin 2) : star (psi N M h) = psi N M h := by
  funext s
  simp only [psi, tileState, rowVec, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    star_sum, star_mul', star_prod, Complex.star_def, Complex.conj_ofReal]

end SpinLiquid
