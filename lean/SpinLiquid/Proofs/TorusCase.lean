-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Parent
public import SpinLiquid.Proofs.Fine
public import SpinLiquid.Proofs.FineLocal
public import SpinLiquid.Proofs.Row
public import SpinLiquid.Proofs.Translations

/-! # Item 1 of the theorem -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

/-- Data shared by all three items: the row penalty, the parent terms, and their estimates. -/
structure ParentData (w : ℕ) (t : Fin 4 → LocalTerm) (K n₀ : ℕ) : Prop where
  symmetric : ∀ k, (t k).IsSymmetricProjection
  large : 1000 ≤ n₀
  fits : ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ k (x : Torus N M),
    Function.Injective fun z : (t k).supp => toTorus x (z : Plane)
  kills : ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → Even (N * M) →
    ∀ k (x : Torus N M) p, (t k).onTorus x *ᵥ psi N M p = 0
  colorable : ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → Even (N * M) →
    ∃ c : Torus N M → Fin K, Proper 80 c
  /-- every local pattern of a proper coloring occurs around every site of every large torus -/
  extend : ∀ R : ℕ, ∃ n₁ : ℕ, ∀ (N M N' M' : ℕ) [NeZero N] [NeZero M] [NeZero N'] [NeZero M'],
      n₁ ≤ N → n₁ ≤ M → n₁ ≤ N' → n₁ ≤ M' → ∀ (x : Torus N M) (x' : Torus N' M')
      (c' : Torus N' M' → Fin K), Proper 80 c' →
      ∃ c : Torus N M → Fin K, Proper 80 c ∧ ∀ z ∈ Box R, c (toTorus x z) = c' (toTorus x' z)
  dominates : ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → Even (N * M) →
    ∀ c : Torus N M → Fin K, Proper 80 c → ∀ k x,
      ((t k).onTorus x - pullBack c (refTerm (rowPen w) k x)).PosSemidef
  reference : ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → Even (N * M) →
    (∀ p q, star (phi N M p) ⬝ᵥ phi N M q = if p = q then 1 else 0) ∧
    (∀ k x p, refTerm (rowPen w) k x *ᵥ phi N M p = 0) ∧
    ((∑ k, ∑ x : Torus N M, refTerm (rowPen w) k x) - ((49 / 50 : ℝ) : ℂ) •
      (1 - ∑ p, Matrix.vecMulVec (phi N M p) (star (phi N M p)))).PosSemidef
  rowNorm : ∀ (N : ℕ) [NeZero N], n₀ ≤ N → star (rowVec N 70) ⬝ᵥ rowVec N 70 = 1

/-- The row statement on local uniqueness for the window length `w`. -/
def RowUnique (w : ℕ) : Prop :=
  ∀ (k : ℕ) (A : Op (Fin k)), ∃ a : ℂ, ∀ ε > 0, ∃ m n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
    ∀ (x : ZMod n) (D : Op (ZMod n)), D.PosSemidef →
      (∀ j : ℤ, |j| ≤ m → (D * ringTerm (rowPen w) (x + (j : ZMod n))).trace = 0) →
      ‖(D * ringTerm A x).trace - a * D.trace‖ ≤ ε * ‖D.trace‖

theorem exists_parentData : ∃ (b₀ w : ℕ) (t : Fin 4 → LocalTerm) (K n₀ : ℕ),
    GoodBlock b₀ ∧ 4 * b₀ ≤ w ∧ ParentData w t K n₀ ∧ RowUnique w := by
  obtain ⟨b₀, hb⟩ := exists_blockLen
  obtain ⟨w₀, hw₀⟩ := row_main
  let w := max w₀ (4 * b₀)
  obtain ⟨⟨n₁, hrow⟩, huniq⟩ := hw₀ w (le_max_left _ _)
  obtain ⟨hh, hh2, -⟩ := rowPen_spec w
  have href : ∀ (N M : ℕ) [NeZero N] [NeZero M], 1000 + n₁ + w ≤ N → 1000 + n₁ + w ≤ M →
      Even (N * M) → _ := fun N M _ _ hN hM h2 =>
    ref_gap (N := N) (M := M) (rowPen w) hh hh2 hrow (by omega) (by omega) (by omega) h2 (by omega)
  obtain ⟨t, K, n₂, hsymm, hext, ht⟩ := exists_parent (rowPen w) hh hh2 (m₀ := 1000 + n₁ + w)
    fun N M _ _ hN hM h2 => (href N M hN hM h2).2.1
  -- the supports fit on every large torus
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, ∀ k, ∀ z ∈ (t k).supp, |z.1| ≤ R₀ ∧ |z.2| ≤ R₀ := by
    let S : Finset Plane := Finset.univ.biUnion fun k => (t k).supp
    refine ⟨∑ z ∈ S, (z.1.natAbs + z.2.natAbs), fun k z hz => ?_⟩
    have hzS : z ∈ S := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hz⟩
    have h1 : z.1.natAbs + z.2.natAbs ≤ ∑ z ∈ S, (z.1.natAbs + z.2.natAbs) :=
      Finset.single_le_sum (f := fun z : Plane => z.1.natAbs + z.2.natAbs) (fun _ _ => Nat.zero_le _) hzS
    constructor <;> (rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega))
  refine ⟨b₀, w, t, K, 1000 + n₁ + w + 2 * n₂ + 2 * R₀ + 1, hb, le_max_right _ _, ⟨hsymm, by omega, ?_, ?_, ?_, hext, ?_, ?_, ?_⟩, huniq⟩
  · intro N M _ _ hN hM k x a b hab
    have ha := hR₀ k a a.2
    have hb := hR₀ k b b.2
    simp only [abs_le] at ha hb
    refine Subtype.ext (toTorus_inj_of_lt hab ?_ ?_) <;> rw [abs_lt] <;> constructor <;> omega
  · exact fun N M _ _ hN hM h2 => (ht N M (by omega) (by omega) h2).2.1
  · exact fun N M _ _ hN hM h2 => (ht N M (by omega) (by omega) h2).2.2.1
  · exact fun N M _ _ hN hM h2 => (ht N M (by omega) (by omega) h2).2.2.2
  · exact fun N M _ _ hN hM h2 => href N M (by omega) (by omega) h2
  · exact fun N _ hN => (hrow N (by omega)).1

/-! ### Linear algebra of the four states -/

theorem linearIndependent_of_orthonormal {n ι : Type*} [Fintype n] [DecidableEq ι] {v : ι → n → ℂ}
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) : LinearIndependent ℂ v := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h1 := congrArg (fun x => star (v i) ⬝ᵥ x) hg
  simp only [dotProduct_sum, dotProduct_smul, hv, dotProduct_zero, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at h1
  rwa [Finset.sum_ite_eq, ite_eq_left hi] at h1

/-- The eigenspace of a map that exchanges two pairs of independent vectors. -/
theorem finrank_exchange {V : Type*} [AddCommGroup V] [Module ℂ V] {x : Fin 2 × Fin 2 → V}
    (hx : LinearIndependent ℂ x) (T : V →ₗ[ℂ] V) (hT : ∀ a b, T (x (a, b)) = x (a + 1, b))
    {e : ℂ} (he : e * e = 1) {S : Submodule ℂ V}
    (hS : ∀ v, v ∈ S ↔ v ∈ Submodule.span ℂ (Set.range x) ∧ T v = e • v) :
    Module.finrank ℂ S = 2 := by
  let y : Fin 2 → V := fun b => x (0, b) + e • x (1, b)
  have hy : LinearIndependent ℂ y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have h1 := Fintype.linearIndependent_iff.mp hx (fun p => if p.1 = 0 then g p.2 else e * g p.2) (by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [ite_true, one_ne_zero, ite_false]
      rw [← hg, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_add, smul_smul, mul_comm e]) (0, b)
    simpa using h1
  have hSy : S = Submodule.span ℂ (Set.range y) := by
    apply le_antisymm
    · intro v hv
      obtain ⟨h1, h2⟩ := (hS v).mp hv
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h1
      have h3 : ∑ p, (c (p.1 + 1, p.2) - e * c p) • x p = 0 := by
        rw [map_sum, Finset.smul_sum] at h2
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        simp only [map_smul, smul_smul] at h2
        rw [← h2]
        have e0 : (0 : Fin 2) + 1 = 1 := rfl
        have e1 : (1 : Fin 2) + 1 = 0 := rfl
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hT, e0, e1]
        abel
      have h4 := Fintype.linearIndependent_iff.mp hx _ h3
      have h5 : ∀ b, c (1, b) = e * c (0, b) := fun b => sub_eq_zero.mp (h4 (0, b))
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Submodule.sum_mem _ fun b _ => ?_
      have h6 : c (0, b) • x (0, b) + c (1, b) • x (1, b) = c (0, b) • y b := by
        rw [h5, smul_add, smul_smul, mul_comm e]
      rw [h6]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      refine (hS _).mpr ⟨Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)), ?_⟩
      rw [map_add, map_smul, hT, hT, smul_add, smul_smul, he, one_smul]
      exact add_comm _ _
  rw [hSy, finrank_span_eq_card hy, Fintype.card_fin]

/-- Translation as a linear map. -/
def translateL {N M : ℕ} (a : Torus N M) : Vec (Torus N M) →ₗ[ℂ] Vec (Torus N M) where
  toFun := translate a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section torus
variable {N M : ℕ} [NeZero N] [NeZero M]

theorem torusHam_ofFn (t : Fin 4 → LocalTerm) :
    torusHam (List.ofFn t) N M = ∑ k, ∑ x : Torus N M, (t k).onTorus x := by
  rw [torusHam, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The projection on the span of the four states. -/
noncomputable def psiProj (N M : ℕ) [NeZero N] [NeZero M] : Op (Torus N M) :=
  ∑ p, Matrix.vecMulVec (psi N M p) (star (psi N M p))

theorem pullBack_sub {K : ℕ} (c : Torus N M → Fin K) (A B : Op (Reg N M)) :
    pullBack c (A - B) = pullBack c A - pullBack c B := by
  rw [pullBack, pullBack, pullBack, Matrix.mul_sub, Matrix.sub_mul]

theorem pullBack_smul {K : ℕ} (c : Torus N M → Fin K) (a : ℂ) (A : Op (Reg N M)) :
    pullBack c (a • A) = a • pullBack c A := by
  rw [pullBack, pullBack, Matrix.mul_smul, Matrix.smul_mul]

theorem pullBack_sum {K : ℕ} {ι : Type*} (c : Torus N M → Fin K) (s : Finset ι)
    (A : ι → Op (Reg N M)) : pullBack c (∑ i ∈ s, A i) = ∑ i ∈ s, pullBack c (A i) := by
  simp only [pullBack, Matrix.mul_sum, Matrix.sum_mul]

variable {w : ℕ} {t : Fin 4 → LocalTerm} {K n₀ : ℕ}

theorem ParentData.psi_orthonormal (hP : ParentData w t K n₀) (hN : n₀ ≤ N) (hM : n₀ ≤ M)
    (h2 : Even (N * M)) (p q : Fin 2 × Fin 2) :
    star (psi N M p) ⬝ᵥ psi N M q = if p = q then 1 else 0 := by
  have hl := hP.large
  obtain ⟨c, hc⟩ := hP.colorable N M hN hM h2
  rw [← (hP.reference N M hN hM h2).1 p q, ← decode_psi (by omega) (by omega) c p,
    ← decode_psi (by omega) (by omega) c q, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, decode_isometry (by omega) (by omega), Matrix.one_mulVec]

/-- The gap estimate on the physical spins. -/
theorem ParentData.bound (hP : ParentData w t K n₀) (hN : n₀ ≤ N) (hM : n₀ ≤ M)
    (h2 : Even (N * M)) : (torusHam (List.ofFn t) N M -
      ((49 / 50 : ℝ) : ℂ) • (1 - psiProj N M)).PosSemidef := by
  have hl := hP.large
  obtain ⟨c, hc⟩ := hP.colorable N M hN hM h2
  have h1 : (∑ k, ∑ x : Torus N M, ((t k).onTorus x - pullBack c (refTerm (rowPen w) k x))).PosSemidef :=
    Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_sum _ fun x _ => hP.dominates N M hN hM h2 c hc k x
  have h3 := (hP.reference N M hN hM h2).2.2.conjTranspose_mul_mul_same (decode c)
  have h4 : (decode c)ᴴ * ((∑ k, ∑ x : Torus N M, refTerm (rowPen w) k x) - ((49 / 50 : ℝ) : ℂ) •
      (1 - ∑ p, Matrix.vecMulVec (phi N M p) (star (phi N M p)))) * decode c =
      (∑ k, ∑ x : Torus N M, pullBack c (refTerm (rowPen w) k x)) -
        ((49 / 50 : ℝ) : ℂ) • (1 - psiProj N M) := by
    change pullBack c _ = _
    rw [pullBack_sub, pullBack_smul, pullBack_sub, pullBack_sum, pullBack_sum, psiProj]
    congr 2
    · funext k
      exact pullBack_sum c _ _
    · congr 1
      · rw [pullBack, Matrix.mul_one, decode_isometry (by omega) (by omega)]
      · refine Finset.sum_congr rfl fun p _ => ?_
        have h5 : (decode c)ᴴ *ᵥ phi N M p = psi N M p := by
          rw [← decode_psi (by omega) (by omega) c p, Matrix.mulVec_mulVec,
            decode_isometry (by omega) (by omega), Matrix.one_mulVec]
        have h6 : star (phi N M p) ᵥ* decode c = star (psi N M p) := by
          rw [← h5, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        rw [pullBack, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, h5, h6]
  rw [h4] at h3
  have h7 := h1.add h3
  rw [torusHam_ofFn]
  convert h7 using 1
  simp only [Finset.sum_sub_distrib]
  abel

theorem ParentData.selfAdjoint (hP : ParentData w t K n₀) :
    (torusHam (List.ofFn t) N M).IsHermitian := by
  rw [torusHam_ofFn, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ => push_isHermitian _ (hP.symmetric k).selfAdjoint

theorem ParentData.ham_psi (hP : ParentData w t K n₀) (hN : n₀ ≤ N) (hM : n₀ ≤ M)
    (h2 : Even (N * M)) (p : Fin 2 × Fin 2) : torusHam (List.ofFn t) N M *ᵥ psi N M p = 0 := by
  rw [torusHam_ofFn, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun x _ => hP.kills N M hN hM h2 k x p

/-- The zero space, the projection onto it, and the spectrum. -/
theorem ParentData.spectral (hP : ParentData w t K n₀) (hN : n₀ ≤ N) (hM : n₀ ≤ M)
    (h2 : Even (N * M)) :
    zeroSpace (torusHam (List.ofFn t) N M) = Submodule.span ℂ (Set.range (psi N M)) ∧
    IsZeroProjection (torusHam (List.ofFn t) N M) (psiProj N M) ∧
    ∀ r ∈ spectrum ℝ (torusHam (List.ofFn t) N M), r = 0 ∨ (49 / 50 : ℝ) ≤ r := by
  obtain ⟨h1, h3, h4⟩ := sum_projection (hP.psi_orthonormal hN hM h2)
  have hHP : torusHam (List.ofFn t) N M * psiProj N M = 0 := by
    rw [psiProj, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Matrix.mul_vecMulVec, hP.ham_psi hN hM h2, Matrix.zero_vecMulVec]
  obtain ⟨h5, h6⟩ := gap_of_bound (by norm_num) hP.selfAdjoint h1 h3 hHP (hP.bound hN hM h2)
  have h7 : ∀ v, v ∈ zeroSpace (torusHam (List.ofFn t) N M) ↔ psiProj N M *ᵥ v = v := fun v => by
    rw [zeroSpace, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact h5 v
  exact ⟨Submodule.ext fun v => (h7 v).trans (h4 v), ⟨h1, h3, fun v => (h7 v).symm⟩, h6⟩

/-- Matrix elements of a local operator between the four states. -/
theorem ParentData.elements {d n₁ : ℕ} (hP : ParentData w t K n₀) (hN : n₀ ≤ N) (hM : n₀ ≤ M)
    (h2 : Even (N * M)) (hd : ∀ (N M : ℕ) [NeZero N] [NeZero M], n₁ ≤ N → n₁ ≤ M →
      ∀ c : Torus N M → Fin K, Proper 80 c → ∀ (S : Set (Torus N M)) (A : Op (Reg N M)),
        IsLocal {p | p.1 ∈ S} A → IsLocal (thicken d S) (circuit gate c * A * (circuit gate c)ᴴ))
    (hN1 : n₁ ≤ N) (hM1 : n₁ ≤ M) {S : Set (Torus N M)} {A : Op (Torus N M)} (hA : IsLocal S A)
    (x₀ : ZMod N) (y₀ : ZMod M)
    (hS : ∀ y ∈ S, ∀ z ∈ Box d, (toTorus y z).1 ≠ x₀ ∧ (toTorus y z).1 ≠ x₀ + 1 ∧
      (toTorus y z).2 ≠ y₀ ∧ (toTorus y z).2 ≠ y₀ + 1) :
    ∃ a : ℂ, ∀ p q, star (psi N M p) ⬝ᵥ (A *ᵥ psi N M q) = if p = q then a else 0 := by
  classical
  have hl := hP.large
  obtain ⟨c, hc⟩ := hP.colorable N M hN hM h2
  have hinj : Function.Injective fun v : Torus N M => ((v, 0) : Reg N M) := fun a b h =>
    (Prod.ext_iff.mp h).1
  have hA' : IsLocal {p : Reg N M | p.1 ∈ S} (push (fun v => ((v, 0) : Reg N M)) A) := by
    obtain ⟨B, rfl⟩ := hA
    rw [push_push Subtype.val_injective hinj]
    refine (isLocal_push (hinj.comp Subtype.val_injective) B).mono ?_
    rintro _ ⟨v, rfl⟩
    exact v.2
  have h3 := hd N M hN1 hM1 c hc S _ hA'
  obtain ⟨a, ha⟩ := ref_indistinguishable (by omega) (by omega) h2 (hP.rowNorm N hN) x₀ y₀
    (h3.mono (by
      rintro ⟨r, i⟩ ⟨y, hy, z, hz, hr⟩
      simp only at hr
      subst hr
      exact hS y hy z hz))
  refine ⟨a, fun p q => ?_⟩
  rw [← ha p q, ← decode_psi (by omega) (by omega) c p, ← decode_psi (by omega) (by omega) c q]
  have h4 : circuit gate c * push (fun v => ((v, 0) : Reg N M)) A * (circuit gate c)ᴴ * decode c =
      decode c * A := by
    rw [decode, Matrix.mul_assoc, ← Matrix.mul_assoc (circuit gate c)ᴴ,
      (circuit_unitary (by omega) (by omega) c).1, Matrix.one_mul, Matrix.mul_assoc, push_spin_adjoin,
      Matrix.mul_assoc]
  rw [Matrix.mulVec_mulVec, h4, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, decode_isometry (by omega) (by omega), Matrix.one_mulVec]

theorem ofNat_two_odd {n : ℕ} (h : Odd n) : Fin.ofNat 2 n = 1 := by
  obtain ⟨k, rfl⟩ := h
  apply Fin.ext
  simp [Fin.ofNat, Nat.add_mod]

theorem ofNat_two_even {n : ℕ} (h : Even n) : Fin.ofNat 2 n = 0 := by
  obtain ⟨k, rfl⟩ := h
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_zero]
  omega

/-- Item 1 of the theorem from the shared data. -/
theorem ParentData.torus (hP : ParentData w t K n₀) : ∃ n₁ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M],
    n₁ ≤ N → n₁ ≤ M → Even (N * M) → TorusLiquid (List.ofFn t) N M := by
  obtain ⟨u, hu, hgate⟩ := gate_eq_push
  obtain ⟨d, n₂, hd⟩ := planeCircuit_thicken K 80 u
    fun k => by rw [(hu k).1]; exact ⟨(hu k).2, (hu k).2⟩
  have hl := hP.large
  have hd' : ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ + n₂ ≤ N → n₀ + n₂ ≤ M →
      ∀ c : Torus N M → Fin K, Proper 80 c → ∀ (S : Set (Torus N M)) (A : Op (Reg N M)),
        IsLocal {p | p.1 ∈ S} A →
        IsLocal (thicken d S) (circuit gate c * A * (circuit gate c)ᴴ) := by
    intro N M _ _ hN hM c hc S A hA
    rw [circuit_eq_plane (hgate N M (by omega) (by omega)) c]
    exact hd N M (by omega) (by omega) c hc S A hA
  refine ⟨n₀ + n₂ + 4 * d + 10, fun N M _ _ hN hM h2 => ?_⟩
  obtain ⟨hzero, hproj, hgap⟩ := hP.spectral (N := N) (M := M) (by omega) (by omega) h2
  have horth := hP.psi_orthonormal (N := N) (M := M) (by omega) (by omega) h2
  have hli := linearIndependent_of_orthonormal horth
  have hmem : ∀ p q : ℂ, ∀ v, v ∈ momentumSpace (torusHam (List.ofFn t) N M) p q ↔
      v ∈ Submodule.span ℂ (Set.range (psi N M)) ∧ translate (1, 0) v = p • v ∧
        translate (0, 1) v = q • v := fun p q v => by rw [← hzero]; rfl
  -- a map that fixes the four states fixes their span
  have hfix : ∀ T : Vec (Torus N M) →ₗ[ℂ] Vec (Torus N M), (∀ p, T (psi N M p) = psi N M p) →
      ∀ v ∈ Submodule.span ℂ (Set.range (psi N M)), T v = v := by
    intro T hT v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact hT p
    | zero => exact map_zero T
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, hx]
  refine ⟨?_, ?_, ?_, hP.selfAdjoint, hgap, ⟨psiProj N M, hproj, ?_⟩, ?_, ?_⟩
  · intro h hh x
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' t h).mp hh
    exact hP.fits N M (by omega) (by omega) k x
  · rw [hzero, finrank_span_eq_card hli]
    rfl
  · intro v hv u hu
    rw [hzero] at hv
    exact hfix (Matrix.mulVecLin (spinRot u))
      (fun p => psi_singlet (by omega) (by omega) p hu) v hv
  · intro a b ha hb x A
    have hin : Function.Injective (boxAt x a b) := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have := toTorus_inj_of_lt h (by rw [abs_lt]; constructor <;> simp only <;> omega)
        (by rw [abs_lt]; constructor <;> simp only <;> omega)
      simp only [Prod.mk.injEq, Nat.cast_inj] at this
      exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
    obtain ⟨c, hc⟩ := hP.elements (by omega) (by omega) h2 hd' (by omega) (by omega)
      (isLocal_push hin A) (x.1 + ((a + d : ℕ) : ℤ)) (x.2 + ((b + d : ℕ) : ℤ)) (by
        rintro _ ⟨⟨i, j⟩, rfl⟩ z hz
        rw [mem_box] at hz
        have hi := i.2
        have hj := j.2
        simp only [boxAt, toTorus, add_assoc, ne_eq, add_right_inj, ← Int.cast_add]
        have key : ∀ (n : ℕ) (a b : ℤ), |b - a| < n → a ≠ b → ((a : ℤ) : ZMod n) ≠ (b : ZMod n) :=
          fun n a b h1 h2 h3 => h2 (intCast_inj_of_lt h3 h1)
        have h1 : (1 : ZMod N) = ((1 : ℤ) : ZMod N) := by simp
        have h1' : (1 : ZMod M) = ((1 : ℤ) : ZMod M) := by simp
        rw [h1, h1', ← Int.cast_add, ← Int.cast_add]
        refine ⟨key N _ _ ?_ ?_, key N _ _ ?_ ?_, key M _ _ ?_ ?_, key M _ _ ?_ ?_⟩ <;>
          first
          | (rw [abs_lt]; constructor <;> push_cast <;> omega)
          | (push_cast; omega))
    refine ⟨c, ?_⟩
    have h5 : ∀ p q, Matrix.vecMulVec (psi N M p) (star (psi N M p)) * push (boxAt x a b) A *
        Matrix.vecMulVec (psi N M q) (star (psi N M q)) =
          if p = q then c • Matrix.vecMulVec (psi N M p) (star (psi N M p)) else 0 := by
      intro p q
      rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, hc p q]
      split_ifs with hpq
      · subst hpq
        ext s r; simp [Matrix.vecMulVec_apply]; ring
      · ext s r; simp [Matrix.vecMulVec_apply]
    rw [psiProj, Matrix.sum_mul, Matrix.sum_mul]
    simp only [Matrix.mul_sum, h5, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.smul_sum]
  · intro hMo
    have hNe : Even N := (Nat.even_mul.mp h2).resolve_right (Nat.not_even_iff_odd.mpr hMo)
    have hT1 : ∀ a b, translateL (1, 0) (psi N M (a, b)) = psi N M (a + 1, b) := fun a b => by
      have := translate_psi_fst (N := N) (M := M) (by omega) (by omega) (a, b)
      rwa [ofNat_two_odd hMo] at this
    have hT2 : ∀ p, translateL (0, 1) (psi N M p) = psi N M p := fun p => by
      have := translate_psi_snd (N := N) (M := M) (by omega) (by omega) p
      rwa [ofNat_two_even hNe, add_zero] at this
    have hS : ∀ e : ℂ, ∀ v, v ∈ momentumSpace (torusHam (List.ofFn t) N M) e 1 ↔
        v ∈ Submodule.span ℂ (Set.range (psi N M)) ∧ translateL (1, 0) v = e • v := fun e v => by
      rw [hmem]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by rw [one_smul]; exact hfix _ hT2 v h.1⟩⟩
    exact ⟨finrank_exchange hli _ hT1 (by norm_num) (hS 1),
      finrank_exchange hli _ hT1 (by norm_num) (hS (-1))⟩
  · intro hNo
    have hMe : Even M := (Nat.even_mul.mp h2).resolve_left (Nat.not_even_iff_odd.mpr hNo)
    have hT2 : ∀ a b, translateL (0, 1) (psi N M (b, a)) = psi N M (b, a + 1) := fun a b => by
      have := translate_psi_snd (N := N) (M := M) (by omega) (by omega) (b, a)
      rwa [ofNat_two_odd hNo] at this
    have hT1 : ∀ p, translateL (1, 0) (psi N M p) = psi N M p := fun p => by
      have := translate_psi_fst (N := N) (M := M) (by omega) (by omega) p
      rwa [ofNat_two_even hMe, add_zero] at this
    have hli' : LinearIndependent ℂ fun p : Fin 2 × Fin 2 => psi N M p.swap :=
      hli.comp Prod.swap Prod.swap_injective
    have hr : Set.range (fun p : Fin 2 × Fin 2 => psi N M p.swap) = Set.range (psi N M) :=
      (Equiv.prodComm (Fin 2) (Fin 2)).surjective.range_comp (psi N M)
    have hS : ∀ e : ℂ, ∀ v, v ∈ momentumSpace (torusHam (List.ofFn t) N M) 1 e ↔
        v ∈ Submodule.span ℂ (Set.range fun p : Fin 2 × Fin 2 => psi N M p.swap) ∧
          translateL (0, 1) v = e • v := fun e v => by
      rw [hmem, hr]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [one_smul]; exact hfix _ hT1 v h.1, h.2⟩⟩
    exact ⟨finrank_exchange hli' _ hT2 (by norm_num) (hS 1),
      finrank_exchange hli' _ hT2 (by norm_num) (hS (-1))⟩
end torus

theorem torus_liquid : ∃ terms : List LocalTerm, (∀ h ∈ terms, h.IsSymmetricProjection) ∧
    ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → Even (N * M) →
      TorusLiquid terms N M := by
  obtain ⟨-, w, t, K, n₀, -, -, hP, -⟩ := exists_parentData
  refine ⟨List.ofFn t, fun h hh => ?_, hP.torus⟩
  obtain ⟨k, rfl⟩ := (List.mem_ofFn' t h).mp hh
  exact hP.symmetric k

end SpinLiquid
