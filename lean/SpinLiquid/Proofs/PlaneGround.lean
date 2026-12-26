-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.LocalUnique
public import SpinLiquid.Proofs.PlaneSymmetry
public import SpinLiquid.Defs.Plane

/-! # The unique frustration-free state of the infinite lattice -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

/-! ### Density matrices -/

theorem ground_trace {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ) (B : Matrix n n ℂ) :
    (Matrix.vecMulVec v (star v) * B).trace = star v ⬝ᵥ (B *ᵥ v) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec]

theorem ground_ext {f f' : PlaneState} (h : ∀ X A, f'.ev X A = f.ev X A) : f' = f := by
  have h1 : f'.ev = f.ev := funext fun X => LinearMap.ext (h X)
  cases f; cases f'
  simp only at h1
  subst h1
  rfl

/-- A state takes real values on self-adjoint operators. -/
theorem ground_real (f : PlaneState) {X : Finset Plane} {H : Op X} (hH : H.IsHermitian) :
    starRingEnd ℂ (f.ev X H) = f.ev X H := by
  have h1 : ∀ B : Op X, B.IsHermitian → starRingEnd ℂ (f.ev X (B * B)) = f.ev X (B * B) := fun B hB => by
    have h2 := f.pos X (B * B) (by
      have h3 := Matrix.posSemidef_conjTranspose_mul_self B
      rwa [hB.eq] at h3)
    exact Complex.conj_eq_iff_im.mpr (Complex.le_def.mp h2).2.symm
  have h2 : H = (1 / 4 : ℂ) • ((H + 1) * (H + 1) - (H - 1) * (H - 1)) := by
    have h3 : (H + 1) * (H + 1) - (H - 1) * (H - 1) = (4 : ℂ) • H := by
      rw [show (4 : ℂ) • H = H + H + H + H by module]
      noncomm_ring
    rw [h3, smul_smul]; norm_num
  rw [h2, map_smul, map_sub, smul_eq_mul, map_mul, map_sub, h1 _ (hH.add Matrix.isHermitian_one),
    h1 _ (hH.sub Matrix.isHermitian_one)]
  congr 1
  simp [map_ofNat]

theorem ground_star (f : PlaneState) {X : Finset Plane} (A : Op X) :
    f.ev X Aᴴ = starRingEnd ℂ (f.ev X A) := by
  have h1 := ground_real f (H := A + Aᴴ) (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm])
  have h2 := ground_real f (H := Complex.I • (A - Aᴴ)) (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I]
    module)
  rw [map_add, map_add] at h1
  rw [map_smul, map_sub, smul_eq_mul, map_mul, map_sub, Complex.conj_I] at h2
  have h3 := mul_left_cancel₀ Complex.I_ne_zero (show Complex.I *
    (-(starRingEnd ℂ (f.ev X A) - starRingEnd ℂ (f.ev X Aᴴ))) = Complex.I * (f.ev X A - f.ev X Aᴴ) by
      rw [← h2]; ring)
  linear_combination (-1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h3

/-- The density matrix of a state on a finite region. -/
noncomputable def groundDensity (f : PlaneState) (Y : Finset Plane) : Op Y := fun s t =>
  f.ev Y (Matrix.single t s 1)

theorem groundDensity_trace (f : PlaneState) {Y : Finset Plane} (B : Op Y) :
    (groundDensity f Y * B).trace = f.ev Y B := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single B]
  rw [Matrix.trace]
  simp only [map_sum, Matrix.diag_apply, Matrix.mul_apply, groundDensity]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  have h : Matrix.single t s (B t s) = B t s • Matrix.single t s (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul, mul_comm]

theorem groundDensity_pos (f : PlaneState) (Y : Finset Plane) : (groundDensity f Y).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext s t
    rw [Matrix.conjTranspose_apply, groundDensity, groundDensity, Complex.star_def, ← ground_star,
      Matrix.conjTranspose_single, star_one]
  · rw [← ground_trace, Matrix.trace_mul_comm, groundDensity_trace]
    exact f.pos _ _ (Matrix.posSemidef_vecMulVec_self_star v)

open Classical in
/-- Put a region into a larger system, with zeros on all other sites. -/
noncomputable def groundEmb {X W : Type*} (e : X → W) : Matrix (Cfg W) (Cfg X) ℂ := fun s v =>
  if s = glue e 0 v then 1 else 0

theorem groundEmb_compress {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    {e : X → W} (he : Function.Injective e) (B : Op X) :
    (groundEmb e)ᴴ * push e B * groundEmb e = B := by
  classical
  ext v v'
  rw [Matrix.mul_apply, Finset.sum_eq_single (glue e 0 v')]
  · rw [groundEmb, ite_eq_left rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single (glue e 0 v)]
    · rw [Matrix.conjTranspose_apply, groundEmb, ite_eq_left rfl, star_one, one_mul, push_of_agree,
        glue_comp he, glue_comp he]
      intro w hw
      rw [glue_of_notMem _ _ hw, glue_of_notMem _ _ hw]
    · intro s _ hs
      rw [Matrix.conjTranspose_apply, groundEmb, ite_eq_right hs, star_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro s _ hs
    rw [groundEmb, ite_eq_right hs, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A positive operator on the large system with the expectations of the state. -/
theorem ground_extend (f : PlaneState) {Y : Finset Plane} {W : Type*} [Fintype W] [DecidableEq W]
    {e : Y → W} (he : Function.Injective e) :
    ∃ D : Op W, D.PosSemidef ∧ ∀ B : Op Y, (D * push e B).trace = f.ev Y B := by
  refine ⟨groundEmb e * groundDensity f Y * (groundEmb e)ᴴ,
    (groundDensity_pos f Y).mul_mul_conjTranspose_same _, fun B => ?_⟩
  rw [Matrix.mul_assoc (groundEmb e * groundDensity f Y), Matrix.mul_assoc (groundEmb e),
    Matrix.trace_mul_comm, Matrix.mul_assoc (groundDensity f Y), groundEmb_compress he,
    groundDensity_trace]

/-! ### Positions on the torus -/

theorem ground_radius (S : Finset Plane) : ∃ R : ℕ, ∀ z ∈ S, z ∈ Box R := by
  refine ⟨∑ z ∈ S, (z.1.natAbs + z.2.natAbs), fun z hz => ?_⟩
  have h1 : z.1.natAbs + z.2.natAbs ≤ ∑ z ∈ S, (z.1.natAbs + z.2.natAbs) :=
    Finset.single_le_sum (f := fun z : Plane => z.1.natAbs + z.2.natAbs) (fun _ _ => Nat.zero_le _) hz
  rw [circuit_mem_box]
  omega

/-- The position of a region on the torus. -/
def groundPos {N M : ℕ} (x : Torus N M) (Y : Finset Plane) : Y → Torus N M := fun z => toTorus x (z : Plane)

theorem groundPos_injective {N M R : ℕ} (x : Torus N M) {Y : Finset Plane} (hY : ∀ z ∈ Y, z ∈ Box R)
    (hN : 2 * R + 1 ≤ N) (hM : 2 * R + 1 ≤ M) : Function.Injective (groundPos x Y) := by
  intro a b h
  have h1 := @toTorus_injOn R N M hN hM x ⟨a, hY a a.2⟩ ⟨b, hY b b.2⟩ h
  exact Subtype.ext (congrArg (fun p : Box R => (p : Plane)) h1)

theorem ground_term_push {N M : ℕ} [NeZero N] [NeZero M] (T : LocalTerm) (x : Torus N M) (a : Plane)
    (h : Function.Injective (groundPos x (shiftSet T.supp a))) :
    push (groundPos x _) (shiftOp a T.op) = T.onTorus (toTorus x a) := by
  rw [shiftOp, push_push (sym_shift_injective _ _) h, LocalTerm.onTorus]
  congr 1
  funext z
  change toTorus x (z.1 + a) = toTorus (toTorus x a) z.1
  rw [circuit_toTorus_add, add_comm]

/-! ### The limit of the torus ground states -/

/-- The expectation in one ground state of a sequence of tori. -/
noncomputable def groundVal {X : Finset Plane} (A : Op X) (n : ℕ) : ℂ :=
  star (psi (2 * n + 2) (2 * n + 2) 0) ⬝ᵥ
    (push (groundPos (0 : Torus (2 * n + 2) (2 * n + 2)) X) A *ᵥ psi (2 * n + 2) (2 * n + 2) 0)

theorem ground_even (n : ℕ) : Even ((2 * n + 2) * (2 * n + 2)) := ⟨(n + 1) * (2 * n + 2), by ring⟩

theorem ground_eventually (X : Finset Plane) : ∀ᶠ n : ℕ in Filter.atTop,
    Function.Injective (groundPos (0 : Torus (2 * n + 2) (2 * n + 2)) X) := by
  obtain ⟨R, hR⟩ := ground_radius X
  filter_upwards [Filter.eventually_ge_atTop R] with n hn
  exact groundPos_injective 0 hR (by omega) (by omega)

/-- The torus ground states converge to a state, which is the only frustration-free one. -/
theorem plane_ground {w K n₀ : ℕ} {t : Fin 4 → LocalTerm} (hP : ParentData w t K n₀)
    (hw : RowUnique w) : ∃ f : PlaneState, FrustrationFree (List.ofFn t) f ∧
      (∀ f', FrustrationFree (List.ofFn t) f' → f' = f) ∧
      ∀ (X : Finset Plane) (A : Op X), ∀ ε > 0, ∃ n₁ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M],
        n₁ ≤ N → n₁ ≤ M → Even (N * M) → ∀ (x : Torus N M) (p : Fin 2 × Fin 2),
          ‖star (psi N M p) ⬝ᵥ (push (fun z : X => toTorus x (z : Plane)) A *ᵥ psi N M p) -
            f.ev X A‖ ≤ ε := by
  choose a ha using local_unique hP hw
  have hconv : ∀ (X : Finset Plane) (A : Op X), ∀ ε > 0, ∃ n₁ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M],
        n₁ ≤ N → n₁ ≤ M → Even (N * M) → ∀ (x : Torus N M) (p : Fin 2 × Fin 2),
          ‖star (psi N M p) ⬝ᵥ (push (fun z : X => toTorus x (z : Plane)) A *ᵥ psi N M p) -
            a X A‖ ≤ ε := by
    intro X A ε hε
    obtain ⟨m, n₁, h⟩ := ha X A ε hε
    refine ⟨n₀ + n₁, fun N M _ _ hN hM h2 x p => ?_⟩
    have h1 := h N M (by omega) (by omega) h2 x (Matrix.vecMulVec (psi N M p) (star (psi N M p)))
      (Matrix.posSemidef_vecMulVec_self_star _) fun k z _ => by
        rw [ground_trace, hP.kills N M (by omega) (by omega) h2, dotProduct_zero]
    have h3 : (Matrix.vecMulVec (psi N M p) (star (psi N M p))).trace = 1 := by
      rw [← mul_one (Matrix.vecMulVec _ _), ground_trace, Matrix.one_mulVec,
        hP.psi_orthonormal (by omega) (by omega) h2, ite_eq_left rfl]
    rwa [ground_trace, h3, mul_one, norm_one, mul_one] at h1
  have hten : ∀ (X : Finset Plane) (A : Op X), Filter.Tendsto (groundVal A) Filter.atTop (nhds (a X A)) := by
    intro X A
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₁, hn₁⟩ := hconv X A (ε / 2) (half_pos hε)
    refine ⟨n₁, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hn₁ (2 * n + 2) (2 * n + 2) (by omega) (by omega) (ground_even n) 0 0)
      (half_lt_self hε)
  have hzero : ∀ k (b : Plane), a (shiftSet (t k).supp b) (shiftOp b (t k).op) = 0 := by
    intro k b
    refine tendsto_nhds_unique (hten _ _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ground_eventually (shiftSet (t k).supp b), Filter.eventually_ge_atTop n₀] with n h1 h2
    rw [groundVal, ground_term_push _ _ _ h1, hP.kills _ _ (by omega) (by omega) (ground_even n),
      dotProduct_zero]
  let f : PlaneState :=
    { ev := fun X =>
        { toFun := a X
          map_add' := fun A B => tendsto_nhds_unique (hten X (A + B))
            (((hten X A).add (hten X B)).congr fun n => by
              simp only [groundVal]
              rw [push_add, Matrix.add_mulVec, dotProduct_add])
          map_smul' := fun c A => tendsto_nhds_unique (hten X (c • A))
            (((hten X A).const_mul c).congr fun n => by
              simp only [groundVal]
              rw [push_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]) }
      compat := fun X Y h A => by
        refine tendsto_nhds_unique (hten Y (push (incl h) A)) ((hten X A).congr' ?_)
        filter_upwards [ground_eventually Y] with n hn
        rw [groundVal, groundVal, push_push (sym_incl_injective h) hn]
        rfl
      pos := fun X A hA => by
        refine ge_of_tendsto (hten X A) ?_
        filter_upwards [ground_eventually X] with n hn
        exact (push_posSemidef hn hA).dotProduct_mulVec_nonneg _
      one := fun X => by
        refine tendsto_nhds_unique (hten X 1) (tendsto_const_nhds.congr' ?_)
        filter_upwards [ground_eventually X, Filter.eventually_ge_atTop n₀] with n hn h2
        rw [groundVal, push_one hn, Matrix.one_mulVec,
          hP.psi_orthonormal (by omega) (by omega) (ground_even n), ite_eq_left rfl] }
  refine ⟨f, ?_, ?_, hconv⟩
  · intro T hT b
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' t T).mp hT
    exact hzero k b
  · intro f' hf'
    refine ground_ext fun X A => ?_
    change f'.ev X A = a X A
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨m, n₁, h⟩ := ha X A ε hε
    let Y : Finset Plane := X ∪ Finset.univ.biUnion fun k => (Box m).biUnion fun z => shiftSet (t k).supp z
    have hX : X ⊆ Y := Finset.subset_union_left
    have hT : ∀ k, ∀ z ∈ Box m, shiftSet (t k).supp z ⊆ Y := fun k z hz y hy =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨z, hz, hy⟩⟩)
    obtain ⟨R, hR⟩ := ground_radius Y
    let n := n₁ + R
    have he : Function.Injective (groundPos (0 : Torus (2 * n + 2) (2 * n + 2)) Y) :=
      groundPos_injective 0 hR (by omega) (by omega)
    obtain ⟨D, hD, htr⟩ := ground_extend f' he
    have h1 := h (2 * n + 2) (2 * n + 2) (by omega) (by omega) (ground_even n) 0 D hD fun k z hz => by
      have h2 : Function.Injective (groundPos (0 : Torus (2 * n + 2) (2 * n + 2)) (shiftSet (t k).supp z)) :=
        he.comp (sym_incl_injective (hT k z hz))
      rw [← ground_term_push _ _ _ h2]
      have h3 := htr (push (incl (hT k z hz)) (shiftOp z (t k).op))
      rw [push_push (sym_incl_injective _) he, f'.compat, hf' _ ((List.mem_ofFn' t _).mpr ⟨k, rfl⟩)] at h3
      exact h3
    have h4 := htr (push (incl hX) A)
    rw [push_push (sym_incl_injective _) he, f'.compat] at h4
    have h5 := htr 1
    rw [push_one he, mul_one, f'.one] at h5
    rw [h5, mul_one, norm_one, mul_one] at h1
    rw [← h4]
    exact h1

end SpinLiquid
