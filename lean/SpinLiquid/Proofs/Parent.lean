-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.LinAlg
public import SpinLiquid.Proofs.CircuitLocal
public import SpinLiquid.Proofs.GateLocal
public import SpinLiquid.Proofs.Decoder
public import SpinLiquid.Proofs.Singlets

/-! # From the decoder to finitely many symmetric projections -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

/-- The decoder followed the inclusion of clean bits, as one isometry. -/
noncomputable def decode {N M : ℕ} [NeZero N] [NeZero M] {K : ℕ} (c : Torus N M → Fin K) :
    Matrix (Cfg (Reg N M)) (Cfg (Torus N M)) ℂ := circuit gate c * adjoin (Torus N M)

/-- An operator on the enlarged system, pulled back to the physical spins by the decoder. -/
noncomputable def pullBack {N M : ℕ} [NeZero N] [NeZero M] {K : ℕ} (c : Torus N M → Fin K)
    (A : Op (Reg N M)) : Op (Torus N M) := (decode c)ᴴ * A * decode c

/-! ### Projections and invariant subspaces -/

section proj
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem projection_mul_of_range {P C : Matrix n n ℂ} (h : ∀ v, P *ᵥ (C *ᵥ v) = C *ᵥ v) : P * C = C :=
  ext_mulVec fun v => by rw [← Matrix.mulVec_mulVec, h]

theorem projection_unique {P Q : Matrix n n ℂ} (hP : P.IsHermitian) (hP2 : P * P = P)
    (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) (h : ∀ v, P *ᵥ v = v ↔ Q *ᵥ v = v) : P = Q := by
  have h1 : P * Q = Q := projection_mul_of_range fun v =>
    (h _).mpr (by rw [Matrix.mulVec_mulVec, hQ2])
  have h2 : Q * P = P := projection_mul_of_range fun v =>
    (h _).mp (by rw [Matrix.mulVec_mulVec, hP2])
  have h3 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, hP.eq, hQ.eq, h2] at h3
  exact h3

/-- A projection commutes with an operator that leaves its range invariant together with its
adjoint. -/
theorem projection_commute {P S : Matrix n n ℂ} (hP : P.IsHermitian)
    (h1 : ∀ v, P *ᵥ v = v → P *ᵥ (S *ᵥ v) = S *ᵥ v)
    (h2 : ∀ v, P *ᵥ v = v → P *ᵥ (Sᴴ *ᵥ v) = Sᴴ *ᵥ v) (hP2 : P * P = P) : S * P = P * S := by
  have e1 : P * (S * P) = S * P := projection_mul_of_range fun v => by
    rw [← Matrix.mulVec_mulVec]
    exact h1 _ (by rw [Matrix.mulVec_mulVec, hP2])
  have e2 : P * (Sᴴ * P) = Sᴴ * P := projection_mul_of_range fun v => by
    rw [← Matrix.mulVec_mulVec]
    exact h2 _ (by rw [Matrix.mulVec_mulVec, hP2])
  have e3 := congrArg Matrix.conjTranspose e2
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.eq,
    mul_assoc, e1] at e3
  exact e3

theorem projection_kills {P : Matrix n n ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) {w : n → ℂ}
    (h : ∀ v, P *ᵥ v = v → star w ⬝ᵥ v = 0) : P *ᵥ w = 0 := by
  have h1 := h (P *ᵥ w) (by rw [Matrix.mulVec_mulVec, hP2])
  rw [norm_sq_projection hP hP2] at h1
  exact dotProduct_star_self_eq_zero.mp h1
end proj

/-! ### The local space orthogonal to all ground states -/

/-- The position of the box of radius `R` around `x`. -/
def boxPos (R : ℕ) {N M : ℕ} (x : Torus N M) : Box R → Torus N M := fun z => toTorus x (z : Plane)

/-- The vectors on a box that are orthogonal to every slice of every ground state on every torus
of even area with periods at least `m`. -/
def parentSpace (R m : ℕ) : Submodule ℂ (Vec (Box R)) where
  carrier := {v | ∀ (N M : ℕ) [NeZero N] [NeZero M], m ≤ N → m ≤ M → Even (N * M) →
    ∀ (x : Torus N M) (p : Fin 2 × Fin 2) (s : Cfg (Torus N M)),
      star (fun r => psi N M p (glue (boxPos R x) s r)) ⬝ᵥ v = 0}
  zero_mem' := fun N M _ _ _ _ _ x p s => dotProduct_zero _
  add_mem' := fun hv hw N M _ _ h1 h2 h3 x p s => by
    rw [dotProduct_add, hv N M h1 h2 h3, hw N M h1 h2 h3, add_zero]
  smul_mem' := fun c v hv N M _ _ h1 h2 h3 x p s => by
    rw [dotProduct_smul, hv N M h1 h2 h3, smul_zero]

/-- The orthogonal projection onto that space. -/
noncomputable def parentOp (R m : ℕ) : Op (Box R) := (exists_projection (parentSpace R m)).choose

/-- The projection as a local term. -/
noncomputable def parentTerm (R m : ℕ) : LocalTerm where
  supp := Box R
  op := parentOp R m

theorem parentOp_spec (R m : ℕ) : (parentOp R m).IsHermitian ∧
    parentOp R m * parentOp R m = parentOp R m ∧
    ∀ v, parentOp R m *ᵥ v = v ↔ v ∈ parentSpace R m :=
  (exists_projection (parentSpace R m)).choose_spec

theorem boxPos_injective {R N M : ℕ} (hN : 2 * R + 1 ≤ N) (hM : 2 * R + 1 ≤ M) (x : Torus N M) :
    Function.Injective (boxPos R x) := toTorus_injOn R hN hM x

theorem parentTerm_kills {R m N M : ℕ} [NeZero N] [NeZero M] (hN : m ≤ N) (hM : m ≤ M)
    (hRN : 2 * R + 1 ≤ N) (hRM : 2 * R + 1 ≤ M) (h2 : Even (N * M)) (x : Torus N M)
    (p : Fin 2 × Fin 2) : (parentTerm R m).onTorus x *ᵥ psi N M p = 0 := by
  obtain ⟨h1, h3, h4⟩ := parentOp_spec R m
  refine (push_mulVec_eq_zero (f := boxPos R x) (boxPos_injective hRN hRM x) _ _).mpr fun s => ?_
  exact projection_kills h1 h3 fun v hv => (h4 v).mp hv N M hN hM h2 x p s

/-- Membership in terms of the rank-one operator of a vector. -/
theorem mem_parentSpace {R m : ℕ} (hm : 2 * R + 1 ≤ m) {v : Vec (Box R)} : v ∈ parentSpace R m ↔
    ∀ (N M : ℕ) [NeZero N] [NeZero M], m ≤ N → m ≤ M → Even (N * M) →
      ∀ (x : Torus N M) (p : Fin 2 × Fin 2),
        push (boxPos R x) (Matrix.vecMulVec v (star v)) *ᵥ psi N M p = 0 := by
  have hstar : ∀ a b : Vec (Box R), star a ⬝ᵥ b = 0 ↔ star b ⬝ᵥ a = 0 := fun a b => by
    rw [← star_eq_zero, Matrix.star_dotProduct, star_star]
  refine forall₄_congr fun N M _ _ => forall₃_congr fun hN hM h2 => forall₂_congr fun x p => ?_
  rw [push_mulVec_eq_zero (boxPos_injective (hm.trans hN) (hm.trans hM) x)]
  refine forall_congr' fun s => ?_
  rw [hstar, Matrix.vecMulVec_mulVec]
  constructor
  · intro h
    rw [h]; ext; simp
  · intro h
    by_cases hv : v = 0
    · subst hv; simp
    · obtain ⟨r, hr⟩ := Function.ne_iff.mp hv
      have h1 := congrFun h r
      simp only [Pi.smul_apply, Pi.zero_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h1
      exact (mul_eq_zero.mp h1).resolve_left hr

theorem parentSpace_rotation {R m : ℕ} (hm : 2 * R + 1 ≤ m) (hm2 : 1000 ≤ m)
    {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) {v : Vec (Box R)}
    (hv : v ∈ parentSpace R m) : spinRot u *ᵥ v ∈ parentSpace R m := by
  rw [mem_parentSpace hm] at hv ⊢
  intro N M _ _ hN hM h2 x p
  have h1 : Matrix.vecMulVec (spinRot u *ᵥ v) (star (spinRot u *ᵥ v)) =
      spinRot u * Matrix.vecMulVec v (star v) * (spinRot u)ᴴ := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  have hs := psi_singlet (hm2.trans hN) (hm2.trans hM) p hu
  rw [h1]
  conv_lhs => rw [← hs]
  rw [Matrix.mulVec_mulVec, ← spinRot_mul_push (boxPos_injective (hm.trans hN) (hm.trans hM) x) _ hu,
    ← Matrix.mulVec_mulVec, hv N M hN hM h2, Matrix.mulVec_zero]

theorem conjTranspose_mem {u : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : uᴴ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hu ⊢
  exact ⟨Unitary.star_mem hu.1, by rw [Matrix.det_conjTranspose, hu.2, star_one]⟩

theorem flipY_mem : flipY ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [flipY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [flipY, Matrix.det_fin_two]

theorem parentTerm_symmetric {R m : ℕ} (hm : 2 * R + 1 ≤ m) (hm2 : 1000 ≤ m) :
    (parentTerm R m).IsSymmetricProjection := by
  obtain ⟨h1, h3, h4⟩ := parentOp_spec R m
  have hrot : ∀ u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      spinRot u * parentOp R m = parentOp R m * spinRot u := by
    intro u hu
    refine projection_commute h1 (fun v hv => ?_) (fun v hv => ?_) h3
    · exact (h4 _).mpr (parentSpace_rotation hm hm2 hu ((h4 v).mp hv))
    · rw [← spinRot_conjTranspose]
      exact (h4 _).mpr (parentSpace_rotation hm hm2 (conjTranspose_mem hu) ((h4 v).mp hv))
  have hreal : (parentOp R m).map (starRingEnd ℂ) = parentOp R m := by
    have hmv : ∀ v, (parentOp R m).map (starRingEnd ℂ) *ᵥ v = star (parentOp R m *ᵥ star v) := by
      intro v
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', star_star,
        Matrix.map_apply]
      rfl
    have hconj : ∀ v, v ∈ parentSpace R m → star v ∈ parentSpace R m := by
      intro v hv N M _ _ hN hM h2 x p s
      have h5 := hv N M hN hM h2 x p s
      have h6 : star (fun r => psi N M p (glue (boxPos R x) s r)) =
          fun r => psi N M p (glue (boxPos R x) s r) := by
        funext r
        exact congrFun (psi_real p) _
      rw [h6] at h5 ⊢
      conv_lhs => rw [← h6]
      rw [Matrix.star_dotProduct_star, dotProduct_comm, h5, star_zero]
    refine projection_unique ?_ ?_ h1 h3 fun v => ?_
    · ext i j
      have := congrFun (congrFun h1 i) j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply] at this ⊢
      rw [← this]; simp
    · rw [← Matrix.map_mul, h3]
    · rw [hmv, h4]
      constructor
      · intro h
        have h5 : parentOp R m *ᵥ star v = star v := by
          have := congrArg star h
          rwa [star_star] at this
        have := hconj _ ((h4 _).mp h5)
        rwa [star_star] at this
      · intro h
        rw [(h4 _).mpr (hconj v h), star_star]
  have h9 : spinRot flipY * (parentOp R m).map (starRingEnd ℂ) = parentOp R m * spinRot flipY := by
    rw [hreal]
    exact hrot _ flipY_mem
  exact ⟨h1, h3, hrot, h9⟩

/-! ### The decoder is an isometry, and pulled back terms are local -/

theorem circuit_eq_plane {u : Fin 7 → Op (Box 80 × Fin 4)} {N M K : ℕ} [NeZero N] [NeZero M]
    (hu : ∀ k (x : Torus N M), gate k x = push (place 80 x) (u k)) (c : Torus N M → Fin K) :
    circuit gate c = planeCircuit u c := by
  have : (gate : Fin 7 → Torus N M → Op (Reg N M)) = fun k x => push (place 80 x) (u k) :=
    funext fun k => funext fun x => hu k x
  rw [planeCircuit, ← this]

theorem circuit_unitary {N M K : ℕ} [NeZero N] [NeZero M] (hN : 1000 ≤ N) (hM : 1000 ≤ M)
    (c : Torus N M → Fin K) :
    (circuit gate c)ᴴ * circuit gate c = 1 ∧ circuit gate c * (circuit gate c)ᴴ = 1 := by
  obtain ⟨u, hu, hgate⟩ := gate_eq_push
  rw [circuit_eq_plane (hgate N M hN hM) c]
  exact planeCircuit_unitary u (fun k => by rw [(hu k).1]; exact ⟨(hu k).2, (hu k).2⟩)
    (by omega) (by omega) c

theorem decode_isometry {N M K : ℕ} [NeZero N] [NeZero M] (hN : 1000 ≤ N) (hM : 1000 ≤ M)
    (c : Torus N M → Fin K) : (decode c)ᴴ * decode c = 1 := by
  rw [decode, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (circuit gate c)ᴴ,
    (circuit_unitary hN hM c).1, Matrix.one_mul, adjoin_isometry]

theorem decode_psi {N M K : ℕ} [NeZero N] [NeZero M] (hN : 1000 ≤ N) (hM : 1000 ≤ M)
    (c : Torus N M → Fin K) (p : Fin 2 × Fin 2) : decode c *ᵥ psi N M p = phi N M p := by
  rw [decode, ← Matrix.mulVec_mulVec, decoder_psi hN hM]

/-- Four symmetric projections whose translates annihilate the four states on all large tori and
dominate the compressed reference terms, for every schedule. -/
theorem exists_parent {w : ℕ} (h : Op (Fin w)) (hh : h.IsHermitian) (hh2 : h * h = h)
    {m₀ : ℕ} (hrow : ∀ (N M : ℕ) [NeZero N] [NeZero M], m₀ ≤ N → m₀ ≤ M → Even (N * M) →
      ∀ k x p, refTerm h k x *ᵥ phi N M p = 0) :
    ∃ (t : Fin 4 → LocalTerm) (K n₀ : ℕ), (∀ k, (t k).IsSymmetricProjection) ∧
      (∀ R : ℕ, ∃ n₁ : ℕ, ∀ (N M N' M' : ℕ) [NeZero N] [NeZero M] [NeZero N'] [NeZero M'],
      n₁ ≤ N → n₁ ≤ M → n₁ ≤ N' → n₁ ≤ M' → ∀ (x : Torus N M) (x' : Torus N' M')
      (c' : Torus N' M' → Fin K), Proper 80 c' →
      ∃ c : Torus N M → Fin K, Proper 80 c ∧ ∀ z ∈ Box R, c (toTorus x z) = c' (toTorus x' z)) ∧
      ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → Even (N * M) →
        (∀ k (x : Torus N M), Function.Injective fun z : (t k).supp => toTorus x (z : Plane)) ∧
        (∀ k (x : Torus N M) p, (t k).onTorus x *ᵥ psi N M p = 0) ∧
        (∃ c : Torus N M → Fin K, Proper 80 c) ∧
        ∀ c : Torus N M → Fin K, Proper 80 c → ∀ k x,
          ((t k).onTorus x - pullBack c (refTerm h k x)).PosSemidef := by
  obtain ⟨u, hu, hgate⟩ := gate_eq_push
  obtain ⟨K, -, ⟨n₁, hcol⟩, hext⟩ := exists_coloring 80
  obtain ⟨ρ, g, hg, n₂, href⟩ := refTerm_eq_push h hh hh2
  obtain ⟨R, n₃, loc, _, hconj⟩ := planeCircuit_conj K 80 ρ u
    fun k => by rw [(hu k).1]; exact ⟨(hu k).2, (hu k).2⟩
  obtain ⟨n₄, hn₄⟩ := hext R
  let m := 1000 + m₀ + n₁ + n₂ + n₃ + n₄ + 2 * (R + 3) + 1 + 2 * ρ
  -- the compressed term as an operator on the box
  let C : Fin 4 → (Box R → Fin K) → Op (Box R) := fun k q =>
    (adjoin (Box R))ᴴ * loc q (g k) * adjoin (Box R)
  have hC : ∀ (N M : ℕ) [NeZero N] [NeZero M], m ≤ N → m ≤ M → ∀ c : Torus N M → Fin K,
      Proper 80 c → ∀ k x, pullBack c (refTerm h k x) =
        push (boxPos R x) (C k fun z => c (toTorus x z)) := by
    intro N M _ _ hN hM c hc k x
    have h1 := (hconj N M (by omega) (by omega) c hc x (g k)).1
    rw [pullBack, decode, Matrix.conjTranspose_mul, href N M (by omega) (by omega),
      circuit_eq_plane (hgate N M (by omega) (by omega)) c]
    have h2 : (adjoin (Torus N M))ᴴ * (planeCircuit u c)ᴴ * push (place ρ x) (g k) *
        (planeCircuit u c * adjoin (Torus N M)) = (adjoin (Torus N M))ᴴ *
          ((planeCircuit u c)ᴴ * push (place ρ x) (g k) * planeCircuit u c) * adjoin (Torus N M) := by
      simp only [Matrix.mul_assoc]
    rw [h2, h1]
    exact adjoin_push (boxPos_injective (by omega) (by omega) x) _
  have hzero : ∀ (N M : ℕ) [NeZero N] [NeZero M], m ≤ N → m ≤ M → Even (N * M) →
      ∀ c : Torus N M → Fin K, ∀ k x p, pullBack c (refTerm h k x) *ᵥ psi N M p = 0 := by
    intro N M _ _ hN hM h2 c k x p
    rw [pullBack, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, decode_psi (by omega) (by omega),
      hrow N M (by omega) (by omega) h2, Matrix.mulVec_zero]
  refine ⟨fun k => parentTerm (R + k) m, K, m, fun k => parentTerm_symmetric (by omega) (by omega), hext,
    fun N M _ _ hN hM h2 => ⟨fun k x => boxPos_injective (R := R + k) (by omega) (by omega) x,
      fun k x p => parentTerm_kills hN hM (by omega) (by omega) h2 x p,
      hcol N M (by omega) (by omega), fun c hc k x => ?_⟩⟩
  -- the box of radius `R` inside the box of radius `R + k`
  let ι : Box R → Box (R + k) := fun z => ⟨z, by
    have := mem_box.mp z.2
    rw [mem_box]; push_cast; omega⟩
  have hι : Function.Injective ι := fun a b hab => by
    have h7 : (ι a).1 = (ι b).1 := by rw [hab]
    exact Subtype.ext h7
  let q : Box R → Fin K := fun z => c (toTorus x z)
  have hcomp : ∀ (N M : ℕ) (x : Torus N M), boxPos (R + k) x ∘ ι = boxPos R x := fun _ _ _ => rfl
  have hpush : ∀ (N M : ℕ) [NeZero N] [NeZero M], m ≤ N → m ≤ M → ∀ x : Torus N M,
      push (boxPos (R + k) x) (push ι (C k q)) = push (boxPos R x) (C k q) := by
    intro N M _ _ hN hM x
    rw [push_push hι (boxPos_injective (by omega) (by omega) x), hcomp]
  have hbig := boxPos_injective (R := R + k) (N := N) (M := M) (by omega) (by omega) x
  have hrefproj : (refTerm h k x).IsHermitian ∧ refTerm h k x * refTerm h k x = refTerm h k x := by
    rw [href N M (by omega) (by omega)]
    have hinj := place_injective ρ (N := N) (M := M) (by omega) (by omega) x
    exact ⟨push_isHermitian _ (hg k).1, by rw [← push_mul hinj, (hg k).2]⟩
  have hcontr := compress_projection (decode_isometry (by omega) (by omega) c) hrefproj.1 hrefproj.2
  have hCh : (push ι (C k q)).IsHermitian := by
    refine push_injective hbig ?_
    rw [push_conjTranspose, hpush N M hN hM, ← hC N M hN hM c hc]
    exact hcontr.1.1
  have hran : parentOp (R + k) m * push ι (C k q) = push ι (C k q) := by
    refine projection_mul_of_range fun v => ((parentOp_spec (R + k) m).2.2 _).mpr ?_
    intro N' M' _ _ hN' hM' h2' x' p s
    obtain ⟨c', hc', hq⟩ := hn₄ N' M' N M (by omega) (by omega) (by omega) (by omega) x' x c hc
    have h5 : push (boxPos R x') (C k q) = pullBack c' (refTerm h k x') := by
      rw [hC N' M' hN' hM' c' hc']
      congr 2
      funext z
      exact (hq z z.2).symm
    have h6 := hzero N' M' hN' hM' h2' c' k x' p
    rw [← h5, ← hpush N' M' hN' hM', push_mulVec_eq_zero (boxPos_injective (by omega) (by omega) x')] at h6
    rw [Matrix.dotProduct_mulVec, ← hCh.eq, ← Matrix.star_mulVec, h6 s, star_zero, zero_dotProduct]
  refine contraction_le_projection hcontr.1 hcontr.2 ?_ ?_ fun v => ?_
  · exact push_isHermitian _ (parentOp_spec (R + k) m).1
  · change push (boxPos (R + k) x) (parentOp (R + k) m) * push (boxPos (R + k) x) (parentOp (R + k) m) =
      push (boxPos (R + k) x) (parentOp (R + k) m)
    rw [← push_mul hbig, (parentOp_spec (R + k) m).2.1]
  · change push (boxPos (R + k) x) (parentOp (R + k) m) *ᵥ (pullBack c (refTerm h k x) *ᵥ v) = pullBack c (refTerm h k x) *ᵥ v
    rw [hC N M hN hM c hc, ← hpush N M hN hM, Matrix.mulVec_mulVec, ← push_mul hbig, hran]

end SpinLiquid
