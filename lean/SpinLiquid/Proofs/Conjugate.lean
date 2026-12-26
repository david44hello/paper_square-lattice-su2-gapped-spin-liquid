-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Deform
public import SpinLiquid.Proofs.PathFlip

/-! # Removing a layered circuit along a gapped path

All gates are switched off at the same time: `u = 1 - 2 q` becomes `1 + (e^{iπt} - 1) q`. At each
time this is again a circuit of unitary gates, so the gap does not change, and the conjugated terms
are given by one local rule with entries that are smooth in the time. -/

@[expose] public section
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator ContDiff
namespace SpinLiquid

section gates
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The path from `1` to the self-adjoint unitary `u`. -/
noncomputable def conjGate (u : Op X) (t : ℝ) : Op X :=
  1 + ((Complex.exp (t * (Real.pi * Complex.I)) - 1) / 2) • (1 - u)

theorem conjGate_zero (u : Op X) : conjGate u 0 = 1 := by simp [conjGate]

theorem conjGate_one (u : Op X) : conjGate u 1 = u := by
  have h : ((Complex.exp ((1 : ℝ) * (Real.pi * Complex.I)) - 1) / 2) = -1 := by
    rw [Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I]; norm_num
  rw [conjGate, h]
  module

theorem conjGate_unitary {u : Op X} (hu : uᴴ = u ∧ u * u = 1) (t : ℝ) :
    (conjGate u t)ᴴ * conjGate u t = 1 ∧ conjGate u t * (conjGate u t)ᴴ = 1 := by
  have h1 : (conjGate u t)ᴴ * conjGate u t = 1 := by
    have he : (starRingEnd ℂ) (Complex.exp (t * (Real.pi * Complex.I))) *
        Complex.exp (t * (Real.pi * Complex.I)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp
    have h2 : (1 - u) * (1 - u) = (2 : ℂ) • (1 - u) := by
      rw [sub_mul, mul_sub, mul_sub, hu.2, one_mul, mul_one, one_mul]
      module
    rw [conjGate, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hu.1, Complex.star_def, map_div₀, map_sub, map_one, map_ofNat]
    generalize Complex.exp (t * (Real.pi * Complex.I)) = z at *
    generalize (starRingEnd ℂ) z = z' at *
    rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, h2, smul_smul, add_assoc, ← add_smul,
      ← add_smul]
    have h3 : (z - 1) / 2 + ((z' - 1) / 2 + (z' - 1) / 2 * ((z - 1) / 2) * 2) = 0 := by
      linear_combination (1 / 2) * he
    rw [h3, zero_smul, add_zero]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

theorem conjGate_smooth (u : Op X) (s s' : Cfg X) : ContDiff ℝ ∞ fun t => conjGate u t s s' := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * (Real.pi * Complex.I)) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  simp only [conjGate, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact contDiff_const.add (((h1.sub contDiff_const).div_const 2).mul contDiff_const)

/-- Smooth entries, for products of lists. -/
theorem conj_smooth_list {α : Type*} (l : List α) (g : α → ℝ → Op X)
    (h : ∀ a ∈ l, ∀ s s', ContDiff ℝ ∞ fun t => g a t s s') (s s' : Cfg X) :
    ContDiff ℝ ∞ fun t => (l.map fun a => g a t).prod s s' := by
  induction l generalizing s with
  | nil => exact contDiff_const
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact ContDiff.sum fun r _ => (h a List.mem_cons_self s r).mul
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) r)

theorem conj_smooth_push {Y : Type*} (f : X → Y) (g : ℝ → Op X)
    (h : ∀ s s', ContDiff ℝ ∞ fun t => g t s s') (s s' : Cfg Y) :
    ContDiff ℝ ∞ fun t => push f (g t) s s' := by
  by_cases hs : ∀ w, w ∉ Set.range f → s w = s' w
  · simp only [push_of_agree _ hs]
    exact h _ _
  · push Not at hs
    simp only [push_of_not_agree _ hs]
    exact contDiff_const

end gates

theorem conj_plane_one {n K r N M : ℕ} [NeZero N] [NeZero M] (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M)
    (c : Torus N M → Fin K) : planeCircuit (fun _ : Fin n => (1 : Op (Box r × Fin 4))) c = 1 := by
  rw [circuit_eq_layers]
  refine List.prod_eq_one fun A hA => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hA
  rw [circuitLayer, colorLayer]
  refine List.prod_eq_one fun B hB => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hB
  exact push_one (place_injective r hN hM x)

/-- Conjugation by the scheduled circuit of self-adjoint unitary plane gates is undone along a
gapped path: replace each gate `u = 1 - 2 q` by `1 + (e^{iπt} - 1) q`. -/
theorem connected_circuit {K b₀ n : ℕ} (u : Fin n → Op (Box 80 × Fin 4))
    (hu : ∀ k, (u k)ᴴ = u k ∧ u k * u k = 1) {H : Family K} (hH : LocalSum b₀ H) {g : ℝ} (hg : 0 < g)
    {n₀ : ℕ} (hP : ∀ (N M : ℕ) [NeZero N] [NeZero M] (l : Torus N M → Label K), GoodLabel K b₀ n₀ l →
      ∃ P, FourGap g (H N M l) P) :
    Connected b₀ (fun N M _ _ l => (planeCircuit u fun x => (l x).1)ᴴ * H N M l *
      planeCircuit u fun x => (l x).1) H := by
  obtain ⟨ρ, n₁, rule, hrule, hsum⟩ := hH
  let L : List (Fin n × Fin K) := (circuitOrder n K).reverse
  let D : ℕ := ρ + 2 * 80 * L.length
  have hρ : ρ ≤ D + 80 := by omega
  let v : ℝ → Fin n → Op (Box 80 × Fin 4) := fun t k => conjGate (u k) t
  have hv : ∀ t k, (v t k)ᴴ * v t k = 1 ∧ v t k * (v t k)ᴴ = 1 := fun t k => conjGate_unitary (hu k) t
  have hv' : ∀ t k, ((v t k)ᴴ)ᴴ * (v t k)ᴴ = 1 ∧ (v t k)ᴴ * ((v t k)ᴴ)ᴴ = 1 := fun t k => by
    rw [Matrix.conjTranspose_conjTranspose]; exact ⟨(hv t k).2, (hv t k).1⟩
  let V : ℝ → (Box (D + 80) → Label K) → Op (Box (D + 80) × Fin 4) := fun t q =>
    (L.map (circuitBoxLayer (fun k => (v t k)ᴴ) fun z => (q z).1)).prod
  let small : (Box (D + 80) → Label K) → Box ρ → Label K := fun q z => q ⟨z.1, circuit_box_mono hρ z.2⟩
  let F : ℝ → Family K := fun t N M _ _ l => (planeCircuit (v t) fun x => (l x).1)ᴴ * H N M l *
    planeCircuit (v t) fun x => (l x).1
  have hsm : ∀ q s s', ContDiff ℝ ∞ fun t => V t q s s' := by
    intro q
    refine conj_smooth_list L _ fun a _ => ?_
    simp only [circuitBoxLayer]
    refine conj_smooth_list _ (fun z t => push (circuitShift z) (v t a.1)ᴴ) fun z _ => ?_
    refine conj_smooth_push _ _ fun s s' => ?_
    simp only [Matrix.conjTranspose_apply, Complex.star_def]
    exact Complex.conjCLE.contDiff.comp (conjGate_smooth (u a.1) s' s)
  have hmain : Connected b₀ (F 0) (F 1) := by
    refine connected_of_smooth (R := D + 80) (n₀ := n₀ + n₁ + 2 * (D + 80) + 1)
      (rule := fun q t => V t q * push (circuitIncl hρ) (rule (small q)) * (V t q)ᴴ)
      (fun q t => ?_) (fun q => ?_) hg ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (push_isHermitian _ (hrule _)).eq, mul_assoc]
    · refine flip_contDiff fun s s' => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
      refine ContDiff.sum fun a _ => ContDiff.mul (ContDiff.sum fun b _ =>
        ContDiff.mul (hsm q s b) contDiff_const) ?_
      exact Complex.conjCLE.contDiff.comp (hsm q s' a)
    · intro N M _ _ l hl t _
      have h1 := hl.large_fst
      have h2 := hl.large_snd
      have hUV : (planeCircuit (v t) fun x => (l x).1)ᴴ =
          (L.map (circuitLayer (fun k => (v t k)ᴴ) fun x => (l x).1)).prod := by
        rw [circuit_eq_layers, circuitLayers_conjTranspose _ (by omega) (by omega) hl.coloring]
      constructor
      · change (planeCircuit (v t) fun x => (l x).1)ᴴ * H N M l * planeCircuit (v t) (fun x => (l x).1) = _
        rw [hsum N M l (flip_goodLabel_mono (by omega) hl), Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h3 := circuitLayers_conj_plane (hv' t) (D := D) (ρ := ρ) (by omega) (by omega) hl.coloring x hρ
          (rule fun z => l (toTorus x z)) L le_rfl
        rw [← hUV, Matrix.conjTranspose_conjTranspose] at h3
        exact h3
      · obtain ⟨P, hP'⟩ := hP N M l (flip_goodLabel_mono (by omega) hl)
        exact ⟨_, flip_fourGap_conj (planeCircuit_unitary _ (hv t) (by omega) (by omega) _) hP'⟩
  refine (flip_congr (n₁ := 161) hmain fun N M _ _ l hl => ⟨?_, ?_⟩).symm
  · have h : v 0 = fun _ => 1 := funext fun k => conjGate_zero (u k)
    change (planeCircuit (v 0) fun x => (l x).1)ᴴ * H N M l * planeCircuit (v 0) (fun x => (l x).1) = _
    rw [h, conj_plane_one hl.large_fst hl.large_snd, Matrix.conjTranspose_one, one_mul, mul_one]
  · have h : v 1 = u := funext fun k => conjGate_one (u k)
    change (planeCircuit (v 1) fun x => (l x).1)ᴴ * H N M l * planeCircuit (v 1) (fun x => (l x).1) = _
    rw [h]

end SpinLiquid
