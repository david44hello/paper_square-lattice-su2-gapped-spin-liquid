-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.LinAlg
public import SpinLiquid.Proofs.CircuitLocal
public import SpinLiquid.Proofs.RowDefs
public import SpinLiquid.Proofs.FineChains

/-! # No local operator distinguishes the reference states -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
variable {N M : ℕ} [NeZero N] [NeZero M]

theorem mem_sector' {h : Fin 2 × Fin 2} {z : Cfg (Edge N M)} :
    z ∈ sector N M h ↔ Legal z ∧ wind z = h := by
  classical
  simp [sector]

/-- Legal chains with the same bits on one column and one row lie in the same sector. -/
theorem wind_eq_of_agree {z z' : Cfg (Edge N M)} (hz : Legal z) (hz' : Legal z') (x₀ : ZMod N)
    (y₀ : ZMod M) (h1 : ∀ y, z ((x₀, y), 0) = z' ((x₀, y), 0))
    (h2 : ∀ x, z ((x, y₀), 1) = z' ((x, y₀), 1)) : wind z = wind z' := by
  have hc := closed_add hz hz'
  have key : ∀ a b : Fin 2, a + b = 0 → a = b := by decide
  have c1 := col_sum_const (H := fun i j => z ((i, j), 0) + z' ((i, j), 0))
    (V := fun i j => z ((i, j), 1) + z' ((i, j), 1)) hc x₀
  have c2 := row_sum_const (H := fun i j => z ((i, j), 0) + z' ((i, j), 0))
    (V := fun i j => z ((i, j), 1) + z' ((i, j), 1)) hc y₀
  rw [Finset.sum_eq_zero fun y _ => by rw [h1 y, f2_self], Finset.sum_add_distrib] at c1
  rw [Finset.sum_eq_zero fun x _ => by rw [h2 x, f2_self], Finset.sum_add_distrib] at c2
  exact Prod.ext (key _ _ c1.symm) (key _ _ c2.symm)

/-- Add one on a set of edge registers. -/
def shiftReg (S : Reg N M → Fin 2) (s : Cfg (Reg N M)) : Cfg (Reg N M) := s + S

theorem shiftReg_involutive (S : Reg N M → Fin 2) : Function.Involutive (shiftReg S) := by
  intro s
  funext p
  simp only [shiftReg, Pi.add_apply]
  rw [add_assoc, f2_self, add_zero]

/-- The horizontal loop in the row `y₀`. -/
def loopH (N : ℕ) {M : ℕ} (y₀ : ZMod M) : Reg N M → Fin 2 := fun p =>
  if p.2 = 2 ∧ p.1.2 = y₀ then 1 else 0
/-- The vertical loop in the column `x₀`. -/
def loopV (M : ℕ) {N : ℕ} (x₀ : ZMod N) : Reg N M → Fin 2 := fun p =>
  if p.2 = 3 ∧ p.1.1 = x₀ then 1 else 0

theorem edgeBits_loopH (y₀ : ZMod M) (s : Cfg (Reg N M)) : edgeBits (shiftReg (loopH N y₀) s) =
    fun e => edgeBits s e + if e.2 = 0 ∧ e.1.2 = y₀ then 1 else 0 := by
  funext ⟨x, d⟩
  fin_cases d <;> simp [edgeBits, shiftReg, loopH]

theorem edgeBits_loopV (x₀ : ZMod N) (s : Cfg (Reg N M)) : edgeBits (shiftReg (loopV M x₀) s) =
    fun e => edgeBits s e + if e.2 = 1 ∧ e.1.1 = x₀ then 1 else 0 := by
  funext ⟨x, d⟩
  fin_cases d <;> simp [edgeBits, shiftReg, loopV]

theorem sum_ite_point {n : ℕ} [NeZero n] (i₀ : ZMod n) :
    ∑ i : ZMod n, (if i = i₀ then (1 : Fin 2) else 0) = 1 := by
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

theorem addLoopH_mem {y₀ : ZMod M} {z : Cfg (Edge N M)} {p : Fin 2 × Fin 2} (h : z ∈ sector N M p) :
    (fun e => z e + if e.2 = 0 ∧ e.1.2 = y₀ then 1 else 0) ∈ sector N M (p.1 + 1, p.2) := by
  obtain ⟨h1, rfl⟩ := mem_sector'.mp h
  refine mem_sector'.mpr ⟨fun x => ?_, Prod.ext ?_ ?_⟩
  · have h2 := h1 x
    simp only [inc, left_one, down] at h2 ⊢
    have key : ∀ a b c d u : Fin 2, a + b + c + d = 1 → (a + u) + (b + u) + (c + 0) + (d + 0) = 1 := by
      decide
    simpa using key _ _ _ _ (if x.2 = y₀ then 1 else 0) h2
  · simp only [wind, true_and]
    rw [Finset.sum_add_distrib, sum_ite_point]
  · simp [wind]

theorem addLoopV_mem {x₀ : ZMod N} {z : Cfg (Edge N M)} {p : Fin 2 × Fin 2} (h : z ∈ sector N M p) :
    (fun e => z e + if e.2 = 1 ∧ e.1.1 = x₀ then 1 else 0) ∈ sector N M (p.1, p.2 + 1) := by
  obtain ⟨h1, rfl⟩ := mem_sector'.mp h
  refine mem_sector'.mpr ⟨fun x => ?_, Prod.ext ?_ ?_⟩
  · have h2 := h1 x
    simp only [inc, left_one, down] at h2 ⊢
    have key : ∀ a b c d u : Fin 2, a + b + c + d = 1 → (a + 0) + (b + 0) + (c + u) + (d + u) = 1 := by
      decide
    simpa using key _ _ _ _ (if x.1 = x₀ then 1 else 0) h2
  · simp [wind]
  · simp only [wind, true_and]
    rw [Finset.sum_add_distrib, sum_ite_point]

/-- An involution that maps one sector to another one carries one uniform vector to the other. -/
theorem fineVec_transport {p q : Fin 2 × Fin 2} (L : Cfg (Edge N M) → Cfg (Edge N M))
    (hL : Function.Involutive L) (h1 : ∀ z ∈ sector N M p, L z ∈ sector N M q)
    (h2 : ∀ z ∈ sector N M q, L z ∈ sector N M p) (z : Cfg (Edge N M)) :
    fineVec N M q (L z) = fineVec N M p z := by
  classical
  have hc : (sector N M p).card = (sector N M q).card :=
    Finset.card_bij' (fun z _ => L z) (fun z _ => L z) h1 h2 (fun z _ => hL z) fun z _ => hL z
  rw [fineVec, fineVec, hc]
  exact if_congr ⟨fun h => hL z ▸ h2 _ h, h1 z⟩ rfl rfl

theorem f2_add_two (a : Fin 2) : a + 1 + 1 = a := by decide +revert

theorem phi_loopH (y₀ : ZMod M) (p : Fin 2 × Fin 2) (s : Cfg (Reg N M)) :
    phi N M (p.1 + 1, p.2) (shiftReg (loopH N y₀) s) = phi N M p s := by
  rw [phi, phi, edgeBits_loopH]
  have h1 := fineVec_transport (p := p) (q := (p.1 + 1, p.2))
    (fun (z : Cfg (Edge N M)) e => z e + if e.2 = 0 ∧ e.1.2 = y₀ then 1 else 0)
    (fun z => funext fun e => by change z e + _ + _ = z e; rw [add_assoc, f2_self, add_zero]) (fun z hz => addLoopH_mem hz)
    (fun z hz => by simpa [f2_add_two] using addLoopH_mem (y₀ := y₀) hz) (edgeBits s)
  rw [h1]
  congr 2
  · simp [shiftReg, loopH]
  · simp [shiftReg, loopH]

theorem phi_loopV (x₀ : ZMod N) (p : Fin 2 × Fin 2) (s : Cfg (Reg N M)) :
    phi N M (p.1, p.2 + 1) (shiftReg (loopV M x₀) s) = phi N M p s := by
  rw [phi, phi, edgeBits_loopV]
  have h1 := fineVec_transport (p := p) (q := (p.1, p.2 + 1))
    (fun (z : Cfg (Edge N M)) e => z e + if e.2 = 1 ∧ e.1.1 = x₀ then 1 else 0)
    (fun z => funext fun e => by change z e + _ + _ = z e; rw [add_assoc, f2_self, add_zero]) (fun z hz => addLoopV_mem hz)
    (fun z hz => by simpa [f2_add_two] using addLoopV_mem (x₀ := x₀) hz) (edgeBits s)
  rw [h1]
  congr 2
  · simp [shiftReg, loopV]
  · simp [shiftReg, loopV]

/-- A shift of registers outside the support of `A` does not change its entries. -/
theorem entry_shift {S : Set (Reg N M)} {A : Op (Reg N M)} (hA : IsLocal S A) {L : Reg N M → Fin 2}
    (hL : ∀ p ∈ S, L p = 0) (s t : Cfg (Reg N M)) : A (shiftReg L s) (shiftReg L t) = A s t := by
  obtain ⟨h1, h2⟩ := isLocal_iff.mp hA
  by_cases h : ∀ w, w ∉ S → s w = t w
  · refine h2 _ _ _ _ (fun w hw => ?_) fun w hw => ?_
    · simp [shiftReg, hL w hw]
    · exact ⟨by simp [shiftReg, h w hw], h w hw⟩
  · push Not at h
    obtain ⟨w, hw, hn⟩ := h
    rw [h1 s t ⟨w, hw, hn⟩, h1 _ _ ⟨w, hw, fun hc => hn (add_right_cancel hc)⟩]

theorem phi_ne_zero {p : Fin 2 × Fin 2} {s : Cfg (Reg N M)} (h : phi N M p s ≠ 0) :
    edgeBits s ∈ sector N M p := by
  classical
  by_contra hc
  apply h
  rw [phi, fineVec, ite_eq_right hc, mul_zero, zero_mul]

/-- The quadratic form is invariant when states and operator are transported by a shift. -/
theorem form_shift {A : Op (Reg N M)} {L : Reg N M → Fin 2} {f g : Vec (Reg N M)}
    (hA : ∀ s t, A (shiftReg L s) (shiftReg L t) = A s t) (hf : ∀ s, g (shiftReg L s) = f s) :
    star g ⬝ᵥ (A *ᵥ g) = star f ⬝ᵥ (A *ᵥ f) := by
  let e : Cfg (Reg N M) ≃ Cfg (Reg N M) := (shiftReg_involutive L).toPerm
  simp only [dotProduct, Matrix.mulVec]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp e]
  have h1 : ∀ s, e s = shiftReg L s := fun _ => rfl
  simp only [h1, hA, hf, Pi.star_apply]

/-- An operator that leaves out one row and one column of the torus acts as a scalar on the
span of the reference states. -/
theorem ref_indistinguishable (_ : 1000 ≤ N) (_ : 1000 ≤ M) (_ : Even (N * M))
    (_ : star (rowVec N 70) ⬝ᵥ rowVec N 70 = 1)
    {A : Op (Reg N M)} (x₀ : ZMod N) (y₀ : ZMod M)
    (hA : IsLocal {p : Reg N M | p.1.1 ≠ x₀ ∧ p.1.1 ≠ x₀ + 1 ∧ p.1.2 ≠ y₀ ∧ p.1.2 ≠ y₀ + 1} A) :
    ∃ a : ℂ, ∀ p q, star (phi N M p) ⬝ᵥ (A *ᵥ phi N M q) = if p = q then a else 0 := by
  have hdiag1 : ∀ p : Fin 2 × Fin 2, star (phi N M (p.1 + 1, p.2)) ⬝ᵥ (A *ᵥ phi N M (p.1 + 1, p.2)) =
      star (phi N M p) ⬝ᵥ (A *ᵥ phi N M p) := fun p =>
    form_shift (entry_shift hA fun r hr => by
      simp only [loopH, ite_eq_right_iff]; exact fun h => absurd h.2 hr.2.2.1) (phi_loopH y₀ p)
  have hdiag2 : ∀ p : Fin 2 × Fin 2, star (phi N M (p.1, p.2 + 1)) ⬝ᵥ (A *ᵥ phi N M (p.1, p.2 + 1)) =
      star (phi N M p) ⬝ᵥ (A *ᵥ phi N M p) := fun p =>
    form_shift (entry_shift hA fun r hr => by
      simp only [loopV, ite_eq_right_iff]; exact fun h => absurd h.2 hr.1) (phi_loopV x₀ p)
  refine ⟨star (phi N M (0, 0)) ⬝ᵥ (A *ᵥ phi N M (0, 0)), fun p q => ?_⟩
  split_ifs with hpq
  · subst hpq
    have e1 := hdiag1 (0, 0)
    have e2 := hdiag2 (0, 0)
    have e3 := hdiag2 (1, 0)
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b
    · rfl
    · exact e2
    · exact e1
    · exact e3.trans e1
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
    by_contra hne
    have hs : phi N M p s ≠ 0 := fun h => hne (by simp [h])
    have ht : phi N M q t ≠ 0 := fun h => hne (by simp [h])
    have hAst : A s t ≠ 0 := fun h => hne (by simp [h])
    have hag : ∀ w, w ∉ {p : Reg N M | p.1.1 ≠ x₀ ∧ p.1.1 ≠ x₀ + 1 ∧ p.1.2 ≠ y₀ ∧ p.1.2 ≠ y₀ + 1} →
        s w = t w := by
      intro w hw
      by_contra hn
      exact hAst ((isLocal_iff.mp hA).1 s t ⟨w, hw, hn⟩)
    obtain ⟨l1, w1⟩ := mem_sector'.mp (phi_ne_zero hs)
    obtain ⟨l2, w2⟩ := mem_sector'.mp (phi_ne_zero ht)
    refine hpq (w1.symm.trans ((wind_eq_of_agree l1 l2 x₀ y₀ (fun y => ?_) fun x => ?_).trans w2))
    · exact hag _ fun h => h.1 rfl
    · exact hag _ fun h => h.2.2.1 rfl

end SpinLiquid
