-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.LinAlg
public import SpinLiquid.Proofs.CircuitLocal
public import SpinLiquid.Proofs.RowDefs

/-! # Legal chains on the torus: the four sectors -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid
variable {N M : ℕ} [NeZero N] [NeZero M]

theorem f2_self (a : Fin 2) : a + a = 0 := by decide +revert

theorem left_one (x : Torus N M) : left x 1 = (x.1 - 1, x.2) := by simp [left]

/-- A function on a ring that does not change under one step is constant. -/
theorem const_of_step {n : ℕ} [NeZero n] {α : Type*} {g : ZMod n → α} (h : ∀ x, g x = g (x - 1))
    (x : ZMod n) : g x = g 0 := by
  have key : ∀ k : ℕ, g (k : ZMod n) = g 0 := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [h, Nat.cast_succ, add_sub_cancel_right, ih]
  rw [← ZMod.natCast_zmod_val x]
  exact key _

theorem sum_range_cast {n : ℕ} [NeZero n] (g : ZMod n → Fin 2) :
    ∑ i ∈ Finset.range n, g (i : ZMod n) = ∑ x, g x := by
  refine Finset.sum_bij (fun i _ => (i : ZMod n)) (fun _ _ => Finset.mem_univ _) ?_ ?_ fun _ _ => rfl
  · intro i hi j hj h
    have h1 := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] at h1
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

/-- A one-dimensional chain on a ring with sum zero is a coboundary. -/
theorem ring_potential {n : ℕ} [NeZero n] (g : ZMod n → Fin 2) (hg : ∑ x, g x = 0) :
    ∃ f : ZMod n → Fin 2, ∀ x, f x + f (x - 1) = g x := by
  let F : ℕ → Fin 2 := fun k => ∑ i ∈ Finset.range k, g (i : ZMod n)
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hF : F n = 0 := (sum_range_cast g).trans hg
  refine ⟨fun x => F (x.val + 1), fun x => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, x.val = k := ⟨_, rfl⟩
  have hx : (k : ZMod n) = x := by rw [← hk, ZMod.natCast_zmod_val]
  have hkn : k < n := hk ▸ ZMod.val_lt x
  have hstep : F (k + 1) = F k + g x := by
    simp only [F]; rw [Finset.sum_range_succ, hx]
  cases k with
  | zero =>
    have h1 : x - 1 = ((n - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, ← hx]; simp
    have h2 : (x - 1).val + 1 = n := by
      rw [h1, ZMod.val_natCast_of_lt (by omega)]; omega
    simp only [hk, h2, hF, add_zero, hstep]
    simp [F]
  | succ k =>
    have h1 : x - 1 = (k : ZMod n) := by rw [← hx]; push_cast; ring
    have h2 : (x - 1).val + 1 = k + 1 := by rw [h1, ZMod.val_natCast_of_lt (by omega)]
    simp only [hk, h2, hstep]
    rw [add_right_comm, f2_self, zero_add]

/-- The sum of two legal chains has zero incidence. -/
theorem closed_add {z z' : Cfg (Edge N M)} (hz : Legal z) (hz' : Legal z') (i : ZMod N) (j : ZMod M) :
    (z ((i, j), 0) + z' ((i, j), 0)) + (z ((i - 1, j), 0) + z' ((i - 1, j), 0)) +
      (z ((i, j), 1) + z' ((i, j), 1)) + (z ((i, j - 1), 1) + z' ((i, j - 1), 1)) = 0 := by
  have h1 := hz (i, j)
  have h2 := hz' (i, j)
  simp only [inc, left_one, down] at h1 h2
  have key : ∀ a b c d a' b' c' d' : Fin 2, a + b + c + d = 1 → a' + b' + c' + d' = 1 →
      (a + a') + (b + b') + (c + c') + (d + d') = 0 := by decide
  exact key _ _ _ _ _ _ _ _ h1 h2

/-- Crossings of vertical seams do not depend on the seam. -/
theorem col_sum_const {H V : ZMod N → ZMod M → Fin 2}
    (h : ∀ i j, H i j + H (i - 1) j + V i j + V i (j - 1) = 0) (i : ZMod N) :
    ∑ j, H i j = ∑ j, H 0 j := by
  refine const_of_step (g := fun i => ∑ j, H i j) (fun i => ?_) i
  have h1 : ∑ j, (H i j + H (i - 1) j + V i j + V i (j - 1)) = 0 := Finset.sum_eq_zero fun j _ => h i j
  have hs : ∑ j, V i (j - 1) = ∑ j, V i j := Equiv.sum_comp (Equiv.subRight (1 : ZMod M)) (fun j => V i j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hs] at h1
  have key : ∀ a b c : Fin 2, a + b + c + c = 0 → a = b := by decide
  exact key _ _ _ h1

/-- Crossings of horizontal seams do not depend on the seam. -/
theorem row_sum_const {H V : ZMod N → ZMod M → Fin 2}
    (h : ∀ i j, H i j + H (i - 1) j + V i j + V i (j - 1) = 0) (j : ZMod M) :
    ∑ i, V i j = ∑ i, V i 0 := by
  refine const_of_step (g := fun j => ∑ i, V i j) (fun j => ?_) j
  have h1 : ∑ i, (H i j + H (i - 1) j + V i j + V i (j - 1)) = 0 := Finset.sum_eq_zero fun i _ => h i j
  have hs : ∑ i, H (i - 1) j = ∑ i, H i j := Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun i => H i j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hs] at h1
  have key : ∀ a b c : Fin 2, a + a + b + c = 0 → b = c := by decide
  exact key _ _ _ h1

/-- A closed chain with zero winding is a sum of faces. -/
theorem closed_potential {H V : ZMod N → ZMod M → Fin 2}
    (h : ∀ i j, H i j + H (i - 1) j + V i j + V i (j - 1) = 0)
    (h1 : ∑ j, H 0 j = 0) (h2 : ∑ i, V i 0 = 0) :
    ∃ f : ZMod N → ZMod M → Fin 2, ∀ i j, H i j = f i j + f i (j - 1) ∧ V i j = f i j + f (i - 1) j := by
  obtain ⟨p, hp⟩ := ring_potential (fun i => V i 0) h2
  choose q hq using fun i => ring_potential (H i) ((col_sum_const h i).trans h1)
  refine ⟨fun i j => q i j + q i 0 + p i, fun i j => ⟨?_, ?_⟩⟩
  · have key : ∀ a b c d e : Fin 2, a + b = e → e = a + c + d + (b + c + d) := by decide
    exact key _ _ _ _ _ (hq i j)
  · have hD : ∀ j, (q i j + q i 0 + p i) + (q (i - 1) j + q (i - 1) 0 + p (i - 1)) + V i j =
        (q i 0 + q i 0 + p i) + (q (i - 1) 0 + q (i - 1) 0 + p (i - 1)) + V i 0 := by
      refine fun j => const_of_step (g := fun j =>
        (q i j + q i 0 + p i) + (q (i - 1) j + q (i - 1) 0 + p (i - 1)) + V i j) (fun j => ?_) j
      have key : ∀ a a' b b' c d e e' v v' H H' : Fin 2, a + a' = H → b + b' = H' →
          H + H' + v + v' = 0 → (a + c + d) + (b + e + e') + v = (a' + c + d) + (b' + e + e') + v' := by
        decide
      exact key _ _ _ _ _ _ _ _ _ _ _ _ (hq i j) (hq (i - 1) j) (h i j)
    have key2 : ∀ A B V V0 a b p p' : Fin 2, A + B + V = (a + a + p) + (b + b + p') + V0 → p + p' = V0 →
        V = A + B := by decide
    exact key2 _ _ _ _ _ _ _ _ (hD j) (hp i)

/-- Two legal chains of the same sector differ by a sum of face boundaries. -/
theorem sector_connected (_ : 3 ≤ N) (_ : 3 ≤ M) {z z' : Cfg (Edge N M)} (hz : Legal z)
    (hz' : Legal z') (h : wind z = wind z') : ∃ f : Cfg (Torus N M), ∀ x,
      z' (x, 0) = z (x, 0) + f x + f (down x) ∧ z' (x, 1) = z (x, 1) + f x + f (left x 1) := by
  have hw := Prod.ext_iff.mp h
  simp only [wind] at hw
  obtain ⟨f, hf⟩ := closed_potential (H := fun i j => z ((i, j), 0) + z' ((i, j), 0))
    (V := fun i j => z ((i, j), 1) + z' ((i, j), 1)) (closed_add hz hz')
    (by rw [Finset.sum_add_distrib, hw.1, f2_self]) (by rw [Finset.sum_add_distrib, hw.2, f2_self])
  refine ⟨fun x => f x.1 x.2, fun x => ?_⟩
  have key : ∀ a b c d : Fin 2, a + b = c + d → b = a + c + d := by decide
  rw [left_one]
  exact ⟨key _ _ _ _ (hf x.1 x.2).1, key _ _ _ _ (hf x.1 x.2).2⟩

/-- An alternating function on a ring of even length. -/
theorem exists_alternating {n : ℕ} (h : Even n) : ∃ q : ZMod n → Fin 2, ∀ i, q i + q (i - 1) = 1 := by
  let p := ZMod.castHom (even_iff_two_dvd.mp h) (ZMod 2)
  refine ⟨fun i => p i, fun i => ?_⟩
  have key : ∀ a : ZMod 2, a + (a - 1) = 1 := by decide
  have h1 := key (p i)
  rw [← map_one p, ← map_sub, map_one] at h1
  exact h1

theorem sum_ite_zero {n : ℕ} [NeZero n] (a : Fin 2) : ∑ i : ZMod n, (if i = 0 then a else 0) = a := by
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

theorem sector_nonempty (_ : 3 ≤ N) (_ : 3 ≤ M) (h2 : Even (N * M)) (h : Fin 2 × Fin 2) :
    (sector N M h).Nonempty := by
  classical
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Cfg (Edge N M), Legal z₀ := by
    rcases Nat.even_mul.mp h2 with hN | hM
    · obtain ⟨q, hq⟩ := exists_alternating hN
      refine ⟨fun e => if e.2 = 0 then q e.1.1 else 0, fun x => ?_⟩
      simp only [inc, left_one]
      simpa using hq x.1
    · obtain ⟨q, hq⟩ := exists_alternating hM
      refine ⟨fun e => if e.2 = 0 then 0 else q e.1.2, fun x => ?_⟩
      simp only [inc, down]
      simpa using hq x.2
  let a := h.1 + (wind z₀).1
  let b := h.2 + (wind z₀).2
  let z : Cfg (Edge N M) := fun e =>
    z₀ e + if e.2 = 0 then (if e.1.2 = 0 then a else 0) else (if e.1.1 = 0 then b else 0)
  refine ⟨z, ?_⟩
  rw [sector, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun x => ?_, ?_⟩
  · have h1 := hz₀ x
    simp only [inc, left_one, down] at h1 ⊢
    have key : ∀ a b c d u v : Fin 2, a + b + c + d = 1 → (a + u) + (b + u) + (c + v) + (d + v) = 1 := by
      decide
    exact key _ _ _ _ _ _ h1
  · have key : ∀ a b : Fin 2, a + (b + a) = b := by decide
    refine Prod.ext ?_ ?_
    · change ∑ y : ZMod M, (z₀ (((0 : ZMod N), y), 0) + if y = 0 then a else 0) = h.1
      rw [Finset.sum_add_distrib, sum_ite_zero]
      exact key _ _
    · change ∑ x : ZMod N, (z₀ ((x, (0 : ZMod M)), 1) + if x = 0 then b else 0) = h.2
      rw [Finset.sum_add_distrib, sum_ite_zero]
      exact key _ _

end SpinLiquid
