-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Defs.Model

/-! # Proper colorings of the boxes, and extension of local patterns -/

@[expose] public section
namespace SpinLiquid

/-- Greedy coloring: a proper coloring of a part extends to everything. -/
theorem greedy_extend {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} (adj : V → V → Prop)
    (hsymm : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u)
    (hdeg : ∀ v, ∃ s : Finset V, (∀ u, adj v u → u ∈ s) ∧ s.card < K)
    (S : Finset V) (c₀ : V → Fin K) (h₀ : ∀ u ∈ S, ∀ v ∈ S, adj u v → c₀ u ≠ c₀ v) :
    ∃ c : V → Fin K, (∀ v ∈ S, c v = c₀ v) ∧ ∀ u v, adj u v → c u ≠ c v := by
  have key : ∀ T : Finset V, ∃ c : V → Fin K, (∀ v ∈ S, c v = c₀ v) ∧
      ∀ u ∈ S ∪ T, ∀ v ∈ S ∪ T, adj u v → c u ≠ c v := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨c₀, fun _ _ => rfl, ?_⟩
      simpa using h₀
    | insert a T _ ih =>
      obtain ⟨c, hcS, hc⟩ := ih
      by_cases haS : a ∈ S ∪ T
      · refine ⟨c, hcS, ?_⟩
        have : S ∪ insert a T = S ∪ T := by
          rw [Finset.union_insert, Finset.insert_eq_of_mem haS]
        rwa [this]
      obtain ⟨s, hs, hsK⟩ := hdeg a
      obtain ⟨k, hk⟩ : ∃ k : Fin K, k ∉ s.image c := by
        by_contra hcon
        push Not at hcon
        have h1 : (Finset.univ : Finset (Fin K)) ⊆ s.image c := fun k _ => hcon k
        have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin] at h2
        omega
      refine ⟨Function.update c a k, fun v hv => ?_, fun u hu v hv huv => ?_⟩
      · rw [Function.update_of_ne, hcS v hv]
        rintro rfl
        exact haS (Finset.mem_union_left _ hv)
      · have hmem : ∀ w ∈ S ∪ insert a T, w ≠ a → w ∈ S ∪ T := by
          intro w hw hwa
          rw [Finset.union_insert] at hw
          exact (Finset.mem_insert.mp hw).resolve_left hwa
        by_cases hua : u = a
        · subst hua
          have hvu : v ≠ u := fun h => hirr u (h ▸ huv)
          rw [Function.update_self, Function.update_of_ne hvu]
          intro h
          exact hk (h ▸ Finset.mem_image_of_mem c (hs v huv))
        · by_cases hva : v = a
          · subst hva
            rw [Function.update_self, Function.update_of_ne hua]
            intro h
            exact hk (h ▸ Finset.mem_image_of_mem c (hs u (hsymm _ _ huv)))
          · rw [Function.update_of_ne hua, Function.update_of_ne hva]
            exact hc u (hmem u hu hua) v (hmem v hv hva) huv
  obtain ⟨c, h1, h2⟩ := key Finset.univ
  exact ⟨c, h1, fun u v => h2 u (by simp) v (by simp)⟩

theorem intCast_inj_of_lt {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = b) (hab : |b - a| < N) : a = b := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp h
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 hab
  omega

theorem mem_box {r : ℕ} {z : Plane} : z ∈ Box r ↔
    (-(r : ℤ) ≤ z.1 ∧ z.1 ≤ r) ∧ (-(r : ℤ) ≤ z.2 ∧ z.2 ≤ r) := by
  simp only [Box, Finset.mem_Icc, Prod.le_def]
  tauto

theorem toTorus_inj_of_lt {N M : ℕ} {x : Torus N M} {z z' : Plane} (h : toTorus x z = toTorus x z')
    (h1 : |z'.1 - z.1| < N) (h2 : |z'.2 - z.2| < M) : z = z' := by
  simp only [toTorus, Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (intCast_inj_of_lt h.1 h1) (intCast_inj_of_lt h.2 h2)

theorem toTorus_toTorus {N M : ℕ} (x : Torus N M) (z z' : Plane) :
    toTorus (toTorus x z) z' = toTorus x (z + z') := by
  simp [toTorus, add_assoc]

theorem toTorus_sub {N M : ℕ} {x y : Torus N M} {z z' : Plane} (h : toTorus x z = toTorus y z') :
    y = toTorus x (z - z') := by
  simp only [toTorus, Prod.mk.injEq] at h
  ext
  · simp only [toTorus, Prod.fst_sub, Int.cast_sub]
    rw [← add_sub_assoc, h.1]; ring
  · simp only [toTorus, Prod.snd_sub, Int.cast_sub]
    rw [← add_sub_assoc, h.2]; ring

/-- Boxes embed into large tori. -/
theorem toTorus_injOn (r : ℕ) {N M : ℕ} (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M)
    (x : Torus N M) : Function.Injective fun z : Box r => toTorus x (z : Plane) := by
  rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
  rw [mem_box] at hz hz'
  refine Subtype.ext (toTorus_inj_of_lt h ?_ ?_) <;> rw [abs_lt] <;> constructor <;> push_cast <;> omega

theorem place_injective (r : ℕ) {N M : ℕ} (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M)
    (x : Torus N M) : Function.Injective (place r x) := by
  rintro ⟨z, i⟩ ⟨z', i'⟩ h
  simp only [place, Prod.mk.injEq] at h
  exact Prod.ext (toTorus_injOn r hN hM x h.1) h.2

/-- Two different sites whose boxes meet. -/
def Conflict {N M : ℕ} (r : ℕ) (x y : Torus N M) : Prop :=
  x ≠ y ∧ ∃ z ∈ Box r, ∃ z' ∈ Box r, toTorus x z = toTorus y z'

theorem proper_iff {N M : ℕ} {r K : ℕ} {c : Torus N M → Fin K} :
    Proper r c ↔ ∀ x y, Conflict r x y → c x ≠ c y := by
  constructor
  · rintro h x y ⟨hxy, z, hz, z', hz', he⟩ hc
    exact Set.disjoint_left.mp (h x y hc hxy) ⟨z, hz, rfl⟩ ⟨z', hz', he.symm⟩
  · intro h x y hc hxy
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    exact h x y ⟨hxy, z, hz, z', hz', he.symm⟩ hc

/-- With enough colors, large tori have proper colorings, and the pattern of any proper coloring
in a box of radius `R` occurs around any site of any other large torus. -/
theorem exists_coloring (r : ℕ) : ∃ K : ℕ, 0 < K ∧
    (∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
      ∃ c : Torus N M → Fin K, Proper r c) ∧
    ∀ R : ℕ, ∃ n₀ : ℕ, ∀ (N M N' M' : ℕ) [NeZero N] [NeZero M] [NeZero N'] [NeZero M'],
      n₀ ≤ N → n₀ ≤ M → n₀ ≤ N' → n₀ ≤ M' → ∀ (x : Torus N M) (x' : Torus N' M')
      (c' : Torus N' M' → Fin K), Proper r c' →
      ∃ c : Torus N M → Fin K, Proper r c ∧ ∀ z ∈ Box R, c (toTorus x z) = c' (toTorus x' z) := by
  classical
  let K := (Box (2 * r)).card + 1
  have hsymm : ∀ {N M : ℕ} (x y : Torus N M), Conflict r x y → Conflict r y x := by
    rintro N M x y ⟨hxy, z, hz, z', hz', he⟩
    exact ⟨hxy.symm, z', hz', z, hz, he.symm⟩
  have hdeg : ∀ {N M : ℕ} (x : Torus N M), ∃ s : Finset (Torus N M),
      (∀ y, Conflict r x y → y ∈ s) ∧ s.card < K := by
    intro N M x
    refine ⟨(Box (2 * r)).image (toTorus x), ?_, Nat.lt_succ_of_le Finset.card_image_le⟩
    rintro y ⟨_, z, hz, z', hz', he⟩
    refine Finset.mem_image.mpr ⟨z - z', ?_, (toTorus_sub he).symm⟩
    rw [mem_box] at hz hz' ⊢
    simp only [Prod.fst_sub, Prod.snd_sub]
    push_cast
    omega
  refine ⟨K, Nat.succ_pos _, ⟨0, fun N M _ _ _ _ => ?_⟩, fun R => ⟨2 * (R + r) + 1, ?_⟩⟩
  · obtain ⟨c, -, hc⟩ := greedy_extend (K := K) (Conflict r) hsymm (fun x h => h.1 rfl) hdeg ∅
      (fun _ : Torus N M => ⟨0, Nat.succ_pos _⟩) (by simp)
    exact ⟨c, proper_iff.mpr hc⟩
  · intro N M N' M' _ _ _ _ hN hM hN' hM' x x' c' hc'
    rw [proper_iff] at hc'
    let c₀ : Torus N M → Fin K := fun y =>
      if h : ∃ z ∈ Box R, toTorus x z = y then c' (toTorus x' h.choose) else ⟨0, Nat.succ_pos _⟩
    have hc₀ : ∀ z ∈ Box R, c₀ (toTorus x z) = c' (toTorus x' z) := by
      intro z hz
      have h : ∃ z' ∈ Box R, toTorus x z' = toTorus x z := ⟨z, hz, rfl⟩
      have h1 : c₀ (toTorus x z) = c' (toTorus x' h.choose) := dite_eq_left h
      rw [h1]
      congr 2
      obtain ⟨h2, h3⟩ := h.choose_spec
      rw [mem_box] at h2 hz
      refine toTorus_inj_of_lt h3 ?_ ?_ <;> rw [abs_lt] <;> constructor <;> omega
    obtain ⟨c, hcS, hc⟩ := greedy_extend (K := K) (Conflict r) hsymm (fun x h => h.1 rfl) hdeg
      ((Box R).image (toTorus x)) c₀ (by
        intro u hu v hv huv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hv
        rw [hc₀ z hz, hc₀ z' hz']
        obtain ⟨hne, a, ha, b, hb, he⟩ := huv
        rw [toTorus_toTorus, toTorus_toTorus] at he
        rw [mem_box] at hz hz' ha hb
        have h1 : z + a = z' + b := by
          refine toTorus_inj_of_lt he ?_ ?_ <;> rw [abs_lt] <;> constructor <;>
            simp only [Prod.fst_add, Prod.snd_add] <;> omega
        refine hc' _ _ ⟨fun h => hne ?_, a, mem_box.mpr ha, b, mem_box.mpr hb, ?_⟩
        · have h2 : z = z' := by
            refine toTorus_inj_of_lt h ?_ ?_ <;> rw [abs_lt] <;> constructor <;> omega
          rw [h2]
        · rw [toTorus_toTorus, toTorus_toTorus, h1])
    exact ⟨c, proper_iff.mpr hc, fun z hz => by
      rw [hcS _ (Finset.mem_image_of_mem _ hz), hc₀ z hz]⟩

end SpinLiquid
