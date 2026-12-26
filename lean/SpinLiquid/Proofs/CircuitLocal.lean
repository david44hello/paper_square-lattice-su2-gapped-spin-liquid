-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinLiquid.Proofs.Ops
public import SpinLiquid.Proofs.Coloring

/-! # Conjugation by a scheduled circuit is local, with a rule that only sees the local pattern -/

@[expose] public section
open scoped Matrix ComplexOrder
namespace SpinLiquid

/-! ### Products of gates along lists -/

section lists
variable {W : Type*} [Fintype W] [DecidableEq W] {α : Type*}

/-- Gates of a list without repetitions, applied one after the other. -/
theorem circuit_list_mulVec [DecidableEq α] (u : α → Op W) (F : Finset α → Vec W)
    (h : ∀ D x, x ∉ D → u x *ᵥ F D = F (insert x D)) (l : List α) (hl : l.Nodup) :
    (l.map u).prod *ᵥ F ∅ = F l.toFinset := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih hl.2, h _ _ (by simpa using hl.1),
      List.toFinset_cons]

/-- A product of products is the product along the joined list. -/
theorem circuit_prod_flatMap {β γ : Type*} (l : List α) (m : α → List β) (f : β → γ)
    (g : γ → Op W) :
    (l.map fun k => ((m k).map fun j => g (f j)).prod).prod =
      ((l.flatMap fun k => (m k).map f).map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, Function.comp_def]

theorem circuit_listProd_unitary {l : List α} {g : α → Op W}
    (h : ∀ a ∈ l, g a ∈ unitary (Op W)) : (l.map g).prod ∈ unitary (Op W) :=
  Submonoid.list_prod_mem _ (by simpa using h)

theorem circuit_commute_star {A U : Op W} (hU : U ∈ unitary (Op W)) (h : Commute A U) :
    Commute A Uᴴ := by
  have h1 : Uᴴ * U = 1 := hU.1
  have h2 : U * Uᴴ = 1 := hU.2
  change A * Uᴴ = Uᴴ * A
  calc A * Uᴴ = Uᴴ * U * (A * Uᴴ) := by rw [h1, one_mul]
    _ = Uᴴ * (A * U) * Uᴴ := by rw [h.eq]; simp only [mul_assoc]
    _ = Uᴴ * A * (U * Uᴴ) := by simp only [mul_assoc]
    _ = Uᴴ * A := by rw [h2, mul_one]

/-- In a conjugation by commuting gates, the gates that commute with the operator drop out. -/
theorem circuit_conj_filter (l : List α) (g : α → Op W) (σ : α → Prop) [DecidablePred σ]
    (B : Op W) (hu : ∀ a ∈ l, g a ∈ unitary (Op W))
    (hc : l.Pairwise fun a b => Commute (g a) (g b))
    (hB : ∀ a ∈ l, ¬ σ a → Commute (g a) B) :
    (l.map g).prod * B * ((l.map g).prod)ᴴ =
      ((l.filter σ).map g).prod * B * (((l.filter σ).map g).prod)ᴴ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at hc
    have ih' := ih (fun b hb => hu b (List.mem_cons_of_mem _ hb)) hc.2
      (fun b hb => hB b (List.mem_cons_of_mem _ hb))
    have e : ∀ P : Op W, g a * P * B * (g a * P)ᴴ = g a * (P * B * Pᴴ) * (g a)ᴴ := by
      intro P
      simp only [Matrix.conjTranspose_mul, mul_assoc]
    rw [List.map_cons, List.prod_cons, e, ih']
    by_cases ha : σ a
    · rw [List.filter_cons_of_pos (by simpa using ha), List.map_cons, List.prod_cons, e]
    · rw [List.filter_cons_of_neg (by simpa using ha)]
      have hP : Commute (g a) ((l.filter σ).map g).prod := by
        refine Commute.list_prod_right _ _ ?_
        intro y hy
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact hc.1 b (List.mem_of_mem_filter hb)
      have hPu : ((l.filter σ).map g).prod ∈ unitary (Op W) :=
        circuit_listProd_unitary fun b hb =>
          hu b (List.mem_cons_of_mem _ (List.mem_of_mem_filter hb))
      have hcomm := (hP.mul_right (hB a List.mem_cons_self ha)).mul_right
        (circuit_commute_star hPu hP)
      have h2 : g a * (g a)ᴴ = 1 := (hu a List.mem_cons_self).2
      rw [hcomm.eq, mul_assoc, h2, mul_one]

theorem circuit_listProd_local {S : Set W} {l : List α} {g : α → Op W}
    (h : ∀ a ∈ l, IsLocal S (g a)) : IsLocal S (l.map g).prod := by
  induction l with
  | nil => simpa using isLocal_one S
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (h a List.mem_cons_self).mul (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem circuit_push_listProd {X : Type*} [Fintype X] [DecidableEq X] {f : X → W}
    (hf : Function.Injective f) (l : List α) (g : α → Op X) :
    push f (l.map g).prod = (l.map fun a => push f (g a)).prod := by
  induction l with
  | nil => simpa using push_one hf
  | cons a l ih => rw [List.map_cons, List.prod_cons, push_mul hf, ih, List.map_cons, List.prod_cons]

theorem circuit_push_unitary {X : Type*} [Fintype X] [DecidableEq X] {f : X → W}
    (hf : Function.Injective f) {A : Op X} (hA : Aᴴ * A = 1 ∧ A * Aᴴ = 1) :
    push f A ∈ unitary (Op W) := by
  constructor
  · change (push f A)ᴴ * push f A = 1
    rw [← push_conjTranspose, ← push_mul hf, hA.1, push_one hf]
  · change push f A * (push f A)ᴴ = 1
    rw [← push_conjTranspose, ← push_mul hf, hA.2, push_one hf]

end lists

/-- Action of a stage on states, gate by gate, in every order. -/
theorem stageOp_mulVec {N M : ℕ} [NeZero N] [NeZero M] {W : Type*} [Fintype W] [DecidableEq W]
    {K : ℕ} (u : Torus N M → Op W) (c : Torus N M → Fin K) (F : Finset (Torus N M) → Vec W)
    (h : ∀ D x, x ∉ D → u x *ᵥ F D = F (insert x D)) :
    stageOp u c *ᵥ F ∅ = F Finset.univ := by
  have e : stageOp u c = (((List.finRange K).reverse.flatMap fun k =>
      (Finset.univ.filter fun x => c x = k).toList).map u).prod := by
    unfold stageOp colorLayer
    have := circuit_prod_flatMap (List.finRange K).reverse
      (fun k => (Finset.univ.filter fun x => c x = k).toList) id u
    simpa using this
  rw [e, circuit_list_mulVec u F h]
  · congr 1
    ext x
    simp
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => Finset.nodup_toList _, ?_⟩
    rw [List.pairwise_reverse]
    refine (List.nodup_finRange K).imp ?_
    intro a b hab x hx hx'
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    exact hab (hx'.symm.trans hx)

/-- The circuit on the torus whose gates are translates of the plane matrices `u k`. -/
noncomputable def planeCircuit {n K r : ℕ} (u : Fin n → Op (Box r × Fin 4)) {N M : ℕ} [NeZero N]
    [NeZero M] (c : Torus N M → Fin K) : Op (Reg N M) :=
  circuit (fun k x => push (place r x) (u k)) c

/-! ### The layers of the circuit -/

/-- One color of one stage. -/
noncomputable def circuitLayer {n K r : ℕ} (u : Fin n → Op (Box r × Fin 4)) {N M : ℕ} [NeZero N]
    [NeZero M] (c : Torus N M → Fin K) (a : Fin n × Fin K) : Op (Reg N M) :=
  colorLayer (fun x => push (place r x) (u a.1)) c a.2

/-- All pairs of a stage and a color, the last one stands on the left. -/
def circuitOrder (n K : ℕ) : List (Fin n × Fin K) :=
  (List.finRange n).reverse.flatMap fun k => (List.finRange K).reverse.map fun j => (k, j)

theorem circuitOrder_length (n K : ℕ) : (circuitOrder n K).length = n * K := by
  simp [circuitOrder, List.length_flatMap]

theorem circuit_eq_layers {n K r : ℕ} (u : Fin n → Op (Box r × Fin 4)) {N M : ℕ} [NeZero N]
    [NeZero M] (c : Torus N M → Fin K) :
    planeCircuit u c = ((circuitOrder n K).map (circuitLayer u c)).prod := by
  unfold planeCircuit circuit stageOp circuitOrder
  induction (List.finRange n).reverse with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append, List.prod_append,
      List.map_map]
    rfl

section layers
variable {n K r : ℕ} {N M : ℕ} [NeZero N] [NeZero M]

theorem circuitLayer_unitary {u : Fin n → Op (Box r × Fin 4)}
    (hu : ∀ k, (u k)ᴴ * u k = 1 ∧ u k * (u k)ᴴ = 1)
    (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M) (c : Torus N M → Fin K) (a : Fin n × Fin K) :
    circuitLayer u c a ∈ unitary (Op (Reg N M)) :=
  circuit_listProd_unitary fun x _ => circuit_push_unitary (place_injective r hN hM x) (hu a.1)

omit [NeZero N] [NeZero M] in
theorem circuit_mem_box {d : ℕ} {z : Plane} :
    z ∈ Box d ↔ (-(d : ℤ) ≤ z.1 ∧ z.1 ≤ d) ∧ (-(d : ℤ) ≤ z.2 ∧ z.2 ≤ d) := by
  rw [Finset.mem_Icc, Prod.le_def, Prod.le_def]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

omit [NeZero N] [NeZero M] in
theorem circuit_toTorus_add (x : Torus N M) (z w : Plane) :
    toTorus (toTorus x z) w = toTorus x (z + w) := by
  simp [toTorus, add_assoc]

theorem circuit_gate_local (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M) (x : Torus N M)
    (A : Op (Box r × Fin 4)) :
    IsLocal {p : Reg N M | p.1 ∈ toTorus x '' (Box r : Set Plane)} (push (place r x) A) := by
  refine (isLocal_push (place_injective r hN hM x) A).mono ?_
  rintro _ ⟨⟨z, i⟩, rfl⟩
  exact ⟨z, z.2, rfl⟩

/-- Two gates of one color at different sites commute. -/
theorem circuit_gate_commute (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M) {c : Torus N M → Fin K}
    (hc : Proper r c) {x y : Torus N M} (hxy : c x = c y) (hne : x ≠ y)
    (A B : Op (Box r × Fin 4)) : Commute (push (place r x) A) (push (place r y) B) := by
  refine IsLocal.commute ?_ (circuit_gate_local hN hM x A) (circuit_gate_local hN hM y B)
  rw [Set.disjoint_left]
  intro p hp hp'
  exact Set.disjoint_left.1 (hc x y hxy hne) hp hp'

/-- The gates of one color may be multiplied in every order. -/
theorem circuit_perm_prod (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M) {c : Torus N M → Fin K}
    (hc : Proper r c) (A : Op (Box r × Fin 4)) {k : Fin K} {l l' : List (Torus N M)}
    (hl : l.Nodup) (hk : ∀ x ∈ l, c x = k) (h : l.Perm l') :
    (l.map fun x => push (place r x) A).prod = (l'.map fun x => push (place r x) A).prod := by
  refine (h.map _).prod_eq' ?_
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ hl
  intro x y hx hy hne
  exact circuit_gate_commute hN hM hc ((hk x hx).trans (hk y hy).symm) hne A A

/-- The adjoint of a layer is the layer of the adjoint gates. -/
theorem circuitLayer_conjTranspose (u : Fin n → Op (Box r × Fin 4))
    (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M) {c : Torus N M → Fin K} (hc : Proper r c)
    (a : Fin n × Fin K) :
    (circuitLayer u c a)ᴴ = circuitLayer (fun k => (u k)ᴴ) c a := by
  unfold circuitLayer colorLayer
  rw [Matrix.conjTranspose_list_prod, List.map_map, ← List.map_reverse]
  have e : (Matrix.conjTranspose ∘ fun x : Torus N M => push (place r x) (u a.1)) =
      fun x => push (place r x) (u a.1)ᴴ := by
    funext x
    exact (push_conjTranspose _ _).symm
  rw [e]
  refine circuit_perm_prod (k := a.2) hN hM hc _ ?_ ?_ (List.reverse_perm _)
  · exact List.nodup_reverse.2 (Finset.nodup_toList _)
  · intro x hx
    simpa using hx

/-- The adjoint of a product of layers. -/
theorem circuitLayers_conjTranspose (u : Fin n → Op (Box r × Fin 4))
    (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M) {c : Torus N M → Fin K} (hc : Proper r c)
    (L : List (Fin n × Fin K)) :
    ((L.map (circuitLayer u c)).prod)ᴴ =
      (L.reverse.map (circuitLayer (fun k => (u k)ᴴ) c)).prod := by
  rw [Matrix.conjTranspose_list_prod, List.map_map, ← List.map_reverse]
  congr 2
  funext a
  exact circuitLayer_conjTranspose u hN hM hc a

/-- The sites within sup distance `d` of `S`. -/
def circuitNear (d : ℕ) (S : Set (Torus N M)) : Set (Torus N M) :=
  {q | ∃ y ∈ S, ∃ z ∈ Box d, q = toTorus y z}

omit [NeZero N] [NeZero M] in
theorem circuitNear_near (d e : ℕ) (S : Set (Torus N M)) :
    circuitNear d (circuitNear e S) ⊆ circuitNear (e + d) S := by
  rintro _ ⟨_, ⟨y, hy, z, hz, rfl⟩, w, hw, rfl⟩
  refine ⟨y, hy, z + w, ?_, circuit_toTorus_add y z w⟩
  rw [circuit_mem_box] at *
  simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]
  omega

omit [NeZero N] [NeZero M] in
theorem circuitNear_self (d : ℕ) (S : Set (Torus N M)) : S ⊆ circuitNear d S := by
  intro y hy
  refine ⟨y, hy, 0, ?_, by simp [toTorus]⟩
  rw [circuit_mem_box]
  simp

omit [NeZero N] [NeZero M] in
theorem circuitNear_reg (d : ℕ) (S : Set (Torus N M)) :
    {p : Reg N M | p.1 ∈ S} ⊆ {p | p.1 ∈ circuitNear d S} :=
  fun _ hp => circuitNear_self d S hp

omit [NeZero N] [NeZero M] in
/-- If the box at `y` meets `S`, then `y` is within distance `r` of `S`. -/
theorem circuit_box_meets {S : Set (Torus N M)} {y : Torus N M}
    (h : ¬ Disjoint (toTorus y '' (Box r : Set Plane)) S) : y ∈ circuitNear r S := by
  obtain ⟨_, ⟨w, hw, rfl⟩, hS⟩ := Set.not_disjoint_iff.1 h
  refine ⟨_, hS, -w, ?_, ?_⟩
  · have hw' := circuit_mem_box.1 (Finset.mem_coe.1 hw)
    rw [circuit_mem_box]
    simp only [Prod.fst_neg, Prod.snd_neg]
    omega
  · rw [circuit_toTorus_add]
    simp [toTorus]

open Classical in
/-- Only the gates near the support matter in the conjugation by one layer. -/
theorem circuitLayer_conj_filter {u : Fin n → Op (Box r × Fin 4)}
    (hu : ∀ k, (u k)ᴴ * u k = 1 ∧ u k * (u k)ᴴ = 1)
    (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M) {c : Torus N M → Fin K} (hc : Proper r c)
    (a : Fin n × Fin K) {S Q : Set (Torus N M)} (hQ : circuitNear r S ⊆ Q) {B : Op (Reg N M)}
    (hB : IsLocal {p | p.1 ∈ S} B) :
    circuitLayer u c a * B * (circuitLayer u c a)ᴴ =
      (((Finset.univ.filter fun x => c x = a.2).toList.filter (· ∈ Q)).map
        fun x => push (place r x) (u a.1)).prod * B *
      ((((Finset.univ.filter fun x => c x = a.2).toList.filter (· ∈ Q)).map
        fun x => push (place r x) (u a.1)).prod)ᴴ := by
  unfold circuitLayer colorLayer
  refine circuit_conj_filter _ _ (· ∈ Q) B ?_ ?_ ?_
  · intro x _
    exact circuit_push_unitary (place_injective r hN hM x) (hu a.1)
  · refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList _)
    intro x y hx hy hne
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact circuit_gate_commute hN hM hc (hx.trans hy.symm) hne _ _
  · intro x _ hx
    refine IsLocal.commute ?_ (circuit_gate_local hN hM x _) hB
    have hd : Disjoint (toTorus x '' (Box r : Set Plane)) S := by
      by_contra h
      exact hx (hQ (circuit_box_meets h))
    rw [Set.disjoint_left]
    intro p hp hp'
    exact Set.disjoint_left.1 hd hp hp'

/-- Conjugation by one layer enlarges the support by at most `2 r`. -/
theorem circuitLayer_conj_local {u : Fin n → Op (Box r × Fin 4)}
    (hu : ∀ k, (u k)ᴴ * u k = 1 ∧ u k * (u k)ᴴ = 1)
    (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M) {c : Torus N M → Fin K} (hc : Proper r c)
    (a : Fin n × Fin K) {S : Set (Torus N M)} {B : Op (Reg N M)}
    (hB : IsLocal {p | p.1 ∈ S} B) :
    IsLocal {p | p.1 ∈ circuitNear (2 * r) S}
      (circuitLayer u c a * B * (circuitLayer u c a)ᴴ) := by
  classical
  rw [circuitLayer_conj_filter hu hN hM hc a subset_rfl hB]
  have hP : IsLocal {p : Reg N M | p.1 ∈ circuitNear (2 * r) S}
      (((Finset.univ.filter fun x => c x = a.2).toList.filter (· ∈ circuitNear r S)).map
        fun x => push (place r x) (u a.1)).prod := by
    refine circuit_listProd_local fun x hx => (circuit_gate_local hN hM x _).mono ?_
    have hx' : x ∈ circuitNear r S := by simpa using (List.mem_filter.1 hx).2
    rintro p ⟨w, hw, hp⟩
    have := circuitNear_near r r S ⟨x, hx', w, hw, hp.symm⟩
    rw [two_mul]
    exact this
  exact (hP.mul (hB.mono (circuitNear_reg _ _))).mul hP.conjTranspose

/-- Conjugation by a list of layers enlarges the support by at most `2 r` for each layer. -/
theorem circuitLayers_conj_local {u : Fin n → Op (Box r × Fin 4)}
    (hu : ∀ k, (u k)ᴴ * u k = 1 ∧ u k * (u k)ᴴ = 1)
    (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M) {c : Torus N M → Fin K} (hc : Proper r c)
    (L : List (Fin n × Fin K)) {S : Set (Torus N M)} {B : Op (Reg N M)}
    (hB : IsLocal {p | p.1 ∈ S} B) :
    IsLocal {p | p.1 ∈ circuitNear (2 * r * L.length) S}
      ((L.map (circuitLayer u c)).prod * B * ((L.map (circuitLayer u c)).prod)ᴴ) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.conjTranspose_one, one_mul, mul_one]
    exact hB.mono (circuitNear_reg _ _)
  | cons a L ih =>
    have e : ((a :: L).map (circuitLayer u c)).prod * B *
        (((a :: L).map (circuitLayer u c)).prod)ᴴ = circuitLayer u c a *
        ((L.map (circuitLayer u c)).prod * B * ((L.map (circuitLayer u c)).prod)ᴴ) *
        (circuitLayer u c a)ᴴ := by
      simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, mul_assoc]
    rw [e]
    refine (circuitLayer_conj_local hu hN hM hc a ih).mono ?_
    intro p hp
    have := circuitNear_near _ _ S hp
    rw [List.length_cons, mul_add, mul_one]
    exact this

omit [NeZero N] [NeZero M] in
theorem circuitNear_mono {d e : ℕ} (h : d ≤ e) (S : Set (Torus N M)) :
    circuitNear d S ⊆ circuitNear e S := by
  rintro _ ⟨y, hy, z, hz, rfl⟩
  refine ⟨y, hy, z, ?_, rfl⟩
  rw [circuit_mem_box] at *
  omega

omit [NeZero N] [NeZero M] in
theorem circuitNear_subset {d : ℕ} {S S' : Set (Torus N M)} (h : S ⊆ S') :
    circuitNear d S ⊆ circuitNear d S' := by
  rintro _ ⟨y, hy, z, hz, rfl⟩
  exact ⟨y, h hy, z, hz, rfl⟩

/-! ### The same circuit inside a box -/

theorem circuit_box_mono {d e : ℕ} (h : d ≤ e) {z : Plane} (hz : z ∈ Box d) : z ∈ Box e := by
  rw [circuit_mem_box] at *
  omega

theorem circuit_box_add {d e : ℕ} {z w : Plane} (hz : z ∈ Box d) (hw : w ∈ Box e) :
    z + w ∈ Box (d + e) := by
  rw [circuit_mem_box] at *
  simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]
  omega

/-- The small box inside the large box, both with the same center. -/
def circuitIncl {d e : ℕ} (h : d ≤ e) : Box d × Fin 4 → Box e × Fin 4 :=
  fun p => (⟨p.1, circuit_box_mono h p.1.2⟩, p.2)

/-- The box of radius `r` around `z`, inside the box of radius `D + r`. -/
def circuitShift {D r : ℕ} (z : Box D) : Box r × Fin 4 → Box (D + r) × Fin 4 :=
  fun p => (⟨z.1 + p.1.1, circuit_box_add z.2 p.1.2⟩, p.2)

theorem circuitIncl_injective {d e : ℕ} (h : d ≤ e) : Function.Injective (circuitIncl h) := by
  rintro ⟨⟨z, hz⟩, i⟩ ⟨⟨w, hw⟩, j⟩ hzw
  simpa [circuitIncl] using hzw

theorem circuitShift_injective {D r : ℕ} (z : Box D) :
    Function.Injective (circuitShift (r := r) z) := by
  rintro ⟨⟨v, hv⟩, i⟩ ⟨⟨w, hw⟩, j⟩ hvw
  simpa [circuitShift] using hvw

/-- One color of one stage inside the box, for the pattern `p` of the colors. -/
noncomputable def circuitBoxLayer (u : Fin n → Op (Box r × Fin 4)) {D : ℕ}
    (p : Box (D + r) → Fin K) (a : Fin n × Fin K) : Op (Box (D + r) × Fin 4) :=
  ((Finset.univ.filter fun z : Box D =>
    p ⟨z.1, circuit_box_mono (Nat.le_add_right D r) z.2⟩ = a.2).toList.map
      fun z => push (circuitShift z) (u a.1)).prod

/-- A gate inside the box is a gate of the torus. -/
theorem circuit_push_shift {D : ℕ} (hN : 2 * (D + r) + 1 ≤ N) (hM : 2 * (D + r) + 1 ≤ M)
    (x : Torus N M) (z : Box D) (A : Op (Box r × Fin 4)) :
    push (place (D + r) x) (push (circuitShift z) A) = push (place r (toTorus x z.1)) A := by
  rw [push_push (circuitShift_injective z) (place_injective _ hN hM x)]
  congr 1
  funext p
  simp only [Function.comp_apply, place, circuitShift, circuit_toTorus_add]

open Classical in
/-- The layer inside the box is the part of the torus layer with centers in the smaller box. -/
theorem circuit_push_boxLayer (u : Fin n → Op (Box r × Fin 4)) {D : ℕ}
    (hN : 2 * (D + r) + 1 ≤ N) (hM : 2 * (D + r) + 1 ≤ M) {c : Torus N M → Fin K}
    (hc : Proper r c) (x : Torus N M) (a : Fin n × Fin K) :
    push (place (D + r) x) (circuitBoxLayer u (fun z => c (toTorus x z)) a) =
      (((Finset.univ.filter fun y => c y = a.2).toList.filter (· ∈ circuitNear D {x})).map
        fun y => push (place r y) (u a.1)).prod := by
  unfold circuitBoxLayer
  rw [circuit_push_listProd (place_injective _ hN hM x)]
  have e : (fun z : Box D => push (place (D + r) x) (push (circuitShift z) (u a.1))) =
      (fun y : Torus N M => push (place r y) (u a.1)) ∘ fun z : Box D => toTorus x z.1 := by
    funext z
    exact circuit_push_shift hN hM x z _
  rw [e, ← List.map_map]
  have hinj : Function.Injective fun z : Box D => toTorus x (z : Plane) :=
    toTorus_injOn D (by omega) (by omega) x
  have hnd := (Finset.nodup_toList (Finset.univ.filter fun z : Box D =>
    c (toTorus x z.1) = a.2)).map hinj
  refine circuit_perm_prod (k := a.2) (by omega) (by omega) hc _ hnd ?_ ?_
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    simpa using hz
  · rw [List.perm_ext_iff_of_nodup hnd ((Finset.nodup_toList _).filter _)]
    intro y
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, x, rfl, z.1, z.2, rfl⟩
    · rintro ⟨hy, x', hx', z, hz, rfl⟩
      obtain rfl : x' = x := hx'
      exact ⟨⟨z, hz⟩, hy, rfl⟩

/-- Conjugation by layers of the torus is conjugation by the layers inside the box, as long as
the supports stay away from the boundary of the box. -/
theorem circuitLayers_conj_box {u : Fin n → Op (Box r × Fin 4)}
    (hu : ∀ k, (u k)ᴴ * u k = 1 ∧ u k * (u k)ᴴ = 1) {D ρ : ℕ}
    (hN : 2 * (D + r) + 1 ≤ N) (hM : 2 * (D + r) + 1 ≤ M) {c : Torus N M → Fin K}
    (hc : Proper r c) (x : Torus N M) (B : Op (Box (D + r) × Fin 4))
    (hB : IsLocal {p | p.1 ∈ circuitNear ρ {x}} (push (place (D + r) x) B))
    (L : List (Fin n × Fin K)) (hL : ρ + 2 * r * L.length ≤ D) :
    (L.map (circuitLayer u c)).prod * push (place (D + r) x) B *
        ((L.map (circuitLayer u c)).prod)ᴴ =
      push (place (D + r) x)
        ((L.map (circuitBoxLayer u fun z => c (toTorus x z))).prod * B *
          ((L.map (circuitBoxLayer u fun z => c (toTorus x z))).prod)ᴴ) := by
  classical
  have hinj := place_injective (D + r) hN hM x
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, mul_add, mul_one] at hL
    have ih' := ih (by omega)
    have e : ∀ {W : Type _} [Fintype W] [DecidableEq W] (P Q B : Op W),
        P * Q * B * (P * Q)ᴴ = P * (Q * B * Qᴴ) * Pᴴ := by
      intro W _ _ P Q B
      simp only [Matrix.conjTranspose_mul, mul_assoc]
    have hloc := circuitLayers_conj_local hu (by omega) (by omega) hc L hB
    have hQ : circuitNear r (circuitNear (2 * r * L.length) (circuitNear ρ {x})) ⊆
        circuitNear D {x} :=
      ((circuitNear_subset (circuitNear_near _ _ _)).trans (circuitNear_near _ _ _)).trans
        (circuitNear_mono (by omega) _)
    rw [List.map_cons, List.prod_cons, e, circuitLayer_conj_filter hu (by omega) (by omega) hc a hQ
      hloc, ih', ← circuit_push_boxLayer u hN hM hc x a, List.map_cons, List.prod_cons, e]
    simp only [push_mul hinj, push_conjTranspose]

/-- The rule for a list of layers, in the form in which it is used below. -/
theorem circuitLayers_conj_plane {u : Fin n → Op (Box r × Fin 4)}
    (hu : ∀ k, (u k)ᴴ * u k = 1 ∧ u k * (u k)ᴴ = 1) {D ρ : ℕ}
    (hN : 2 * (D + r) + 1 ≤ N) (hM : 2 * (D + r) + 1 ≤ M) {c : Torus N M → Fin K}
    (hc : Proper r c) (x : Torus N M) (hρ : ρ ≤ D + r) (A : Op (Box ρ × Fin 4))
    (L : List (Fin n × Fin K)) (hL : ρ + 2 * r * L.length ≤ D) :
    (L.map (circuitLayer u c)).prod * push (place ρ x) A * ((L.map (circuitLayer u c)).prod)ᴴ =
      push (place (D + r) x)
        ((L.map (circuitBoxLayer u fun z => c (toTorus x z))).prod * push (circuitIncl hρ) A *
          ((L.map (circuitBoxLayer u fun z => c (toTorus x z))).prod)ᴴ) := by
  have e : push (place ρ x) A = push (place (D + r) x) (push (circuitIncl hρ) A) := by
    rw [push_push (circuitIncl_injective hρ) (place_injective _ hN hM x)]
    rfl
  have hB : IsLocal {p : Reg N M | p.1 ∈ circuitNear ρ {x}} (push (place ρ x) A) := by
    refine (circuit_gate_local (by omega) (by omega) x A).mono ?_
    rintro p ⟨w, hw, hp⟩
    exact ⟨x, rfl, w, hw, hp.symm⟩
  rw [e] at hB ⊢
  exact circuitLayers_conj_box hu hN hM hc x _ hB L hL

end layers

theorem planeCircuit_unitary {n K r : ℕ} (u : Fin n → Op (Box r × Fin 4))
    (hu : ∀ k, (u k)ᴴ * u k = 1 ∧ u k * (u k)ᴴ = 1) {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 2 * r + 1 ≤ N) (hM : 2 * r + 1 ≤ M) (c : Torus N M → Fin K) :
    (planeCircuit u c)ᴴ * planeCircuit u c = 1 ∧ planeCircuit u c * (planeCircuit u c)ᴴ = 1 := by
  rw [circuit_eq_layers]
  exact circuit_listProd_unitary fun a _ => circuitLayer_unitary hu hN hM c a

/-- Conjugating a translate of a plane operator gives the translate of a plane operator that
depends only on the pattern of the coloring in a box of fixed radius. -/
theorem planeCircuit_conj {n : ℕ} (K r ρ : ℕ) (u : Fin n → Op (Box r × Fin 4))
    (hu : ∀ k, (u k)ᴴ * u k = 1 ∧ u k * (u k)ᴴ = 1) :
    ∃ (R n₀ : ℕ) (loc loc' : (Box R → Fin K) → Op (Box ρ × Fin 4) → Op (Box R × Fin 4)),
      ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ c : Torus N M → Fin K, Proper r c →
      ∀ (x : Torus N M) (A : Op (Box ρ × Fin 4)),
        (planeCircuit u c)ᴴ * push (place ρ x) A * planeCircuit u c =
          push (place R x) (loc (fun z => c (toTorus x z)) A) ∧
        planeCircuit u c * push (place ρ x) A * (planeCircuit u c)ᴴ =
          push (place R x) (loc' (fun z => c (toTorus x z)) A) := by
  have hρ : ρ ≤ ρ + 2 * r * (n * K) + r := by omega
  have hu' : ∀ k, ((u k)ᴴ)ᴴ * (u k)ᴴ = 1 ∧ (u k)ᴴ * ((u k)ᴴ)ᴴ = 1 := by
    intro k
    rw [Matrix.conjTranspose_conjTranspose]
    exact ⟨(hu k).2, (hu k).1⟩
  refine ⟨ρ + 2 * r * (n * K) + r, 2 * (ρ + 2 * r * (n * K) + r) + 1,
    fun p A => ((circuitOrder n K).reverse.map (circuitBoxLayer (fun k => (u k)ᴴ) p)).prod *
      push (circuitIncl hρ) A *
      (((circuitOrder n K).reverse.map (circuitBoxLayer (fun k => (u k)ᴴ) p)).prod)ᴴ,
    fun p A => ((circuitOrder n K).map (circuitBoxLayer u p)).prod * push (circuitIncl hρ) A *
      (((circuitOrder n K).map (circuitBoxLayer u p)).prod)ᴴ, ?_⟩
  intro N M _ _ hN hM c hc x A
  constructor
  · have h := circuitLayers_conj_plane hu' hN hM hc x hρ A (circuitOrder n K).reverse
      (by rw [List.length_reverse, circuitOrder_length])
    rw [← circuitLayers_conjTranspose u (by omega) (by omega) hc, ← circuit_eq_layers,
      Matrix.conjTranspose_conjTranspose] at h
    exact h
  · have h := circuitLayers_conj_plane hu hN hM hc x hρ A (circuitOrder n K)
      (by rw [circuitOrder_length])
    rw [← circuit_eq_layers] at h
    exact h

/-- All registers at sites within sup distance `d` of the sites of `S`. -/
def thicken {N M : ℕ} (d : ℕ) (S : Set (Torus N M)) : Set (Reg N M) :=
  {p | ∃ y ∈ S, ∃ z ∈ Box d, p.1 = toTorus y z}

/-- Conjugation enlarges every support by at most a fixed distance. -/
theorem planeCircuit_thicken {n : ℕ} (K r : ℕ) (u : Fin n → Op (Box r × Fin 4))
    (hu : ∀ k, (u k)ᴴ * u k = 1 ∧ u k * (u k)ᴴ = 1) :
    ∃ d n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
      ∀ c : Torus N M → Fin K, Proper r c → ∀ (S : Set (Torus N M)) (A : Op (Reg N M)),
        IsLocal {p | p.1 ∈ S} A →
        IsLocal (thicken d S) (planeCircuit u c * A * (planeCircuit u c)ᴴ) := by
  refine ⟨2 * r * (n * K), 2 * r + 1, ?_⟩
  intro N M _ _ hN hM c hc S A hA
  have h := circuitLayers_conj_local hu hN hM hc (circuitOrder n K) hA
  rw [circuitOrder_length, ← circuit_eq_layers] at h
  exact h

end SpinLiquid
