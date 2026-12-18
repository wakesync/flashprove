-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Not claimed. FaceProof/Derived/Rules.lean: what the derivations of Face/DerivedSeedsRules keep, and the controls.
-/
import Face.DerivedSeedsRules
import FaceProof.Derived.Service

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference.Derived
open Prob HashCore.ZK
variable {C γ : Type} {layout : SeedLayout} {name : ℕ ↪ layout.Label}

theorem tail_le (B : ℕ) {j m : ℕ} (h : j < m) : (1 : ℝ≥0∞) / ((j + 1) * (j + 2) * B : ℕ) + 1 / ((m + 1) * B : ℕ) ≤ 1 / ((j + 1) * B : ℕ) := by
  have a : (1 : ℝ≥0∞) / ((m + 1) * B : ℕ) ≤ (j + 1 : ℕ) / ((j + 1) * (j + 2) * B : ℕ) := by
    rw [mul_assoc, Nat.cast_mul (j + 1), ← mul_one ((j + 1 : ℕ) : ℝ≥0∞), mul_assoc, ENNReal.mul_div_mul_left _ _ (by simp) (by simp), one_mul]
    exact ENNReal.div_le_div_left (Nat.cast_le.2 (Nat.mul_le_mul_right _ (by omega))) _
  refine (add_le_add le_rfl a).trans_eq ?_
  rw [← ENNReal.add_div, ← ENNReal.mul_div_mul_left 1 _ (c := (j + 2 : ℕ)) (by simp) (by simp)]
  congr 1 <;> push_cast <;> ring

theorem spare (B b j : ℕ) (big : 1 < B) : let k := if b + 1 ∣ B then 1 else Nat.clog B ((b + 1) * ((j + 1) * (j + 2))) + 1
    ((B ^ k % (b + 1) : ℕ) : ℝ≥0∞) / (B ^ k : ℕ) ≤ 1 / ((j + 1) * (j + 2) * B : ℕ) := by
  intro k
  by_cases d : b + 1 ∣ B
  · rw [show k = 1 from if_pos d, pow_one, Nat.mod_eq_zero_of_dvd d]; simp
  rw [show k = _ from if_neg d, ← ENNReal.mul_div_mul_left 1 _ (c := (b + 1 : ℕ)) (by simp) (by simp), mul_one, ← Nat.cast_mul, ← mul_assoc (b + 1) _ B]
  exact ENNReal.div_le_div (Nat.cast_le.2 (Nat.mod_lt _ b.succ_pos).le) (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_pow_clog big _)))

/-- The bias so far leaves room for all later draws. -/
def Room (n : List (SeedNote C γ)) : Prop := (n.map (·.bias)).sum + 1 / ((n.length + 1) * 2 ^ 256 : ℕ) ≤ 1 / 2 ^ 256

theorem Room.start : Room ([] : List (SeedNote C γ)) := by rw [Room, List.map_nil, List.sum_nil, zero_add, List.length_nil, Nat.zero_add, one_mul, Nat.cast_pow]; rfl
theorem Room.more {n m : List (SeedNote C γ)} (r : Room n) (long : n.length < m.length) (h : (m.map (·.bias)).sum ≤ 1 / ((n.length + 1) * (n.length + 2) * 2 ^ 256 : ℕ) + (n.map (·.bias)).sum) : Room m :=
  (add_le_add h le_rfl).trans (by rw [add_comm (1 / _), add_assoc]; exact (add_le_add le_rfl (tail_le _ long)).trans r)
theorem Room.cons {n : List (SeedNote C γ)} (r : Room n) {x} (h : x.bias = 0) : Room (x :: n) := r.more (Nat.lt_succ_self _) (by rw [List.map_cons, List.sum_cons, h]; exact add_le_add zero_le le_rfl)
theorem Room.read {n m : List (SeedNote C γ)} (r : Room n) {b v l} (k : l.length = digestsFor b n.length) (le : n.length ≤ m.length) (e : (m.map (·.bias)).sum = (n.map (·.bias)).sum) : Room (notesAfterRead b v l m) :=
  r.more (by simp only [notesAfterRead, List.length_cons, List.length_append]; omega) (by
    rw [(read_facts b v l m).2.2.2.2, e, k]; exact add_le_add (spare (2 ^ 256) b _ (Nat.one_lt_two_pow (by decide))) le_rfl)

/-- Parents first, labels among the names below the number of steps, nodes apart under f. -/
def Fine (name : ℕ ↪ layout.Label) (f : SeedNode layout.Label → γ) (ns : List (SeedStep layout.Label)) : Prop :=
  ParentsFirst ns ∧ (∀ u ∈ ns.filterMap (·.node), u.parent < kept ns ∧ ∃ i < ns.length, u.label = name i) ∧ ((ns.filterMap (·.node)).map f).Nodup

variable {f : SeedNode layout.Label → γ} {ns : List (SeedStep layout.Label)}
theorem Fine.root (h : Fine name f ns) : Fine name f (.root :: ns) :=
  ⟨⟨nofun, h.1⟩, fun u m => ⟨(h.2.1 u m).1.trans_le (kept_cons _ ns ▸ Nat.le_add_right ..), (h.2.1 u m).2.imp fun _ k => ⟨k.1.trans (Nat.lt_succ_self _), k.2⟩⟩, h.2.2⟩
theorem Fine.node (h : Fine name f ns) {s u i} (is : s.node = some u) (p : u.parent < kept ns) (le : i ≤ ns.length) (l : u.label = name i) (new : ∀ u' ∈ ns.filterMap (·.node), f u' ≠ f u) : Fine name f (s :: ns) := by
  have k : kept ns ≤ kept (s :: ns) := kept_cons _ ns ▸ Nat.le_add_right ..
  rw [Fine, List.filterMap_cons_some is]
  exact ⟨⟨fun _ e => Option.some.inj (is.symm.trans e) ▸ p, h.1⟩, List.forall_mem_cons.2 ⟨⟨p.trans_le k, i, Nat.lt_succ_of_le le, l⟩, fun u m => ⟨(h.2.1 u m).1.trans_le k, (h.2.1 u m).2.imp fun _ k => ⟨k.1.trans (Nat.lt_succ_self _), k.2⟩⟩⟩,
    List.nodup_cons.2 ⟨fun m => let ⟨u', a, b⟩ := List.mem_map.1 m; new u' a b, h.2.2⟩⟩
theorem Fine.named (tells : ∀ u u', f u = f u' → u.label = u'.label) (h : Fine name f ns) {s u} (is : s.node = some u) (p : u.parent < kept ns) (l : u.label = name ns.length) : Fine name f (s :: ns) :=
  h.node is p le_rfl l fun u' m e => let ⟨_, a, b⟩ := (h.2.1 u' m).2; a.ne (name.injective (b.symm.trans ((tells _ _ e).trans l)))

theorem leaf_counts (l : List (SeedNode γ)) (ns) : let ms := (l.map SeedStep.leaf).reverse ++ ns
    ms.countP (·.isRoot) = ns.countP (·.isRoot) ∧ ms.countP (·.isInner) = ns.countP (·.isInner) ∧ ms.filter (·.isInner) = ns.filter (·.isInner) ∧ ms.length = ns.length + l.length := by
  simp [SeedStep.isRoot, SeedStep.isInner, List.countP_map, Function.comp_def, List.filter_map, Nat.add_comm]

theorem Fine.leaves (tells : ∀ u u', f u = f u' → u.label = u'.label) (h : Fine name f ns) {p} (lt : p < kept ns) : ∀ k, Fine name f (((leavesUnder layout name p ns.length k).map .leaf).reverse ++ ns)
  | 0 => h
  | k + 1 => by
    have c := leaf_counts (leavesUnder layout name p ns.length k) ns
    have := (leaves tells h lt k).named tells (s := .leaf ⟨p, name (ns.length + k), fun _ => []⟩) rfl (by rw [kept, c.1, c.2.1]; exact lt) (by rw [c.2.2.2]; simp [leavesUnder])
    simpa [leavesUnder, List.range_succ] using this

theorem under_length (p i k) : (leavesUnder layout name p i k).length = k := by simp [leavesUnder]

/-- What the chain keeps. -/
def Chained (name : ℕ ↪ layout.Label) (n : List (SeedNote C layout.Label)) : Prop := let ns := n.filterMap (·.step)
  Fine name (·.label) ns ∧ Room n ∧ n.countP (·.isForLabel) = 0 ∧ .fresh ∉ n ∧ n.countP (·.isDraw) = ns.countP (·.isRoot) ∧ (ns = [] ∨ ns.countP (·.isRoot) = 1) ∧
    ((ns.filter (·.isInner)).filterMap (·.node)).map (·.parent) = (List.range (ns.countP (·.isInner))).reverse

theorem Chained.link {n m : List (SeedNote C layout.Label)} (r : Room n) (le : n.length ≤ m.length) (e : (m.map (·.bias)).sum = (n.map (·.bias)).sum) (h : Chained name m) (one : (m.filterMap (·.step)).countP (·.isRoot) = 1) (b v) :
    let ns := m.filterMap (·.step); let last := ns.countP (·.isInner)
    let after := notesAfterRead b v (leavesUnder layout name (last + 1) (ns.length + 1) (digestsFor b n.length)) (.made (.inner ⟨last, name ns.length, (·.headD [])⟩) :: m)
    Chained name after ∧ (after.filterMap (·.step)).countP (·.isInner) = last + 1 := by
  intro ns last after
  obtain ⟨a, -, c, d, g, -, j⟩ := h
  obtain ⟨s, -, t, u, -⟩ := read_facts b v (leavesUnder layout name (last + 1) (ns.length + 1) (digestsFor b n.length)) (.made (.inner ⟨last, name ns.length, (·.headD [])⟩) :: m)
  obtain ⟨x, y, z, -⟩ := leaf_counts (leavesUnder layout name (last + 1) (ns.length + 1) (digestsFor b n.length)) (.inner ⟨last, name ns.length, (·.headD [])⟩ :: ns)
  have a' := a.named (fun _ _ => id) (s := .inner ⟨last, name ns.length, (·.headD [])⟩) rfl (by rw [kept, one]; exact Nat.lt_one_add_iff.2 le_rfl) rfl
  have i : (SeedStep.inner ⟨last, name ns.length, (·.headD [])⟩ :: ns).countP (·.isInner) = last + 1 := List.countP_cons_of_pos rfl
  replace s : after.filterMap (·.step) = _ ++ (_ :: ns) := s
  unfold Chained
  simp only [s]
  refine ⟨⟨a'.leaves (fun _ _ => id) (by rw [kept, i]; exact Nat.lt_add_of_pos_left (one.symm ▸ Nat.one_pos :)) _, r.read (under_length ..) (le.trans (Nat.le_succ _)) ((zero_add _).trans e), t.trans c, ?_, (u.trans g).trans x.symm, .inr (x.trans one), ?_⟩, y.trans i⟩
  · simpa [after, notesAfterRead] using d
  · rw [z, y, i, List.range_succ, List.reverse_append, ← j]; rfl

theorem chain_step {n after : List (SeedNote C layout.Label)} {b} (h : Chained name n) (l : RecipeLeaves (Label := layout.Label) b after ((Derivation.chain layout name C).recipe n b) n) :
    Chained name after ∧ (after.filterMap (·.step)).countP (·.isInner) = (n.filterMap (·.step)).countP (·.isInner) + 1 := by
  by_cases e : n.filterMap (·.step) = []
  · obtain ⟨v, -, rfl⟩ : ∃ v ≤ b, after = _ := (congrArg (RecipeLeaves b after · n) (if_pos e)).mp l
    have s : (SeedNote.made .root :: n).filterMap (·.step) = [.root] := congrArg (SeedStep.root :: ·) e
    obtain ⟨a, r, c, d, g, -, -⟩ := h
    have k := Chained.link (m := .made .root :: n) r (Nat.le_succ _) (zero_add _) ⟨a.root, r.cons rfl, c, by simpa using d, by rw [List.countP_cons_of_pos rfl, g, s, e]; rfl, .inr (by rw [s]; rfl), by rw [s]; rfl⟩ (by rw [s]; rfl) b v
    rw [s] at k
    rw [e]
    exact k
  · obtain ⟨v, -, rfl⟩ : ∃ v ≤ b, after = _ := (congrArg (RecipeLeaves b after · n) (if_neg e)).mp l
    exact h.link h.2.1 le_rfl rfl (h.2.2.2.2.2.1.resolve_left e) b v

theorem chained {n} (w : (Derivation.chain layout name C).Writes n) : Chained name n := by
  induction w with
  | start => exact ⟨⟨trivial, nofun, .nil⟩, .start, rfl, nofun, rfl, .inl rfl, rfl⟩
  | call _ _ h => exact ⟨h.1, h.2.1.cons rfl, h.2.2.1, fun m => h.2.2.2.1 ((List.mem_cons.1 m).resolve_left nofun), h.2.2.2.2⟩
  | asked _ _ _ h => exact ⟨h.1, h.2.1.cons rfl, h.2.2.1, fun m => h.2.2.2.1 ((List.mem_cons.1 m).resolve_left nofun), h.2.2.2.2⟩
  | drew _ _ l h => exact (chain_step h l).1

theorem some_end (b) : ∀ r (n : List (SeedNote C γ)), ∃ after, RecipeLeaves b after r n
  | .fresh, _ | .read _, _ => ⟨_, 0, Nat.zero_le _, rfl⟩
  | .root r, _ | .inner _ r, _ => some_end b r _
  | .ask _ r, _ => (some_end b (r default) _).imp fun _ h => ⟨_, h⟩

theorem deep {A B : Type} : ∀ d, ∃ n, (Derivation.chain layout name (A ⊕ B)).Writes n ∧ n.filterMap (·.called) = [] ∧ (n.filterMap (·.step)).countP (·.isInner) = d
  | 0 => ⟨[], .start, rfl, rfl⟩
  | d + 1 => let ⟨_, w, c, e⟩ := deep d; let ⟨a, l⟩ := some_end 0 _ _
    ⟨a, w.drew 0 l, (called_of l).trans c, (chain_step (chained w) l).2.trans (congrArg (· + 1) e)⟩

end VerifiableInference.Derived
