-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How a program in form grows. -/
import Direct.Tidy
import Direct.Later
namespace Readable
open KL List
def Grows (ts ts' : List Toss) : Prop := ∀ r : ℕ, ∀ t ∈ ts[r]?, ∃ u ∈ ts'[r]?, t.counts <+: u.counts ∧ t.made.toList ⊆ u.made.toList
variable {ts ts' : List Toss} {B : Start} {P : Program} {l m : List Step} {x : Step} {id r : ℕ}
theorem mem_madeBy {q d} : q ∈ madeBy (ts.drop d) r ↔ ∃ j < r, ∃ t ∈ ts[d + j]?, ∃ k, (q.1, k, q.2) ∈ t.made.toList := by
  simp only [madeBy, mem_flatMap, mem_map, mem_iff_getElem? (l := take ..), getElem?_take, getElem?_drop, Option.ite_none_right_eq_some, Option.mem_def]
  exact ⟨fun ⟨t, ⟨j, a, b⟩, y, c, e⟩ => ⟨j, a, t, b, y.2.1, e ▸ c⟩, fun ⟨j, a, t, b, _, c⟩ => ⟨t, ⟨j, a, b⟩, _, c, rfl⟩⟩
theorem Grows.made (g : Grows ts ts') (d) {r'} (le : r ≤ r') : madeBy (ts.drop d) r ⊆ madeBy (ts'.drop d) r' := fun _ h =>
  let ⟨j, a, t, b, k, c⟩ := mem_madeBy.1 h; let ⟨u, e, f⟩ := g _ t b; mem_madeBy.2 ⟨j, a.trans_le le, u, e, k, f.2 c⟩
theorem Grows.length (g : Grows ts ts') : ts.length ≤ ts'.length := Nat.le_of_not_lt fun h => by
  obtain ⟨u, e, -⟩ := g _ _ (getElem?_eq_getElem h); simp at e
theorem Grows.refl : Grows ts ts := fun _ t e => ⟨t, e, prefix_rfl, Subset.refl _⟩
theorem Grows.push {t} : Grows ts (ts ++ [t]) := fun _ u e => ⟨u, (getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, prefix_rfl, Subset.refl _⟩
theorem Grows.modify {f : Toss → Toss} (h : ∀ t, t.counts <+: (f t).counts ∧ t.made.toList ⊆ (f t).made.toList) : Grows ts (ts.modify r f) := fun j t e =>
  ⟨_, by rw [Option.mem_def, getElem?_modify, show ts[j]? = _ from e]; rfl, by split; exacts [h t, ⟨prefix_rfl, Subset.refl _⟩]⟩
theorem seenBy_grows {S S'} (a : S ⊆ S') (g : Grows ts ts') : seenBy S ts l ⊆ seenBy S' ts' (l ++ m) := Subset.trans (seenBy_mono a fun _ => g.made 0 le_rfl) seenBy_append
theorem Tied.grows {z} (h : Tied l ts z) (g : Grows ts ts') : Tied (l ++ m) ts' z :=
  let ⟨pre, post, a, b, c⟩ := h; ⟨pre, post ++ m, by simp [a], b, g.made _ g.length c⟩
theorem made_modify {f : Toss → Toss} {t new} (e : ts[r]? = some t) (h : (f t).made.toList = t.made.toList ++ new) :
    ((madeBy (ts.modify r f) (ts.modify r f).length).map (·.1)).Perm (new.map (·.1) ++ (madeBy ts ts.length).map (·.1)) := by
  simp only [madeBy, take_length]
  induction ts generalizing r with
  | nil => cases e
  | cons a l ih =>
    cases r
    · cases e; simp only [modify_zero_cons, flatMap_cons, h, map_append, map_map, append_assoc]; exact perm_append_comm_assoc ..
    · simp only [modify_succ_cons, flatMap_cons, map_append]; exact ((ih e).append_left _).trans (perm_append_comm_assoc ..)
namespace Program.Tidy
variable (h : P.Tidy B)
include h
/-- More steps, tosses, arrays and checks, each in form. -/
theorem grow {data drawn checks new} (g : Grows P.tosses ts) : let Q := { P with steps := P.steps ++ m, tosses := ts, data := P.data ++ data, drawn := P.drawn ++ drawn, checks := P.checks ++ checks }
    Walk (Q.found B) (Q.oracles B) ts P.steps m → (P.tosses.length + draws m = ts.length ∧ ∀ t ∈ ts, t.Ok) → Q.written.Perm (new ++ P.written) → (new.Nodup ∧ ∀ i ∈ new, Numbered i ∧ i ∉ P.written) →
    ((data.map (·.1)).Nodup ∧ ∀ q ∈ data, IsListed q.1 ∧ q.1 ∉ P.data.map (·.1)) →
    (∀ c ∈ checks, c.pending = [] ∧ ids c.terms ⊆ Q.visible B ++ B.brought ∧ ∀ k ∈ KL.names c.terms, k.1 < ts.length) → Q.Tidy B := by
  intro Q w t p n d c
  have f : P.found B ⊆ Q.found B := fun i => by simp only [found, base, Q, map_append, mem_append]; tauto
  refine ⟨walk_append.2 ⟨h.walk.mono f (Subset.refl _) fun _ => g.made 0 le_rfl, w⟩, ⟨by rw [← t.1, ← h.tossed.1]; exact countP_append, t.2⟩,
    ⟨p.nodup_iff.2 (nodup_append.2 ⟨n.1, h.new.1, fun a u b v e => (n.2 a u).2 (e ▸ v)⟩), fun i u => (mem_append.1 (p.subset u)).elim (n.2 i · |>.1) (h.new.2 i)⟩,
    ⟨?_, forall_mem_append.2 ⟨h.listed.2, (d.2 · · |>.1)⟩⟩, forall_mem_append.2 ⟨fun y u => (h.checks y u).imp_right (.imp (fun a i v => ?_) fun a k v => (a k v).trans_le g.length), c⟩,
    fun q u => (h.index q u).imp_right (.imp_right (.imp_right (.imp fun few => .imp (subset_append_of_subset_left _) (.imp_right (.imp_right (.mono (fun i => ?_) (Subset.refl _) fun _ => Subset.refl _))))))⟩
  · rw [map_append]; exact nodup_append.2 ⟨h.listed.1, d.1, fun a u => forall_mem_map.2 fun b v e => (d.2 b v).2 (e ▸ u)⟩
  · exact mem_append.2 ((mem_append.1 (a v)).imp_left (seenBy_grows f g ·))
  · simp only [Q, map_append, mem_append]; tauto
theorem emit (nd : x.isDraw = false) (w : x.writes = [id]) (ok : x.Ok (P.found B) (P.oracles B) P.tosses P.steps) (new : Numbered id ∧ id ∉ P.written) : Tidy B { P with steps := P.steps ++ [x] } := by
  have := h.grow (m := [x]) (data := []) (drawn := []) (checks := []) (new := [id]) .refl
  simp only [append_nil] at this
  refine this ⟨ok, trivial⟩ ⟨by simp [draws, nd], h.tossed.2⟩ ?_ ⟨nodup_singleton _, forall_mem_singleton.2 new⟩ ⟨.nil, nofun⟩ nofun
  simp only [written, definitions, ← append_assoc, flatMap_append, flatMap_singleton, w]
  exact (perm_append_comm.trans (by simp)).append_right _
theorem draw {work} (w : work ≤ 32) : Tidy B { P with steps := P.steps ++ [.draw], tosses := P.tosses ++ [{ work }] } := by
  have := h.grow (m := [.draw]) (data := []) (drawn := []) (checks := []) (new := []) (.push (t := { work }))
  simp only [append_nil] at this
  exact this ⟨trivial, trivial⟩ ⟨by simp [draws, Step.isDraw], forall_mem_append.2 ⟨h.tossed.2, forall_mem_singleton.2 ⟨w, by simp, nofun⟩⟩⟩
    (by simp [written, definitions, madeBy, Step.writes, take_of_length_le]) ⟨.nil, nofun⟩ ⟨.nil, nofun⟩ nofun
theorem toss {f : Toss → Toss} {t new} (e : P.tosses[r]? = some t) (a : ∀ t, t.counts <+: (f t).counts ∧ (f t).made.toList = t.made.toList ++ new) (ok : (f t).Ok)
    (n : (new.map (·.1)).Nodup ∧ ∀ i ∈ new.map (·.1), Numbered i ∧ i ∉ P.written) : Tidy B { P with tosses := P.tosses.modify r f } := by
  have := h.grow (m := []) (data := []) (drawn := []) (checks := []) (new := new.map (·.1)) (.modify (r := r) fun t => (a t).imp_right (· ▸ subset_append_left ..))
  simp only [append_nil] at this
  refine this trivial ⟨by simp [draws], fun u v => ?_⟩ (((made_modify e (a t).2).append_left _).trans (perm_append_comm_assoc ..)) n ⟨.nil, nofun⟩ nofun
  obtain ⟨j, v⟩ := mem_iff_getElem?.1 v
  obtain ⟨y, b, rfl⟩ := Option.map_eq_some_iff.1 ((getElem?_modify ..).symm.trans v)
  split; · subst j; cases e.symm.trans b; exact ok
  exact h.tossed.2 y (mem_of_getElem? b)
theorem check {c : Claim} (a : c.pending = [] ∧ ids c.terms ⊆ P.visible B ++ B.brought ∧ ∀ k ∈ KL.names c.terms, k.1 < P.tosses.length) : Tidy B { P with checks := P.checks ++ [c] } :=
  { h with checks := forall_mem_append.2 ⟨h.checks, forall_mem_singleton.2 a⟩ }
theorem list {data} (a : (map (·.1) data).Nodup ∧ ∀ q ∈ data, IsListed q.1 ∧ q.1 ∉ P.data.map (·.1)) : Tidy B { P with data := P.data ++ data } := by
  have := h.grow (m := []) (data := data) (drawn := []) (checks := []) (new := []) .refl
  simp only [append_nil] at this
  exact this trivial ⟨rfl, h.tossed.2⟩ .rfl ⟨.nil, nofun⟩ a nofun
theorem drawing {q : ℕ × ℕ × Made} (a : Numbered q.1 ∧ q.1 ∉ P.written) : Tidy B { P with drawn := P.drawn ++ [q] } := by
  have := h.grow (m := []) (data := []) (drawn := [q]) (checks := []) (new := [q.1]) .refl
  simp only [append_nil] at this
  refine this trivial ⟨rfl, h.tossed.2⟩ ?_ ⟨nodup_singleton _, forall_mem_singleton.2 a⟩ ⟨.nil, nofun⟩ nofun
  simp only [written, definitions, map_append, append_assoc]; exact perm_append_comm_assoc ..
omit h in
theorem walk_high {S S' O} (a : ∀ i ∈ S, 2 ^ 25 ≤ i → i ∈ S') : ∀ {l pre}, (∀ x ∈ l, ∃ i vs ts, x = .define i vs ts ∧ ∀ j ∈ ids ts, 2 ^ 25 ≤ j) → Walk S O [] pre l → Walk S' [] [] pre l
  | [], _, _, _ => trivial
  | x :: _, _, d, w => by
    obtain ⟨_, _, _, rfl, b⟩ := d x (.head _)
    refine ⟨⟨fun j u => ?_, w.1.2⟩, walk_high a (fun y u => d y (.tail _ u)) w.2⟩
    have := w.1.1 u; simp only [seenBy, mem_append] at this ⊢; exact this.imp_left (.imp_left (a j · (b j u)))
/-- The steps so far define the index. -/
theorem indexed {n c r body} (low : ∀ i ∈ B.shown, i < 2 ^ 25) (none : P.tosses = [] ∧ P.index = none ∧ P.checks = []) (a : 0 < n ∧ n ≤ 2 ^ 35) : let x := Step.define indexRows [c, r] body
    x.Ok (P.found B) (P.oracles B) P.tosses P.steps → (∀ y ∈ P.steps ++ [x], ∃ i vs ts, y = .define i vs ts ∧ ∀ j ∈ ids ts, 2 ^ 25 ≤ j) →
    (P.data.length ≤ 16 ∧ ∀ q ∈ P.data, ¬q.2.2 matches .first _ | .depth _) → Tidy B { P with steps := [], index := some (n, P.steps ++ [x]) } := by
  intro x ok d few
  have w := h.walk.snoc ok; have k := h.new
  refine ⟨trivial, by simp [none, draws], by simpa [written, definitions, none] using k, h.listed, by simp [none], ?_⟩
  rintro _ ⟨⟩
  refine ⟨a, all_eq_true.2 fun y u => by obtain ⟨_, _, _, rfl, -⟩ := d y u; rfl, ⟨c, r, body, getLast?_concat⟩, _, Subset.refl _, few.1, few.2, walk_high (fun i u v => ?_) d (none.1 ▸ w)⟩
  simp only [found, none, Option.toList_none, map_nil, append_nil] at u
  exact (mem_append.1 u).resolve_left fun u => by have := low i u; omega
end Program.Tidy
end Readable
