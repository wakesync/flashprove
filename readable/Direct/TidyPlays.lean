-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A play leaves a program in form. -/
import Direct.TidySteps
import Direct.FinishTidy
import Direct.CountsPlays
noncomputable section
namespace Readable.Direct
open KL List
variable (B : Start)
def Sees (P : Program) : Seen → Prop
  | .leaf i | .sealed i => i ∈ P.visible B
  | .coin k n => ∃ t ∈ P.tosses[k.1]?, t.counts[k.2]? = some n
  | .word i n rows => (i, n, rows) ∈ P.oracles B ++ P.steps.flatMap (·.oracle)
  | .made i how => (i, how) ∈ madeBy P.tosses P.tosses.length
  | .tied z => Tied P.steps P.tosses z
  | _ => True
namespace Script
variable (c : Script)
/-- The steps ahead of the delegation point. -/
def early : List Step := c.delegated.elim c.steps.toList (c.steps.toList.take ·.1)
/-- The program so far. The inputs have no definition yet. -/
def raw : Program :=
  { steps := c.early ++ c.delegated.elim [] fun q => .define q.2.inputs[0]! [] [] :: c.steps.toList.drop q.1, tosses := c.tosses.toList, checks := c.checks.toList
    data := c.data.toList, names := #[], drawn := c.drawn.toList, laid := c.laid, index := if c.indexSteps.isEmpty then none else some (c.positions, c.indexSteps.toList) }
def Below (i : ℕ) : Prop := i < 2 ^ 23 ∧ c.Picked i ∨ 2 ^ 25 ≤ i ∧ i < 2 ^ 34 ∧ (i - 2 ^ 25) % 2 ^ 32 < c.counts.numbers ∨ 2 ^ 44 ≤ i ∧ i < c.computed
variable {c} {d : Script} {x : Step}
theorem raw_push (h : c.Placed) (a : d.steps = c.steps.push x) (b : d.delegated = c.delegated) : d.raw.steps = c.raw.steps ++ [x] ∧ c.early <+: d.early ∧ d.Placed := by
  refine ⟨?_, ?_, fun q m => (h q (b ▸ m)).trans (by simp [a])⟩ <;> simp only [raw, early, a, b] <;> rcases e : c.delegated with _ | q
  any_goals simp; done
  all_goals have : q.1 ≤ c.steps.toList.length := h _ e; simp [take_append_of_le_length this, drop_append_of_le_length this]
theorem raw_handed {X : Circuit} {i ids} (none : c.delegated = none) (a : d.steps = c.steps) (b : d.delegated = some (c.steps.size, X)) (e : X.inputs = i :: ids) :
    d.raw.steps = c.raw.steps ++ [.define i [] []] := by simp [raw, early, none, a, b, e, take_of_length_le]
end Script
/-- The lists of the layout are those noted, and the index has these sizes. -/
def _root_.Readable.Program.Laid (P : Program) : Prop := (P.data.map (·.2)).filter (isLayout ·.2) = P.laid ∧ ∀ q ∈ P.index, q.1 = 2 ^ 31 ∧ (indexSizes q.2).1 = 2 ^ 27 ∧ (indexSizes q.2).2 ≤ 4096
variable [Setting]
def Leafed (x : Step) : Prop := ∀ id n rows r, x = .commit id n rows r → r ≠ 99 ∧ (Setting.parameters.salted → r = 0)
structure Formed (c : Script) (seen : Seen → Prop) : Prop where
  placed : c.Placed
  tidy : c.raw.Tidy B
  sees : ∀ a, seen a ∨ a ∈ c.marks → Sees B c.raw a
  below : ∀ i ∈ c.raw.written, c.Below i
  data : ∀ q ∈ c.raw.data, Setting.parameters.lists q.2.2 ∧ ∃ k < c.raw.data.length, q.1 = listedNumber Setting.parameters.delegates k
  sums : ∀ t ∈ c.raw.tosses, t.counts.sum < 2 ^ 60
  hot : (c.hot → c.raw.steps.foldl Step.clears true = true) ∧ (c.raw.steps.any (·.opensIndex) → c.Opened indexWord)
  fed : ∀ q ∈ c.fed, q.2.1.id ∈ seenBy (c.raw.found B) c.raw.tosses c.early
  drawn : ∀ q ∈ c.raw.drawn, (Setting.parameters.salted = false ∧ Setting.parameters.delegates) ∧ q.2.2 matches .matrix ..
  laid : c.raw.Laid
  rest : (c.indexSteps = #[] ↔ c.positions = 0) ∧ (∀ q ∈ c.delegated, q.2.words = if classed then some wordsNumber else none) ∧ ∀ x ∈ c.raw.steps, Leafed x
/-- The setting begins with these. -/
structure TidyBegins : Prop where
  shown : (∀ i ∈ Setting.shown, i ∈ B.shown) ∧ ∀ i ∈ B.shown, i < 2 ^ 25
  words : ∀ q ∈ Setting.words, q ∈ B.oracles
  brought : 0 < Setting.parameters.owns → ∀ i, Brought i → i ∈ B.brought
variable {B} {c d : Script} {s s' : Seen → Prop} {P Q : Program} {a : Seen} {ω : World}
omit [Setting] in
theorem Sees.grow {m} (h : Sees B P a) (e : Q.steps = P.steps ++ m) (f : P.found B ⊆ Q.found B) (o : Q.index = P.index) (g : Grows P.tosses Q.tosses) : Sees B Q a := by
  cases a <;> try trivial
  all_goals simp only [Sees, Program.visible, Program.oracles, e, o] at h ⊢
  case leaf | sealed => exact seenBy_grows f g h
  case coin => obtain ⟨t, u, v⟩ := h; obtain ⟨y, w, ⟨_, z⟩, -⟩ := g _ t u; exact ⟨y, w, z ▸ (getElem?_append_left (List.getElem?_eq_some_iff.1 v).1).trans v⟩
  case word => rw [flatMap_append, ← append_assoc]; exact mem_append_left _ h
  case made => exact g.made 0 g.length h
  case tied => exact h.grows g
theorem TidyBegins.first (b : TidyBegins B) (h : a.first) : Sees B P a := by
  cases a <;> try cases h
  · exact mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _ (b.shown.1 _ h))))
  · exact mem_append_left _ (mem_append_left _ (b.words _ h))
theorem Formed.see (h : Formed B c ω.seen) {new p} (k : ∀ a ∈ new, Sees B c.raw a) : Formed B c (ω.and new p).seen :=
  { h with sees a m := m.elim (·.elim (h.sees a <| .inl ·) (k a)) (h.sees a <| .inr ·) }
theorem Formed.shows (h : Formed B c ω.seen) {id x sealed} (k : id ∈ c.raw.visible B) : Formed B c (ω.shows id x sealed).seen :=
  h.see (forall_mem_singleton.2 (by cases sealed <;> exact k))
theorem Formed.past (h : Formed B c s) {k n} (m : s (.coin k n)) : k.1 < c.raw.tosses.length := let ⟨_, u, _⟩ := h.sees _ (.inl m); (List.getElem?_eq_some_iff.1 u).1
theorem Formed.defines (h : Formed B c ω.seen) {id vs ts O} (k : ω.Scopes vs ts) : (Step.define id vs ts).Ok (c.raw.found B) O c.raw.tosses c.raw.steps :=
  ⟨fun i m => h.sees (.leaf i) (.inl ((k.1 i m).resolve_right not_false)), ⟨fun y m => .inl (h.tidy.tossed.1 ▸ h.past (k.2.1 y m).choose_spec), k.2.2.1⟩, k.2.2.2⟩
theorem Formed.check (h : Formed B c ω.seen) {vs ts more} (k : ω.Scopes vs ts more) (b : ∀ i, more i → i ∈ B.brought) : Formed B { c with checks := c.checks.push ⟨[], ts⟩ } ω.seen :=
  { h with
    tidy := by simpa only [Script.raw, Script.early, Array.toList_push] using h.tidy.check (c := ⟨[], ts⟩) ⟨rfl, fun i m => mem_append.2 ((k.1 i m).imp (h.sees (.leaf i) <| .inl ·) (b i)), fun y m => h.past (k.2.1 y m).choose_spec⟩
    sees a m := (h.sees a m).grow (append_nil _).symm (Subset.refl _) rfl .refl }
theorem Formed.emit (h : Formed B c ω.seen) {x id p} (e : d.raw.steps = c.raw.steps ++ [x] ∧ c.early <+: d.early ∧ d.Placed) (same : d.raw = { c.raw with steps := d.raw.steps } ∧ d.fed = c.fed ∧ d.marks = c.marks)
    (nd : x.isDraw = false) (w : x.writes = [id]) (ok : x.Ok (c.raw.found B) (c.raw.oracles B) c.raw.tosses c.raw.steps) (new : Numbered id ∧ ¬c.Below id ∧ d.Below id)
    (more : c.counts.numbers ≤ d.counts.numbers ∧ c.leaves ≤ d.leaves ∧ ∀ y ∈ c.steps, y ∈ d.steps) (hot : (d.hot → c.hot ∧ x.clears true) ∧ (x.opensIndex → x ∈ d.steps))
    (seen : x.shows ⊆ d.raw.visible B → x.oracle ⊆ d.raw.oracles B ++ d.raw.steps.flatMap (·.oracle) → Sees B d.raw a)
    (rest : (d.indexSteps = #[] ↔ d.positions = 0) ∧ (∀ q ∈ d.delegated, q.2.words = if classed then some wordsNumber else none) ∧ Leafed x := by have := ‹Formed _ _ _›.rest; exact ⟨this.1, this.2.1, nofun⟩) :
    Formed B d (ω.and [a] p).seen := by
  obtain ⟨e, ⟨m, early⟩, placed⟩ := e; obtain ⟨raw, fed, marks⟩ := same; rw [e] at raw
  refine Formed.see ⟨placed, raw ▸ h.tidy.emit nd w ok ⟨new.1, (new.2.1 <| h.below _ ·)⟩, fun a u => (h.sees a (marks ▸ u)).grow e (raw ▸ Subset.refl _) (raw ▸ rfl) (raw ▸ .refl), fun i u => ?_,
    raw ▸ h.data, raw ▸ h.sums, ⟨fun u => ?_, fun u => ?_⟩, fun q u => ?_, raw ▸ h.drawn, raw ▸ h.laid, rest.imp_right (.imp_right fun u => e ▸ forall_mem_append.2 ⟨h.rest.2.2, forall_mem_singleton.2 u⟩)⟩
    (forall_mem_singleton.2 (seen (fun i u => by simp [Program.visible, seenBy, e, u]) fun i u => by simp [e, u]))
  · have : i ∈ c.raw.written ∨ i = id := by rw [raw] at u; simp only [Program.written, Program.definitions, flatMap_append, flatMap_singleton, w, mem_append, mem_singleton] at u ⊢; tauto
    rcases this with u | rfl; swap; · exact new.2.2
    exact (h.below i u).imp (.imp_right (.imp fun _ => more.2.2 _)) (.imp (by omega) (by unfold Script.computed; omega))
  · rw [e, foldl_append, h.hot.1 (hot.1 u).1]; exact (hot.1 u).2
  · rw [e, any_append, Bool.or_eq_true, any_cons, any_nil, Bool.or_false] at u
    rcases u with u | u; · exact let ⟨_, _, _, _, _, v⟩ := h.hot.2 u; ⟨_, _, _, _, _, more.2.2 _ v⟩
    have := hot.2 u; cases x <;> first | (cases of_decide_eq_true u; exact ⟨_, _, _, _, _, this⟩) | cases u
  · rw [raw, ← early]; exact seenBy_append (h.fed q (fed ▸ u))
/-- The steps stay. -/
theorem Formed.widen (h : Formed B c s) {tosses data drawn leaves counts laid} : let d := { c with tosses, data, drawn, leaves, counts, laid }
    d.raw.Tidy B → Grows c.raw.tosses d.raw.tosses → c.raw.base ⊆ d.raw.base → (c.counts.numbers ≤ counts.numbers ∧ c.leaves ≤ leaves) → (∀ i ∈ d.raw.written, i ∈ c.raw.written ∨ d.Below i) →
    (∀ q ∈ d.raw.data, Setting.parameters.lists q.2.2 ∧ ∃ k < d.raw.data.length, q.1 = listedNumber Setting.parameters.delegates k) → (∀ t ∈ d.raw.tosses, t.counts.sum < 2 ^ 60) → (∀ q ∈ d.raw.drawn, (Setting.parameters.salted = false ∧ Setting.parameters.delegates) ∧ q.2.2 matches .matrix ..) → d.raw.Laid → Formed B d s := by
  intro d tidy g b more new data sums drawn laid
  have f : c.raw.found B ⊆ d.raw.found B := fun i u => mem_append.2 ((mem_append.1 u).imp_left fun u => mem_append.2 ((mem_append.1 u).imp_right (b ·)))
  exact ⟨h.placed, tidy, fun a u => (h.sees a u).grow (append_nil _).symm f rfl g, fun i u => (new i u).elim (fun u => (h.below i u).imp_right (.imp (by dsimp only [d]; omega) (by dsimp only [d, Script.computed]; omega))) id,
    data, sums, h.hot, fun q u => seenBy_mono f (fun _ => g.made 0 le_rfl) (h.fed q u), drawn, laid, h.rest⟩
theorem Formed.toss (h : Formed B c s) {r t f new leaves counts} (e : c.raw.tosses[r]? = some t) (a : ∀ t, t.counts <+: (f t).counts ∧ (f t).made.toList = t.made.toList ++ new)
    (ok : (f t).Ok ∧ (f t).counts.sum < 2 ^ 60) (more : c.counts.numbers ≤ counts.numbers ∧ c.leaves ≤ leaves) : let d := { c with tosses := c.tosses.modify r f, leaves, counts }
    ((new.map (·.1)).Nodup ∧ ∀ i ∈ new.map (·.1), Numbered i ∧ ¬c.Below i ∧ d.Below i) → Formed B d s ∧ d.raw.tosses[r]? = some (f t) := by
  intro d n
  have k : d.raw = { c.raw with tosses := c.raw.tosses.modify r f } := by simp only [Script.raw, d, Array.toList_modify]; rfl
  refine ⟨h.widen (k ▸ h.tidy.toss e a ok.1 (n.imp_right fun n i u => (n i u).imp_right fun v w => v.1 (h.below i w))) (k ▸ .modify fun t => ⟨(a t).1, (a t).2 ▸ subset_append_left ..⟩) (Subset.refl _) more
    (fun i u => ?_) h.data (fun y u => ?_) h.drawn h.laid, by simp [k, e]⟩ <;> erw [k] at u
  · exact (mem_append.1 u).elim (.inl <| mem_append_left _ ·) fun u => (mem_append.1 ((made_modify e (a t).2).subset u)).symm.imp (mem_append_right _) (n.2 i · |>.2.2)
  · obtain ⟨j, v⟩ := mem_iff_getElem?.1 u
    obtain ⟨y, b, rfl⟩ := Option.map_eq_some_iff.1 ((getElem?_modify ..).symm.trans v)
    split; · subst j; cases e.symm.trans b; exact ok.2
    exact h.sums y (mem_of_getElem? b)
theorem Plays.numbers {last result t} (p : Plays last result c ω t) : c.counts.numbers ≤ last.counts.numbers := by
  induction p <;> first | rfl | (rename_i ih; first | exact ih | exact ih 0 | exact ih 0 0 | exact Nat.le_of_succ_le ih | exact Nat.le_of_succ_le (ih 0))
theorem Plays.kindless {last result t} (p : Plays last result c ω t) (salt : Setting.parameters.salted) (h : c.kinds = []) : last.kinds = [] := by
  induction p
  case accept => exact h
  case index pos _ _ ih => exact ih 0 0 (pos.2.2.2.1.2.2.2 salt)
  all_goals rename_i ih; first | exact ih h | exact ih 0 h
open Script in
theorem Plays.formed (b : TidyBegins B) {last result t} (p : Plays last result c ω t) (few : last.counts.numbers ≤ 2 ^ 31) (h : Formed B c ω.seen) : Formed B last ⊥ := by
  have next {c d : Script} {narrow} (lt : d.counts.numbers ≤ last.counts.numbers) (e : d.counts.numbers = c.counts.numbers + 1) : Numbered (c.next narrow) ∧ ¬c.Below (c.next narrow) ∧ d.Below (c.next narrow) := by
    have : 2 ^ 25 ≤ c.next narrow ∧ c.next narrow < 2 ^ 34 ∧ (c.next narrow - 2 ^ 25) % 2 ^ 32 = c.counts.numbers := by unfold Script.next; split <;> omega
    exact ⟨.inr (.inl (by omega)), by rintro (_ | _ | _) <;> omega, .inr (.inl (by omega))⟩
  have made {c d : Script} (e : d.leaves = c.leaves + 1) : Numbered c.computed ∧ ¬c.Below c.computed ∧ d.Below c.computed := by
    unfold Below Script.computed; exact ⟨.inr (.inr (by omega)), by rintro (_ | _ | _) <;> omega, .inr (.inr (by omega))⟩
  have push {α} {a : Array α} {y} x (m : x ∈ a) : x ∈ a.push y := Array.mem_push_of_mem _ m
  have last' {c : Script} (k : c.tosses ≠ #[]) : c.raw.tosses[c.tosses.size - 1]? = some c.last := by
    have := Array.size_pos_iff.2 k; simp [raw, Script.last, show c.tosses.size - 1 < c.tosses.size by omega]
  induction p with
  | accept => exact { h with sees a m := h.sees a (.inr (m.resolve_left id)) }
  | any _ _ ih | tag _ _ ih | hint _ ih | know _ _ ih => exact ih h
  | note _ ih | foretell _ _ ih | vouch _ _ ih => exact ih { h with }
  | mark m _ ih => exact ih { h with sees a u := h.sees a (u.elim .inl fun u => (mem_cons.1 u).imp_left fun e : a = _ => e ▸ m) }
  | reveal m _ _ ih => exact ih 0 { h.shows (h.sees (.sealed _) (.inl m)) with }
  | listed m _ ih => exact ih 0 (h.shows (by simp only [Program.visible, seenBy, Program.found, Program.base, mem_append]; exact .inl (.inl (.inl (.inr (.inr (mem_map_of_mem (f := (·.1)) (Array.mem_toList_iff.2 m))))))))
  | own k _ _ ih => exact ih (h.check k.1 (b.brought k.2))
  | check k _ _ ih => exact ih (h.check k nofun)
  | feed m _ ih => exact ih { h with fed q u := (Array.mem_push.1 u).elim (h.fed q) fun e => by simpa [e, Sees, Program.visible, raw, early, m.2] using h.sees _ (.inl m.1) }
  | send _ _ g ih =>
    refine ih 0 ?_; refine h.emit (raw_push h.placed rfl rfl) ⟨rfl, rfl, rfl⟩ rfl rfl trivial (next (g 0).numbers rfl) ⟨Nat.le_succ _, Nat.le_succ _, push⟩ ⟨fun u => ?_, nofun⟩ fun k _ => by split <;> exact k (.head _)
    cases (hot_emit ..).symm.trans u
  | commit k g ih =>
    refine ih 0 ?_; refine h.emit (raw_push h.placed rfl rfl) ⟨rfl, rfl, rfl⟩ rfl rfl k.1 (next (g 0).numbers rfl) ⟨Nat.le_succ _, Nat.le_succ _, push⟩ ⟨fun u => ?_, nofun⟩ (fun _ k => k (.head _))
      ⟨h.rest.1, h.rest.2.1, by rintro _ _ _ _ ⟨⟩; rw [k.2]; split_ifs <;> simp [*]⟩
    cases (hot_emit ..).symm.trans u
  | @query c ω o M how _ _ t n rows _ _ pos w _ m _ form index g ih =>
    refine ih 0 ?_; refine h.emit (raw_push h.placed rfl rfl) ⟨rfl, rfl, rfl⟩ rfl rfl ?_ (next (g 0).numbers rfl) ⟨Nat.le_succ _, Nat.le_succ _, push⟩
      ⟨fun u => ⟨(hot_emit ..).symm.trans u, rfl⟩, fun _ => Array.mem_push_self⟩ fun k _ => by split <;> exact k (.head _)
    simp only [Step.Ok, Nat.sub_add_cancel pos.1, Nat.sub_add_cancel pos.2.1, Nat.sub_add_cancel pos.2.2, h.tidy.tossed.1]
    exact ⟨h.sees (.word ..) (.inl w), how, h.sees (.made ..) (.inl m), by rcases form with rfl | ⟨_, rfl⟩ <;> exact .head _, fun e => (index e).imp_right (.imp h.hot.1 (mt (e ▸ h.hot.2)))⟩
  | pick cold k new _ ih =>
    refine ih 0 ?_; exact h.emit (raw_push h.placed rfl rfl) ⟨rfl, rfl, rfl⟩ rfl rfl trivial ⟨.inl (by omega), by rintro (u | _ | _); exacts [new u.2, by omega, by omega], .inl ⟨k.2.2, _, Array.mem_push_self⟩⟩ ⟨le_rfl, le_rfl, push⟩
      ⟨fun u => ⟨(hot_emit ..).symm.trans u, rfl⟩, nofun⟩ fun _ _ => trivial
  | define k _ _ ih =>
    refine ih ?_; exact h.emit (raw_push h.placed rfl rfl) ⟨rfl, rfl, rfl⟩ rfl rfl (h.defines k) (made rfl) ⟨le_rfl, Nat.le_succ _, push⟩ ⟨fun u => ⟨(hot_emit ..).symm.trans u, rfl⟩, nofun⟩ fun k _ => k (.head _)
  | @ghost c ω g _ _ k told _ _ ih =>
    have ok : ((Fact.is c.computed g).told (· ⊆ c.raw.visible B)).isSome := by
      simp only [Fact.told, Option.isSome_ite, decide_eq_true_eq] at told ⊢; exact ⟨told.1, told.2.1, fun i m => h.sees (.leaf i) (.inl (k i m))⟩
    refine ih ?_; refine (h.emit (raw_push h.placed rfl rfl) ⟨rfl, rfl, rfl⟩ rfl rfl ?_ (made rfl) ⟨le_rfl, Nat.le_succ _, push⟩ ⟨fun u => ⟨(hot_emit ..).symm.trans u, rfl⟩, nofun⟩ fun k _ => k ?_) <;>
      cases g <;> first | exact .head _ | exact ok | cases told
  | @handOver c ω X _ _ _ _ none plain _ ins _ _ g ih =>
    refine ih 0 ?_; exact h.emit (x := .define c.next [] []) ⟨raw_handed none rfl rfl ins, by simp [early, none, named, noted, take_of_length_le], by rintro _ ⟨⟩; rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl rfl ⟨nofun, ⟨nofun, nofun⟩, .nil⟩ (next (g 0).numbers rfl) ⟨Nat.le_succ _, Nat.le_succ _, fun _ => id⟩ ⟨(⟨·, rfl⟩), nofun⟩ (fun k _ => k (.head _)) ⟨h.rest.1, by rintro _ ⟨⟩; exact plain, nofun⟩
  | @draw c ω work _ w _ ih =>
    obtain ⟨e, ⟨m, early⟩, placed⟩ := raw_push (d := { c.emit .draw with counts := c.counts.after work .draw, tosses := c.tosses.push { work } }) h.placed rfl rfl
    generalize hd : Script.mk .. = d at *
    have k : d.raw = { c.raw with steps := c.raw.steps ++ [.draw], tosses := c.raw.tosses ++ [{ work }] } := by rw [← e, ← hd]; simp only [raw, Array.toList_push]; rfl
    refine ih ⟨placed, k ▸ h.tidy.draw w, fun a u => (h.sees a (by subst hd; exact u)).grow e (k ▸ Subset.refl _) (k ▸ rfl) (k ▸ .push), fun i u => ?_, k ▸ h.data,
      k ▸ forall_mem_append.2 ⟨h.sums, by simp [Toss.counts]⟩, ⟨fun _ => by simp [e, Step.clears], fun u => ?_⟩, fun q u => ?_, k ▸ h.drawn, k ▸ h.laid,
      hd ▸ h.rest.1, hd ▸ h.rest.2.1, e ▸ forall_mem_append.2 ⟨h.rest.2.2, forall_mem_singleton.2 nofun⟩⟩
    · subst hd; exact (h.below i (by simpa [k, Program.written, Program.definitions, madeBy, Step.writes, take_of_length_le] using u)).imp_left (.imp_right (.imp fun _ => push _))
    · obtain ⟨_, _, _, _, _, v⟩ := h.hot.2 (by simpa [e, Step.opensIndex] using u); subst hd; exact ⟨_, _, _, _, _, push _ v⟩
    · rw [k, ← early]; subst hd; exact seenBy_grows (Subset.refl _) .push (h.fed q u)
  | @strings c ω n use risk _ _ some _ small _ _ ih =>
    have o := h.tidy.tossed.2 _ (mem_of_getElem? (last' some))
    replace small : (c.last.counts ++ [n]).sum < 2 ^ 60 := by
      have := Array.size_pos_iff.2 some
      rw [Script.last, Script.run] at small; dsimp only at small; rw [Array.size_modify, get_modify, if_pos ⟨rfl, by omega⟩] at small; simpa [Toss.counts, Script.last] using small
    have k := h.toss (f := fun y => { y with runs := y.runs.push (n, use), risks := y.risks.push risk }) (new := []) (counts := (c.run n use risk).counts) (last' some) (by simp [Toss.counts]) ?_ ⟨le_rfl, le_rfl⟩ ⟨.nil, nofun⟩
    · exact ih 0 (k.1.see (new := [.coin ..]) (forall_mem_singleton.2 ⟨_, k.2, by simp [Toss.counts]⟩))
    simp only [Toss.Ok, Toss.counts, Array.toList_push, map_append, map_singleton] at small ⊢
    exact ⟨⟨o.1, by omega, fun q u => have := o.2.2 q u; ⟨by simp at this ⊢; omega, by rw [getD_append _ _ _ _ this.1]; exact this.2⟩⟩, small⟩
  | @made c ω n k how _ _ m fits far _ lt ih =>
    obtain ⟨t, e, v⟩ := h.sees _ (.inl m); have o := h.tidy.tossed.2 _ (mem_of_getElem? e)
    obtain ⟨f, g⟩ := h.toss (f := fun t => { t with made := t.made.push (c.next, k.2, how) }) (new := [(c.next, k.2, how)]) (leaves := c.named.leaves) (counts := c.named.counts) e (by simp [Toss.counts])
      ⟨⟨o.1, o.2.1, by
        rw [Array.toList_push]; exact forall_mem_append.2 ⟨o.2.2, forall_mem_singleton.2 ⟨(List.getElem?_eq_some_iff.1 v).1, by erw [getD_eq_getElem?_getD, v]; exact fits, far.symm⟩⟩⟩, h.sums t (mem_of_getElem? e)⟩
      ⟨Nat.le_succ _, Nat.le_succ _⟩ ⟨nodup_singleton _, forall_mem_singleton.2 (next lt.numbers rfl)⟩
    have := (mem_madeBy (d := 0) (q := (c.next, how))).2 ⟨_, (List.getElem?_eq_some_iff.1 g).1, _, (congrArg _ (zero_add _)).trans g, k.2, by simp⟩
    exact ih { f.see (new := [.leaf c.next, .made c.next how]) (p := ⊤) (forall_mem_cons.2 ⟨mem_append_right _ (f.tidy.tossed.1 ▸ mem_map_of_mem (f := (·.1)) this), forall_mem_singleton.2 this⟩) with }
  | @tie c ω z pre shape _ k _ ih =>
    have e : c.raw.steps = pre ++ [.ghost 13 (.such 0 shape [])] ++ [.draw] := by simp [raw, early, k]
    have n : draws (pre ++ [.ghost 13 (.such 0 shape [])]) + 1 = c.tosses.size := by have := h.tidy.tossed.1; rw [e] at this; simpa [draws, Step.isDraw, raw] using this
    exact ih (h.see (forall_mem_singleton.2 ⟨_, _, e, by simp [Step.writes], mem_madeBy.2 ⟨0, by simp [raw]; omega, _, by rw [add_zero, Nat.eq_sub_of_add_eq n]; exact last' (by rintro u; simp [u] at n), 0, Array.mem_toList_iff.2 k.2.1⟩⟩))
  | @list c ω shape x _ ok _ ih =>
    have k := h.tidy.list (data := [(listedNumber Setting.parameters.delegates c.data.size, shape, x)]) ⟨nodup_singleton _, forall_mem_singleton.2 ⟨?_, fun u => ?_⟩⟩
    refine ih (h.widen (by simp only [raw, early, noted, Array.toList_push] at k ⊢; exact { k with }) .refl (fun i => by simp [raw, Program.base, noted]; exact .imp_right .inl) ⟨le_rfl, Nat.le_succ _⟩ (fun _ => .inl) ?_ h.sums h.drawn
      ⟨by have := h.laid.1; simp only [raw] at this ⊢; split <;> simp [*], h.laid.2⟩)
    rotate_left
    · unfold IsListed listedNumber; split <;> omega
    · obtain ⟨q, u, v⟩ := mem_map.1 u; obtain ⟨-, k, w, e⟩ := h.data q u
      simp only [e, listedNumber, raw, Array.length_toList] at v w; omega
    · simp only [raw, Array.toList_push]; exact forall_mem_append.2 ⟨fun q u => (h.data q u).imp_right (.imp fun _ => .imp_left (by simp [raw]; omega)), forall_mem_singleton.2 ⟨ok, _, by simp, rfl⟩⟩
  | @drawn c ω run how _ salt _ ih =>
    have n := made (c := c) (d := c.noted) rfl
    refine ih 0 (Formed.shows ?_ (by simp [Program.visible, seenBy, Program.found, Program.base, raw]))
    refine h.widen (by simpa only [raw, early, noted, Array.toList_push] using h.tidy.drawing (q := (c.computed, run, how)) ⟨n.1, (n.2.1 <| h.below _ ·)⟩) .refl (fun i => by simp [raw, Program.base, noted]; exact .imp_right .inr) ⟨le_rfl, Nat.le_succ _⟩
      (fun i u => Or.imp_right (fun e : i = c.computed => e ▸ n.2.2) ?_) h.data h.sums (by simp only [raw, Array.toList_push]; exact forall_mem_append.2 ⟨h.drawn, forall_mem_singleton.2 salt⟩) h.laid
    simp only [Program.written, Program.definitions, raw, early, noted, Array.toList_push, map_append, mem_append, map_singleton, mem_singleton] at u ⊢; tauto
  | @index c ω ω₀ n len rows body _ kinds _ em le _ pos val _ ih =>
    obtain ⟨⟨high, few⟩, fixed⟩ : (_ ∧ _) ∧ _ := by simpa only [apartIndex, Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq] using pos.2.2.2.2
    have e : c.raw.steps = c.steps.toList := by simp [raw, early, em]
    have all : ∀ y ∈ c.raw.steps, ∃ i vs ts, y = .define i vs ts ∧ ∀ j ∈ ids ts, 2 ^ 25 ≤ j := fun y u => by
      have := high y (push _ (Array.mem_toList_iff.1 (e ▸ u))); cases y <;> first | exact ⟨_, _, _, rfl, by simpa using this⟩ | cases this
    have tidy := h.tidy.indexed b.shown.2 (by simp [raw, em]) ⟨pos.1, by omega⟩ (h.defines val.1)
      (forall_mem_append.2 ⟨all, forall_mem_singleton.2 ⟨_, _, _, rfl, by simpa using high _ Array.mem_push_self⟩⟩) ⟨few, fun q u => by have := fixed q (Array.mem_toList_iff.1 u); revert this; cases q.2.2 <;> simp⟩
    generalize hd : Script.mk .. = d at *
    have k : d.raw = { c.raw with steps := [], index := some (n, c.raw.steps ++ [.define indexRows [⟨len - 1, 0⟩, ⟨rows - 1, 1⟩] body]) } := by rw [e, ← hd]; simp [raw, early, em]
    refine ih 0 0 (Formed.see ⟨by simp [Placed, ← hd, em], k ▸ tidy, fun a u => b.first (le.2.1 a (by simpa [← hd, le.2.2] using u)), fun i u => ?_, k ▸ h.data, k ▸ h.sums, by simp [k], by simp [← hd, em], k ▸ h.drawn,
      k ▸ ⟨h.laid.1, by simp [indexSizes]; omega⟩, by simp [← hd, pos.1.ne'], by simp [← hd, em], by simp [k]⟩ ?_)
    · subst hd
      refine .inr ((h.below i (by simpa [k, Program.written, Program.definitions, show c.raw.index = none by simp [raw, em]] using u)).resolve_left fun ⟨_, _, v⟩ => ?_)
      cases high _ (push _ v)
    · simp [k, Sees, Program.oracles, indexSizes, Nat.sub_add_cancel pos.2.2.1, Program.visible, seenBy, Program.found]
variable {α β : Type} [Sem α β] {m : Readable.P α} {v : V β} {choices : Choices} {y : α} {t t' : Transcript} {marks : List Seen}
theorem formed (b : TidyBegins B) (acts : den .bare m v) (run : m (opening choices) = .ok y t) (few : t.counts.numbers ≤ 2 ^ 31)
    (seen : ∀ ω x, den ω y x → ∀ a ∈ marks, ω.seen a) (clean : t.script.Clean ∧ ∀ a ∈ marks, ¬a.advised) : Formed B t.script (· ∈ marks) := by
  have mark {c : Script} {ω : World} : ∀ l k : List Seen, (∀ x ∈ l, ω.seen x) → Acted { c with marks := l.reverse ++ k } [] { c with marks := k } ω (.accept []) := fun l => by
    induction l with
    | nil => exact fun _ _ => .accept .nil
    | cons x l ih => exact fun k u => .mark (u x (.head _)) (by simpa using ih (x :: k) fun y w => u y (.tail _ w))
  have := ((acts _ le_rfl _ _ _ _ (fun _ _ => .accept []) { t.script with marks := marks.reverse ++ [] } _ .start run fun ω _ y _ u _ => mark marks [] (seen ω y u)).plays ⟨clean.1.1, by simpa using clean.2⟩ nofun).formed b few
    ⟨nofun, ⟨trivial, ⟨rfl, nofun⟩, ⟨.nil, nofun⟩, ⟨.nil, nofun⟩, nofun, nofun⟩, fun a u => b.first (u.resolve_right nofun),
      nofun, nofun, nofun, ⟨fun _ => rfl, nofun⟩, fun _ u => absurd u (Array.not_mem_empty _), nofun, ⟨rfl, nofun⟩, iff_of_true rfl rfl, nofun, nofun⟩
  exact { this with sees a u := this.sees a (.inr (by simpa using u.resolve_right nofun)) }
/-- What a finished run has. -/
structure Finished (p : Parameters) (B : Start) (P : Program) (marks : List Seen) : Prop where
  tidy : P.Tidy B ∧ ∀ i ∈ P.written, i < 2 ^ 23 ∨ 2 ^ 25 ≤ i
  seen : ∀ i, (.leaf i ∈ marks → i ∈ P.visible B) ∧ (.tied i ∈ marks → Tied P.steps P.tosses i)
  data : ∀ q ∈ P.data, p.lists q.2.2
  drawn : ∀ q ∈ P.drawn, (p.salted = false ∧ p.delegates) ∧ q.2.2 matches .matrix ..
  ruled : (∀ id n rows r, .commit id n rows r ∈ P.steps → r ≠ 99 ∧ (p.salted → r = 0)) ∧ ∀ c ∈ P.circuit, c.words = if p.share != 0 then some wordsNumber else none
  index : P.index.isSome = p.delegates
  kinds : p.salted → P.kinds = []
  plays_counted : P.Counted
  laid : P.Laid
omit [Setting] in
theorem Finished.plain {p} (h : Finished p B P marks) (none : p.share = 0) : P.Ruled fun r => r ≠ 99 ∧ (p.salted → r = 0) :=
  h.ruled.imp_right fun k => Option.bind_eq_none_iff.2 (by simpa [none] using k)
/-- **A run from the start leaves a program in form**, which has all that the meaning of its result has seen. -/
theorem finished (b : TidyBegins B) (acts : den .bare m v) (run : m (opening choices) = .ok y t) (last : finish t = .ok P t') (clean : t.clean)
    (seen : ∀ ω x, den ω y x → ∀ a ∈ marks, ω.seen a) (plain : ∀ a ∈ marks, ¬a.advised := by nofun) : Finished Setting.parameters B P marks := by
  obtain ⟨_, _, _, -, means⟩ := means_last acts run
  obtain ⟨-, k, fed, orders, -, o, e⟩ := finish_ok last
  have h := formed b acts run (k.2.2.2.2.trans (by decide)) seen ⟨run_clean acts run clean, plain⟩
  have same : t.raw = { t.raw with steps := t.script.raw.steps } := by
    simp only [Transcript.raw, Script.raw, Script.early, Transcript.script]; cases t.delegated <;> simp
  obtain ⟨x, w, z⟩ := finish_tidy (B := B) last (same ▸ { h.tidy with }) fun q u d g _ => by have := h.fed q u; rwa [Script.early, show t.script.delegated = _ from g] at this
  have steps : P.steps.map Step.bare = t.script.raw.steps.map Step.bare := by rw [e, o.alike.steps, Transcript.alike.steps, same]
  refine ⟨⟨x, fun i u => ?_⟩, fun i => ⟨fun u => w.mem_iff.2 (same ▸ h.sees _ (.inl u)), fun u => z i (same ▸ h.sees _ (.inl u))⟩, e ▸ fun q u => (h.data q u).1, e ▸ h.drawn, ⟨fun i n r x u => ?_, ?_⟩, ?_,
    fun u => e ▸ (played (out := fun _ => []) acts run (fun _ _ _ => .nil) (run_clean acts run clean)).kindless u rfl, plays_counted acts run last clean, e ▸ h.laid.1, fun q u => ?_⟩
  · rcases h.below i (by have := (o.alike.written.trans Transcript.alike.written).subset (e ▸ u); rwa [same] at this) with _ | _ | _ <;> omega
  · obtain ⟨y, u, g⟩ := mem_map.1 (steps ▸ mem_map_of_mem u)
    exact h.rest.2.2 y u i n r x (by cases y <;> cases g; rfl)
  · subst e; intro c u; obtain ⟨q, v, rfl⟩ := Option.map_eq_some_iff.1 u; exact h.rest.2.1 q v
  · rw [← means.parameters, k.2.2.2.1, e, Bool.eq_iff_iff]; simpa [Program.arranged, Transcript.program, Transcript.script] using h.rest.1.not
  · obtain ⟨π, g⟩ := o.alike.index
    obtain ⟨q, r, rfl⟩ := Option.map_eq_some_iff.1 (g ▸ e ▸ u)
    simpa only [indexSizes_renamed] using h.laid.2 q r
end Readable.Direct
