-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FastPlanOk.lean: the fast run of a plan is the kernel's. -/
import KL.FastPlan
import KL.CompleteRun
set_option linter.unusedSectionVars false
namespace KL
theorem mem_setOf {l i} : (setOf l).contains i ↔ i ∈ l := by simp [setOf, Heap.inserts, -Std.HashSet.contains_iff_mem]
theorem get_put {α : Type} {t : Std.HashMap ℕ α} {l} (h : ∀ i, t[i]? = l.lookup i) (l' i) : (loadAll t l')[i]? = (l' ++ l).lookup i := by
  induction l' with
  | nil => exact h i
  | cons q _ ih => rw [loadAll, List.foldr_cons, Std.HashMap.getElem?_insert, List.cons_append, List.lookup_cons, ← ih, BEq.comm]; cases i == q.1 <;> rfl
theorem Props.sub_add {P Q : Props} : P.sub (P.add Q) ∧ Q.sub (P.add Q) := by simp [sub, add]
theorem Props.sub.then {P Q R : Props} (a : P.sub Q) (b : Q.sub R) : P.sub R := ⟨fun _ x => b.1 (a.1 x), fun _ x => b.2 (a.2 x)⟩
namespace Heap.Sub
variable {b : Heap} {P Q R : Props}
theorem more (h : b.Sub P) (a : P.sub R) : b.Sub R := ⟨fun c x => a.1 (h.1 c x), fun c x => a.2 (h.2 c x)⟩
theorem add (h : b.Sub R) (a : Q.sub R) : (b.add Q).Sub R := by
  simp only [Sub, has, Heap.add, Bool.and_eq_true, inserts] at h ⊢
  exact ⟨fun c x => x.2.elim (a.1 ·) fun y => h.1 c ⟨x.1, y⟩, fun c x => x.elim (a.2 ·) (h.2 c)⟩
theorem del (h : b.Sub R) (Q) : (b.del Q).Sub R := by
  simp only [Sub, has, Heap.del, Bool.and_eq_true, erases] at h ⊢
  exact ⟨fun c x => h.1 c ⟨x.1, x.2.2⟩, fun c x => h.2 c x.2⟩
theorem adds {l : List (Props × Props)} (h : b.Sub R) (a : ∀ q ∈ l, q.2.sub R) : (l.foldl (·.add ·.2) b).Sub R := by
  induction l generalizing b with
  | nil => exact h
  | cons q l ih => exact ih (h.add (a q (.head _))) fun u x => a u (.tail _ x)
theorem new (P : Props) : (Heap.add {} P).Sub P := add (by simp [Sub, has]) ⟨fun _ x => x, fun _ x => x⟩
end Heap.Sub
theorem sub_gained {l : List (Props × Props)} {q} (a : q ∈ l) : q.2.sub (l.foldr (·.2.add ·) {}) := by
  induction a with
  | head => exact Props.sub_add.1
  | tail _ _ ih => exact ih.then Props.sub_add.2

namespace Brain
structure Ok (b : Brain) (h : Mind) : Prop where
  x : b.x.Ok h.z
  left : b.left = h.left
  made : ∀ i, b.made[i]? = h.made.lookup i
  dep : ∀ i, b.dep[i]? = h.dep.lookup i
  facts : b.facts = h.facts
  found : ∀ f, b.found.contains f ↔ f ∈ h.facts
  all : b.all.Sub h.all
  mine : b.mine.Sub h.mine
  flow : b.flow ⊆ h.all.claims
theorem of_ok {h : Mind} (e : ∀ s ∈ h.z.sides, s.todo.ids ⊆ h.z.ids) : (of h).Ok h :=
  ⟨Swift.of_ok e, rfl, by simpa [of] using get_put (t := {}) (l := []) (by simp) _, by simpa [of] using get_put (t := {}) (l := []) (by simp) _, rfl, by simp [of, Heap.inserts, -Std.HashSet.contains_iff_mem], .new _, .new _, nofun⟩
variable {cfg : Config} {owed : Props} {plan : Plan} {slots size : ℕ} {ts : List Hope} {b b' : Brain} {h : Mind} (ok : b.Ok h)
local notation "J" => Job.of cfg owed plan.maskParams plan.maskBody slots size ts
include ok
theorem Ok.look : b.look = h.look := by simp only [Brain.look, Mind.look, ok.made, ok.dep, ok.x.fixed, ok.x.oracles]
theorem Ok.has {i} : b.has i ↔ i ∈ h.ids := by
  simp only [Brain.has, Mind.ids, Bool.or_eq_true, ok.x.has, List.mem_append]
  simp only [Std.HashMap.contains_eq_isSome_getElem?, ok.made, List.lookup_isSome_iff, List.mem_map, beq_iff_eq, @eq_comm _ i]
theorem Ok.knows {mine} (c) (e : b.knows mine c) : c ∈ (h.holds mine).claims := by
  simp only [Brain.knows, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at e
  exact List.mem_append.2 (e.imp (·.elim (ok.all.1 c) (ok.flow ·)) fun x => by simpa [x.1] using ok.mine.1 c x.2)
theorem Ok.holds {mine P} (e : b.holds mine P) : P.sub (h.holds mine) := by
  simp only [Brain.holds, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at e
  exact ⟨fun c a => ok.knows c (e.1 c a), fun d a => List.mem_append.2 ((e.2 d a).imp (ok.all.2 d) fun x => by simpa [x.1] using ok.mine.2 d x.2)⟩
theorem Ok.claim : b.claim = h.z.claim := funext₂ fun d i => by simp [Brain.claim, State.claim, ← ok.x.sides, Option.bind_map, Lane.side]
theorem Ok.derive {mine why P} (e : b.derive J mine why = some P) : h.derive cfg owed plan mine why = some P := by
  cases why <;> simp only [Brain.derive, Mind.derive, Job.of, ok.made, ok.facts, ok.x.fixed, ok.x.now, mem_setOf, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e ⊢
  case rule => exact e.imp_left fun ⟨a, c, d, f⟩ => ⟨(Heap.is_new _).holds a, c, d, fun i x => by have := f i x; split_ifs at this ⊢; exacts [this, mem_of_lookup this]⟩
  case infer => exact e.imp fun _ => .imp (Rule.quick_ok ok.found) (.imp_left ok.holds)
  case back r =>
    have sub (f) : f ∈ b.found ↔ f ∈ h.facts := Std.HashSet.mem_iff_contains.trans (ok.found f)
    exact e.imp fun _ => .imp (fun x => by rw [← x]; cases r <;> simp only [Back.apply, livesBy, sub]) (.imp_left ok.holds)
  case trust => cases e
  case prove => exact e.imp_left (asks_ok ok.knows)
  case swap => exact e.imp_left (.imp (ok.knows _) (.imp_left fun a q x => (a q x).imp_right (ok.knows _)))
  all_goals exact e
theorem Ok.move {m} (e : b.move J m = some b') : ∃ z, KL.step cfg h.z m = some z ∧ b'.Ok { h with z, left := h.left.tail } := by
  obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (ok.x.step a).imp fun z c => ⟨c.1, { ok with x := c.2.1, left := congrArg List.tail ok.left }⟩
theorem Ok.grow {all mine : Props} : b.Ok { h with all := all.add h.all, mine := mine.add h.mine } :=
  { ok with all := ok.all.more Props.sub_add.2, mine := ok.mine.more Props.sub_add.2, flow := fun _ x => List.mem_append_right _ (ok.flow x) }
theorem Ok.first {d} : b.first d ⊆ Mind.first h.z d := fun c a => by
  simp only [Brain.first, ok.claim, State.claim, Option.mem_toList, Option.filter_eq_some_iff, Mind.first, List.head?_eq_getElem?] at a ⊢
  exact a.1
theorem Ok.rests {a m d old used} (e : b.rests a m = some (d, old, used)) (z) : h.look.newDeps m = [] ∧ m.facts = [] ∧ (⟨old ++ used, []⟩, ⟨Mind.first z d, []⟩) ∈ h.gains cfg a z m := by
  have key {d i : ℕ} {q} (e : b.x.lanes[d]?.bind (pull i ·.claims) = some q) : h.z.sides[d]?.bind (pull i ·.todo.claims) = some (q.1.1, q.2.map (·.1)) := by
    obtain ⟨s, x, y⟩ := Option.bind_eq_some_iff.1 e
    simp [← ok.x.sides, x, Lane.side, Swift.pull_map _ y]
  cases m <;> try cases e
  all_goals obtain ⟨q, x, y⟩ := Option.bind_eq_some_iff.1 e; refine ⟨rfl, rfl, ?_⟩
  · obtain ⟨l, y, ⟨⟩⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 y).2
    simp only [Mind.gains, key x, Option.bind_some, ← ok.made, Option.mem_toList, Option.map_eq_some_iff]
    exact ⟨_, y, rfl⟩
  · obtain ⟨l, w, ⟨⟩⟩ := Option.map_eq_some_iff.1 y
    simp [Mind.gains, key x, Swift.pull_map _ w]
theorem Ok.gains {a z m} : b.gains J m ⊆ h.gains cfg a z m := by
  cases m
  case learn => exact fun _ x => Option.mem_toList.2 (Rule.quick_ok ok.found (Option.mem_toList.1 x))
  case pay => exact fun _ x => Option.mem_toList.2 (Option.bind_eq_some_iff.2 ((Option.bind_eq_some_iff.1 (Option.mem_toList.1 x)).imp fun _ => .imp_right (Rule.quick_ok ok.found)))
  all_goals simp [Brain.gains, Mind.gains, ok.found, ok.x.sides, Job.of, -Std.HashSet.contains_iff_mem]
theorem Ok.step {a} (e : b.step J a = some b') : ∃ h', h.step cfg owed plan slots size a = some h' ∧ b'.Ok h' := by
  rcases a with _ | ⟨_ | _, a⟩ | ⟨mine, _⟩ | _ | _ <;>
    simp only [Brain.step, Mind.step, ok.look, ok.has, ok.made, ok.x.now, ← ok.left, Props.every_eq, List.all_eq_true, bne_iff_ne, List.forall_mem_ne', Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e ⊢
  case own id how =>
    obtain ⟨d, x, y, rfl⟩ := e
    exact ⟨_, ⟨d, x, y, rfl⟩, { ok with
      left := rfl, made := get_put ok.made [(id, how)], dep := get_put ok.dep [(id, d)], facts := congrArg _ ok.facts, found := fun f => by simp only [Heap.inserts, ok.found, List.mem_append]
      all := (ok.all.more Props.sub_add.1).add Props.sub_add.2, flow := fun _ x => List.mem_append_left _ (ok.flow x) }⟩
  case next.false =>
    obtain ⟨m, hm, new, e⟩ := e
    suffices ∃ z, KL.step cfg h.z m = some z ∧ b'.Ok _ from let ⟨z, x, y⟩ := this; ⟨_, ⟨m, hm, z, x, new, rfl⟩, y⟩
    rw [ok.left]
    have gain {z me q} (x : q ∈ h.gains cfg a z m) (y : q.1.sub (h.holds me)) {P} : q.2.sub ((h.gained cfg a z m me).add P) :=
      (sub_gained (List.mem_filter.2 ⟨x, decide_eq_true y⟩)).then Props.sub_add.1
    split at e
    · rename_i r
      have r := ok.rests (cfg := cfg) r
      simp only [(r h.z).1, (r h.z).2.1, List.nil_append]
      split_ifs at e with u v
      · obtain ⟨c, e', rfl⟩ := Option.map_eq_some_iff.1 e
        refine (Ok.move (h := h) (by exact { ok with flow := fun _ x => ok.flow (List.mem_of_mem_filter x) }) e').imp fun z => .imp_right fun k => { k.grow with flow := List.append_subset.2 ⟨?_, k.grow (mine := {}).flow⟩ }
        exact fun _ x => (gain (r z).2.2 ⟨fun c a => ok.knows c (u c a), nofun⟩).1 (k.first x)
      · obtain ⟨c, e', rfl⟩ := Option.map_eq_some_iff.1 e
        exact (ok.move e').imp fun z => .imp_right fun k => { k.grow (mine := {}) with mine := (k.grow (all := {})).mine.add ⟨fun _ x => (gain (r z).2.2 ⟨fun c a => ok.knows c (v c a), nofun⟩).1 (k.first x), nofun⟩ }
      · exact (ok.move e).imp fun z => .imp_right fun k => { k.grow with }
    · obtain ⟨x, e', rfl⟩ := Option.map_eq_some_iff.1 e
      simp only [List.partition_eq_filter_filter]
      exact (ok.x.step e').imp fun z c => ⟨c.1, { ok.grow (mine := {}) with
        x := c.2.1, left := congrArg List.tail ok.left, dep := get_put ok.dep _, facts := congrArg _ ok.facts, found := fun f => by simp only [Heap.inserts, ok.found, List.mem_append]
        all := (ok.all.more Props.sub_add.2).adds fun q x => gain (ok.gains (List.mem_filter.1 x).1) (ok.holds (List.mem_filter.1 x).2)
        mine := (ok.mine.more Props.sub_add.2).adds fun q x => gain (ok.gains (List.mem_filter.1 (List.mem_filter.1 x).1).1) (ok.holds (List.mem_filter.1 x).2) }⟩
  case next.true =>
    obtain ⟨m, hm, q, hq, how, made, c, e, fit, rfl⟩ := e
    obtain ⟨z, x, k⟩ := ok.move e
    exact ⟨_, ⟨m, hm, z, x, q, hq, how, made, by simpa only [k.x.shown] using fit, rfl⟩, ok.left ▸ k⟩
  case know =>
    obtain ⟨P, x, y, rfl⟩ := e
    refine ⟨_, ⟨P, ok.derive x, y, rfl⟩, ?_⟩
    cases mine
    · exact { ok.grow (all := P) (mine := {}) with left := rfl, all := (ok.all.more Props.sub_add.2).add Props.sub_add.1 }
    · exact { ok with left := rfl, mine := (ok.mine.more Props.sub_add.2).add Props.sub_add.1 }
  case hope =>
    obtain ⟨y, rfl⟩ := e
    exact ⟨_, ⟨y, rfl⟩, { ok with left := rfl, all := (ok.all.more Props.sub_add.1).add Props.sub_add.2, flow := fun _ x => List.mem_append_left _ (ok.flow x) }⟩
  case drop => subst e; exact ⟨_, rfl, { ok with all := ok.all.del _, mine := ok.mine.del _ }⟩
theorem Ok.timely {a h'} (e : b.timely J a) (s : h.step cfg owed plan slots size a = some h') :
    (∀ t ∈ ts, ((h.toss a).elim (∀ i ∈ t.marks, i ∈ h'.ids → i ∈ h.ids) fun q => t.timely (· ∈ h.ids) q.1 q.2 : Bool)) ∧ h.hoping ts a := by
  have mark {t i} (x : t ∈ ts) (y : i ∈ t.marks) : (J).marks.contains i := mem_setOf.2 (List.mem_flatMap_of_mem x y)
  have made := (Mind.cp_step_below s).2.2.1
  have quiet (n : ∀ k v, a ≠ .next k v) (o : ∀ i how, a = .own i how → ¬(J).marks.contains i) t (x : t ∈ ts) : decide (∀ i ∈ t.marks, i ∈ h'.ids → i ∈ h.ids) :=
    decide_eq_true fun i y w => List.mem_append.2 ((List.mem_append.1 w).imp ((Mind.cp_step_same s n).1 ▸ id) fun w => by
      obtain ⟨q, w', rfl⟩ := List.mem_map.1 w
      exact List.mem_map_of_mem (((made q).1 w').resolve_right fun u => o _ _ u (mark x y)))
  cases a
  case own => exact ⟨quiet nofun (by rintro _ _ ⟨⟩; simpa [Brain.timely] using e), rfl⟩
  case hope => exact ⟨quiet nofun nofun, List.any_eq_true.2 ((List.any_eq_true.1 e).imp fun t => .imp_right fun x => by
    cases t; exacts [decide_eq_true ((of_decide_eq_true x).imp_right fun y => decide_eq_true (ok.holds y)), decide_eq_true ((of_decide_eq_true x).imp_right (ok.made _).symm.trans)])⟩
  case next =>
    obtain ⟨m, l, st, -, same, -⟩ := Mind.cp_next_cases s
    refine ⟨fun t x => ?_, rfl⟩
    simp only [Brain.timely, Mind.toss, ok.left, l, show b.has = (· ∈ h.ids) from funext fun i => Bool.eq_iff_iff.2 (ok.has.trans decide_eq_true_iff.symm)] at e ⊢
    have plain (e : m.news.all (!(J).marks.contains ·)) : decide (∀ i ∈ t.marks, i ∈ h'.ids → i ∈ h.ids) := decide_eq_true fun i y w => by
      rw [Mind.ids, (step_cases st).news.1, same, List.append_assoc] at w
      exact (List.mem_append.1 w).resolve_left fun u => by simpa [mark x y] using List.all_eq_true.1 e i u
    cases m <;> try exact plain e
    exact (Bool.or_eq_true_iff.1 e).elim (fun e => by cases t <;> simp [List.isEmpty_iff.1 e, Hope.timely, Tail.timely]) fun e => List.all_eq_true.1 e t x
  all_goals exact ⟨quiet nofun nofun, rfl⟩
theorem Ok.run {cs n} (e : Brain.run J cs n b = .ok b') (done : b'.complete J) : let acts := expand cfg cs h.left h.z
    ∃ h', acts.foldlM (fun h a => h.step cfg owed plan slots size a) h = some h' ∧ b'.Ok h' ∧ h'.complete cfg ∧ tailed cfg owed plan slots size ts acts h := by
  induction cs generalizing b h n with
  | nil =>
    cases e
    obtain ⟨x, y, w⟩ := of_decide_eq_true done
    exact ⟨h, rfl, ok, decide_eq_true ⟨ok.left ▸ x, fun c a => ok.knows c (y c (ok.x.checks ▸ a))⟩, decide_eq_true fun t a i u => ok.has.1 (List.all_eq_true.1 (w t a) i u)⟩
  | cons c cs ih =>
    simp only [Brain.run, ok.claim] at e; split at e; · cases e
    obtain ⟨time, x⟩ := Option.ite_none_right_eq_some.1 ‹_ = some _›
    obtain ⟨g, s, k⟩ := ok.step x
    have : expand cfg (c :: cs) h.left h.z = c.at h.z.claim :: expand cfg cs g.left g.z := by
      rcases c with (_ | _ | _ | _ | _) | _
      case act.next => obtain ⟨m, l, st, -⟩ := Mind.cp_next_cases s; simp [l, expand, st, Cue.at]
      all_goals rw [(Mind.cp_step_same s nofun).1, (Mind.cp_step_same s nofun).2]; rfl
    obtain ⟨h', r1, r2, r3, r4⟩ := ih k e
    exact ⟨h', by simpa [this, s] using r1, r2, r3, by rw [this, tailed, s]; exact decide_eq_true ⟨(ok.timely time s).1, (ok.timely time s).2, r4⟩⟩
end Brain
theorem expand_same {α : Type} (f : Act → Option α) (hf : ∀ id d i D claim, f ((Cue.coefs id d i D).at claim) = none) (cfg cs ms z) :
    (expand cfg cs ms z).filterMap f = (cs.map (·.at fun _ _ => none)).filterMap f := by
  fun_induction expand cfg cs ms z with
  | case1 => rfl
  | case2 => simp only [List.map_cons, List.filterMap_cons, Cue.at, *]
  | case3 c => cases c <;> simp only [List.map_cons, List.filterMap_cons, *]; rfl
end KL
