-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SwiftOk.lean: the swift run is the kernel's. -/
import KL.Swift
set_option linter.unusedSectionVars false
namespace KL.Swift
open scoped NNRat

structure Neat (x : Swift) (s : Lane) : Prop where
  deep : ∀ q ∈ s.claims.drop s.depth, q.2
  held : s.held.Is x.log (spent x.known ·) (s.claims.map (·.1))
  owed : s.owed.Is x.dues (x.known.debts.contains ·) (s.debts.map id)
structure Ok (x : Swift) (z : State) : Prop where
  now : x.now = z.now
  oracles : x.oracles = z.oracles
  live : x.live = z.live
  sure : ∀ f, x.sure.contains f ↔ f ∈ z.sure
  lucky : x.lucky = z.lucky
  sides : x.lanes.map (·.side) = z.sides
  fixed : ∀ i, x.fixed[i]? = z.fixed.lookup i
  shown : ∀ i, x.shown.contains i ↔ i ∈ z.shown
  known : x.known.Is z.known
  facts : ∀ f, x.facts.contains f ↔ f ∈ z.sure ++ z.lucky
  lanes : ∀ s ∈ x.lanes, s.side.todo.ids ⊆ z.ids ∧ ∀ q ∈ s.claims, q.2 → cold x.now q.1.terms
  opened : ∀ i, x.opened.contains i ↔ i ∈ z.oracles
  tidy : ∀ s ∈ x.lanes, x.Neat s
/-- What a move adds to the tosses and to the kept moves. -/
def Adds (cfg : Config) (x y : Swift) (z : State) (m : Move) : Prop :=
  y.tossed = (match m with | .draw work counts made watch => [(work, drawErr cfg z counts made watch)] | _ => []) ++ x.tossed ∧
  y.kept = (match m with | .draw .. | .send .. | .commit .. | .query .. => [(z.now, m)] | .define _ _ body => if ids body ⊆ z.shown then [(z.now, m)] else [] | .ghost f => if (f.told (· ⊆ z.shown)).isSome then [(z.now, m)] else [] | _ => []) ++ x.kept

theorem side_lane (s : Side) : s.lane.side = s := by simp [Side.lane, Lane.side, Function.comp_def]
theorem neat_lane (x : Swift) (s : Side) : x.Neat s.lane :=
  ⟨by simp [Side.lane, ← List.map_drop], by simpa [Side.lane, Function.comp_def] using Sack.is_new _ _ s.todo.claims, by simpa [Side.lane] using Sack.is_new _ _ s.todo.debts⟩
theorem Neat.know {x : Swift} {s} (h : x.Neat s) (P) : (x.know P).Neat s :=
  ⟨h.deep, h.held.learn _ fun a => by simp only [spent, Swift.know, Heap.has, Heap.add, Bool.or_eq_true, Bool.and_eq_true, Heap.inserts]; tauto, h.owed.learn _ fun a => by simp only [Swift.know, Heap.add, Heap.inserts]; tauto⟩
theorem side_eq (x : Swift) (d f) : x.side d f = (x.lanes[d]?.bind (f { x with lanes := [] })).map fun s => { x with lanes := x.lanes.set d s } := by
  have key (g : Lane → Option Lane) (d : ℕ) (l : List Lane) : onNth g d l = (l[d]?.bind g).map (l.set d ·) := by
    induction l generalizing d with
    | nil => cases d <;> rfl
    | cons s l ih => cases d; exacts [rfl, by simp [onNth, ih, Function.comp_def]]
  simp [side, key, Function.comp_def]
theorem pull_sublist {α : Type} {i} {l : List α} {q} (h : pull i l = some q) : q.2.Sublist l := by
  induction l generalizing i q with
  | nil => cases i <;> cases h
  | cons a l ih =>
    cases i; · cases h; exact .cons _ (.refl _)
    obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (ih e).cons_cons _
theorem mark_eq (now) (s : Lane) (h : ∀ q ∈ s.claims.drop s.depth, q.2) : (s.mark now).claims = s.claims.map (fun q => if q.2 then q else (q.1, cold now q.1.terms)) ∧ ∀ q ∈ (s.mark now).claims.drop (s.mark now).depth, q.2 := by
  obtain ⟨cs, ds, g, n, _, _⟩ := s
  simp only [Lane.mark, List.splitAt_eq] at h ⊢
  generalize ha : List.map _ (cs.take n) = a
  refine ⟨by conv_rhs => rw [← List.take_append_drop n cs, List.map_append, ha, List.map_congr_left (l := cs.drop n) (g := id) (fun q m => by simp [h q m]), List.map_id], fun q m => ?_⟩
  rw [← List.rdropWhile_append_rtakeWhile (p := (·.2)) (l := a), List.append_assoc] at m
  simp only [List.rdropWhile_append_rtakeWhile, List.drop_left] at m
  exact (List.mem_append.1 m).elim List.mem_rtakeWhile_imp (h q)
theorem get_load {t : Std.HashMap ℕ (List ℕ)} {l} (h : ∀ i, t[i]? = l.lookup i) (l' i) : (load t l')[i]? = (l' ++ l).lookup i := by
  induction l' with
  | nil => exact h i
  | cons q _ ih => rw [load, List.foldr_cons, Std.HashMap.getElem?_insert, List.cons_append, List.lookup_cons, ← ih, BEq.comm]; cases i == q.1 <;> rfl
theorem of_ok {z : State} (h : ∀ s ∈ z.sides, s.todo.ids ⊆ z.ids) : (of z).Ok z :=
  ⟨rfl, rfl, rfl, by simp [of, Heap.inserts, -Std.HashSet.contains_iff_mem], rfl, by simp [of, Function.comp_def, side_lane], by simpa [of] using get_load (t := {}) (l := []) (by simp) _, by simp [of, Heap.inserts, -Std.HashSet.contains_iff_mem],
    Heap.is_new _, by simp [of, Heap.inserts, or_comm, -Std.HashSet.contains_iff_mem], List.forall_mem_map.2 fun s a => ⟨(side_lane s).symm ▸ h s a, by simp [Side.lane]⟩,
    by simp [of, Heap.inserts, -Std.HashSet.contains_iff_mem], List.forall_mem_map.2 fun s _ => neat_lane _ s⟩
theorem pull_map {α β : Type} (f : α → β) {i l q} (h : pull i l = some q) : pull i (l.map f) = some (f q.1, q.2.map f) := by
  induction l generalizing i q with
  | nil => cases i <;> cases h
  | cons a l ih =>
    cases i; · cases h; rfl
    obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [pull, ih e]
theorem degs_eq (cfg : Config) (now l m) (h : ∀ q ∈ l, q.2 → cold now q.1.terms) : degs cfg now l m =
    (max m.1 (most (((l.map (·.1)).filter (·.shared cfg)).map (·.deg now))), m.2 ++ (l.map (·.1)).filter fun c => c.deg now ≠ 0 ∧ ¬ c.shared cfg) := by
  induction l generalizing m with
  | nil => simp [degs, most]
  | cons q l ih =>
    obtain ⟨c, b⟩ := q
    have e : allOld (· ∉ cfg.own) c.terms = c.shared cfg := by rw [Bool.eq_iff_iff, allOld_iff]; simp [Claim.shared]
    have := fun a => (cold_ok (counts := []) (h _ (.head _) a)).2
    have cons (a l) : most (a :: l) = max a (most l) := rfl
    have ih m := ih m fun q a => h q (.tail _ a)
    cases b <;> simp only [degs, ih, maxDeg_eq, e, List.map_cons, List.filter_cons] <;> cases c.shared cfg <;>
      first | simp [cons, show Claim.deg now c = 0 from this rfl] | (split <;> simp [*, max_left_comm, max_assoc])
theorem degs_front (cfg : Config) (now a b m) (h : ∀ q ∈ b, q.2) : degs cfg now (a ++ b) m = degs cfg now a m := by
  induction a generalizing m with
  | nil =>
    induction b with
    | nil => rfl
    | cons q b ih => obtain ⟨c, k⟩ := q; cases (show k = true from h _ (.head _)); exact ih fun q a => h q (.tail _ a)
  | cons q a ih => obtain ⟨c, _ | _⟩ := q <;> exact ih _
theorem burden_eq (cfg : Config) (now) (s : Lane) (h : ∀ q ∈ s.claims, q.2 → cold now q.1.terms) (deep : ∀ q ∈ s.claims.drop s.depth, q.2) : burden cfg now s =
    most ((s.side.todo.claims.filter (·.shared cfg)).map (·.deg now)) + charges cfg now (s.side.todo.claims.filter fun c => c.deg now ≠ 0 ∧ ¬ c.shared cfg) := by
  have none : charges cfg now [] = 0 := by simp [charges, charge, most]
  rw [burden, Lane.front, ← degs_front _ _ _ _ _ deep, List.take_append_drop, degs_eq cfg _ _ _ h, List.nil_append, Nat.zero_max, Lane.side]
  generalize charges cfg now = f at none
  dsimp only; split_ifs with e; exacts [by rw [List.isEmpty_iff.1 e, none]; rfl, rfl]

variable {cfg : Config} {x y : Swift} {z : State} (ok : x.Ok z)
include ok
theorem Ok.has {i} : x.fixed.contains i ↔ i ∈ z.ids := by
  simp only [Std.HashMap.contains_eq_isSome_getElem?, ok.fixed, State.ids, List.lookup_isSome_iff, List.mem_map, beq_iff_eq, @eq_comm _ i]
theorem Ok.neat {i} : x.neat cfg i ↔ i ∈ z.ids ∧ i ∉ cfg.own := by simp only [Swift.neat, Bool.and_eq_true, ok.has, List.all_eq_true, bne_iff_ne, List.forall_mem_ne']
theorem Ok.old {P} : x.oldAll P ↔ P.ids ⊆ z.ids := by simp only [oldAll, Props.every_eq, List.all_eq_true, ok.has, List.subset_def]
theorem Ok.watch {counts made f} : x.watch cfg counts made f = watchErr cfg z counts made f := by
  have c {is} (h : is ⊆ f.ids) : State.clean cfg ⟨x.now, (f.ids.filter x.fixed.contains).map (·, []), [], [], {}, [], [], x.lucky, []⟩ is ↔ z.clean cfg is :=
    forall₂_congr fun i hi => by rw [← ok.has]; simp [State.ids, h hi]
  have l (l : Luck) : x.watch cfg counts made (.luck l) = if l.old.all (x.neat cfg) then l.watch cfg.p made else none := by cases l <;> simp only [Swift.watch, watch_hot, watch_third, Luck.old, List.all_cons, Bool.and_eq_true, allRead_iff, List.all_eq_true]
  cases f <;> (first | rw [l] | unfold Swift.watch) <;> simp only [watchErr, ← ok.now, ← ok.lucky] <;> try simp (disch := simp [Fact.ids]) only [c]
  · congr 3; ext; refine forall₂_congr fun q hq => and_congr_left' (c fun i hi => List.mem_flatMap.2 ⟨q, hq, ?_⟩)
    revert hi; simp only [List.mem_cons]; tauto
  · congr 1; funext; congr 3; ext; exact and_congr_right' (forall₂_congr fun q hq => c fun i hi => List.mem_flatMap.2 ⟨q, hq, .tail _ hi⟩)
  · simp only [List.all_eq_true, ok.neat, ← State.clean.eq_1]; split <;> cases Luck.watch .. <;> simp [*]
theorem Ok.degrees : x.degrees cfg = z.degrees cfg := by
  rw [Swift.degrees, State.degrees, ← ok.sides, ← ok.live, ← ok.now, List.map_map, List.map_congr_left fun s a => burden_eq cfg _ s (ok.lanes s a).2 (ok.tidy s a).deep]
  simp only [maxDeg_eq, Function.comp_def]
theorem Ok.fix {id shape b keep new} (h : x.fix id shape b keep new = some y) : ∃ z', z.fix id shape b = some z' ∧ y.Ok { z' with known := z.known.add ⟨new, []⟩ } ∧
    y.tossed = x.tossed ∧ y.kept = keep.toList.map (z.now, ·) ++ x.kept := by
  simp only [Swift.fix, State.fix, ok.has, Option.ite_none_left_eq_some, Option.some.injEq] at h ⊢
  obtain ⟨a, rfl⟩ := h
  refine ⟨_, ⟨a, rfl⟩, { ok with fixed := get_load ok.fixed [(id, shape)], shown := fun i => ?_, known := (ok.known.add _).1, lanes := fun s b => ?_, tidy := fun s b => Neat.know (by exact { ok.tidy s b with }) _ }, rfl, by rw [← ok.now]; rfl⟩
  · cases b <;> simp [know, ← ok.shown, @eq_comm _ i]
  · exact (ok.lanes s b).imp_left (List.subset_cons_of_subset _)
theorem Ok.side {d f g} (h : x.side d f = some y) (e : ∀ s s', s.side.todo.ids ⊆ z.ids → x.Neat s → f { x with lanes := [] } s = some s' →
    g s.side = some s'.side ∧ (s'.side.todo.ids ⊆ z.ids ∧ ∀ q ∈ s'.claims, q.2 → q ∈ s.claims) ∧ x.Neat s') : ∃ z', z.onSide d g = some z' ∧ y.Ok z' ∧ y.tossed = x.tossed ∧ y.kept = x.kept := by
  simp only [side_eq, State.onSide, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h ⊢
  obtain ⟨s', ⟨s, a, b⟩, rfl⟩ := h
  have old := ok.lanes s (List.mem_of_getElem? a)
  obtain ⟨c, ⟨e, f⟩, k⟩ := e s s' old.1 (ok.tidy s (List.mem_of_getElem? a)) b
  exact ⟨_, ⟨_, ⟨_, by simp [← ok.sides, a], c⟩, e, rfl⟩, { ok with
    sides := by simp [← ok.sides, List.map_set]
    lanes := fun u hu => (List.mem_or_eq_of_mem_set hu).elim (ok.lanes u) fun g => by subst g; exact ⟨e, fun q a b => old.2 q (f q a b) b⟩
    tidy := fun u hu => (List.mem_or_eq_of_mem_set hu).elim (fun m => { ok.tidy u m with }) fun g => by subst g; exact { k with } }, rfl, rfl⟩

theorem Ok.step {m} (h : x.step cfg m = some y) : ∃ z', KL.step cfg z m = some z' ∧ y.Ok z' ∧ Adds cfg x y z m := by
  have clean {ts} : allOld (x.neat cfg) ts ↔ z.clean cfg (ids ts) := by simp only [allOld_iff, ok.neat, State.clean]
  have clean' {is : List ℕ} : is.all (x.neat cfg) ↔ z.clean cfg is := by simp only [List.all_eq_true, ok.neat, State.clean]
  have part {s : Lane} {c} (a : s.side.todo.ids ⊆ z.ids) (e : c ∈ s.claims) : allOld x.fixed.contains c.1.terms :=
    allOld_iff.2 fun i b => ok.has.2 (a (Props.mem_ids.2 (.inl ⟨_, List.mem_map_of_mem e, b⟩)))
  have one {s : Lane} {c l n h o} (a : s.side.todo.ids ⊆ z.ids) (b : allOld x.fixed.contains c.terms) (e : l ⊆ s.claims) :
      (Lane.side ⟨(c, false) :: l, s.debts, s.goals, n, h, o⟩).todo.ids ⊆ z.ids ∧ ∀ q ∈ (c, false) :: l, q.2 → q ∈ s.claims :=
    ⟨fun i hi => (Props.ids_add (P := ⟨[c], []⟩) (Q := ⟨_, s.debts⟩).1 hi).elim (fun g => ok.has.1 (allOld_iff.1 b i (by simpa [Props.ids] using g)))
      fun g => a (Props.ids_sub (P := ⟨l.map (·.1), s.debts⟩) (Q := s.side.todo) ⟨List.map_subset _ e, fun _ => id⟩ g), List.forall_mem_cons.2 ⟨nofun, fun q a _ => e a⟩⟩
  have none : z.known.add ⟨[], []⟩ = z.known := by simp [Props.add]
  have known (c) (a : x.known.has c) := ((ok.known.1 c).1 a).2
  have there {α} [DecidableEq α] [Hashable α] {b : Sack α} {g bad l a} (h : b.Is g bad l) (k : b.has a != 0) : a ∈ l := List.count_pos_iff.1 (by rw [← h.count]; simpa [Nat.pos_iff_ne_zero] using k)
  have taken {b : Sack Claim} {l : List (Claim × Bool)} {i q} (h : b.Is x.log (spent x.known ·) (l.map (·.1))) (e : pull i l = some q) : (b.take q.1.1).Is x.log (spent x.known ·) (q.2.map (·.1)) := h.take ((pull_perm e).map _)
  cases m <;> simp only [Swift.step, KL.step, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, clean, Props.every_eq, clean', ok.sure, ok.old, ok.has,
    ok.shown, ok.fixed, ok.opened, Adds, List.nil_append] at h ⊢
  case draw work counts made watch =>
    obtain ⟨errs, e, ⟨a, b, c, d, f, g⟩, rfl⟩ := h
    rw [show x.watch cfg counts made = _ from funext fun _ => ok.watch] at e
    simp only [List.all_eq_true, Bool.or_eq_true] at f g
    have mk s (a : s ∈ x.lanes) := mark_eq (x.now + 1) s (ok.tidy s a).deep
    have same s (a : s ∈ x.lanes) : (s.mark (x.now + 1)).claims.map (·.1) = s.claims.map (·.1) := by simp [(mk s a).1, Function.comp_def, apply_ite Prod.fst]
    have sides s (a : s ∈ x.lanes) : (s.mark (x.now + 1)).side = s.side := by rw [Lane.side, same s a]; rfl
    refine ⟨_, ⟨⟨a, b, c, d, (mapM_eq 0 e).2, ?_⟩, rfl⟩, ⟨by simp [know, ok.now], ok.oracles, ok.live, fun f => by simp only [know, Heap.inserts, ok.sure, List.mem_append], by simp [know, ok.lucky], ?_, get_load ok.fixed _,
      fun i => by simp only [know, Heap.inserts, ok.shown, List.mem_append], (ok.known.add _).1, fun f => by simp only [know, Heap.inserts, List.mem_append, ok.facts]; tauto, List.forall_mem_map.2 fun s a => ⟨?_, ?_⟩, ok.opened,
      List.forall_mem_map.2 fun s a => Neat.know (by exact ⟨(mk s a).2, (same s a).symm ▸ (ok.tidy s a).held, (ok.tidy s a).owed⟩) _⟩, by simp [know, drawErr, ok.degrees, (mapM_eq 0 e).1], by simp [know, ok.now]⟩
    · simp only [← ok.sides, ← ok.live, ← ok.now, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, Lane.side]
      refine ⟨fun c a => covers_ok (f c a), fun s a q b => Or.elim ?_ (fun e => (cold_ok ((ok.lanes s a).2 q b e)).1) covers_ok⟩
      rw [← List.take_append_drop s.depth s.claims] at b
      exact (List.mem_append.1 b).elim (g s a q) fun b => .inl ((ok.tidy s a).deep q b)
    · exact List.map_map.trans ((List.map_congr_left sides).trans ok.sides)
    · exact sides s a ▸ List.Subset.trans (ok.lanes s a).1 (List.map_subset _ (List.subset_append_right ..))
    · rw [(mk s a).1]
      refine List.forall_mem_map.2 fun q b => ?_
      split
      · exact fun e => cold_iff.2 fun k hk => Nat.lt_succ_of_lt (cold_iff.1 ((ok.lanes s a).2 q b e) k hk)
      · exact id
  case send => obtain ⟨z', a, b, c⟩ := ok.fix h; have := a; cases (Option.ite_none_left_eq_some.1 this).2; exact ⟨_, a, none ▸ b, c⟩
  case commit =>
    obtain ⟨e, _, h, rfl⟩ := h; obtain ⟨z', a, b, c⟩ := ok.fix h; have := a; cases (Option.ite_none_left_eq_some.1 this).2
    exact ⟨_, ⟨e, _, a, rfl⟩, { b with oracles := congrArg _ b.oracles, known := none ▸ b.known, opened := fun i => by simp [← b.opened, @eq_comm _ i], tidy := fun s m => { b.tidy s m with } }, c⟩
  case query => obtain ⟨z', a, b, c⟩ := ok.fix h.2; exact ⟨_, ⟨h.1, _, a, rfl⟩, b, c⟩
  case define id ps body =>
    have : allOld x.shown.contains body = decide (ids body ⊆ z.shown) := by rw [Bool.eq_iff_iff, allOld_iff]; simp only [ok.shown, decide_eq_true_eq]; rfl
    obtain ⟨z', a, b, c, d⟩ := ok.fix (this ▸ h.2)
    exact ⟨_, ⟨⟨h.1.1, ⟨fun k a => .inl (ok.now ▸ cold_iff.1 h.1.2.1 k a), h.1.2.2.1⟩, h.1.2.2.2⟩, _, a, rfl⟩, b, c, by rw [d]; split <;> simp_all⟩
  case ghost =>
    rw [show (fun l : List ℕ => l.all x.shown.contains) = (· ⊆ z.shown) from funext fun l => by rw [Bool.eq_iff_iff, List.all_eq_true]; simp only [ok.shown, decide_eq_true_eq]; rfl] at h
    obtain ⟨q, e, e', _, h, rfl⟩ := h; obtain ⟨z', a, b, c, d⟩ := ok.fix h; have := a; cases (Option.ite_none_left_eq_some.1 this).2
    exact ⟨_, ⟨q, e, e', _, a, rfl⟩, { b with sure := fun f => by simp [← b.sure, @eq_comm _ f], known := none ▸ b.known, facts := fun f => by simp [← b.facts, @eq_comm _ f, -List.mem_append], tidy := fun s m => { b.tidy s m with } }, c, d.trans (by split <;> rfl)⟩
  case assert d P keep =>
    refine ok.side h.2 fun s s' a t b => ?_
    cases b
    have key (n h o) : (Lane.side ⟨P.claims.map (·, false) ++ s.claims, P.debts ++ s.debts, if keep then s.goals.map P.add else s.goals, n, h, o⟩).todo = P.add s.side.todo := by
      simp [Lane.side, Props.add, Function.comp_def]
    exact ⟨by rw [← key _ _ _]; rfl, ⟨key .. ▸ fun i hi => (Props.ids_add.1 hi).elim (h.1 ·) (a ·), by simp +contextual [or_imp]⟩,
      fun q m => t.deep q (by rwa [← List.length_map (·, false), List.drop_length_add_append] at m), by simpa [Function.comp_def] using t.held.put P.claims, by simpa using t.owed.put P.debts⟩
  case pay =>
    obtain ⟨q, a, b⟩ := h
    refine (ok.side b fun s s' a t b => ?_).imp fun _ => .imp_left fun e => ⟨q, Rule.quick_ok ok.facts a, e⟩
    replace b := Option.ite_none_right_eq_some.1 b
    obtain ⟨b, ⟨⟩⟩ := b
    obtain ⟨hc, kc⟩ := Sack.pay_ok t.held q.2.claims; obtain ⟨hd, kd⟩ := Sack.pay_ok t.owed q.2.debts
    change (q.1.claims.all fun c => x.known.has c || (s.held.pay (·.1) x.log (spent x.known) q.2.claims s.claims).2.has c != 0) && (q.1.debts.all fun e => x.known.debts.contains e || (s.owed.pay id x.dues x.known.debts.contains q.2.debts s.debts).2.has e != 0) at b
    suffices let u := s.held.pay (·.1) x.log (spent x.known) q.2.claims s.claims; let v := s.owed.pay id x.dues x.known.debts.contains q.2.debts s.debts; let s' : Lane := ⟨u.1, v.1, s.goals, s.depth, u.2, v.2⟩
      (let rest := s.side.todo.without (q.2.add z.known); if q.1.sub (rest.add z.known) then some (⟨rest, s.side.goals⟩ : Side) else Option.none) = some s'.side ∧ (s'.side.todo.ids ⊆ z.ids ∧ ∀ c ∈ u.1, c.2 → c ∈ s.claims) ∧ x.Neat s' from this
    dsimp only
    generalize s.held.pay (·.1) x.log (spent x.known) q.2.claims s.claims = u at *; generalize s.owed.pay id x.dues x.known.debts.contains q.2.debts s.debts = v at *
    have : s.side.todo.without (q.2.add z.known) = ⟨u.1.map (·.1), v.1⟩ := by
      rw [hc, hd]
      simp only [Props.without, Lane.side, List.filter_map, Props.add]
      congr 1
      · refine congrArg _ (List.filter_congr fun c _ => ?_)
        rw [Bool.eq_iff_iff]; simp [spent, ← Bool.not_eq_true, ok.known.1]; tauto
      · refine List.filter_congr fun c _ => ?_
        rw [Bool.eq_iff_iff]; simp [← ok.known.2]; tauto
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, ok.known.2] at b
    refine ⟨?_, ⟨fun i hi => a (Props.ids_sub (Props.without_sub _ (q.2.add z.known)) (this ▸ hi)), fun c a _ => (List.mem_filter.1 (hc ▸ a)).1⟩, fun c m => t.deep c ((hc ▸ List.filter_sublist : u.1.Sublist _).drop _ |>.subset m), kc, kd⟩
    rw [this]
    exact if_pos ⟨fun c e => List.mem_append.2 ((b.1 c e).imp (known c) (there kc)).symm, fun c e => List.mem_append.2 ((b.2 c e).imp_right fun k => List.map_id v.1 ▸ there kd k).symm⟩
  case claim =>
    refine ok.side h.2 fun s s' a t b => ?_
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at b ⊢
    obtain ⟨q, b, c, d, rfl⟩ := b
    have k := taken t.held b
    have := Step.ask_ok (beside := z.known.claims ++ q.2.map (·.1)) (fun c e => List.mem_append.2 ((Bool.or_eq_true_iff.1 e).imp (known c) (there k))) d
    exact ⟨⟨_, pull_map _ b, c, ok.now ▸ ok.live ▸ this, rfl⟩, one a (Step.old_ok this h.1 (part a (pull_sub b).1)) (pull_sub b).2,
      fun u m => t.deep u (((pull_sublist b).drop _).subset (by rwa [add_comm] at m)), k.put [c], t.owed⟩
  case merge =>
    refine ok.side h fun s s' a t b => ?_
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at b ⊢
    obtain ⟨q, b, q', b', c, d, rfl⟩ := b
    refine ⟨⟨_, pull_map _ b, _, pull_map _ b', c, ok.now ▸ d, rfl⟩, one a ?_ (List.Subset.trans (pull_sub b').2 (pull_sub b).2),
      fun u m => t.deep u ((((pull_sublist b').trans (pull_sublist b)).drop _).subset (by rwa [add_comm] at m)), (taken (taken t.held b) b').put [c], t.owed⟩
    cases (Option.ite_none_right_eq_some.1 d).2
    exact List.all_append.trans (Bool.and_eq_true_iff.2 ⟨part a (pull_sub b).1, part a ((pull_sub b).2 (pull_sub b').1)⟩)
  case learn => obtain ⟨q, a, ⟨b, c⟩, rfl⟩ := h; exact ⟨_, ⟨q, Rule.quick_ok ok.sure a, ⟨ok.known.holds b, c⟩, rfl⟩, { ok with known := (ok.known.add _).2, tidy := fun s m => (ok.tidy s m).know _ }, rfl, rfl⟩
  case prove => obtain ⟨⟨b, c⟩, rfl⟩ := h; exact ⟨_, ⟨⟨ok.now ▸ asks_ok known b, c⟩, rfl⟩, { ok with known := (ok.known.add _).1, tidy := fun s m => (ok.tidy s m).know _ }, rfl, rfl⟩
  case trust => cases h
  case forget =>
    subst h
    exact ⟨_, rfl, { ok with known := ok.known.del _, tidy := fun s m => have t := ok.tidy s m; ⟨t.deep, t.held.less fun a => by
      simp only [spent, Heap.has, Heap.del, Bool.or_eq_true, Bool.and_eq_true, Heap.erases]; tauto, t.owed.less fun a => by simp only [Heap.del, Heap.erases]; tauto⟩ }, rfl, rfl⟩
  case born => obtain ⟨b, rfl⟩ := h; exact ⟨_, ⟨b, rfl⟩, { ok with live := congrArg _ ok.live, tidy := fun s m => { ok.tidy s m with } }, rfl, rfl⟩
  case live i w stay =>
    obtain ⟨q, a, h⟩ := h
    cases w <;> simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h ⊢
    · subst h; exact ⟨_, ⟨q, ok.live ▸ a, rfl⟩, { ok with live := by rw [← ok.live], tidy := fun s m => { ok.tidy s m with } }, rfl, rfl⟩
    · obtain ⟨c, d, e, rfl⟩ := h
      exact ⟨_, ⟨q, ok.live ▸ a, c, ok.now ▸ ok.live ▸ Step.ask_ok known d, e, rfl⟩, { ok with live := by rw [← ok.live], tidy := fun s m => { ok.tidy s m with } }, rfl, rfl⟩
  case choose =>
    rw [ok.sides] at h
    obtain ⟨u, g, e, rfl⟩ := h
    refine ⟨{ z with sides := u.sides }, ?_, { ok with sides := by simp [side_lane, Function.comp_def], lanes := List.forall_mem_map.2 fun s a => ⟨?_, by simp [Side.lane]⟩, tidy := List.forall_mem_map.2 fun s _ => neat_lane _ s }, rfl, rfl⟩
    · split at g
      · cases g; exact if_pos ‹_›
      · obtain ⟨⟨a, b, c, d⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 g
        refine (if_neg ‹_›).trans (if_pos ⟨a, b, fun i hi => ?_, d⟩)
        have := c hi; rw [← ok.has]; simp [State.ids] at this; simp [this]
    · rw [side_lane]; exact ok.old.1 (List.all_eq_true.1 e s a)
  case invert => obtain ⟨⟨b, c⟩, rfl⟩ := h; exact ⟨_, ⟨⟨(ok.known.holds b).1, ok.now ▸ c⟩, rfl⟩, { ok with known := (ok.known.add _).1, live := congrArg _ ok.live, tidy := fun s m => Neat.know (by exact { ok.tidy s m with }) _ }, rfl, rfl⟩

theorem Ok.checks : x.checks = z.checks := by simp [Swift.checks, State.checks, ← ok.sides, List.flatMap_map, Lane.side]
theorem Ok.goals : x.goals = z.goals := by simp [Swift.goals, State.goals, ← ok.sides, List.flatMap_map, Lane.side]
theorem Ok.final (h : x.final cfg) : z.final cfg := by
  simp only [Swift.final, decide_eq_true_eq, ok.checks, cold_iff, allOld_iff, ok.now, Bool.or_eq_true, ok.shown] at h
  exact ⟨by simp [← ok.sides, h.1], by simpa [← ok.sides, List.flatMap_map, Lane.side] using h.2.1, fun c a => (h.2.2 c a).imp_right (.imp_right fun b i e => List.mem_append.2 (b i e))⟩
theorem Ok.meets {more rules} (h : x.meets more rules) : ∀ g ∈ z.goals, more.sub g ∧ ∀ l ∈ rules, ∃ R ∈ l, R.sub g := fun g a => by
  have := List.all_eq_true.1 h g (ok.goals ▸ a)
  simp only [Bool.and_eq_true, Option.all_eq_true_iff_get, List.any_eq_true] at this
  exact ⟨(Heap.is_new g).holds this.1, by rintro l rfl; exact (this.2 rfl).imp fun _ => .imp_right (Heap.is_new g).holds⟩
theorem Ok.run {ms n} (h : Swift.run cfg ms n x = .ok y) : ∃ z', KL.run cfg ms z = some z' ∧ y.Ok z' ∧ y.tossed = (tosses cfg ms z).reverse ++ x.tossed ∧
    y.kept.foldl wrap (opsOf cfg [] z') = x.kept.foldl wrap (opsOf cfg ms z) := by
  induction ms generalizing x z n with
  | nil => cases h; exact ⟨z, rfl, ok, rfl, rfl⟩
  | cons m ms ih =>
    unfold Swift.run at h; split at h; · cases h
    obtain ⟨z', a, b, c, d⟩ := ok.step ‹_›
    obtain ⟨z'', e, f, g, i⟩ := ih b h
    refine ⟨z'', by simpa [KL.run, a] using e, f, ?_, ?_⟩
    · rw [g, c]; cases m <;> simp [tosses, a]
    · rw [i, d]; cases m <;> simp only [opsOf, Move.ops, a, decide_eq_true_eq]
      case ghost f _ => cases e : f.told (· ⊆ z.shown); exacts [rfl, by rw [(Fact.told_is e).1]; rfl]
      all_goals (try split) <;> rfl
omit ok in
/-- **The swift yes**: the kernel's run, its tosses and the verifier's operations. -/
theorem run_ok {ms} (start : ∀ s ∈ z.sides, s.todo.ids ⊆ z.ids) (h : Swift.run cfg ms 0 (of z) = .ok y) (fin : y.final cfg) :
    ∃ z', KL.run cfg ms z = some z' ∧ y.Ok z' ∧ z'.final cfg ∧ tosses cfg ms z = y.tossed.reverse ∧ opsOf cfg ms z = y.ops cfg := by
  obtain ⟨z', a, b, c, d⟩ := (of_ok start).run h
  exact ⟨z', a, b, b.final fin, by simp [c, of], by rw [ops, b.checks]; simpa [opsOf, b.final fin, of] using d.symm⟩
end KL.Swift
