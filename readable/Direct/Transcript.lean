-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for the steps of the transcript. -/
import Direct.Ran
noncomputable section
namespace Readable.Direct
open KL Script
deriving instance ReflBEq, LawfulBEq for Main.Given
variable [Setting] {ω : World} {name : String} {shape : List ℕ} {n : ℕ} {narrow : Bool} {a : Arr} {b : ArrV} {e : Ex} {c : F} {x : Secret} {y : SecretV}
@[den] theorem den_throw {α β} [Sem α β] : den ω (EStateM.throw name : P α) V.fail := by intro _ _ _ _ _ _ _ _ _ _ run; cases run
@[den] theorem den_parameters : den ω parameters (pure Setting.parameters) := acts fun _ _ _ _ _ _ m run => by cases run; exact ⟨rfl, _, _, m.parameters, m, fun _ => .inl rfl⟩
@[den] theorem den_cards : den ω cards (pure Setting.parameters.cards) := acts fun _ _ _ _ _ _ m run => by
  cases run; exact ⟨rfl, _, _, congrArg (·.cards) m.parameters, m, fun _ => .inl rfl⟩
@[den] theorem den_choice : den ω (choice name) V.choice := acts fun _ _ _ _ _ _ m run => by
  obtain ⟨_, rfl⟩ := choice_ok run; exact ⟨rfl, _, _, by exact den_refl .., by exact { m with }, fun _ => .inr ⟨_, _, rfl, rfl⟩⟩
@[den] theorem den_require {t : Bool} : den ω (require t name) (V.require t) := acts fun _ _ _ _ _ _ m run => by
  obtain ⟨c, rfl, rfl⟩ := ok_require.1 run; exact ⟨rfl, _, _, rfl, m, fun _ => .inl (if_pos c)⟩
@[den] theorem den_fresh : den ω fresh V.fresh := acts fun _ _ s _ _ _ m run => by
  ran [fresh] at run; obtain ⟨c, rfl, rfl⟩ := run
  exact ⟨rfl, _, _, rfl, m.fresh le_rfl, fun _ => .inr ⟨_, [s.count], rfl, if_pos ⟨m.count.1, c⟩⟩⟩
omit [Setting] in
theorem modulo_none {u : Cover} {l : Option Late} (e : l = none) : u.modulo (l.map (·.q)) = u := by cases e; cases u <;> rfl
omit [Setting] in
theorem not_third {l : Option Late} (e : l = none) : l.any (·.third) = false := e ▸ rfl
@[den] theorem den_send {u v} : den ω u v → den ω (send name shape narrow u) (V.send shape narrow v) := fun h => by
  intro ω le s st a s' k last result m run go
  ran [send, modulo_none m.plain.1, not_third m.plain.1, Bool.or_false, Bool.false_eq_true, if_false, List.append_nil] at run; obtain ⟨c, rfl, rfl⟩ := run
  rw [V.send, if_neg c, ← m.unread.2.2.2]
  exact .send c (Sem.mono le h) fun x => (Plays.of (go _ (ω.le_and ..) _ _ (den_shown (.inl (next_lt ..).1)) ((m.emit _ ⟨by rw [hot_emit]; rfl, by simp⟩ (·.resolve_right (by simp)) fun _ => (·.resolve_right (by simp))).shows (by simp))))
@[den] theorem den_sendSealed {u v} : den ω u v → den ω (sendSealed name shape u) (V.sendSealed shape v) := fun h => by
  intro ω le s st a s' k last result m run go
  ran [sendSealed, send, modulo_none m.plain.1, not_third m.plain.1, Bool.or_false, Bool.false_eq_true, if_false, List.append_nil] at run; obtain ⟨c, rfl, rfl⟩ := run
  rw [V.sendSealed, if_neg c, ← m.unread.2.2.2]
  exact .send c (Sem.mono le h) fun x => (Plays.of (go _ (ω.le_and ..) _ _ den_sealed ((m.emit _ ⟨by rw [hot_emit]; rfl, by simp⟩ (·.resolve_right (by simp)) fun _ => (·.resolve_right (by simp))).shows (by simp))))
@[den] theorem den_commit {rows veil} : den ω (commit name n rows veil narrow) (V.commit n rows veil narrow) := by
  intro ω le s st a s' k last result m run go
  ran [commit] at run; obtain ⟨c, d, e, rfl, rfl⟩ := run
  rw [V.commit, if_pos ⟨c, d, e⟩, ← m.unread.2.2.2]
  generalize r : (if s.salted then 0 else _) = rule at go
  exact .commit (rule := rule) ⟨⟨c, d, e⟩, by rw [← r, ← m.parameters]⟩ fun x => (Plays.of (go _ (ω.le_and ..) _ _ ⟨⟨rfl, fun e => absurd ((next_lt s.script narrow).2.trans_eq e) (by decide)⟩,
    fun _ => ⟨.inr (.head _), fun _ => And.right⟩⟩ ((m.emit _ ⟨by rw [hot_emit]; rfl, by simp⟩ (·.resolve_right (by simp)) fun _ => (·.resolve_right (by simp))).and (by simp) (by simp))))
@[den] theorem den_querySealed {o M o' M'} : den ω o o' → den ω M M' → den ω (querySealed o M) (V.queryAs true o' M') := fun h g => by
  intro ω le s st a s' k last result m run go
  obtain ⟨x, r, rfl⟩ := ok_map.1 run
  exact ran_query (Sem.mono le h) (Sem.mono le g) m r fun y e n => go _ (ω.le_and ..) _ _ (e ▸ den_sealed) n
@[den] theorem den_reveal {u v} : den ω u v → den ω (Sealed.reveal u) (V.reveal v) := fun h => by
  intro ω le s st a s' k last result m run go
  ran [Sealed.reveal] at run; obtain ⟨c, rfl, rfl⟩ := run
  obtain ⟨p, ⟨q, r⟩, t⟩ := Sem.mono le h; rw [p] at c
  rw [V.reveal, if_neg c]
  exact .reveal ⟨(t c).1, r ▸ q⟩ (t c).2 fun y => r ▸ go _ (ω.le_and ..) _ _ (p ▸ den_shown (.inl q)) (Means.shows (by exact { m with }) fun e => m.early e _ (t c).1 nofun)
@[den] theorem den_note : den ω (note shape) (V.note shape) := by
  intro ω le s st a s' k last result m run go
  cases run; exact .note (go _ le_rfl _ _ rfl { m with })
@[den] theorem den_vouch {u v v' w w'} (h : den ω v v') (g : den ω w w') :
    den ω (vouch u v w) (V.vouch ⟨u, v'.map (·.map LeafV.toArrV), w'.map LeafV.toArrV⟩) := by
  intro ω le s st a s' k last result m run go
  have all z (t : ω.has z) {l : List Leaf} {l'} (d : den ω l l') : l.map (fun y => ArrV.mk y.shape (z.τ y.id)) = l'.map LeafV.toArrV := by
    induction d with | nil => rfl | cons d _ ih => rw [List.map_cons, ih, d.1, d.2.2 z t]; rfl
  have seen {l : List Leaf} {l'} (d : den ω l l') : ∀ y ∈ l, ω.seen (.leaf y.id) := by
    induction d with | nil => nofun | cons d _ ih => exact List.forall_mem_cons.2 ⟨d.2.1.2.1, ih⟩
  have plain : s.advice = Setting.parameters.advice := congrArg (·.advice) m.parameters
  simp only [vouch, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at run; split at run <;> cases run
  refine .vouch ⟨plain ▸ eq_false_of_ne_true ‹_›, fun z t => congrArg₂ _ ?_ (all z t (Sem.mono le g)), seen (den_append (List.rel_flatten (Sem.mono le h)) (Sem.mono le g))⟩ (go _ le_rfl _ _ rfl { m with })
  clear go; induction Sem.mono le h with | nil => rfl | cons d e ih => cases h; rw [List.map_cons, ih ‹_›, all z t d]; rfl
@[den] theorem den_checkOwn {u v} : den ω u v → den ω (checkOwn u) (V.checkOwn v) := fun h => by
  intro ω le s st a s' k last result m run go
  ran [checkOwn, check, m.plain.2.2.2.2, show s.owns = _ from congrArg (·.owns) m.parameters] at run; obtain ⟨pos, rfl⟩ := run
  have key (mine : Holder) := body_means (ω := ω.and ((List.range (Setting.parameters.owns + 1)).map (.leaf <| ownNumber ·)) fun τ _ _ _ => ∀ n, τ (ownNumber n) = mine n)
    ⟨m.level.1, fun v e => e.elim (m.level.2 v) (by simp)⟩ (h _ (le.trans (ω.le_and ..)) (fun x => { x with number := x.number % (Setting.parameters.owns + 1) }.leaf)
      (fun o => { shape := o.shape, entry := mine (o.number % (Setting.parameters.owns + 1)) }) (den_lam_same fun o =>
        ⟨rfl, ⟨.inl <| by simp only [Own.leaf, ownNumber, mask]; split <;> omega, .inr (List.mem_map_of_mem (List.mem_range.2 (Nat.mod_lt _ (Nat.succ_pos _)))), nofun⟩, fun _ e => e.2 _⟩))
  refine .own ⟨fun t => let ⟨p, q, r⟩ := (key 0 t).1; ⟨fun i e => ((p i e).resolve_right id).imp_right ?_, fun k e => (q k e).imp fun _ => (·.resolve_right (by simp)), r⟩, by omega⟩
    (fun t x e => ((key _ t).2 x ⟨e, fun _ => rfl⟩).2) (go _ le_rfl _ _ rfl { m with plain := ⟨m.plain.1, m.plain.2.1, m.plain.2.2.1, m.plain.2.2.2.1, rfl⟩ })
  simpa [Brought, Nat.lt_succ_iff] using fun n a b => ⟨n, a, b.symm⟩
/-- A page gives each hint its rule by this: @[den] theorem .. : den ω a b → den ω (hint "name" a) (V.ghost (f b)) := fun _ => den_hint. -/
theorem den_hint {α} {a : α} {f} : den ω (hint name a) (V.ghost f) :=
  fun _ _ _ _ _ _ _ _ _ means run go => by cases run; exact .hint (go _ le_rfl _ _ rfl means)
@[den] theorem den_masked : den ω Cover.masked .masked := trivial
@[den] theorem den_bare : den ω Cover.bare .bare := trivial
@[den] theorem den_solved : den ω Cover.solved .solved := trivial
@[den] theorem den_answers {o z o' z'} (h : den ω o o') (g : den ω z z') : den ω (Cover.answers o z) (.answers o'.id z') :=
  ⟨(congrArg (·.id) h.1.1).symm, g.2.1.2.1, g.2.2⟩
@[den] theorem den_copy {z z'} (g : den ω z z') : den ω (Cover.copy z) (.answers KL.copy z') := ⟨rfl, g.2.1.2.1, g.2.2⟩
@[den] theorem den_late {z z'} (g : den ω z z') : den ω (Cover.late z) (.late z') := ⟨trivial, g.2.1.2.1, g.2.2⟩
@[den] theorem den_foretell {key} : den ω (foretell key shape) (V.foretell key shape) := by
  intro ω le s st a s' k last result m run go
  ran [foretell] at run; obtain ⟨c, rfl⟩ := run
  exact .foretell (Option.isSome_eq_false_iff.trans Option.isNone_iff_eq_none |>.1 c) (Plays.of (go _ le_rfl _ _ rfl { m with }) (by
    simp only [Transcript.script, Assoc.get?_insert]; congr; funext; rw [Function.update_apply]))
@[den] theorem den_hide : den ω (hide n shape) (V.hide n shape) := by
  intro ω le s st a s' k last result m run go
  ran [hide] at run; obtain ⟨c, d, e, f, g, rfl, rfl⟩ := run
  refine .pick (by simpa [c] using m.unread.1) ⟨d, e, f⟩ (mt (m.index.2 _) g) fun y => go _ (ω.le_and ..) _ _ (by rintro _ ⟨⟩; exact ⟨.inr (.head _), fun _ => And.right⟩) (Means.and ?_ (by simp) (by simp))
  exact m.same ▸ m.emit _ ⟨m.unread.1.trans (by rw [hot_emit]), nofun⟩ (·.resolve_right (by simp)) (by rintro _ (h | ⟨_, ⟨⟩⟩) <;> simp [*])
instance : Defaults Picked := ⟨fun _ => nofun⟩
@[den] theorem den_given {u} : den ω (given name shape u) (V.given shape u) := by
  intro ω le s st a s' k last result m run go
  ran [given, parameters, listData, listNew] at run; obtain ⟨lists, plain, run⟩ := run
  revert run go; rcases e : s.data.find? (·.2 == (shape, u)) with _ | q <;> intro go run <;> ran [e] at run <;> obtain ⟨rfl, rfl⟩ := run; swap
  · have p := Array.mem_of_find?_eq_some e; have r := beq_iff_eq.1 (Array.find?_some (p := fun q : ℕ × _ => q.2 == (shape, u)) e :)
    exact .listed ⟨r ▸ p, m.data _ p⟩ fun y => go _ (ω.le_and ..) _ _ (den_shown (m.data _ p).itself) (m.shows fun e => by simp [e.2.2.2] at p)
  · have small : Real (listedNumber s.delegates s.data.size) := .inr (by unfold listedNumber; omega)
    refine .list (shape := shape) (m.parameters ▸ lists) ?_
    rw [← m.parameters, plain]
    exact (.listed ⟨Array.mem_push_self, small⟩ fun y => (Plays.of (go _ (ω.le_and ..) _ _ (den_shown small.itself) (Means.shows
      (by exact { m with
        early := by simp, data q e := (Array.mem_push.1 e).elim (m.data q) (· ▸ small)
        laid q e := (m.laid q e).imp fun _ => .imp_left (Array.mem_push_of_mem _) }) (by simp)))))
@[den] theorem den_layout {u} : den ω (givenLayout shape u) (V.given shape (.first u)) := by
  intro ω le s st a s' k last result m run go
  ran [givenLayout, parameters, listNew, discard, Functor.discard, map_const, Function.comp] at run; obtain ⟨lists, rfl, rfl⟩ := run
  have small n : Real (listedNumber s.delegates n) := .inr (by unfold listedNumber; omega)
  refine .list (shape := shape) (m.parameters ▸ lists) (.list (shape := shape) (x := .depth u) (m.parameters ▸ lists) ?_)
  simp only [← m.parameters, isLayout, if_true]
  exact .listed ⟨Array.mem_push_of_mem _ Array.mem_push_self, small _⟩ fun y => Plays.of (go _ (ω.le_and ..) _ _ (den_shown (small _).itself) (Means.shows (by
    exact { m with
      early := by simp, data q e := (Array.mem_push.1 e).elim (fun e => (Array.mem_push.1 e).elim (m.data q) (· ▸ small _)) (· ▸ small _)
      laid := by simpa [or_and_right, exists_or, or_imp, forall_and, -Prod.exists, -Prod.forall] using fun q e => .inl (.inl (m.laid q e)) }) (by simp)))
theorem tagged_by (u : Note) {s st a s' k last result} (m : Means ω s st) (run : newTag s = .ok a s') (go : ∀ ω', ω ≤ ω' → ∀ n st', a = ⟨some n⟩ ∧ u ∈ ω'.tags n →
    Means ω' s' st' → Acted last result s'.script ω' (k n st')) : Acted last result s.script ω (V.fresh k st) := by
  ran [newTag, fresh] at run; obtain ⟨c, rfl, rfl⟩ := run
  have le : ω ≤ { ω with tags := Function.update ω.tags s.count u } := ⟨le_rfl, fun _ => id, fun _ => id, fun n x e => by
    dsimp only; rwa [Function.update_of_ne]; rintro rfl; cases e.symm.trans (m.count.2.2 _ le_rfl)⟩
  refine .any [s.count] ?_
  rw [if_pos ⟨m.count.1, c⟩]
  exact (.tag _ (go _ le _ _ ⟨rfl, by simp⟩ { m.fresh le_rfl with
    count := ⟨le_rfl, m.count.2.1, fun n e => (Function.update_of_ne (Nat.ne_of_gt e) ..).trans (m.count.2.2 n (Nat.le_of_lt e))⟩
    known := m.known.imp fun _ => .imp_left (Sem.mono le), terms k := (m.terms k).imp fun _ => .imp_left (Sem.mono le)
    advised k a e := (m.advised k a e).imp_right (.imp fun _ => .imp (Sem.mono le) (Sem.mono le)) }))
theorem den_newTag (u) : den ω newTag (V.newTag u) := fun _ _ _ _ _ _ _ _ _ m run go =>
  tagged_by { p := u } m run fun _ l i _ e n => go _ l ⟨i, u⟩ _ (by rw [e.1]; exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨_, e.2, rfl⟩⟩) n
/-- What holds at all points may be assumed. -/
theorem den_know {P} (h : ∀ x, ω.has x → P) : den ω (pure () : Readable.P Unit) (V.know P) := fun _ l _ _ _ _ _ _ _ m run go => by
  cases run; exact .know (fun x u => h x (l.2.1 x u)) (go _ le_rfl _ _ rfl m)
def TagV.Same (s t : TagV) : Prop := s.number = t.number ∧ (s.number ≠ none → s.meant = t.meant)
@[den] theorem den_noTag : den ω (Tag.mk none) ⟨none, 0⟩ := ⟨rfl, nofun⟩
@[den] theorem den_tagNumber {s : Tag} {t} : den ω s t → den ω s.number t.number := fun h => Same.iff.2 h.1
open Classical in
@[den] theorem den_tagEq {s s' : Tag} {t t'} : den ω s t → den ω s' t' → den ω (s == s') (decide (t.Same t')) := fun h g => by
  obtain ⟨s⟩ := s; obtain ⟨s'⟩ := s'
  refine Bool.eq_iff_iff.2 (beq_iff_eq.trans (.trans ⟨fun e => ?_, fun e => congrArg _ (h.1.trans (e.1.trans g.1.symm))⟩ decide_eq_true_iff.symm))
  cases e; refine ⟨h.1.symm.trans g.1, fun e => ?_⟩
  obtain ⟨n, e⟩ := Option.ne_none_iff_exists'.1 (h.1 ▸ e); obtain ⟨_, a, b⟩ := h.2 n e; obtain ⟨_, c, d⟩ := g.2 n e
  cases a.symm.trans c; exact b.symm.trans d
instance : Inhabited SealedV := ⟨⟨[], 0⟩, 0⟩
instance : Defaults Sealed := ⟨fun _ => ⟨rfl, ⟨by decide, rfl⟩, fun h => absurd rfl h⟩⟩
@[den] theorem den_query {o M o' M'} : den ω o o' → den ω M M' → den ω (query o M) (V.query o' M') := fun h g => by
  intro ω le s st a s' k last result m run go
  exact ran_query (Sem.mono le h) (Sem.mono le g) m run fun y e n => go _ (ω.le_and ..) _ _ (e ▸ den_shown (.inl (next_lt ..).1)) n
@[den] theorem den_toss : den ω (toss n) V.toss := by
  intro ω le s st a s' k last result m run go
  ran [toss] at run; obtain ⟨c, rfl⟩ := run; exact .draw c (go _ le_rfl _ _ rfl m.draw)
@[den] theorem den_newWork : den ω (newWork n) (V.newWork n) := by
  intro ω le s st a s' k last result m run go
  ran [newWork, toss] at run; obtain ⟨c, rfl⟩ := run; exact .draw c (go _ le_rfl _ _ rfl m.draw)
@[den] theorem den_work {past} : den ω (work n past) (V.work n past) := den_read fun _ _ s st m => ⟨_, den_ite (den_pure rfl) den_newWork, fun k => by
  rw [V.work, m.unread.2.2.1, m.unread.2.2.2]; split <;> rfl⟩
@[den] theorem den_newRun {use risk} : den ω (newRun n use risk) (V.strings n risk) := by
  intro ω le s st a s' k last result m run go
  ran [newRun] at run; obtain ⟨c, d, e, f, rfl, rfl⟩ := run
  have hot : s.script.hot := by simpa [e] using m.unread.1
  have some := m.unread.2.1 hot
  obtain ⟨t1, t2, t3, t4⟩ := m.toss
  have new : (s.script.run n use risk).last = { s.script.last with runs := s.script.last.runs.push (n, use), risks := s.script.last.risks.push risk } := by
    have := Array.size_pos_iff.2 some
    simp only [Script.last, Script.run, Array.size_modify, get_modify]; exact if_pos ⟨trivial, by show s.tosses.size - 1 < s.tosses.size; omega⟩
  have up : risk * 2 ^ 200 ≤ inUnits risk := Nat.le_ceil _
  have here : (s.script.last.risks.toList.sum + risk) * 2 ^ 200 ≤ (s.riskHere + inUnits risk : ℕ) := by rw [add_mul, Nat.cast_add]; gcongr
  rw [V.strings, if_pos ⟨c, by omega⟩]
  refine .strings (use := use) hot some c (by simpa [new, ← t3] using d) ?_ fun x => Plays.of (go _ (ω.le_and ..) _ _
    ⟨rfl, .inr ⟨fun e => absurd ((congrArg Prod.snd e).symm.trans_le t2) (by simp [noCoin]; omega), .inr (.head _), fun _ => And.right⟩⟩ (Means.and ?_ (by simp) fun e => by simp [Script.hot, Transcript.script, show s.steps = #[] from e.2.1] at hot))
    (by rw [Script.run, ← t1]; rfl)
  · rw [new, ← t1, le_div_iff₀ (by positivity), ← mul_le_mul_iff_left₀ (show (0 : ℚ≥0) < 2 ^ 72 by positivity), mul_assoc, ← pow_add, ← pow_add, add_comm s.bits, add_mul]
    refine (add_le_add (by simpa using here) (by norm_num : (1 / 2 ^ 160 * 2 ^ (128 + 72) : ℚ≥0) ≤ (2 ^ 40 : ℕ))).trans ?_
    exact_mod_cast f
  · refine { m with unread := ⟨m.unread.1, fun _ => by simpa [← Array.size_pos_iff] using some, m.unread.2.2⟩, toss := ?_ }
    intro t; rw [show t = _ from new]; clear t
    exact ⟨t1, by simp; omega, by simp [← t3], by simpa using here⟩
@[den] theorem den_strings {use risk} : den ω (strings n use risk) (V.strings n risk) := den_read fun _ _ s st m => ⟨_, by rw [m.plain.1]; exact den_newRun, fun _ => rfl⟩
@[den] theorem den_rawStrings {risk} : den ω (rawStrings n risk) (V.strings n risk) := den_freshly fun _ _ _ => den_strings
@[den] theorem den_coins {apart risk} : den ω (coins n apart risk) (V.coins n risk) := by
  have rest {ω} : den ω (if apart then (do strings n (.coins (← fresh)) risk) else do
      let line ← (← get).sharedLine.getDM fresh; modify fun s => { s with sharedLine := line }; strings n (.coins line) risk : P Coin) (V.strings n risk) := by
    split; · exact den_freshly fun _ _ _ => den_strings
    have line {ω} (l : ℕ) : den ω (do modify fun s => { s with sharedLine := l }; strings n (.coins l) risk : P Coin) (V.strings n risk) :=
      fun _ le s _ _ _ _ _ _ m run => den_strings _ le { s with sharedLine := l } _ _ _ _ _ _ { m with } (by ran [id] at run; exact run)
    exact den_read fun _ _ s _ _ => ⟨_, by cases s.sharedLine; exacts [den_freshly fun _ _ => line, line _], fun _ => rfl⟩
  have tail {ω} := den_read (ω := ω) (f := fun s => work s.work false >>= fun _ => _) fun _ _ s _ m =>
    ⟨_, by rw [show s.work = _ from congrArg (·.work) m.parameters]; exact den_bind den_work fun _ _ _ _ _ => rest, fun _ => rfl⟩
  intro ω le s st a s' k last result m run go
  simp only [coins] at run
  replace run : (ite _ _ _ : P Coin) s = _ := run
  split at run; swap; · exact .any [] (tail _ le _ _ _ _ _ _ _ m run go)
  obtain ⟨_, _, r, run⟩ := ok_bind.1 run
  obtain ⟨_, r, -⟩ := ok_map.1 (show (_ <$> choice _) s = _ from r)
  obtain ⟨_, rfl⟩ := choice_ok r
  have := den_bind (ω := ω) (den_newWork (n := s.work)) (fun _ _ _ _ _ => tail) _ le_rfl _ st _ _ k _ _ (by exact { m with }) run go
  rw [show s.work = _ from congrArg (·.work) m.parameters] at this
  exact .any [0] (by simp [bind, V.newWork, V.work] at this ⊢; exact this)
def V.point (n : ℕ) (apart : Bool) (risk := degreeRisk 1) : V (List CoinV) := if apart then
    V.work Setting.parameters.work false >>= fun _ => (List.range n).mapM fun _ => V.strings 1 risk
  else (List.range n).mapM fun _ => V.coins 1 risk
@[den] theorem den_point {apart risk} : den ω (point n apart risk) (V.point n apart risk) := by
  unfold point V.point; cases apart
  · exact den_mapM (fun _ _ _ _ _ => den_coins) (den_refl _ (List.range n))
  · exact den_read fun _ _ s _ m => ⟨_, by
      rw [show s.work = _ from congrArg (·.work) m.parameters]
      exact den_bind den_work fun _ _ _ _ _ => den_freshly fun _ _ _ => den_mapM (fun _ _ _ _ _ => den_strings) (den_refl _ (List.range n)), fun _ => rfl⟩
@[den] theorem den_made {k k' how} : den ω k k' → den ω (made name k how) (V.made k' how) := fun h => by
  intro ω le s st a s' k₀ last result m run go
  exact ran_made (Sem.mono le h) m run fun _ l _ d _ n => go _ l _ _ d n
@[den] theorem den_positions {k k' t cell} : den ω k k' → den ω (drawPositions k n t cell) (V.made k' (placing n t cell)) := fun h => by
  intro ω le s st a s' k₀ last result m run go
  obtain ⟨x, _, run, ⟨⟩⟩ := ok_bind.1 run
  exact ran_made (Sem.mono le h) m run fun _ l _ d e n => go _ l _ _ ⟨d, e⟩ n
@[den] theorem den_positionsLeaf {u : Positions} {v} : den ω u v → den ω u.toLeaf v := And.left
instance : Sem CopyRows (Option Values) := ⟨fun ω _ b => b.isSome ∧ den ω (Picked.mk 13) b, fun h g => ⟨g.1, Sem.mono h g.2⟩⟩
def V.copyPoints (shape : List ℕ) (risk : ℚ≥0) : V (Option Values × LeafV) := V.hide 13 shape >>= fun rows => V.newWork Setting.parameters.work >>= fun _ =>
  V.fresh >>= fun _ => V.strings 2 risk >>= fun k => V.made k .points >>= fun x => pure (rows, x)
@[den] theorem den_copyPoints {risk} : den ω (copyPoints shape risk) (V.copyPoints shape risk) := by
  intro ω _ s st a s' k last result means run go
  have rest {ω} : den ω (parameters >>= fun p => newWork p.work >>= fun _ => fresh >>= fun n => newRun 2 (.coins n) risk >>= (made "points of the copy" · .points))
      (V.newWork Setting.parameters.work >>= fun _ => V.fresh >>= fun _ => V.strings 2 risk >>= (V.made · .points)) :=
    MonadSem.bind den_parameters (g := fun p => V.newWork p.work >>= _) fun _ _ _ _ e => MonadSem.bind (by cases e; exact den_newWork) fun _ _ _ _ _ =>
      MonadSem.bind den_fresh fun _ _ _ _ _ => MonadSem.bind den_newRun fun _ _ _ _ => den_made
  have fact : s'.steps.toList = s.steps.toList ++ [.ghost 13 (.such 0 (tops shape) []), .draw] ∧ (a.2.id, 0, .points) ∈ s'.script.last.made ∧ s'.delegated = none := by
    have := means.handed
    ran [copyPoints, hide, newWork, toss, parameters, fresh, newRun, made, discard, Functor.discard, map_const, Function.comp] at run
    casesm* _ ∧ _; subst a s'
    simp_all [Script.last, Transcript.script, Array.getElem_modify]
  simp only [copyPoints, discard, Functor.discard, map_const, Function.comp, ok_bind, ok_get, ok_require, ok_pure, ok_map] at run
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨-, -, rfl⟩, _, t, ⟨x, h, -⟩, _, _, b, _, _, c, _, _, d, _, _, e, y, _, f, rfl, rfl⟩ := run
  obtain rfl : ⟨13⟩ = x := by ran [hide] at h; exact h.2.2.2.2.2.1
  have more {ω' st'} (z) (le : ω ≤ ω') (p : den ω' (Picked.mk 13) (some z)) (m : Means ω' t st') := rest _ le_rfl t st' y _ (fun v => k (some z, v)) last result m
    (by simp only [ok_bind]; exact ⟨_, _, b, _, _, c, _, _, d, _, _, e, f⟩) fun ω₂ l v _ u m => .tie fact (go _ (le.trans (l.trans (ω₂.le_and ..))) (some z, v) _
      ⟨⟨rfl, Sem.mono (l.trans (ω₂.le_and ..)) p⟩, Sem.mono (ω₂.le_and ..) u, .inr (.head _)⟩ (m.and (by simp) fun e => by simp [e] at fact))
  ran [hide] at h; obtain ⟨c, d, e, f, g, rfl⟩ := h
  refine .pick (by simpa [c] using means.unread.1) ⟨d, e, f⟩ (mt (means.index.2 _) g) fun z => more z (ω.le_and ..) (by rintro _ ⟨⟩; exact ⟨.inr (.head _), fun _ => And.right⟩) (Means.and ?_ (by simp) (by simp))
  exact means.same ▸ means.emit _ ⟨means.unread.1.trans (by rw [hot_emit]), nofun⟩ (·.resolve_right (by simp)) (by rintro _ (h | ⟨_, ⟨⟩⟩) <;> simp [*])
@[den] theorem den_tiedLeaf {u : TiedLeaf} {v} : den ω u v → den ω u.toLeaf v := And.left
@[den] theorem den_inClass : den ω inClass (pure classed) := acts fun _ _ _ _ _ _ m run => by cases run; exact ⟨rfl, _, _, m.plain.2.2.1, m, fun _ => .inl rfl⟩
def V.classOnly {β} (v : V β) : V β := if classed then v else V.fail
theorem V.classOnly_eq [Unclassed] {β} (v : V β) : V.classOnly v = V.fail := if_neg (by simp [Unclassed.out])
@[den] theorem den_classOnly {α β} [Sem α β] {m : P α} {v : V β} (h : den ω m v) : den ω (classOnly m) (V.classOnly v) :=
  den_bind (M := P) (g := fun b => if b then v else V.fail) den_inClass fun _ le _ _ e => by cases e; exact den_ite (Sem.mono le h) den_throw
@[den] theorem den_define : den ω a b → den ω (define name a) (V.define b) := fun h => by
  intro ω le s st _ s' k last result m run go
  have q := body_means m.level (Sem.mono le h); obtain ⟨on, r⟩ := body_unmasked m.level (Sem.mono le h)
  ran [define, m.plain.2.2.2.1] at run; obtain ⟨rfl, rfl⟩ := run
  by_cases p : s.old (0, a.body.1, unmasked classed a.body.2) = none ∧ 0 = 0 ∧ advisedIn (unmasked classed a.body.2) ≠ [] ∧ 0 ∉ a.shape ∧ s.advised.size < 2 ^ 32
  · have e : unmasked s.classed a.body.2 = unmasked classed a.body.2 := by rw [m.plain.2.2.2.2]
    simp only [remember, W.run_bind, W.run_get, e, p.1, true_and, if_pos p.2.2] at go; rw [h.1] at go
    have n := m.advise ⟨on p.2.2.1, p.2.2.2.2⟩ (d := a) (by rintro _ ⟨⟩; exact ⟨p.2.2.2.1, _, Sem.mono le h, rfl⟩)
    exact .advise ⟨on p.2.2.1, m.plain.2.1 ▸ p.2.2.2.2⟩ (go _ (ω.le_advise _) _ _ (n.2 _) n.1)
  obtain ⟨id, e, u⟩ | u := remembered (field := 0) (name := name) (step := fun id vs ts => .define id vs (ts.map overPrime)) m.plain.2.2.2.2 p <;> rw [u] at go
  · have := m.defined _ _ _ e
    exact go _ le_rfl _ _ ⟨h.1, ⟨this.1, this.2.1, nofun⟩, fun x t => (this.2.2 x t).trans (r x t)⟩ m
  · have n := m.define (id := s.script.computed) (name := (s.script.computed, name)) (q · |>.1) fun u x t => ((q u).2 x t).1
    refine .define (q · |>.1) (fun u x t => ((q u).2 x t).1) (Plays.of (go _ (ω.le_and ..) _ _ (h.1 ▸ den_shown (computed_itself _)) { n with defined vs ts id e := ?_, binary vs ts id e := ?_, late q vs ts id l e := ?_ }))
    all_goals rw [Std.HashMap.getElem?_insert] at e; split at e
    · cases e; cases beq_iff_eq.1 ‹_›; exact ⟨computed_itself s.script, .inr (.head _), fun x t => t.2.trans (r x t.1).symm⟩
    exacts [n.defined _ _ _ e, by simp at *, n.binary _ _ _ e, by simp at *; omega, n.late _ _ _ _ l e]
@[den] theorem den_feed {x s : Leaf} {y} : den ω x y → den ω (feed x s) (pure y) := fun h => by
  intro ω le t st a s' k last result m run go
  ran [feed] at run; obtain ⟨rfl, rfl⟩ := run
  have := go _ le_rfl _ _ (Sem.mono le h) { m with }
  split at this; · exact this
  exact .feed ⟨(Sem.mono le h).2.1.2.1, Option.not_isSome_iff_eq_none.1 ‹_›⟩ this
@[den] theorem den_check : den ω a b → den ω (check a) (V.check b) := fun h => by
  intro ω le s st _ s' k last result m run go
  have q := body_means m.level (Sem.mono le h)
  cases run; rw [← m.plain.2.2.2.2] at q; exact .check (q · |>.1) (fun u x t => ((q u).2 x t).2) (go _ le_rfl _ _ rfl { m with })
@[den] theorem den_addKnown : den ω e c → den ω (addKnown e) (V.addKnown c) := fun h => acts fun _ le _ _ _ _ m run => by
  cases run; obtain ⟨l, d, e⟩ := m.known
  exact ⟨rfl, _, _, by exact rfl, by exact { m with known := ⟨l ++ [c], List.concat_eq_append ▸ den_push (y := ⟨l⟩) d (Sem.mono le h), by simp [e]⟩ }, fun _ => .inl rfl⟩
@[den] theorem den_newPending : den ω (newPending shape) (V.newPending shape) := den_read fun _ _ _ _ _ => ⟨_, den_bind (y := pure ()) (acts fun _ _ _ _ _ _ m run => by
    obtain ⟨-, rfl, rfl⟩ := ok_require.1 run; exact ⟨rfl, _, _, rfl, m, fun _ => .inl rfl⟩) fun _ _ _ _ _ => den_bind den_fresh fun _ _ _ n e => show den _ _ (fun k s =>
      k ⟨2 * n, shape, id, 0⟩ { s with pending := 2 * n :: s.pending } : V SecretV) from acts fun _ _ _ _ _ _ m run => by
  cases e; cases run
  exact ⟨rfl, _, _, by exact ⟨rfl, rfl, den_id, rfl⟩, by exact { m with count := ⟨m.count.1, congrArg _ m.count.2.1, m.count.2.2⟩ }, fun _ => .inl rfl⟩, fun _ => rfl⟩
@[den] theorem den_fix : den ω x y → den ω (fix x) (V.fix y) := fun h => acts fun _ _ _ _ _ _ m run => by
  ran [fix, h.1, m.count.2.1] at run; obtain ⟨c, rfl⟩ := run
  exact ⟨rfl, _, _, by exact rfl, by exact { m with count := ⟨m.count.1, rfl, m.count.2.2⟩ }, fun _ => .inl (if_pos c)⟩
@[den] theorem den_fixed : den ω x y → den ω (fixed x) (V.fixed y) := fun h => acts fun _ _ _ _ _ _ m run => by
  ran [fixed, h.1, m.count.2.1] at run; obtain ⟨c, d, rfl⟩ := run
  exact ⟨rfl, _, _, by exact rfl, by exact { m with count := ⟨max_le m.count.1 (by omega), m.count.2⟩ }, fun _ => .inl (if_neg c)⟩
@[den] theorem den_claim {w v u} : den ω x y → den ω w v → den ω (claim x w n u) (V.claim y v n u) := fun h g => by
  rw [claim, seqRight_eq_bind]
  refine den_bind (den_fixed h) fun _ l _ _ _ => acts fun _ le _ _ _ _ m run => ?_
  cases run
  refine ⟨rfl, _, _, rfl, ?_, fun _ => .inl rfl⟩
  refine { m with terms j := ?_, reached j := ?_ }; swap
  · obtain ⟨p, d, e⟩ := m.terms j
    simp only [Assoc.getD, Assoc.get?_alter, h.1] at d ⊢; split
    · subst j; exact ⟨p ++ [fun z => v (y.entry z)], by simpa [Function.comp_def] using den_append d (.cons (Sem.mono (l.trans le) (den_comp g h.2.2.1)) .nil), by simp [e]⟩
    · exact ⟨p, d, by simp [e, Finsupp.single_eq_of_ne ‹_›]⟩
  · dsimp only; split; swap; · exact m.reached j
    rw [Assoc.getD, Assoc.get?_insert, Function.update_apply, h.1, m.reached]; split; exacts [rfl, m.reached j]
@[den] theorem den_weightsOn : den ω x y → den ω (weightsOn x shape n) (V.weightsOn y shape n) := fun h => acts fun _ le _ _ _ _ m run => by
  cases run; obtain ⟨p, d, e⟩ := m.terms (y.key, n); rw [h.1]
  refine ⟨rfl, _, _, by exact ⟨rfl, fun _ l _ _ g => by dsimp only; exact e _ ▸ den_total (den_map (fun _ l' _ _ f => den_app f fun _ l'' _ _ => den_sameAll (Sem.mono (l'.trans l'') g)) (Sem.mono l d))⟩,
    ?_, fun _ => .inl rfl⟩
  refine { m with terms j := ?_ }
  simp only [Assoc.getD, Assoc.get?_erase]; split
  · subst j; exact ⟨[], .nil, by simp⟩
  · rw [Finsupp.erase_ne ‹_›]; exact m.terms j
@[den] theorem den_hasTerms : den ω x y → den ω (hasTerms x n) (V.hasTerms y n) := fun h => acts fun _ _ s _ _ _ m run => by
  cases run; refine ⟨rfl, _, _, rfl, m, fun _ => .inr ⟨_, if s.terms.contains (x.key, n) then [0] else [], rfl, ?_⟩⟩
  cases e : s.terms.contains (x.key, n); swap; · simp
  simp [← h.1, m.none (by simpa [Assoc.contains] using e)]
@[den] theorem den_reach : den ω x y → den ω (reach x) (V.reach y) := fun h => acts fun _ _ _ _ _ _ m run => by cases run; exact ⟨rfl, _, _, h.1 ▸ m.reached _, m, fun _ => .inl rfl⟩
@[den] theorem den_noTermsLeft : den ω noTermsLeft V.noTermsLeft := acts fun _ _ _ _ _ _ m run => by
  ran [noTermsLeft] at run; obtain ⟨c, rfl⟩ := run
  exact ⟨rfl, _, _, rfl, m, fun _ => .inl (if_pos (Finsupp.ext fun j => m.none ((Assoc.isEmpty_iff _).1 c j)))⟩
@[den] theorem den_absorb : den ω absorb V.absorb := by
  refine den_read fun _ _ s st m => let ⟨l, d, e⟩ := m.known; ⟨_, den_bind (M := P) (g := fun y k st => k y { st with known := y [] })
    (den_define (den_arr (den_onNone (den_total d)))) fun _ _ _ y g => acts fun _ le _ _ _ _ m run => ?_, fun k => ?_⟩
  · cases run; exact ⟨rfl, _, _, by exact Sem.mono le g, by exact { m with known := ⟨[y []], .cons (den_app (den_leaf (Sem.mono le g)) .nil) .nil, by simp⟩ }, fun _ => .inl rfl⟩
  · rw [e]; refine congrArg₂ k ?_ rfl; exact congrArg (LeafV.mk ⟨[], ·⟩ none) (funext fun l => by cases l <;> simp [clip, tops, onNone])
theorem den_inverse (h : den ω e c) : den ω (return (← define "inverse" (arr ; (← define "coins" (arr ; e)).power ↑n [])) [] : P Ex) (pure (c ^ n)) :=
  den_bind (M := P) (den_define (den_arr (den_onNone h))) fun _ _ _ _ u => den_bind (M := P)
    (den_define (den_arr (den_onNone (den_power u den_num .nil)))) fun _ _ _ _ v => den_pure (den_app (den_leaf v) .nil)
@[den] theorem den_divideBy : den ω e c → den ω (divideBy e) (V.divideBy c) := fun h => den_read fun _ le s _ m =>
  ⟨V.divideBy c, by rw [m.plain.1]; exact den_inverse (Sem.mono le h), fun _ => rfl⟩
@[den] theorem den_newAdvised {d y} : den ω d (pure y) → den ω (newAdvised shape d) (pure { shape, entry := y.entry }) := fun h => by
  intro ω le s st a s' k last result m run go
  ran [newAdvised, adviseOr, parameters] at run; rw [m.parameters] at run
  by_cases c : Setting.parameters.lazy ∧ s.advised.size < 2 ^ 32
  · rw [if_pos c, ← m.parameters] at run; obtain ⟨rfl, rfl⟩ := run
    have n := m.advise c (d := none) (v := y.entry) nofun
    exact .advise (m.plain.2.1 ▸ c) (go _ (ω.le_advise _) _ _ (n.2 _) n.1)
  · rw [if_neg c, ← m.parameters] at run; obtain ⟨rfl, rfl⟩ := run
    exact h _ le _ _ _ _ (fun y => k { shape, entry := y.entry }) _ _ m rfl fun _ l _ _ u => go _ l _ _ ⟨rfl, ⟨u.2.1.1, u.2.1.2.1, nofun⟩, u.2.2⟩
@[den] theorem den_advisedOperands : den ω advisedOperands V.choice := acts fun _ _ s _ a t m run => by
  obtain ⟨_, rfl⟩ : ∃ choices, { s with choices } = t := by
    ran [advisedOperands, hasAdvice] at run; split at run; · exact choice_ok run
    cases run; exact ⟨_, rfl⟩
  exact ⟨rfl, _, _, by exact den_refl .., by exact { m with }, fun _ => .inr ⟨_, _, rfl, rfl⟩⟩
twin digits Arr.size Arr.padded Coin.shaped productOf Secret.view Secret.part coinArray coinsByCard constants eqArray eqCoins newSecret runs
end Readable.Direct
