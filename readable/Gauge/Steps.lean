-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for the steps of the transcript. -/
import Gauge.Assoc
import Gauge.Computed
import Protocol.Hiding.Words
namespace Readable.Gauge
open KL
section
variable {α β : Type} {s t : Transcript} {a : α} {b : β}
theorem ok_bind {x : P α} {f : α → P β} : (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  show EStateM.bind x f s = _ ↔ _; unfold EStateM.bind; cases x s <;> simp [and_assoc]
theorem ok_pure {a' : α} : (pure a' : P α) s = .ok a t ↔ a' = a ∧ s = t := EStateM.Result.ok.injEq .. ▸ Iff.rfl
theorem ok_map {x : P α} {f : α → β} : (f <$> x) s = .ok b t ↔ ∃ a, x s = .ok a t ∧ f a = b := by
  rw [map_eq_pure_bind, ok_bind]; simp [ok_pure]
theorem ok_seqRight {x : P α} {y : P β} : (x *> y) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ y u = .ok b t := by rw [seqRight_eq_bind, ok_bind]
theorem ok_get {u} : (get : P _) s = .ok u t ↔ s = u ∧ s = t := EStateM.Result.ok.injEq .. ▸ Iff.rfl
theorem ok_modifyGet {f} : (modifyGet f : P α) s = .ok a t ↔ (f s).1 = a ∧ (f s).2 = t := EStateM.Result.ok.injEq .. ▸ Iff.rfl
theorem ok_modify {f u} : (modify f : P _) s = .ok u t ↔ () = u ∧ f s = t := EStateM.Result.ok.injEq .. ▸ Iff.rfl
theorem ok_throw {e} : (throw e : P α) s = .ok a t ↔ False := ⟨nofun, nofun⟩
theorem ok_require {c why u} : require c why s = .ok u t ↔ c = true ∧ () = u ∧ s = t := by cases c <;> simp [require, ok_throw, ok_pure]
theorem ok_lift {x : W α} : (monadLift x : P α) s = .ok a t ↔ (x s.toWritten).1 = a ∧ { s with toWritten := (x s.toWritten).2 } = t :=
  EStateM.Result.ok.injEq .. ▸ Iff.rfl
theorem W.run_bind {x : W α} {f : α → W β} {w} : (x >>= f) w = f (x w).1 (x w).2 := rfl
theorem W.run_map {x : W α} {f : α → β} {w} : (f <$> x) w = (f (x w).1, (x w).2) := rfl
theorem W.run_pure {w} : (pure a : W α) w = (a, w) := rfl
theorem W.run_get {w} : (get : W _) w = (w, w) := rfl
theorem W.run_modifyGet {f w} : (modifyGet f : W α) w = f w := rfl
theorem W.run_modify {f w} : (modify f : W _) w = ((), f w) := rfl
end
/-- Unfolds a run of these definitions into requires and equations. -/
macro "ranG" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" " at " h:ident : tactic => `(tactic| simp only [$ds,*, ok_bind, ok_pure, ok_map, ok_seqRight, ok_get,
  ok_modifyGet, ok_modify, ok_throw, ok_require, liftM, ok_lift, W.run_bind, W.run_map, W.run_pure, W.run_get, W.run_modifyGet, W.run_modify, newLeaf, Readable.computed, say,
  Readable.emit, spoken, covered, true_and, and_assoc, exists_and_left, exists_eq_left', exists_const,
  decide_eq_true_eq, Bool.not_eq_true', Bool.false_eq_true, false_and, exists_false, if_true, if_false] at $h:ident)
/-- It never stops at one of the tests. -/
def Calm {α} (m : P α) : Prop := ∀ s why t, m s = .error why t → why ∉ tests
theorem Calm.bind {α β} {x : P α} {f : α → P β} (h : Calm x) (g : ∀ a, Calm (f a)) : Calm (x >>= f) := fun s why t e => by
  simp only [Bind.bind, EStateM.bind] at e; split at e; exacts [g _ _ _ _ e, by cases e; exact h _ _ _ ‹_›]
theorem Calm.require {c why} (h : why ∉ tests) : Calm (require c why) := fun _ _ _ e => by cases c <;> cases e; exact h
theorem Calm.ok {α} {m : P α} (h : ∀ s, ∃ a t, m s = .ok a t) : Calm m := fun s _ _ e => let ⟨_, _, u⟩ := h s; nomatch u.symm.trans e
macro "calm" : tactic => `(tactic| repeat' first | exact .ok fun _ => ⟨_, _, rfl⟩ | exact .require (by decide) | refine .bind ?_ fun _ => ?_)
variable [Setting] {ω : World} {name : String} {shape : List ℕ} {n c : ℕ} {narrow : Bool} {a : Arr} {b : ArrV} {x : Secret} {y : SecretV}
theorem acts {α β} [Sem α β] {m : P α} {v : V β} (h : ∀ ω', ω ≤ ω' → ∀ s e b e' a s', Means ω' s e → v e = .ok b e' → m s = .ok a s' →
    ∃ ω'', ω' ≤ ω'' ∧ den ω'' a b ∧ Means ω'' s' e') (quiet : Calm m := by calm) : den ω m v := fun ω' le s e b e' means run => by
  split <;> rename_i u; exacts [h _ le _ _ _ _ _ _ means run u, quiet _ _ _ u]
/-- The text reads its state. -/
theorem den_read {α β} [Sem α β] {f : Transcript → P α} {g : State → V β} (h : ∀ ω', ω ≤ ω' → ∀ s e, Means ω' s e → den ω' (f s) (g e)) :
    den ω (get >>= f) (get >>= g) := fun ω' le s e b e' m => h _ le _ _ m _ le_rfl s e b e' m
theorem den_reads {α β} [Sem α β] {f : Transcript → P α} {v : V β} (h : ∀ ω', ω ≤ ω' → ∀ s e, Means ω' s e → den ω' (f s) v) : den ω (get >>= f) v :=
  den_read (g := fun _ => v) h
/-- A require that the gauge skips. -/
theorem den_skip {α β} [Sem α β] {t why} {f : Unit → P α} {v : V β} (h : den ω (f ()) v) (no : why ∉ tests := by decide) : den ω (require t why >>= f) v := by
  cases t; exacts [fun _ _ _ _ _ _ _ _ => no, h]
def V.require (t : Bool) : V Unit := if t then pure () else V.fail
/-- The number n, evaluated, if it is at most k. -/
def V.upTo (k n : ℕ) : V ℕ := if n ≤ k then match n with | 0 => pure 0 | j + 1 => pure (j + 1) else V.fail
omit [Setting] in
theorem upTo_ok {β k n e e'} {f : ℕ → V β} {b} (h : (V.upTo k n >>= f) e = .ok b e') : n ≤ k ∧ f n e = .ok b e' := by
  unfold V.upTo at h; split at h; exacts [⟨‹_›, by cases n <;> exact h⟩, nomatch h]
omit [Setting] in
theorem still {β k n} {f : ℕ → β} : Still (V.upTo k n >>= fun n => pure (f n)) := fun _ _ _ u => by
  obtain ⟨le, ⟨⟩⟩ := upTo_ok u; exact ⟨rfl, fun _ => by unfold V.upTo; rw [if_pos le]; cases n <;> rfl⟩
@[denG] theorem den_throw {α β} [Sem α β] : den ω (EStateM.throw name : P α) V.fail := fun _ _ _ _ _ _ _ => nofun
@[denG] theorem den_throw' {α β} [Sem α β] : den ω (throw name : P α) V.fail := den_throw
@[denG] theorem den_throwThe {α β} [Sem α β] : den ω (throwThe String name : P α) V.fail := den_throw
@[denG] theorem den_require {t : Bool} : den ω (require t name) (V.require t) := den_ite (den_pure rfl) den_throw
@[denG] theorem den_hint {α} {a : α} : den ω (hint name a) (pure ()) := den_pure rfl
@[denG] theorem den_parameters : den ω parameters (pure Setting.parameters) := den_reads fun _ _ _ _ m => den_pure m.parameters
@[denG] theorem den_cards : den ω cards (pure Setting.parameters.cards) := den_reads fun _ _ _ _ m => den_pure (congrArg (·.cards) m.parameters)
@[denG] theorem den_inClass : den ω inClass (pure (Setting.parameters.share != 0)) := den_reads fun _ _ _ _ m => den_pure (congrArg (·.share != 0) m.parameters)
@[denG] theorem den_classOnly {α β} [Sem α β] {m : P α} {v : V β} (h : den ω m v) : den ω (classOnly m) (if Setting.parameters.share != 0 then v else V.fail) :=
  den_bind (M := P) (g := fun b : Bool => if b then v else V.fail) den_inClass fun _ le _ _ e => by cases e; exact den_ite (Sem.mono le h) den_throw
theorem den_unadvised {α β} [Sem α β] {f : Bool → P α} {v : V β} (h : den ω (f false) v) : den ω (hasAdvice >>= f) v := fun ω le s e b e' m u => by
  rw [show (hasAdvice >>= f) s = f false s from congrArg (f · s) (Bool.and_eq_false_iff.2 (.inl m.plain.2.1))]; exact h ω le s e b e' m u
@[denG] theorem den_hasAdvice : den ω hasAdvice (pure false) := bind_pure hasAdvice ▸ den_unadvised (den_pure rfl)
@[denG] theorem den_advisedOperands : den ω advisedOperands (pure []) := den_unadvised (den_pure .nil)
@[denG] theorem den_lateFactors : den ω lateFactors (pure none) := den_reads fun _ _ _ _ m => den_pure (by rw [m.plain.1]; exact .none)
def V.choicesOf (name : String) : V (List (List ℕ)) := return (← get).choices.getD name []
def V.setChoices (name : String) (x : List (List ℕ)) : V Unit := modify fun s => { s with choices := s.choices.insert name x }
def V.choice (name : String) : V (List ℕ) := get >>= fun s => match s.choices[name]? with
  | some (x :: rest) => V.setChoices name rest >>= fun _ => pure x | _ => V.fail
@[denG] theorem den_choicesOf : den ω (choicesOf name) (V.choicesOf name) := den_read fun _ _ _ _ m => den_pure (m.same.1 ▸ den_refl ..)
@[denG] theorem den_choicesAhead : den ω (choicesAhead name) (List.flatten <$> V.choicesOf name) :=
  den_read (g := fun e => pure (e.choices.getD name []).flatten) fun _ _ _ _ m => den_pure (m.same.1 ▸ den_refl ..)
@[denG] theorem den_setChoices {l} : den ω (setChoices name l) (V.setChoices name l) := acts fun ω _ _ _ _ _ _ _ m u v => by
  cases u; cases v; exact ⟨ω, le_rfl, rfl, { m with same := by simp [m.same] }⟩
@[denG] theorem den_choice : den ω (choice name) (V.choice name) := den_read fun _ _ _ e m => by
  rw [m.same.1]; rcases e.choices[name]? with _ | _ | _; exacts [den_throw, den_throw, den_bind den_setChoices fun _ _ _ _ _ => den_pure (den_refl ..)]
def V.fresh : V ℕ := modifyGet fun s => (s.count, { s with count := s.count + 1 })
@[denG] theorem den_fresh : den ω fresh V.fresh := acts fun ω _ _ _ _ _ _ _ m u v => by
  cases u; ranG [fresh] at v; obtain ⟨-, rfl, rfl⟩ := v; exact ⟨ω, le_rfl, m.same.2.1, { m with same := by simp [m.same] }⟩
@[denG] theorem den_requireRising {all} : den ω (requireRising all) (pure ()) := fun ω _ s _ _ _ m u => by
  cases u; unfold requireRising; split_ifs; exacts [⟨ω, le_rfl, rfl, m⟩, ⟨ω, le_rfl, rfl, { m with }⟩, show _ ∉ tests by decide]
/-- Steps of which the gauge keeps nothing. -/
macro "unseen" d:ident : term => `(acts fun ω _ _ _ _ _ _ _ m u v => by
  cases u; ranG [$d:ident] at v; (try replace v := v.2); (try replace v := v.2); cases v
  exact ⟨ω, le_rfl, rfl, { m with }⟩)
@[denG] theorem den_foretell {key} : den ω (foretell key shape) (pure ()) := unseen foretell
@[denG] theorem den_fix : den ω (fix x) (pure ()) := unseen fix
@[denG] theorem den_fixed : den ω (fixed x) (pure ()) := unseen fixed
@[denG] theorem den_noTermsLeft : den ω noTermsLeft (pure ()) := unseen noTermsLeft
@[denG] theorem den_note : den ω (note shape) (pure ()) := Acts.writes (still (k := 0) (n := 0) (f := fun _ => ())) (unseen note)
def V.spoken {β} (b : β) : V β := modifyGet fun s => (b, { s with unread := none })
def V.send (shape : List ℕ) (cover : ℕ) : V LeafV := V.upTo 1 cover >>= fun _ => V.spoken ⟨shape, 1⟩
@[denG] theorem den_send {u} (h : den ω u c) : den ω (send name shape narrow u) (V.send shape c) := acts fun ω le _ _ _ _ _ _ m u v => by
  obtain ⟨k, ⟨⟩⟩ := upTo_ok u; ranG [send, m.plain.1, Option.any_none, Bool.or_false, show ∀ u : Cover, u.modulo (Option.map Late.q none) = u from (by cases · <;> rfl)] at v; obtain ⟨-, rfl, rfl⟩ := v
  exact ⟨ω, le_rfl, ⟨rfl, fun _ => has_next⟩, { m.say (.send _ _) next_small nofun with
    plain := ⟨rfl, m.plain.2⟩, same := by simp [m.same], read := ⟨m.read.1, m.read.2.1, forall_push m.read.2.2.1 fun o z e => (h (k.trans_lt (by decide)) o z e).mono le k, m.read.2.2.2⟩ }⟩
@[denG] theorem den_commit {rows veil} : den ω (commit name n rows veil narrow) (V.spoken ⟨n, rows⟩) := acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranG [commit] at v; obtain ⟨-, -, -, rfl, rfl⟩ := v
  exact ⟨ω, le_rfl, ⟨rfl, rfl⟩, { m.say (.commit ..) trivial nofun with same := by simp [m.same], read := ⟨m.read.1, m.read.2.1, forall_push m.read.2.2.1 nofun, m.read.2.2.2⟩ }⟩
twin_structureG Positions TiedLeaf Sealed
def V.query (o : WordV) (M : Positions.V) : V LeafV := modifyGet fun s => (⟨[M.toLeaf.shape.headD 0, o.rows], 1⟩, { s with opened := true })
@[denG] theorem den_query {o M o' M'} (h : den ω o o') (g : den ω M M') : den ω (query o M) (V.query o' M') := acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranG [query] at v; obtain ⟨-, -, -, -, -, -, rfl, rfl⟩ := v
  exact ⟨ω, le_rfl, ⟨by rw [h.2, g.1.1], fun _ => has_next (narrow := false)⟩, { m.say (.query ..) (next_small (narrow := false)) nofun with same := by simp [m.same] }⟩
@[denG] theorem den_reveal {u v} (h : den ω u v) : den ω (Sealed.reveal u) (pure v.leaf) := acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranG [Sealed.reveal] at v; obtain ⟨-, rfl, rfl⟩ := v; exact ⟨ω, le_rfl, Sem.mono le h.1, { m with }⟩
@[denG] theorem den_masked : den ω Cover.masked 0 := fun _ => nofun
@[denG] theorem den_bare : den ω Cover.bare 0 := fun _ => nofun
@[denG] theorem den_solved : den ω Cover.solved 0 := fun _ => nofun
@[denG] theorem den_answers {o z z'} (g : den ω z z') : den ω (Cover.answers o z) z'.grade := by rintro u _ _ ⟨⟩; exact g.2 u
@[denG] theorem den_copy {z z'} (g : den ω z z') : den ω (Cover.copy z) z'.grade := by rintro u _ _ ⟨⟩; exact g.2 u
@[denG] theorem den_hide : den ω (hide n shape) (pure ⟨n⟩) := acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranG [hide] at v; obtain ⟨-, -, -, small, -, rfl, rfl⟩ := v
  exact ⟨ω, le_rfl, rfl, { m.emit (.ghost ..) ⟨has_small (by omega) (by unfold wordsNumber; omega), by simp [Ghost.ids]⟩ nofun with }⟩
@[denG] theorem den_vouch {l r r' said} (h : den ω r r') : den ω (vouch l r said) (V.require (r'.flatten.all (·.grade = 0))) := den_reads fun _ l _ _ p => p.plain.2.1 ▸ acts fun ω le _ _ _ _ _ _ m u v => by
  replace le := l.trans le; cases v; unfold V.require at u; split at u <;> cases u
  refine ⟨ω, le_rfl, rfl, { m with read := ⟨m.read.1, m.read.2.1, m.read.2.2.1, m.read.2.2.2.1, List.forall_mem_cons.2 ⟨fun x p => ?_, m.read.2.2.2.2⟩⟩ }⟩
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem p; have f := List.rel_flatten (Sem.mono le h)
  have := (f.get lt (f.length_eq ▸ lt)).2; rw [show LeafV.grade _ = 0 from of_decide_eq_true (List.all_eq_true.1 ‹r'.flatten.all _ = true› _ (List.get_mem ..))] at this; exact this (by decide)
def V.toss (unread : Option ℕ) : V Unit := modify fun s => { s with unread, opened := false, sharedLine := none, runs := 0 }
@[denG] theorem den_toss : den ω (toss n) (V.toss none) := acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranG [toss] at v; obtain ⟨-, rfl⟩ := v
  exact ⟨ω, le_rfl, rfl, { m.emit .draw trivial nofun with same := by simp [m.same], read := ⟨m.read.1, m.read.2.1, m.read.2.2.1, forall_push m.read.2.2.2.1 (by simp), m.read.2.2.2.2⟩ }⟩
@[denG] theorem den_newWork : den ω (newWork n) (V.toss n) := den_bind (g := fun _ => modify fun s => { s with unread := n }) den_toss fun _ _ _ _ _ =>
  acts fun ω le _ _ _ _ _ _ m u v => by cases u; cases v; exact ⟨ω, le_rfl, rfl, { m with same := by simp [m.same] }⟩
def V.work (bits : ℕ) (past : Bool) : V Unit := get >>= fun s => if s.unread.any (bits ≤ ·) && (past || !s.opened) then pure () else V.toss bits
@[denG] theorem den_work {past} : den ω (work n past) (V.work n past) := den_read fun _ _ _ _ m => by
  rw [m.same.2.2.2.1, m.same.2.2.2.2.2.1]; exact den_ite (den_pure rfl) den_newWork
def V.strings (n : ℕ) : V CoinV := modifyGet fun s => (n, { s with runs := s.runs + 1 })
@[denG] theorem den_newRun {use risk} : den ω (newRun n use risk) (V.strings n) := acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranG [newRun] at v; obtain ⟨-, -, -, -, rfl, rfl⟩ := v
  exact ⟨ω, le_rfl, rfl, { m with same := by simp [m.same], read := ⟨m.read.1, m.read.2.1, m.read.2.2.1, by dsimp only; exact forall_modify m.read.2.2.2.1 (by exact fun _ => id), m.read.2.2.2.2⟩ }⟩
@[denG] theorem den_strings {use risk} : den ω (strings n use risk) (V.strings n) := den_reads fun _ _ _ _ m => by rw [m.plain.1]; exact den_newRun
@[denG] theorem den_made {k how} : den ω (made name k how) (pure ⟨how.shape.map (· + 1), 1⟩) := acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranG [made] at v; obtain ⟨-, -, -, -, rfl, rfl⟩ := v
  exact ⟨ω, le_rfl, ⟨rfl, fun _ => has_next (narrow := false)⟩, { m.named with
    read := ⟨m.read.1, m.read.2.1, m.read.2.2.1, by
      dsimp only; exact forall_modify m.read.2.2.2.1 (by exact fun _ h => forall_push h (has_next (narrow := false))), m.read.2.2.2.2⟩ }⟩
@[denG] theorem den_copyPoints {risk} : den ω (copyPoints shape risk)
    (V.toss Setting.parameters.work >>= fun _ => V.fresh >>= fun _ => V.strings 2 >>= fun _ => pure ({}, ⟨[2], 1⟩)) := den_reads fun ω _ _ _ _ => den_skip <| by
  show den ω _ ((pure (Picked.mk 13) >>= fun _ => pure ()) >>= fun _ => pure Setting.parameters >>= fun p => V.toss p.work >>= fun _ => V.fresh >>= fun _ =>
    V.strings 2 >>= fun _ => pure (LeafV.mk [2] 1) >>= fun x => pure (({}, ⟨x⟩) : CopyRows × TiedLeaf.V))
  twinG
theorem den_usual {α β} [Sem α β] {f : ℕ → P α} {v : V β} (h : den ω (f Setting.parameters.work) v) : den ω (get >>= fun s => f s.work) v :=
  den_reads fun _ l s _ m => by rw [show s.work = _ from congrArg (·.work) m.parameters]; exact Sem.mono l h
def V.draw (n : ℕ) (apart : Bool) : V CoinV := V.work Setting.parameters.work false >>= fun _ => if apart then V.fresh >>= fun _ => V.strings n else
  get >>= fun s => s.sharedLine.getDM V.fresh >>= fun line => modify (fun s => { s with sharedLine := line }) >>= fun _ => V.strings n
def V.coins (n : ℕ) (apart : Bool) : V CoinV := get >>= fun s => if (s.choices.getD "pause" []).head? = some [s.runs] then
  (V.choice "pause" >>= fun _ => pure ()) >>= fun _ => V.toss Setting.parameters.work >>= fun _ => V.draw n apart else V.draw n apart
@[denG] theorem den_coins {apart risk} : den ω (coins n apart risk) (V.coins n apart) := by
  have rest {ω} : den ω (get >>= fun s => work s.work false >>= fun _ => if apart then (do strings n (.coins (← fresh)) risk) else do
      let line ← (← get).sharedLine.getDM fresh; modify fun s => { s with sharedLine := line }; strings n (.coins line) risk : P Coin) (V.draw n apart) :=
    den_usual (f := (work · false >>= _)) <| den_bind den_work fun _ _ _ _ _ => den_ite (den_bind den_fresh fun _ _ _ _ _ => den_strings) <|
      den_read fun _ _ _ _ m => den_bind (den_getDM (Same.iff.2 m.same.2.2.2.2.1) den_fresh) fun _ _ _ _ e => den_bind (acts fun ω _ _ _ _ _ _ _ m u v => by
        cases e; cases u; cases v; exact ⟨ω, le_rfl, rfl, { m with same := by simp [m.same] }⟩) fun _ _ _ _ _ => den_strings
  refine den_read (f := fun s => if (s.choices.getD "pause" []).head? = some [s.runs] then discard (choice "pause") >>= fun _ => get >>= fun s => newWork s.work >>= fun _ => _ else _)
    fun _ _ _ _ m => ?_
  rw [m.same.1, m.same.2.2.1]
  exact den_ite (den_bind (den_discard den_choice) fun _ _ _ _ _ => den_usual (f := (newWork · >>= _)) (den_bind den_newWork fun _ _ _ _ _ => rest)) rest
def V.point (n : ℕ) (apart : Bool) : V (List CoinV) := if apart then
    V.work Setting.parameters.work false >>= fun _ => V.fresh >>= fun _ => (List.range n).mapM fun _ => V.strings 1
  else (List.range n).mapM fun _ => V.coins 1 false
@[denG] theorem den_point {apart risk} : den ω (point n apart risk) (V.point n apart) := by
  unfold point V.point; cases apart
  · exact den_mapM (fun _ _ _ _ _ => den_coins) (den_refl _ (List.range n))
  · exact den_usual (f := (work · false >>= _)) <| den_bind den_work fun _ _ _ _ _ => den_bind den_fresh fun _ _ _ _ _ =>
      den_mapM (fun _ _ _ _ _ => den_strings) (den_refl _ (List.range n))
theorem den_blank {is : List Ix} {l : List ℕ} (h : is.length = l.length) : den ω is (l.map fun _ => ()) := List.forall₂_of_length_eq_of_get (by simpa) fun _ _ _ => trivial
theorem body_within (h : den ω a b) (lt : b.grade < top) : ∀ t ∈ a.body.2, ω.Within false b.grade t := h.2 _ le_rfl _ _ (den_blank (by simp [h.1])) lt _
def V.define (a : ArrV) : V LeafV := V.upTo 999 a.grade >>= fun n => pure ⟨a.shape, n⟩
@[denG] theorem den_define (h : den ω a b) : den ω (define name a) (V.define b) := Acts.writes still <| acts fun ω le s _ _ _ _ _ m u v => by
  obtain ⟨k, ⟨⟩⟩ := upTo_ok u; ranG [define, m.plain.2.2.1] at v; obtain ⟨rfl, rfl⟩ := v
  exact (m.remember (field := 0) (body_within (Sem.mono le h) (Nat.lt_succ_of_le k)) (.inl ⟨rfl, rfl⟩)).imp fun _ => .imp_right (.imp_left fun q => ⟨h.1, fun _ => q⟩)
@[denG] theorem den_feed {x s : Leaf} {y} (h : den ω x y) : den ω (feed x s) (V.upTo 1 y.grade >>= fun _ => pure y) := Acts.writes still <| acts fun ω le s _ _ _ _ _ m u v => by
  obtain ⟨k, ⟨⟩⟩ := upTo_ok u; cases v
  refine ⟨ω, le_rfl, Sem.mono le h, { m with read := ⟨m.read.1, show ∀ q ∈ ite .., _ from ?_, m.read.2.2⟩ }⟩
  split; exacts [m.read.2.1, forall_push m.read.2.1 ((h.2 (k.trans_lt (by decide))).mono le k)]
@[denG] theorem den_bitsOf {x : Leaf} {y} (h : den ω x y) : den ω (bitsOf name x) (V.upTo 1 y.grade >>= fun n => pure ⟨64 :: y.shape, n⟩) := Acts.writes still <| acts fun ω le s _ _ _ _ _ m u v => by
  obtain ⟨k, ⟨⟩⟩ := upTo_ok u; cases v
  exact ⟨_, m.le_next, ⟨congrArg _ h.1, fun _ => has_computed⟩, m.ghost k (g := .bits ..) (List.forall_mem_singleton.2 ((h.2 (k.trans_lt (by decide))).mono le))⟩
theorem listed_has {i} (h : 2 ^ 44 ≤ i ∧ i % 16 = 8) : den ω (Leaf.mk i shape) ⟨shape, 0⟩ :=
  ⟨rfl, fun _ => (has_fixed (i := i) (by unfold Computed; omega)).mono le_rfl (by unfold fixedGrade Masks wordsNumber; split_ifs <;> omega)⟩
omit [Setting] in
theorem listed_form {d k} : 2 ^ 44 ≤ listedNumber d k ∧ listedNumber d k % 16 = 8 := by unfold listedNumber; omega
@[denG] theorem den_given {u} : den ω (given name shape u) (pure ⟨shape, 0⟩) := acts fun ω le s _ _ _ _ _ m w v => by
  cases w; ranG [given, parameters, listData] at v; obtain ⟨-, -, v⟩ := v
  revert v; rcases e : s.data.find? (·.2 == (shape, u)) with _ | q <;> intro v <;> ranG [e] at v <;> obtain ⟨rfl, rfl⟩ := v
  exacts [⟨ω, le_rfl, listed_has listed_form, { m.named with data := forall_push m.data listed_form }⟩, ⟨ω, le_rfl, listed_has (m.data q (Array.mem_of_find?_eq_some e)), m⟩]
@[denG] theorem den_givenLayout {u} : den ω (givenLayout shape u) (pure ⟨shape, 0⟩) := den_bind (M := P) (g := fun _ => pure _) den_parameters fun _ _ _ _ _ => den_skip <| acts fun ω le s _ _ _ _ _ m w v => by
  cases w; cases v; exact ⟨ω, le_rfl, listed_has listed_form, { m.named.named with data := forall_push (forall_push m.data listed_form) listed_form }⟩
def V.check (a : ArrV) : V Unit := V.upTo 1 a.grade >>= fun _ => pure ()
@[denG] theorem den_check (h : den ω a b) : den ω (check a) (V.check b) := Acts.writes still <| acts fun ω le s _ _ _ _ _ m u v => by
  obtain ⟨k, ⟨⟩⟩ := upTo_ok u; cases v
  refine ⟨ω, le_rfl, rfl, { m with read := ⟨forall_push m.read.1 fun i u => ?_, m.read.2⟩ }⟩
  exact (has_of_within (within_unmasked (body_within (Sem.mono le h) (k.trans_lt (by decide)))).1 (m.plain.2.2.2 ▸ ids_overPrime u)).mono le_rfl k
theorem den_checkOwn {u v} (h : ∀ ω', ω ≤ ω' → ∀ read : Own → Leaf, den ω' read (⟨·.shape, 0⟩) → den ω' (u read) v) : den ω (checkOwn u) (V.check v) := den_reads fun _ l _ _ _ => den_skip <|
  Writes.acts <| den_check (h _ l _ (den_lam_same fun o => ⟨rfl, fun _ => (has_fixed (by simp only [Own.leaf, ownNumber, mask, Computed]; split <;> omega)).mono le_rfl (by
    simp only [Own.leaf, ownNumber, mask, fixedGrade, Masks, wordsNumber]; split_ifs <;> omega)⟩))
@[denG] theorem den_newPending : den ω (newPending shape) (V.fresh >>= fun k => pure ⟨2 * k, shape, onZeros zeros, 0⟩) := den_reads fun _ _ _ _ _ => den_skip <| den_bind den_fresh fun _ _ _ _ e => acts fun ω _ _ _ _ _ _ _ m u v => by
  cases e; cases u; cases v; exact ⟨ω, le_rfl, ⟨rfl, rfl, Freezes.ok den_id, rfl⟩, { m with }⟩
def V.addKnown (c : ℕ) : V Unit := get >>= fun s => V.upTo 999 (max s.known c) >>= fun known => set { s with known }
@[denG] theorem den_addKnown {e} (h : den ω e c) : den ω (addKnown e) (V.addKnown c) := fun ω le s e m z _ _ u => by
  obtain ⟨-, ⟨⟩⟩ := upTo_ok (n := max z.known c) u
  exact ⟨ω, c, le_rfl, rfl, rfl, { m with known := forall_push (fun a p => Graded.mono (m.known a p) le_rfl (le_max_left ..)) (Graded.mono h le (le_max_right ..)) }⟩
theorem Means.lookup {s e} (m : Means ω s e) (k) : s.terms.contains k = e.terms.contains k ∧
    ∀ w ∈ s.terms.getD k #[], ∀ ω', ω ≤ ω' → ∀ x, den ω' x (fun _ => 0) → den ω' (w x) (e.terms.getD k 0) := by
  have := m.terms; simp only [Assoc.contains, Assoc.getD, getElem?]
  generalize s.terms.toList = l, e.terms.toList = r at this
  induction this with
  | nil => exact ⟨rfl, by simp⟩
  | @cons p q _ _ h _ ih => obtain ⟨_, _⟩ := p; obtain ⟨_, _⟩ := q; cases h.1; simp only [List.lookup]; split; exacts [⟨rfl, h.2⟩, ih]
theorem Means.erase {s e} (m : Means ω s e) (k) : Means ω { s with terms := s.terms.erase k } { e with terms := e.terms.erase k } :=
  { m with terms := List.rel_filter (fun _ _ h => by simp [h.1]) m.terms }
def V.claim (y : SecretV) (v : Values → ℕ) (power upTo : ℕ) : V Unit := get >>= fun s =>
  V.upTo 999 (max (v (y.entry fun _ => 0)) (s.terms.getD (y.key, power) 0)) >>= fun k => set { s with
    terms := s.terms.insert (y.key, power) k, reached := if power = 2 then s.reached.insert y.key (max upTo (s.reached.getD y.key 0)) else s.reached }
@[denG] theorem den_claim {w v u} (h : den ω x y) (g : den ω w v) : den ω (claim x w n u) (V.claim y v n u) := by
  rw [claim, seqRight_eq_bind]
  refine den_bind (M := P) (g := fun _ => V.claim y v n u) den_fixed fun _ l _ _ _ => acts fun ω le s e _ _ _ _ m p q => ?_
  obtain ⟨-, ⟨⟩⟩ := upTo_ok (n := max (v (y.entry fun _ => 0)) (e.terms.getD (y.key, n) 0)) p; cases q
  rw [h.1]; replace l := l.trans le
  exact ⟨ω, le_rfl, rfl, { m with same := by simp [m.same], terms := .cons ⟨rfl, forall_push (fun a p _ l _ d => Graded.mono ((m.lookup _).2 a p _ l _ d) le_rfl (le_max_right ..))
    fun _ l' _ d => Graded.mono (g _ (l.trans l') _ _ (h.2.2.1 _ (l.trans l') _ _ d)) le_rfl (le_max_left ..)⟩ (m.erase _).terms }⟩
@[denG] theorem den_hasTerms (h : den ω x y) : den ω (hasTerms x n) (get >>= fun s => pure (s.terms.contains (y.key, n))) := den_read fun _ _ _ _ m =>
  den_pure (h.1 ▸ (m.lookup _).1)
@[denG] theorem den_reach (h : den ω x y) : den ω (reach x) (get >>= fun s => pure (s.reached.getD y.key 0)) := den_read fun _ _ _ _ m =>
  den_pure (by rw [h.1, m.same.2.2.2.2.2.2]; rfl)
theorem total_le {l : List Ex} (h : ∀ a ∈ l, den ω a n) : den ω (total l) n :=
  (Graded.total (List.forall₂_map_right_iff.2 (List.forall₂_same.2 h))).mono le_rfl (List.max_le_of_forall_le _ _ (List.forall_mem_map.2 fun _ _ => le_rfl))
def V.weightsOn (y : SecretV) (shape : List ℕ) (power : ℕ) : V ArrV := get >>= fun s => V.upTo 999 (s.terms.getD (y.key, power) 0) >>= fun k =>
  set { s with terms := s.terms.erase (y.key, power) } >>= fun _ => pure ⟨shape, only shape.length k⟩
@[denG] theorem den_weightsOn (h : den ω x y) : den ω (weightsOn x shape n) (V.weightsOn y shape n) := acts fun ω le s e _ _ _ _ m p q => by
  obtain ⟨-, ⟨⟩⟩ := upTo_ok (n := e.terms.getD (y.key, n) 0) p; cases q; rw [h.1]
  exact ⟨ω, le_rfl, ⟨rfl, den_arity (g := fun _ => _) _ fun _ l _ _ _ => total_le (List.forall_mem_map.2 fun w u => (m.lookup _).2 w (Array.mem_toList_iff.1 u) _ l _ den_sameAll)⟩, m.erase _⟩
@[denG] theorem den_absorb : den ω absorb (get >>= fun s => V.define ⟨[], fun _ => s.known⟩) := by
  intro ω _ s e b e' m u
  obtain ⟨ω', l, d, m'⟩ := Writes.acts (den_define (name := "public") (a := arr ; total s.known.toList) (b := ⟨[], fun _ => e.known⟩) ⟨rfl, fun _ l _ _ i => by
    cases i; exacts [total_le fun a p => Sem.mono l (m.known a (Array.mem_toList_iff.1 p)), Graded.number.mono le_rfl (Nat.zero_le _)]⟩) ω le_rfl s e b e' m u
  obtain ⟨-, ⟨⟩⟩ := upTo_ok (n := e.known) u
  exact ⟨ω', l, d, { m' with known _ p := Array.mem_singleton.1 p ▸ Graded.leaf (d.2 · |>.reads) }⟩
@[denG] theorem den_absorbKnown : den ω absorbKnown ((get >>= fun s => V.define ⟨[], fun _ => s.known⟩) >>= fun _ => pure ()) :=
  den_unadvised (den_discard den_absorb)
theorem den_arr' {x : Leaf} {y} (d : den ω x y) : den ω (x : Arr) ⟨y.shape, fun _ => y.grade⟩ := ⟨d.1, den_leaf d⟩
@[denG] theorem den_defineApart (h : den ω a b) : den ω (defineApart name a) (V.define b >>= fun x => pure ⟨x.shape, fun _ => x.grade⟩) := fun ω le s e m z _ _ u => by
  have := (upTo_ok ((bind_assoc (m := V) ..).symm ▸ u :)).1
  have e : defineApart name a s.toWritten = (define name a >>= fun x => pure (x : Arr) : W Arr) s.toWritten :=
    congrFun (if_pos (.inr (unadvised (body_within (Sem.mono le h) (Nat.lt_succ_of_le this))))) _
  exact e ▸ den_bind (M := W) (den_define h) (fun _ _ _ _ d => den_pure (den_arr' d)) ω le s _ m z _ _ u
@[denG] theorem den_divideBy {e} (h : den ω e c) : den ω (divideBy e) (V.upTo 1 c) := den_reads fun _ l _ _ m => by
  rw [m.plain.1]
  have := den_bind (M := P) (den_define (name := "coins") (den_arr (ns := []) (den_onNone (Sem.mono l h)))).acts fun _ _ _ _ u => den_bind (M := P)
    (den_define (name := "inverse") (den_arr (ns := []) (den_onNone (den_power (i := ↑(prime - 2)) (js := []) u)))).acts fun _ _ _ _ v => den_pure (den_app (den_leaf v) .nil)
  obtain _ | _ | c := c; exacts [this, this, by rw [V.upTo, if_neg (by omega)]; exact fun _ _ _ _ _ _ _ => nofun]
twinG Arr.size Arr.padded Coin.shaped Secret.view Secret.part sendSealed querySealed newTag drawPositions underPrime coinArray coinsByCard constants eqArray eqCoins
twinG newSecret runs rawStrings
/-! ## The binary field -/
twin_structureG ArrE
section
variable {a b : ExE} {x y : ℕ} {i j : Ix} {u : Leaf} {v : LeafV}
@[denG] theorem denE_zero : den ω (0 : ExE) 0 := Graded.number
@[denG] theorem denE_add : den ω a x → den ω b y → den ω (a + b) (max x y) := Graded.add
@[denG] theorem denE_mul : den ω a x → den ω b y → den ω (a * b) (times x y) := Graded.mul
@[denG] theorem denE_neg : den ω a x → den ω (-a) x := Graded.neg
@[denG] theorem denE_sub : den ω a x → den ω b y → den ω (a - b) (max x y) := fun h g => Graded.add h g.neg
@[denG] theorem denE_upTo {f g} : den ω f g → den ω (ExE.upTo n f) (g ()) := fun h => Graded.upTo fun _ => den_app h trivial
@[denG] theorem denE_total {as xs} : den ω as xs → den ω (totalE as) (largest xs) := Graded.total
@[denG] theorem denE_product {as xs} : den ω as xs → den ω (productE as) (xs.foldr times 0) := Graded.product
@[denG] theorem denE_same : den ω (sameE i j) 0 := Graded.bare rfl fun _ => rfl
@[denG] theorem denE_onFirst {f : Ix → List Ix → ExE} {g} : den ω f g → den ω (onFirst f) (onFirst g) := fun h _ a _ _ b => by
  cases b; exacts [denE_zero, h _ a _ _ ‹_› _ le_rfl _ _ ‹_›]
@[denG] theorem denE_onNone : den ω a x → den ω (onNone a : List Ix → ExE) (onNone x) := fun h _ a _ _ b => by cases b; exacts [Sem.mono a h, denE_zero]
theorem Graded.view {h : Head} {is k} (e : h.ids ++ h.names.map (·.2) = [k]) (no : ∀ i ∈ h.ids, ¬Masks i) (g : x < top → ω.Has x (k / 8)) : Graded true ω (.factor h is) x :=
  fun u _ _ m => by cases List.mem_singleton.1 m; exact List.forall_mem_singleton.2 ⟨no, e ▸ List.forall_mem_singleton.2 (g u)⟩
@[denG] theorem denE_leaf {a : LeafE} (h : den ω a x) : den ω a.entry fun _ => x := fun _ l _ _ _ => Graded.view rfl (List.forall_mem_singleton.2 h.1) (Sem.mono l h).2
@[denG] theorem denE_power {a : LeafE} (h : den ω a x) : den ω (a.power i) x := Graded.view rfl (List.forall_mem_singleton.2 h.1) h.2
theorem den_view (k) (h : den ω u v) (lt : k < 7 := by decide) : den ω (LeafE.mk (8 * u.id + k)) v.grade :=
  ⟨by unfold Masks; dsimp only; omega, fun t => (show u.id = (8 * u.id + k) / 8 by omega) ▸ h.2 t⟩
@[denG] theorem den_asParities : den ω u v → den ω u.asParities v.grade := (den_view 0 ·)
@[denG] theorem den_asWords : den ω u v → den ω u.asWords v.grade := (den_view 1 ·)
@[denG] theorem den_asElements : den ω u v → den ω u.asElements v.grade := (den_view 2 ·)
@[denG] theorem den_asColumns : den ω u v → den ω u.asColumns v.grade := (den_view 3 ·)
@[denG] theorem den_leafBasis : den ω u v → den ω (u.basisAt i j) v.grade := fun h => Graded.view rfl (List.forall_mem_singleton.2 (den_view 4 h).1) (den_view 4 h).2
@[denG] theorem den_basisAt : den ω (basisAt i j) 0 := Graded.view rfl (by decide) fun _ => has_fixed (by decide)
@[denG] theorem den_yPower : den ω (yPower i) 0 := Graded.view rfl (by decide) fun _ => has_fixed (by decide)
@[denG] theorem denE_pow {k : CoinE} : den ω k x → den ω (k.pow n) x := Graded.view rfl nofun
@[denG] theorem den_eqAtE {r c} (h : den ω r c) : den ω (eqAtE r i) (c.foldr times 0) := by
  rw [show c = c.mapIdx fun _ x => x from List.ext_getElem (by simp) (by simp)]
  exact Graded.product (forall₂_mapIdx (List.forall₂_map_left_iff.2 h) fun _ _ _ => Graded.view rfl nofun)
@[denG] theorem den_firstE {k : Coin} : den ω u v → den ω (k.firstE u) v.grade := fun h => (den_view 2 h).2
@[denG] theorem den_entryE {k : Coin} (h : den ω u v) : den ω (k.entryE u) fun _ => v.grade := fun _ l _ _ _ => by
  unfold Coin.entryE Coin.entry; split <;> exact Graded.view rfl nofun (den_view 2 (Sem.mono l h)).2
@[denG] theorem den_defineWords {a b} (h : den ω a b) : den ω (defineWords name a)
    (V.upTo 1 (b.entry (b.shape.map fun _ => ())) >>= fun n => pure ⟨b.shape ++ [2], n⟩) := Acts.writes still <| acts fun ω le s _ _ _ _ _ m u v => by
  obtain ⟨k, ⟨⟩⟩ := upTo_ok u; cases v; have e : a.shape = b.shape := den_eq h.1
  exact (m.remember (a := ⟨a.shape, a.entry⟩) (field := 1) (h.2.1 _ le _ _ (den_blank (by simp [e])) (k.trans_lt (by decide)) _) (.inr ⟨rfl, k, rfl⟩)).imp
    fun _ => .imp_right (.imp_left fun q => ⟨congrArg (· ++ [2]) e, fun _ => q⟩)
end
twinG productOfE defineE sendE bitsE eqE drawE coinE coinsE
/-! ## Words -/
instance : Plain Stride := {}
instance : Plain Chunks := {}
instance : Plain Paged := {}
instance : Plain Circuit := {}
@[denG] theorem den_maskEntry {n} : den ω (maskEntry n) fun _ => 2 := fun _ _ _ _ _ => Graded.leaf fun _ => ⟨.inl (by decide), (World.mask _ (by decide)).le⟩
def wordNamed (p : Parameters) (name : String) := p.words.lookup name
@[denG] theorem den_firstWord : den ω (firstWord name n) (pure ((wordNamed Setting.parameters name).getD default).1) := den_reads fun ω _ s _ m => by
  show den ω (match s.words.lookup name with | some (_, _) => _ | _ => _) _
  rw [← m.parameters, wordNamed]; cases s.words.lookup name
  exacts [fun _ _ _ _ _ _ _ _ => (Apart.append (by decide) _).other, den_skip (den_pure rfl) (Apart.append (by decide) _).other]
twin_pageG Protocol.Hiding.Words
end Readable.Gauge
