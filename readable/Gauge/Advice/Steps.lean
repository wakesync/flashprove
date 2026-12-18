-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for the steps of the transcript. -/
import Gauge.Advice.Assoc
import Gauge.Advice.Computed
import Protocol.Hiding.Words
namespace Readable.Advised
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
macro "ranA" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" " at " h:ident : tactic => `(tactic| simp only [$ds,*, ok_bind, ok_pure, ok_map, ok_seqRight, ok_get,
  ok_modifyGet, ok_modify, ok_throw, ok_require, liftM, ok_lift, W.run_bind, W.run_map, W.run_pure, W.run_get, W.run_modifyGet, W.run_modify, newLeaf, Readable.computed, say,
  Readable.emit, spoken, covered, true_and, and_assoc, exists_and_left, exists_eq_left', exists_const,
  decide_eq_true_eq, Bool.not_eq_true', Bool.false_eq_true, false_and, exists_false, if_true, if_false] at $h:ident)
variable [Setting] {ω : World} {name : String} {shape : List ℕ} {n c : ℕ} {narrow : Bool} {a : Arr} {b : ArrV} {x : Secret} {y : SecretV}
theorem acts {α β} [Sem α β] {m : P α} {v : V β} (h : ∀ ω', ω ≤ ω' → ∀ s e b e' a s', Means ω' s e → v e = .ok b e' → m s = .ok a s' →
    ∃ ω'', ω' ≤ ω'' ∧ den ω'' a b ∧ Means ω'' s' e') : den ω m v := fun _ le _ _ _ _ means run _ _ => h _ le _ _ _ _ _ _ means run
/-- The text reads its state. -/
theorem den_read {α β} [Sem α β] {f : Transcript → P α} {g : State → V β} (h : ∀ ω', ω ≤ ω' → ∀ s e, Means ω' s e → den ω' (f s) (g e)) :
    den ω (get >>= f) (get >>= g) := fun ω' le s e b e' m => h _ le _ _ m _ le_rfl s e b e' m
theorem den_reads {α β} [Sem α β] {f : Transcript → P α} {v : V β} (h : ∀ ω', ω ≤ ω' → ∀ s e, Means ω' s e → den ω' (f s) v) : den ω (get >>= f) v :=
  den_read (g := fun _ => v) h
/-- A require that the gauge skips. -/
theorem den_skip {α β} [Sem α β] {t : Bool} {why} {f : Unit → P α} {v : V β} (h : t → den ω (f ()) v) : den ω (require t why >>= f) v := by
  cases t; exacts [fun _ _ _ _ _ _ _ _ _ _ u => (nomatch (ok_require.1 (ok_bind.1 u).choose_spec.choose_spec.1).1), h rfl]
theorem den_never {α β} [Sem α β] {m : P α} : den ω m V.fail := fun _ _ _ _ _ _ _ => nofun
/-- The number n is evaluated first. -/
def now {β} (n : ℕ) (f : ℕ → β) : β := match n with | 0 => f 0 | j + 1 => f (j + 1)
omit [Setting] in
theorem now_eq {β} (n) (f : ℕ → β) : now n f = f n := by cases n <;> rfl
def V.test {β} (t : Prop) [Decidable t] (v : V β) : V β := if t then v else V.fail
/-- Counts an array. -/
def V.new {β} (b : β) : V β := fun e => if e.named < 2 ^ 32 then .ok b e.tick else .error () e
omit [Setting] in
theorem test_ok {β t} [Decidable t] {v : V β} {e b e'} (h : V.test t v e = .ok b e') : t ∧ v e = .ok b e' := by unfold V.test at h; split at h; exacts [⟨‹_›, h⟩, nomatch h]
omit [Setting] in
theorem new_ok {β} {a b : β} {e e'} (h : V.new a e = .ok b e') : e.named < 2 ^ 32 ∧ a = b ∧ e.tick = e' := by unfold V.new at h; split at h <;> cases h; exact ⟨‹_›, rfl, rfl⟩
theorem den_test {α β M} [Monad M] [MonadSem M V] [Sem α β] {t} [Decidable t] {m : M α} {v : V β} (h : t → den ω m v) (no : den ω m V.fail := by first | exact den_never | exact den_stops) :
    den ω m (V.test t v) := by unfold V.test; split; exacts [h ‹_›, no]
theorem writes {α β} [Sem α β] {m : W α} {b : β} (h : ∀ ω', ω ≤ ω' → ∀ s e, Means ω' s e → den ω' (m s.toWritten).1 b ∧ Means ω' { s with toWritten := (m s.toWritten).2 } e) :
    den ω m (pure b) := fun ω l s e k z _ _ u _ => by cases u; exact ⟨ω, 0, 0, le_rfl, (h _ l _ _ k).1, z.gain_zero.symm, e.gain_zero.symm ▸ (h _ l _ _ k).2⟩
theorem counts {α β} [Sem α β] {m : W α} {b : β} (h : ∀ ω', ω ≤ ω' → ∀ s e, Means ω' s e → e.named < 2 ^ 32 →
    den ω' (m s.toWritten).1 b ∧ Means ω' { s with toWritten := (m s.toWritten).2 } e.tick) : den ω m (V.new b) := fun ω l s e k z _ _ u c => by
  obtain ⟨r, rfl, rfl⟩ := new_ok u; have := h _ l _ _ k (c.2.trans_lt r); exact ⟨ω, 0, 1, le_rfl, this.1, State.gain_one.symm, State.gain_one ▸ this.2⟩
@[denA] theorem den_throw {α β} [Sem α β] : den ω (EStateM.throw name : P α) V.fail := fun _ _ _ _ _ _ _ => nofun
@[denA] theorem den_throw' {α β} [Sem α β] : den ω (throw name : P α) V.fail := den_throw
@[denA] theorem den_throwThe {α β} [Sem α β] : den ω (throwThe String name : P α) V.fail := den_throw
@[denA] theorem den_hint {α} {a : α} : den ω (hint name a) (pure ()) := den_pure rfl
def V.parameters : V Parameters := get >>= fun e => pure { Setting.parameters with work := e.work }
@[denA] theorem den_parameters : den ω parameters V.parameters := den_read fun _ _ _ _ m => den_pure m.parameters
@[denA] theorem den_cards : den ω cards (pure Setting.parameters.cards) := den_reads fun _ _ _ _ m => den_pure (congrArg (·.cards) m.parameters)
@[denA] theorem den_inClass : den ω inClass (pure false) := den_reads fun _ _ _ _ m => den_pure (congrArg (· != 0) m.plain.2.2.1)
@[denA] theorem den_classOnly {α β} [Sem α β] {m : P α} : den ω (classOnly m) (V.fail : V β) := den_never
theorem Means.early {s e} (m : Means ω s e) : s.late.isNone = e.late.isNone := by have := m.late; generalize s.late = a, e.late = b at *; cases this <;> rfl
@[denA] theorem den_hasAdvice : den ω hasAdvice (get >>= fun e => pure e.late.isNone) :=
  den_read (f := fun s => pure (s.advice && s.late.isNone)) fun _ _ _ _ m => den_pure (by rw [m.plain.1, m.early]; rfl)
@[denA] theorem den_lateFactors : den ω lateFactors (get >>= fun e => pure (e.late.map (·.2.map fun _ => ⟨[], 0, false⟩))) := den_read fun _ _ s e m => den_pure (by
  have := m.late; generalize s.late = a, e.late = b at *; cases this with | none => exact .none | some h => exact .some (List.rel_map (by exact fun _ _ => And.left) h.2.2))
def V.choicesOf (name : String) : V (List (List ℕ)) := return (← get).choices.getD name []
def V.setChoices (name : String) (x : List (List ℕ)) : V Unit := modify fun s => { s with choices := s.choices.insert name x }
def V.choice (name : String) : V (List ℕ) := get >>= fun s => match s.choices[name]? with
  | some (x :: rest) => V.setChoices name rest >>= fun _ => pure x | _ => V.fail
@[denA] theorem den_choicesOf : den ω (choicesOf name) (V.choicesOf name) := den_read fun _ _ _ _ m => den_pure (m.same.1 ▸ den_refl ..)
@[denA] theorem den_choicesAhead : den ω (choicesAhead name) (List.flatten <$> V.choicesOf name) :=
  den_read (g := fun e => pure (e.choices.getD name []).flatten) fun _ _ _ _ m => den_pure (m.same.1 ▸ den_refl ..)
@[denA] theorem den_setChoices {l} : den ω (setChoices name l) (V.setChoices name l) := acts fun ω _ _ _ _ _ _ _ m u v => by
  cases u; cases v; exact ⟨ω, le_rfl, rfl, { m with same := by simp [m.same] }⟩
@[denA] theorem den_choice : den ω (choice name) (V.choice name) := den_read fun _ _ _ e m => by
  rw [m.same.1]; rcases e.choices[name]? with _ | _ | _; exacts [den_throw, den_throw, den_bind den_setChoices fun _ _ _ _ _ => den_pure (den_refl ..)]
def V.fresh : V ℕ := modifyGet fun s => (s.count, { s with count := s.count + 1 })
@[denA] theorem den_fresh : den ω fresh V.fresh := acts fun ω _ _ _ _ _ _ _ m u v => by
  cases u; ranA [fresh] at v; obtain ⟨-, rfl, rfl⟩ := v; exact ⟨ω, le_rfl, m.same.2.1, { m with same := by simp [m.same] }⟩
@[denA] theorem den_requireRising {all} : den ω (requireRising all) (pure ()) := acts fun ω _ s _ _ _ _ _ m u v => by
  cases u; unfold requireRising at v; split_ifs at v <;> cases v; exacts [⟨ω, le_rfl, rfl, m⟩, ⟨ω, le_rfl, rfl, { m with }⟩]
/-- Steps of which the gauge keeps nothing. -/
macro "ignored" d:ident : term => `(acts fun ω _ _ _ _ _ _ _ m u v => by
  cases u; ranA [$d:ident] at v; (try replace v := v.2); (try replace v := v.2); cases v
  exact ⟨ω, le_rfl, rfl, { m with }⟩)
@[denA] theorem den_foretell {key} : den ω (foretell key shape) (pure ()) := ignored foretell
@[denA] theorem den_fix : den ω (fix x) (pure ()) := ignored fix
@[denA] theorem den_fixed : den ω (fixed x) (pure ()) := ignored fixed
@[denA] theorem den_noTermsLeft : den ω noTermsLeft (pure ()) := ignored noTermsLeft
def V.spoken {β} (b : β) : V β := modifyGet fun s => (b, { s.tick with unread := none })
def V.send (shape : List ℕ) (cover : ℕ) : V LeafV := V.test (cover = 0) (V.spoken ⟨shape, 0, false⟩)
@[denA] theorem den_send {u} (h : den ω u c) : den ω (send name shape narrow u) (V.send shape c) := den_test fun k => acts fun ω le s e _ _ _ _ m w v => by
  cases w; ranA [send] at v; obtain ⟨-, rfl, rfl⟩ := v
  have this i : ∀ z ∈ covering (i, (u.modulo (s.late.map (·.q))).record), isHeld z := by
    have := m.late; generalize s.late = a, e.late = b at *; cases this <;> cases u <;> first | exact h k | (rintro _ ⟨⟩; exact ‹World.Lags ..›.2.1)
  exact ⟨ω, le_rfl, den_held held_next, { m.named with same := by simp [m.same, State.tick], clean := { m.clean with steps := forall_push m.clean.steps nofun, covers := forall_push m.clean.covers (this _) } }⟩
@[denA] theorem den_commit {rows veil} : den ω (commit name n rows veil narrow) (V.spoken ⟨n, rows⟩) := acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranA [commit] at v; obtain ⟨-, -, -, rfl, rfl⟩ := v
  exact ⟨ω, le_rfl, ⟨rfl, rfl⟩, { m.named with same := by simp [m.same, State.tick], clean := { m.clean with steps := forall_push m.clean.steps nofun, covers := forall_push m.clean.covers nofun } }⟩
twin_structureA Positions TiedLeaf Sealed
def V.query (o : WordV) (M : Positions.V) : V LeafV := V.test (M.toLeaf.grade = 0) <| modifyGet fun s => (⟨[M.toLeaf.shape.headD 0, o.rows], 0, false⟩, { s.tick with opened := true })
@[denA] theorem den_query {o M o' M'} (h : den ω o o') (g : den ω M M') : den ω (query o M) (V.query o' M') := den_test fun k => acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranA [query] at v; obtain ⟨-, -, -, -, -, -, rfl, rfl⟩ := v
  exact ⟨ω, le_rfl, h.2 ▸ g.1.1 ▸ den_held (held_next (narrow := false)), { m.say (.query ..) (List.forall_mem_singleton.2 (held_of g.1 k)) with same := by simp [m.same, State.tick] }⟩
@[denA] theorem den_reveal {u v} (h : den ω u v) : den ω (Sealed.reveal u) (pure v.leaf) := acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranA [Sealed.reveal] at v; obtain ⟨-, rfl, rfl⟩ := v; exact ⟨ω, le_rfl, Sem.mono le h.1, { m with }⟩
@[denA] theorem den_masked : den ω Cover.masked 0 := fun _ => nofun
@[denA] theorem den_bare : den ω Cover.bare 0 := fun _ => nofun
@[denA] theorem den_solved : den ω Cover.solved 0 := fun _ => nofun
@[denA] theorem den_answers {o z z'} (g : den ω z z') : den ω (Cover.answers o z) z'.grade := by rintro u _ ⟨⟩; exact held_of g u
@[denA] theorem den_copy {z z'} (g : den ω z z') : den ω (Cover.copy z) z'.grade := by rintro u _ ⟨⟩; exact held_of g u
@[denA] theorem den_hide : den ω (hide n shape) (pure ⟨n⟩) := acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranA [hide] at v; obtain ⟨-, -, -, -, -, rfl, rfl⟩ := v
  exact ⟨ω, le_rfl, rfl, { m.emit (.ghost ..) (fun _ h => nomatch (show _ ∈ [] from h)) with }⟩
@[denA] theorem den_vouch {l r said} : den ω (vouch l r said) V.fail := den_never
def V.toss (unread : Option ℕ) : V Unit := modify fun s => { s with unread, opened := false, sharedLine := none, runs := 0 }
@[denA] theorem den_toss : den ω (toss n) (V.toss none) := acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranA [toss] at v; obtain ⟨-, rfl⟩ := v
  have k := m.emit .draw nofun
  exact ⟨ω, le_rfl, rfl, { k with same := by simp [m.same], runs := forall_push m.runs (Nat.zero_le _), clean := { k.clean with } }⟩
@[denA] theorem den_newWork : den ω (newWork n) (V.toss n) := den_bind (g := fun _ => modify fun s => { s with unread := n }) den_toss fun _ _ _ _ _ =>
  acts fun ω le _ _ _ _ _ _ m u v => by cases u; cases v; exact ⟨ω, le_rfl, rfl, { m with same := by simp [m.same] }⟩
def V.work (bits : ℕ) (past : Bool) : V Unit := get >>= fun s => if s.unread.any (bits ≤ ·) && (past || !s.opened) then pure () else V.toss bits
@[denA] theorem den_work {past} : den ω (work n past) (V.work n past) := den_read fun _ _ _ _ m => by
  rw [m.same.2.2.2.1, m.same.2.2.2.2.2.1]; exact den_ite (den_pure rfl) den_newWork
def V.newRun (n : ℕ) : V CoinV := fun s => V.new n { s with runs := s.runs + 1 }
@[denA] theorem den_newRun {use risk} : den ω (newRun n use risk) (V.newRun n) := acts fun ω le s e _ _ _ _ m u v => by
  obtain ⟨r, rfl, rfl⟩ := new_ok u; ranA [newRun] at v; obtain ⟨-, -, -, -, rfl, rfl⟩ := v
  have (t : ℕ) : s.tosses[t]!.runs.size ≤ e.named := by
    by_cases lt : t < s.tosses.size; exacts [getElem!_pos s.tosses t lt ▸ m.runs _ (Array.getElem_mem lt), getElem!_neg s.tosses t lt ▸ Nat.zero_le _]
  exact ⟨ω, le_rfl, ⟨rfl, .inr (decide_eq_true (.inl (by have := this (s.tosses.size - 1); dsimp only at *; omega)))⟩, { m.tick with
    same := by simp [m.same, State.tick], clean := { m.clean with }
    runs := by dsimp only; exact forall_modify m.tick.runs (by exact fun t a => (Array.size_push ..).trans_le (Nat.succ_le_succ (m.runs t a))) }⟩
def V.made {β} (b : β) : V β := modifyGet fun s => (b, s.tick)
@[denA] theorem den_made {k how} : den ω (made name k how) (V.made ⟨how.shape.map (· + 1), 0, false⟩) := acts fun ω le _ _ _ _ _ _ m u v => by
  cases u; ranA [made] at v; obtain ⟨-, -, -, -, rfl, rfl⟩ := v
  exact ⟨ω, le_rfl, den_held (held_next (narrow := false)), { m.named with clean := { m.clean with }, runs := by dsimp only; exact forall_modify m.tick.runs (by exact m.tick.runs) }⟩
def V.strings (n : ℕ) : V CoinV := V.newRun n >>= V.made
@[denA] theorem den_strings {use risk} : den ω (strings n use risk) (V.strings n) := den_reads fun _ _ s _ m => by
  obtain _ | ⟨_, _, c⟩ := s.late
  · exact bind_pure (newRun n use risk) ▸ den_bind den_newRun fun _ _ _ _ d => acts fun ω l _ _ _ _ _ _ m u v => by cases u; cases v; exact ⟨ω, le_rfl, d, m.tick⟩
  cases c <;> exact acts fun ω l _ _ _ _ _ _ m u v => by
    obtain ⟨_, _, p, v⟩ := ok_bind.1 v; obtain ⟨_, _, q, ⟨⟩⟩ := ok_bind.1 v
    simp only [V.strings, bind, EStateM.bind] at u; split at u <;> cases u; rename_i u
    obtain ⟨_, l, -, m⟩ := den_newRun _ le_rfl _ _ _ _ m u _ _ p; obtain ⟨_, l', d, m⟩ := den_made _ le_rfl _ _ _ _ m rfl _ _ q
    exact ⟨_, l.trans l', ⟨(new_ok u).2.1, .inr (by convert held_of d rfl using 2; dsimp only; omega)⟩, m⟩
@[denA] theorem den_copyPoints {risk} : den ω (copyPoints shape risk) (V.parameters >>= fun p =>
    V.toss p.work >>= fun _ => V.fresh >>= fun _ => V.newRun 2 >>= fun _ => V.made ({}, ⟨[2], 0, false⟩)) := den_reads fun ω _ _ _ _ => den_skip fun _ => by
  show den ω (_ : P (CopyRows × TiedLeaf)) ((pure (Picked.mk 13) >>= fun _ => pure ()) >>= fun _ => V.parameters >>= fun p => V.toss p.work >>= fun _ => V.fresh >>= fun _ =>
    V.newRun 2 >>= fun _ => V.made (LeafV.mk [2] 0 false) >>= fun x => pure (({}, ⟨x⟩) : CopyRows × TiedLeaf.V))
  twinA
theorem den_usual {α β} [Sem α β] {f : ℕ → P α} {g : ℕ → V β} (h : ∀ n, den ω (f n) (g n)) : den ω (get >>= fun s => f s.work) (get >>= fun e => g e.work) :=
  den_read fun _ l s _ m => by rw [show s.work = _ from congrArg (·.work) m.parameters]; exact Sem.mono l (h _)
def V.draw (n : ℕ) (apart : Bool) : V CoinV := get >>= fun e => V.work e.work false >>= fun _ => if apart then V.fresh >>= fun _ => V.strings n else
  get >>= fun s => s.sharedLine.getDM V.fresh >>= fun line => modify (fun s => { s with sharedLine := line }) >>= fun _ => V.strings n
def V.coins (n : ℕ) (apart : Bool) : V CoinV := get >>= fun s => if (s.choices.getD "pause" []).head? = some [s.runs] then
  (V.choice "pause" >>= fun _ => pure ()) >>= fun _ => get >>= fun e => V.toss e.work >>= fun _ => V.draw n apart else V.draw n apart
@[denA] theorem den_coins {apart risk} : den ω (coins n apart risk) (V.coins n apart) := by
  have rest {ω} : den ω (get >>= fun s => work s.work false >>= fun _ => if apart then (do strings n (.coins (← fresh)) risk) else do
      let line ← (← get).sharedLine.getDM fresh; modify fun s => { s with sharedLine := line }; strings n (.coins line) risk : P Coin) (V.draw n apart) :=
    den_usual (f := (work · false >>= _)) (g := (V.work · false >>= _)) fun _ => den_bind den_work fun _ _ _ _ _ => den_ite (den_bind den_fresh fun _ _ _ _ _ => den_strings) <|
      den_read fun _ _ _ _ m => den_bind (den_getDM (Same.iff.2 m.same.2.2.2.2.1) den_fresh) fun _ _ _ _ e => den_bind (acts fun ω _ _ _ _ _ _ _ m u v => by
        cases e; cases u; cases v; exact ⟨ω, le_rfl, rfl, { m with same := by simp [m.same] }⟩) fun _ _ _ _ _ => den_strings
  refine den_read (f := fun s => if (s.choices.getD "pause" []).head? = some [s.runs] then discard (choice "pause") >>= fun _ => get >>= fun s => newWork s.work >>= fun _ => _ else _)
    fun _ _ _ _ m => ?_
  rw [m.same.1, m.same.2.2.1]
  exact den_ite (den_bind (den_discard den_choice) fun _ _ _ _ _ => den_usual (f := (newWork · >>= _)) (g := fun n : ℕ => V.toss n >>= _) fun _ => den_bind den_newWork fun _ _ _ _ _ => rest) rest
def V.point (n : ℕ) (apart : Bool) : V (List CoinV) := if apart then
    get >>= fun e => V.work e.work false >>= fun _ => V.fresh >>= fun _ => (List.range n).mapM fun _ => V.strings 1
  else (List.range n).mapM fun _ => V.coins 1 false
@[denA] theorem den_point {apart risk} : den ω (point n apart risk) (V.point n apart) := by
  unfold point V.point; cases apart
  · exact den_mapM (fun _ _ _ _ _ => den_coins) (den_refl _ (List.range n))
  · exact den_usual (f := (work · false >>= _)) (g := (V.work · false >>= _)) fun _ => den_bind den_work fun _ _ _ _ _ => den_bind den_fresh fun _ _ _ _ _ =>
      den_mapM (fun _ _ _ _ _ => den_strings) (den_refl _ (List.range n))
theorem den_blank {is : List Ix} {l : List ℕ} (h : is.length = l.length) : den ω is (l.map fun _ => ()) := List.forall₂_of_length_eq_of_get (by simpa) fun _ _ _ => trivial
theorem body_within (h : den ω a b) (lt : b.grade % 2 = 0) : ∀ t ∈ a.body.2, ω.Within false b.grade t := h.2 _ le_rfl _ _ (den_blank (by simp [h.1])) lt _
theorem body_among (h : den ω a b) (g : Among b.grade n) (u : n % 2 = 0) : ∀ t ∈ a.body.2, ω.Within false n t := fun t m => (body_within h (g.even u) t m).mono le_rfl g
def V.define (a : ArrV) : V LeafV := get >>= fun e => now a.grade fun n => if n = 0 ∨ e.late.isSome ∧ n = 2 then V.new ⟨a.shape, 0, false⟩
  else V.test (e.late.isSome = false ∧ n % 4 = 0 ∧ 0 ∉ a.shape) (V.new ⟨a.shape, n, false⟩)
theorem defines (h : den ω a b) {s e z x z'} (m : Means ω s e) (u : V.define b z = .ok x z') (c : e.late.isSome = z.late.isSome ∧ e.named ≤ z.named) : let r := define name a s.toWritten
    z' = z.tick ∧ ∃ ω', ω ≤ ω' ∧ den ω' r.1 x ∧ Means ω' { s with toWritten := r.2 } e.tick ∧ r.2.known = s.known := by
  simp only [V.define, now_eq, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at u; rw [← c.1, ← h.1] at u; split at u
  · obtain ⟨r, rfl, rfl⟩ := new_ok u
    obtain ⟨-, p, q, -, w⟩ := m.plainly (name := name) (c.2.trans_lt r) (body_among h (by obtain w | ⟨v, w⟩ := ‹b.grade = 0 ∨ _› <;> rw [w]; exacts [.zero, v ▸ .refl]) (by cases e.late.isSome <;> rfl))
    exact ⟨rfl, ω, le_rfl, den_held p, q, w⟩
  · obtain ⟨⟨p, q, w⟩, u⟩ := test_ok u; obtain ⟨r, rfl, rfl⟩ := new_ok u
    exact ⟨rfl, m.define (c.2.trans_lt r) p q w fun is l => h.2 _ le_rfl _ _ (den_blank (h.1 ▸ l))⟩
@[denA] theorem den_define (h : den ω a b) : den ω (define name a) (V.define b) := fun ω le s e m z _ _ u c =>
  let ⟨p, ω', l, d, k, _⟩ := defines (Sem.mono le h) m u c; ⟨ω', 0, 1, l, d, p.trans State.gain_one.symm, State.gain_one ▸ k⟩
@[denA] theorem den_feed {x s : Leaf} {y} (h : den ω x y) : den ω (feed x s) (V.test (y.grade = 0) (pure y)) := den_test fun k => writes fun ω le s _ m =>
  ⟨Sem.mono le h, { m with clean := { m.clean with fed := show ∀ q ∈ ite .., _ by split; exacts [m.clean.fed, forall_push m.clean.fed (held_of h k)] } }⟩
@[denA] theorem den_bitsOf {x : Leaf} {y} (h : den ω x y) : den ω (bitsOf name x) (V.test (y.grade = 0) (V.new ⟨64 :: y.shape, 0, false⟩)) := den_test fun k => counts fun ω le s _ m r =>
  ⟨h.1 ▸ den_held (m.next r), m.say (.ghost _ (.bits ..)) (List.forall_mem_singleton.2 (held_of h k))⟩
theorem Means.listed {s e d u} (m : Means ω s e) (r : e.named ≤ 2 ^ 32) : let y := listNew d name shape u s.toWritten; isHeld y.1 ∧ Means ω { s with toWritten := y.2 } e.tick :=
  have z := m.sizes; have : isHeld (listedNumber d s.data.size) := decide_eq_true (.inr (by unfold listedNumber; split <;> omega))
  ⟨this, { m.tick with
    sizes := show _ ∧ _ ∧ _ ∧ (Array.push ..).size ≤ _ ∧ (Array.push ..).size ≤ _ by have := m.tick.sizes; simp only [Array.size_push, State.tick] at *; exact ⟨z.1, this.2.1, this.2.2.1, by omega, by omega⟩
    clean := { m.clean with data := forall_push m.clean.data this } }⟩
@[denA] theorem den_given {u} : den ω (given name shape u) (V.new ⟨shape, 0, false⟩) := acts fun ω le s _ _ _ _ _ m w v => by
  obtain ⟨r, rfl, rfl⟩ := new_ok w; ranA [given, parameters, listData] at v; obtain ⟨-, -, v⟩ := v
  revert v; rcases e : s.data.find? (·.2 == (shape, u)) with _ | q <;> intro v <;> ranA [e] at v <;> obtain ⟨rfl, rfl⟩ := v
  exacts [⟨ω, le_rfl, den_held (m.listed r.le).1, (m.listed r.le).2⟩, ⟨ω, le_rfl, den_held (m.clean.data q (Array.mem_of_find?_eq_some e)), m.tick⟩]
@[denA] theorem den_givenLayout {u} : den ω (givenLayout shape u) (V.new ⟨shape, 0, false⟩ >>= V.made) := den_reads fun _ _ _ _ _ => den_skip (v := V.new _ >>= V.made) fun _ => acts fun ω le s _ _ _ _ _ m w v => by
  simp only [bind, EStateM.bind] at w; split at w <;> cases w; obtain ⟨r, rfl, rfl⟩ := new_ok ‹_›; cases v
  exact ⟨ω, le_rfl, den_held (m.listed r.le).1, { ((m.listed r.le).2.listed r).2 with }⟩
def V.check (a : ArrV) : V Unit := V.test (a.grade = 0) (pure ())
@[denA] theorem den_check (h : den ω a b) : den ω (check a) (V.check b) := den_test fun k => writes fun ω le s _ m =>
  ⟨rfl, { m with clean := { m.clean with checks := forall_push m.clean.checks (m.plain.2.2.2 ▸ held_overPrime (kept (body_among h (k ▸ .refl) rfl))) } }⟩
theorem den_checkOwn {u v} (h : ∀ ω', ω ≤ ω' → ∀ read : Own → Leaf, den ω' read (⟨·.shape, 0, false⟩) → den ω' (u read) v) : den ω (checkOwn u) (V.check v) := den_reads fun _ l _ _ _ => den_skip fun _ =>
  Writes.acts <| den_check (h _ l _ (den_lam_same fun o => den_held (decide_eq_true (.inl (by show ownNumber _ < _; simp only [ownNumber, mask]; split <;> omega)))))
@[denA] theorem den_newPending : den ω (newPending shape) (V.fresh >>= fun k => pure ⟨2 * k, shape, onZeros zeros, 0⟩) := den_reads fun _ _ _ _ _ => den_skip (v := V.fresh >>= fun _ => pure _) fun _ => den_bind den_fresh fun _ _ _ _ e => acts fun ω _ _ _ _ _ _ _ m u v => by
  cases e; cases u; cases v; exact ⟨ω, le_rfl, ⟨rfl, rfl, Freezes.ok den_id, rfl⟩, { m with }⟩
def V.addKnown (c : ℕ) : V Unit := get >>= fun s => now (s.known ||| c) fun known => set { s with known }
omit [Setting] in
theorem total_push {l : Array Ex} {e} : total (l.push e).toList = total l.toList + e := funext fun _ => by
  rw [Array.toList_push, total]; erw [List.mapM_append (m := StateM ℕ), List.mapM_cons (m := StateM ℕ)]
  exact congrArg (·, _) (List.flatten_concat ..)
theorem World.Claimed.push {k p l e} (h : ω.Claimed k p l) (g : den ω e c) : ω.Claimed (k ||| c) p (l.push e) := by
  replace h := h.mono le_rfl (.left (b := c)); rw [Claimed, total_push]
  exact ⟨h.1, (Graded.add h.2.1 g).mono le_rfl (.or .refl (.trans .right .left)), fun u t m => (List.mem_append.1 m).elim (h.2.2 u t) fun m => .inl (Graded.mono g le_rfl .right u _ t m)⟩
@[denA] theorem den_addKnown {e} (h : den ω e c) : den ω (addKnown e) (V.addKnown c) := fun ω le s e m z _ _ u _ => by
  simp only [V.addKnown, now_eq] at u; cases u
  exact ⟨ω, c, 0, le_rfl, rfl, rfl, { m with known := m.known.push (Sem.mono le h), clean := { m.clean with } }⟩
theorem World.Weighs.lookup {s e} (this : ω.Weighs s e) (k) : s.contains k = e.contains k ∧ ∀ w ∈ s.getD k #[], ω.Form (e.getD k 0) w := by
  simp only [Assoc.contains, Assoc.getD, getElem?, Weighs] at *
  generalize s.toList = l, e.toList = r at this
  induction this with
  | nil => exact ⟨rfl, by simp⟩
  | @cons p q _ _ h _ ih => obtain ⟨_, _⟩ := p; obtain ⟨_, _⟩ := q; cases h.1; simp only [List.lookup]; split; exacts [⟨rfl, h.2⟩, ih]
theorem Means.erase {s e} (m : Means ω s e) (k) : Means ω { s with terms := s.terms.erase k } { e with terms := e.terms.erase k } :=
  { m with terms := List.rel_filter (fun _ _ h => by simp [h.1]) m.terms }
def V.claim (y : SecretV) (v : Values → ℕ) (power upTo : ℕ) : V Unit := get >>= fun s =>
  now (v (y.entry fun _ => 0) ||| s.terms.getD (y.key, power) 0) fun k => set { s with
    terms := s.terms.insert (y.key, power) k, reached := if power = 2 then s.reached.insert y.key (max upTo (s.reached.getD y.key 0)) else s.reached }
@[denA] theorem den_claim {w v u} (h : den ω x y) (g : den ω w v) : den ω (claim x w n u) (V.claim y v n u) := by
  rw [claim, seqRight_eq_bind]
  refine den_bind (M := P) (g := fun _ => V.claim y v n u) den_fixed fun _ l _ _ _ => acts fun ω le s e _ _ _ _ m p q => ?_
  simp only [V.claim, now_eq] at p; cases p; cases q
  rw [h.1]; replace l := l.trans le
  exact ⟨ω, le_rfl, rfl, { m with same := by simp [m.same], terms := .cons ⟨rfl, forall_push (fun a p _ l _ d => Graded.mono ((m.terms.lookup _).2 a p _ l _ d) le_rfl .right)
    fun _ l' _ d => Graded.mono (g _ (l.trans l') _ _ (h.2.2.1 _ (l.trans l') _ _ d)) le_rfl .left⟩ (m.erase _).terms }⟩
@[denA] theorem den_hasTerms (h : den ω x y) : den ω (hasTerms x n) (get >>= fun s => pure (s.terms.contains (y.key, n))) := den_read fun _ _ _ _ m =>
  den_pure (h.1 ▸ (m.terms.lookup _).1)
@[denA] theorem den_reach (h : den ω x y) : den ω (reach x) (get >>= fun s => pure (s.reached.getD y.key 0)) := den_read fun _ _ _ _ m =>
  den_pure (by rw [h.1, m.same.2.2.2.2.2.2]; rfl)
omit [Setting] in
theorem largest_among {l : List ℕ} (h : ∀ a ∈ l, Among a n) : Among (largest l) n := by
  induction l with | nil => exact .zero | cons a l ih => exact (h a (.head _)).or (ih fun a m => h a (.tail _ m))
omit [Setting] in
theorem among_largest {l : List ℕ} (h : n ∈ l) : Among n (largest l) := by induction h; exacts [.left, .trans ‹_› .right]
theorem total_le {l : List Ex} (h : ∀ a ∈ l, den ω a n) : den ω (total l) n :=
  (Graded.total (List.forall₂_map_right_iff.2 (List.forall₂_same.2 h))).mono le_rfl (largest_among (List.forall_mem_map.2 fun _ _ => .refl))
def V.weightsOn (y : SecretV) (shape : List ℕ) (power : ℕ) : V ArrV := get >>= fun s => now (s.terms.getD (y.key, power) 0) fun k =>
  set { s with terms := s.terms.erase (y.key, power) } >>= fun _ => pure ⟨shape, only shape.length k⟩
@[denA] theorem den_weightsOn (h : den ω x y) : den ω (weightsOn x shape n) (V.weightsOn y shape n) := acts fun ω le s e _ _ _ _ m p q => by
  simp only [V.weightsOn, now_eq] at p; cases p; cases q; rw [h.1]
  exact ⟨ω, le_rfl, ⟨rfl, den_arity (g := fun _ => _) _ fun _ l _ _ _ => total_le (List.forall_mem_map.2 fun w u => (m.terms.lookup _).2 w (Array.mem_toList_iff.1 u) _ l _ den_sameAll)⟩, m.erase _⟩
omit [Setting] in
theorem mem_total {l : List Ex} {j t} (m : t ∈ (total l j).1) : ∃ a ∈ l, ∃ j, t ∈ (a j).1 := by
  induction l generalizing j with
  | nil => cases m
  | cons a l ih =>
    rw [show total (a :: l) = a + total l from funext fun _ => by rw [total]; erw [List.mapM_cons (m := StateM ℕ)]; rfl] at m
    exact (List.mem_append.1 m).elim (⟨a, .head _, _, ·⟩) fun m => (ih m).imp fun _ => .imp_left (.tail _)
theorem claimed_of {k p} {l : Array Ex} (u : p % 4 = 0) (h : k % 2 = 0 → ∀ a ∈ l, ∀ j, ∀ t ∈ (a j).1, ω.Claims k p t) : ω.Claimed k p l :=
  ⟨u, total_le fun a m u j t c => (h (Among.left.even u) a (Array.mem_toList_iff.1 m) j t c).elim (·.mono le_rfl .left) (·.1.mono le_rfl .right),
    fun u t m => let ⟨a, b, j, c⟩ := mem_total m; h u a (Array.mem_toList_iff.1 b) j t c⟩
theorem claimed_none : ω.Claimed 0 0 #[] := claimed_of rfl (by simp)
theorem claimed_one {e} (h : den ω e c) : ω.Claimed c 0 #[e] := claimed_of rfl fun u _ p j t m => .inl ((Array.mem_singleton.1 p ▸ h) u j t m)
def V.absorb : V LeafV := get >>= fun s => V.define ⟨[], onNone (s.known ||| s.pushed)⟩ >>= fun x => modifyGet fun s => (x, { s with known := x.grade, pushed := 0 })
@[denA] theorem den_absorb : den ω absorb V.absorb := den_read fun _ _ _ _ m => den_bind (M := P) (den_define (den_arr (den_onNone m.known.2.1))).acts fun _ _ _ _ d =>
  acts fun ω l _ _ _ _ _ _ m u v => by cases u; cases v; exact ⟨ω, le_rfl, Sem.mono l d, { m with known := claimed_one (den_leaf d _ l _ _ .nil), clean := { m.clean with } }⟩
omit [Setting] in
theorem mem_ofTerms {ts vs is j t} (m : t ∈ (Ex.ofTerms ts vs is j).1) : ∃ u ∈ ts, ∃ s, t.fs = subAll s u.fs := by
  unfold Ex.ofTerms at m; by_cases h : is.length ≠ vs.length <;> [erw [if_pos h] at m; erw [if_neg h] at m]; · cases m
  obtain ⟨u, a, rfl⟩ := List.mem_map.1 m; exact ⟨u, a, _, rfl⟩
theorem World.Within.sub {s} {t u : KL.Term} (h : ω.Within false n u) (e : t.fs = subAll s u.fs) : ω.Within false n t := by
  refine ⟨e ▸ List.forall_mem_map.2 fun f m => (h.1 f m).imp_right fun h i c => (h i c).imp_right (.imp_left (.imp_right (by simp))), ?_⟩
  rw [e, subAll, List.countP_map]; exact h.2
theorem World.Claims.sub {k p s} {t u : KL.Term} (h : ω.Claims k p u) (e : t.fs = subAll s u.fs) : ω.Claims k p t :=
  h.imp (·.sub e) (.imp (·.sub e) fun h => e ▸ List.forall_mem_map.2 h)
theorem den_ofTerms {ts vs is} (h : n % 2 = 0 → ∀ t ∈ ts, ω.Within false n t) : den ω (Ex.ofTerms ts vs is) n := fun u _ _ m => let ⟨t, a, _, e⟩ := mem_ofTerms m; (h u t a).sub e
theorem claimed_terms {k p ts} (u : p % 4 = 0) (h : ∀ t ∈ ts, ω.Claims k p t) : ω.Claimed k p #[.ofTerms ts [] []] :=
  claimed_of u fun _ _ a _ _ m => let ⟨t, b, _, e⟩ := mem_ofTerms (Array.mem_singleton.1 a ▸ m); (h t b).sub e
theorem World.Claims.bare {k p t} (h : ω.Claims k p t) (u : k % 4 = 0) (v : p % 4 = 0) (no : advisedIn [t] = []) : ω.Within false 0 t :=
  have := unadvised.1 no t (.head _); h.elim (·.bare u this) (·.1.bare v this)
theorem den_absorbAside : den ω (absorbAside : P Unit) (get >>= fun e => V.test (e.known % 4 = 0) (V.new ())) := acts fun ω _ s e _ _ _ _ m u v => by
  obtain ⟨k, u⟩ := test_ok u; obtain ⟨r, -, rfl⟩ := new_ok u; cases v
  have all := m.known.2.2 (four.1 k).1
  let l := #[Ex.ofTerms ((total s.known.toList 0).1.partition (advisedIn [·] ≠ [])).2 [] []]
  have p : ω.Claimed 0 0 l := claimed_terms rfl fun t a => .inl (by
    rw [List.partition_eq_filter_filter, List.mem_filter] at a; exact (all t a.1).bare k m.known.1 (by simpa using a.2))
  have q : Means ω { s with known := l } { e with known := 0, pushed := 0 } := { m with known := p, clean := { m.clean with } }
  obtain ⟨-, a, b, -⟩ := q.plainly (name := "public") r (body_among (den_arr (ns := []) (den_onNone p.2.1)) .zero (by cases e.late.isSome <;> rfl))
  refine ⟨ω, le_rfl, rfl, { b with clean := { b.clean with }, known := claimed_of m.known.1 fun w => forall_push (l := #[_]) (fun _ z j t c => .inl ?_) fun j t c => ?_ }⟩
  · cases Array.mem_singleton.1 z; exact Graded.leaf (fun _ => .inl (.inl a)) w j t c
  · obtain ⟨t, b, _, e⟩ := mem_ofTerms c; exact (all t (List.mem_of_mem_filter (List.partition_eq_filter_filter .. ▸ (show t ∈ (List.partition ..).1 from b) :))).sub e
@[denA] theorem den_absorbKnown : den ω absorbKnown ((get >>= fun e => pure e.late.isNone) >>= fun c =>
    if c then get >>= fun e => V.test (e.known % 4 = 0) (V.new ()) else V.absorb >>= fun _ => pure ()) :=
  den_bind den_hasAdvice fun _ _ _ _ e => by cases e; exact den_ite den_absorbAside (den_discard den_absorb)
theorem den_arr' {x : Leaf} {y} (d : den ω x y) : den ω (x : Arr) ⟨y.shape, fun _ => y.grade⟩ := ⟨d.1, den_leaf d⟩
theorem den_only {u} (h : den ω a b) : den ω (a.only u) ⟨b.shape, fun _ => b.grade⟩ :=
  ⟨h.1, fun _ l _ _ _ => den_ofTerms fun e t m => body_within (Sem.mono l h) e t (List.mem_of_mem_filter m)⟩
def V.defineApart (b : ArrV) : V ArrV := V.define b >>= fun x => V.test (x.shape = b.shape) (V.define b >>= fun y => pure ⟨b.shape, fun _ => x.grade ||| y.grade⟩)
@[denA] theorem den_defineApart (h : den ω a b) : den ω (defineApart name a) (V.defineApart b) := fun ω le s => by
  have e : defineApart name a s.toWritten = _ := apply_ite (fun x : W Arr => x s.toWritten) ..
  rw [e]; split
  · refine den_bind (M := W) (den_define h) (fun _ l _ x d => den_test fun k ω l' s e m z _ _ u c => ?_) ω le s
    simp only [bind, EStateM.bind] at u; split at u <;> cases u
    exact ⟨ω, 0, 1, le_rfl, ⟨d.1.trans k, fun _ k _ _ i => Graded.mono (den_leaf d _ (l'.trans k) _ _ i) le_rfl .left⟩, (defines (name := name) (Sem.mono (l.trans l') h) m ‹_› c).1.trans State.gain_one.symm, State.gain_one ▸ m.tick⟩
  · exact den_bind (M := W) (den_define (den_only h)) (fun _ l _ _ d => den_test fun _ => den_bind (den_define (den_only (Sem.mono l h))) fun _ l _ _ g =>
      den_pure (And.intro h.1 fun _ k _ _ i => den_add (den_leaf d _ (l.trans k) _ _ i) (den_leaf g _ k _ _ i))) ω le s
twinA inverse advisedOperands
def V.divideBy (c : ℕ) : V ℕ := get >>= fun e => match e.late with
  | some (false, older) => V.test (c = 0) <| V.new () >>= fun _ => older.mapM V.new >>= fun older s => V.test s.late.isSome (pure 0)
    { s with late := some (false, older ++ [s.terms]), terms := {}, known := s.known ||| s.pushed, pushed := 0 }
  | _ => inverse.V c 0
theorem den_scalar {e β γ} [Sem β γ] {f : Leaf → β} {c} (h : den ω e 0) (g : ∀ x, den ω x ⟨[], 0, false⟩ → den ω (f x) c) :
    den ω ((define name (arr ; e) : P _) >>= fun x => pure (f x)) (V.new c) := acts fun ω l s z _ _ _ _ m u v => by
  obtain ⟨r, rfl, rfl⟩ := new_ok u; cases v
  obtain ⟨-, p, q, -⟩ := m.plainly (name := name) r (body_among (den_arr (ns := []) (den_onNone (Sem.mono l h))) .zero (by cases z.late.isSome <;> rfl))
  exact ⟨ω, le_rfl, Sem.mono l (g _ (den_held p)), q⟩
@[reducible] def aged : Sem (Leaf × Terms) TermsV := ⟨fun ω p q => den ω p.1 ⟨[], 0, false⟩ ∧ ω.Weighs p.2 q, fun l => .imp (Sem.mono l) (·.mono l)⟩
@[reducible] def scalar : Sem Leaf Unit := ⟨fun ω x _ => den ω x ⟨[], 0, false⟩, Sem.mono⟩
@[denA] theorem den_divideBy {e} (h : den ω e c) : den ω (divideBy e) (V.divideBy c) := den_read fun ω l s z m => by
  replace h := Sem.mono l h; have i n : den ω (inverse e n) (inverse.V c 0) := (den_app (den_app inverse.den h) (den_refl ω n) :)
  have := m.late; generalize s.late = a, z.late = b at *
  obtain @⟨⟨q, older, _ | _⟩, ⟨_, y⟩, ⟨⟩, held, o⟩ | _ := this <;> try exact i _
  refine den_test fun k => @MonadSem.bind _ P _ _ _ _ _ _ _ _ scalar _ _ _ _ _ _ (@den_scalar _ _ _ _ _ _ scalar id _ (k ▸ h) fun _ => id :) fun ω l x _ d => ?_
  let _ := aged
  refine den_bind (den_mapM (α := Leaf × Terms) (β := TermsV) (α' := Leaf × Terms) (β' := TermsV) (fun ω l p t u => den_scalar (f := (·, p.2)) (den_mul (den_leaf d _ l _ _ .nil) (den_leaf u.1 _ le_rfl _ _ .nil)) fun _ v => ⟨v, u.2⟩) (Sem.mono l o))
    fun ω l _ _ o => acts fun ω l' _ _ _ _ _ _ m u v => ?_
  obtain ⟨late, ⟨⟩⟩ := test_ok u; cases v; replace d : den ω x ⟨[], 0, false⟩ := Sem.mono (l.trans l') d
  exact ⟨ω, le_rfl, den_exNat, { m with
    late := .some ⟨rfl, held, List.rel_append (Sem.mono l' o) (.cons ⟨d, m.terms⟩ .nil)⟩, terms := .nil, clean := { m.clean with }, modulus := m.modulus.imp_left (·.trans late)
    known := claimed_one (Graded.mono (den_mul (den_leaf d _ le_rfl _ _ .nil) m.known.2.1) le_rfl (by simp [times, Among])) }⟩
twinA Arr.size Arr.padded Coin.shaped Secret.view Secret.part sendSealed querySealed newTag drawPositions underPrime coinArray coinsByCard constants eqArray eqCoins
twinA newSecret runs rawStrings
/-! ## The binary field -/
twin_structureA ArrE
section
variable {a b : ExE} {x y : ℕ} {i j : Ix} {u : Leaf} {v : LeafV}
@[denA] theorem denE_zero : den ω (0 : ExE) 0 := Graded.number
@[denA] theorem denE_add : den ω a x → den ω b y → den ω (a + b) (x ||| y) := Graded.add
@[denA] theorem denE_mul : den ω a x → den ω b y → den ω (a * b) (times x y) := Graded.mul
@[denA] theorem denE_neg : den ω a x → den ω (-a) x := Graded.neg
@[denA] theorem denE_sub : den ω a x → den ω b y → den ω (a - b) (x ||| y) := fun h g => Graded.add h g.neg
@[denA] theorem denE_upTo {f g} : den ω f g → den ω (ExE.upTo n f) (g ()) := fun h => Graded.upTo fun _ => den_app h trivial
@[denA] theorem denE_total {as xs} : den ω as xs → den ω (totalE as) (largest xs) := Graded.total
@[denA] theorem denE_product {as xs} : den ω as xs → den ω (productE as) (xs.foldr times 0) := Graded.product
@[denA] theorem denE_same : den ω (sameE i j) 0 := Graded.bare rfl nofun
@[denA] theorem denE_onFirst {f : Ix → List Ix → ExE} {g} : den ω f g → den ω (onFirst f) (onFirst g) := fun h _ a _ _ b => by
  cases b; exacts [denE_zero, h _ a _ _ ‹_› _ le_rfl _ _ ‹_›]
@[denA] theorem denE_onNone : den ω a x → den ω (onNone a : List Ix → ExE) (onNone x) := fun h _ a _ _ b => by cases b; exacts [Sem.mono a h, denE_zero]
theorem Graded.view {h : Head} {is k} (e : h.ids ++ h.names.map (·.2) = [k]) (g : x % 2 = 0 → Viewed k) : Graded true ω (.factor h is) x :=
  fun u _ _ m => by cases List.mem_singleton.1 m; exact List.forall_mem_singleton.2 (e ▸ List.forall_mem_singleton.2 (g u))
@[denA] theorem denE_leaf {a : LeafE} (h : den ω a x) : den ω a.entry fun _ => x := fun _ l _ _ _ => Graded.view rfl h
@[denA] theorem denE_power {a : LeafE} (h : den ω a x) : den ω (a.power i) x := Graded.view rfl h
def LeafV.view (v : LeafV) : ℕ := if v.grade = 0 then 0 else top
theorem den_view (k) (h : den ω u v) (lt : k < 8 := by decide) : den ω (LeafE.mk (8 * u.id + k)) v.view := by
  unfold LeafV.view; split; exacts [fun _ => .inr ((show u.id = (8 * u.id + k) / 8 by omega) ▸ held_of h ‹_›), nofun]
@[denA] theorem den_asParities : den ω u v → den ω u.asParities v.view := (den_view 0 ·)
@[denA] theorem den_asWords : den ω u v → den ω u.asWords v.view := (den_view 1 ·)
@[denA] theorem den_asElements : den ω u v → den ω u.asElements v.view := (den_view 2 ·)
@[denA] theorem den_asColumns : den ω u v → den ω u.asColumns v.view := (den_view 3 ·)
@[denA] theorem den_leafBasis : den ω u v → den ω (u.basisAt i j) v.view := fun h => Graded.view rfl (den_view 4 h)
@[denA] theorem den_basisAt : den ω (basisAt i j) 0 := Graded.view rfl fun _ => .inr rfl
@[denA] theorem den_yPower : den ω (yPower i) 0 := Graded.view rfl fun _ => .inr rfl
@[denA] theorem denE_pow {k : CoinE} : den ω k x → den ω (k.pow n) x := Graded.view rfl
@[denA] theorem den_eqAtE {r c} (h : den ω r c) : den ω (eqAtE r i) (c.foldr times 0) := by
  rw [show c = c.mapIdx fun _ x => x from List.ext_getElem (by simp) (by simp)]
  exact Graded.product (forall₂_mapIdx (List.forall₂_map_left_iff.2 h) fun _ _ _ => Graded.view rfl)
@[denA] theorem den_firstE {k : Coin} : den ω u v → den ω (k.firstE u) v.view := fun h => den_view 2 h
@[denA] theorem den_entryE {k : Coin} (h : den ω u v) : den ω (k.entryE u) fun _ => v.view := fun _ l _ _ _ => by
  unfold Coin.entryE Coin.entry; split <;> exact Graded.view rfl (den_view 2 h)
@[denA] theorem den_defineWords {a b} (h : den ω a b) : den ω (defineWords name a)
    (V.test (b.entry (b.shape.map fun _ => ()) = 0) (V.new ⟨b.shape ++ [2], 0, false⟩)) := den_test fun k => counts fun ω le s _ m r =>
  have e : a.shape = b.shape := den_eq h.1
  have := m.remember (name := name) (a := ⟨a.shape, a.entry⟩) (field := 1) (step := fun id vs ts => .ghost id (.sum vs ts)) r nofun fun _ =>
    held_under (kept (h.2.1 _ le _ _ (den_blank (l := b.shape) (by simp [e])) (by rw [k]) _))
  ⟨e ▸ den_held this.1, this.2.1⟩
end
twinA productOfE defineE sendE bitsE eqE drawE coinE coinsE
/-! ## Words -/
instance : Plain Stride := {}
instance : Plain Chunks := {}
instance : Plain Paged := {}
instance : Plain Circuit := {}
@[denA] theorem den_maskEntry {n} : den ω (maskEntry n) fun _ => top := fun _ _ _ _ _ => nofun
@[denA] theorem den_firstWord : den ω (firstWord name n) V.fail := den_never
twin_pageA Protocol.Hiding.Words
end Readable.Advised
