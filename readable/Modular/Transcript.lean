-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for the steps of a late claim. -/
import Modular.Tags
import Dyadic.Body
import Direct.Choices
noncomputable section
namespace Readable.Direct.Mod
open KL Script
variable [Setting] {ω ω' : World} {name : String} {shape : List ℕ} {n : ℕ} {narrow : Bool} {a : Arr} {b : ArrV} {e : Ex} {c : F} {x : Secret} {y : SecretV}
  {α β γ : Type} {s s' : Transcript} {st : State}
theorem Sums.mono {ws w} (h : Sums ω ws w) (le : ω ≤ ω') : Sums ω' ws w := h.imp fun _ => .imp_left (Sem.mono le)
theorem Inner.mono {z} (h : Inner ω s st z) (le : ω ≤ ω') : Inner ω' s st z :=
  ⟨h.late, ⟨h.q.1, h.q.2.1, le.2.2.1 _ h.q.2.2.1, fun x m => h.q.2.2.2 x (le.2.1 x m)⟩, h.known.imp fun _ => .imp_left (Sem.mono le), (h.terms · |>.mono le),
    h.older.imp fun _ g => ⟨g.1, g.2.1, g.2.2.imp fun _ _ u => ⟨Sem.mono le u.1, (u.2 · |>.mono le)⟩⟩, h.shape⟩
theorem blank {t} (h : Direct.Means ω (outer s) t) : (st.with t).outer = t := by
  obtain ⟨l, d, e⟩ := h.known; cases d
  have := Finsupp.ext (g := 0) fun k => h.none (k := k) rfl; have := funext h.reached
  obtain ⟨⟩ := t; dsimp only at *; subst_vars; rfl
/-- m' does to the rest of the transcript what m does, which leaves the late claim alone. -/
def Beside (m m' : P α) : Prop := ∀ s a s', s.late.any (fun x => x.q.id = Setting.number ∧ x.third = false) → m s = .ok a s' → m' (outer s) = .ok a (outer s') ∧
  s'.late = s.late ∧ s'.modulus = s.modulus ∧ s'.work = s.work ∧ s'.known = s.known ∧ s'.terms = s.terms
theorem outward [Direct.Sem α β] [Sem α γ] {m m' : P α} {v : Direct.V β} (f : β → γ) (h : Direct.den ω m' v) (e : Beside m m')
    (g : ∀ ω (a : α) b, Direct.den ω a b → den ω a (f b)) : den ω m (fun k s => v (fun b t => k (f b) (s.with t)) s.outer : V γ) := by
  rintro ω le s st a s' k last result ⟨m, z, i⟩ run go
  obtain ⟨r, e₁, e₂, e₃, e₄, e₅⟩ := e s a s' (i.late.1 ▸ decide_eq_true ⟨i.q.1, i.shape.2⟩) run
  exact h ω le (outer s) _ a (outer s') _ last result m r fun _ l _ _ d n => have i := i.mono l
    go _ l _ _ (g _ _ _ d) ⟨(blank n).symm ▸ n, z, e₁ ▸ e₂ ▸ e₃ ▸ i.late, i.q, e₄ ▸ i.known, e₅ ▸ i.terms, i.older, i.shape⟩
theorem plainly [Direct.Sem α α] [Sem α α] [Direct.Same α] [Same α] {m : P α} {v : Direct.V α} (h : Direct.den ω m v) (e : Beside m m) :
    den ω m (fun k s => v (fun b t => k b (s.with t)) s.outer : V α) := outward id h e fun _ _ _ d => Same.iff.2 (Direct.Same.iff.1 d)
macro "beside" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  intro s a s' late run
  refine ⟨by_contra fun no => ?_, ?_⟩ <;> (try ran [$ds,*] at no) <;> ran [$ds,*] at run <;> (try casesm* _ ∧ _) <;> subst_vars
  · exact no (by (try constructorm* _ ∧ _) <;> first | assumption | rfl)
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩))
theorem acts [Sem α β] {m : P α} {v : V β} (h : ∀ ω', ω ≤ ω' → ∀ s st a s', Means ω' s st → m s = .ok a s' → s'.script = s.script ∧
    ∃ b st', den ω' a b ∧ Means ω' s' st' ∧ ∀ k, v k st = k b st') : den ω m v :=
  fun ω' le s st a s' k _ _ means run go => by
    obtain ⟨e, b, st', d, n, u⟩ := h ω' le s st a s' means run
    exact u k ▸ e ▸ go _ le_rfl _ _ d n
theorem den_congr [Sem α β] {m m' : P α} {v : V β} (h : den ω m' v) (e : ∀ ω s st, Means ω s st → m s = m' s) : den ω m v :=
  fun _ le _ _ _ _ _ _ _ means run => h _ le _ _ _ _ _ _ _ means (e _ _ _ means ▸ run)
theorem den_read [Sem α β] {f : Transcript → P α} {v : V β} (h : ∀ ω', ω ≤ ω' → ∀ s st, Means ω' s st → ∃ w, den ω' (f s) w ∧ ∀ k, v k st = w k st) :
    den ω (get >>= f) v := fun ω' le s st _ _ k _ _ means run go => let ⟨_, d, e⟩ := h ω' le s st means; e k ▸ d _ le_rfl _ _ _ _ _ _ _ means run go
theorem Means.parameters (m : Means ω s st) : s.toParameters = lateParameters := by
  obtain ⟨m, _, i⟩ := m; rw [lateParameters, ← m.parameters]; simp only [outer, Nat.sub_add_cancel i.late.2.2]
theorem den_named [Sem α β] {f : ℕ → P α} {v : V β} (h : ∀ ω', ω ≤ ω' → ∀ n, den ω' (f n) v) : den ω (fresh >>= f) v := by
  rintro ω le s st a s' k last result ⟨m, z, i⟩ run
  ran [fresh] at run
  exact h _ le _ _ le_rfl { s with count := s.count + 1 } st _ _ _ _ _ ⟨m.fresh (m.count.1.trans s.count.le_succ), z, { i with }⟩ run.2

@[denM] theorem den_throw [Sem α β] : den ω (EStateM.throw name : P α) V.fail := by intro _ _ _ _ _ _ _ _ _ _ run; cases run
@[denM] theorem den_parameters : den ω parameters (pure lateParameters) := acts fun _ _ _ _ _ _ m run => by
  cases run; exact ⟨rfl, _, _, m.parameters, m, fun _ => rfl⟩
@[denM] theorem den_cards : den ω cards (pure Setting.parameters.cards) := plainly Direct.den_cards (by beside [cards])
@[denM] theorem den_choice : den ω (choice name) V.choice := plainly Direct.den_choice fun s _ _ _ run => by
  simp only [choice, ok_bind, ok_get, and_assoc, exists_and_left, exists_eq_left', show (outer s).choices = s.choices from rfl] at run ⊢; revert run
  rcases s.choices[name]? with _ | _ | _ <;> rintro ⟨⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
def V.choicesOf : V (List (List ℕ)) := V.choice >>= fun l => pure (Denumerable.ofNat _ l.sum)
@[denM] theorem den_choicesOf : den ω (choicesOf name) V.choicesOf := plainly Direct.den_choicesOf (by beside [choicesOf])
@[denM] theorem den_setChoices {l} : den ω (setChoices name l) (pure ()) := plainly Direct.den_setChoices (by beside [setChoices])
@[denM] theorem den_require {t : Bool} : den ω (require t name) (V.require t) := plainly Direct.den_require (by beside [id])
@[denM] theorem den_fresh : den ω fresh V.fresh := plainly Direct.den_fresh (by beside [fresh])
@[denM] theorem den_send {u v} : den ω u v → den ω (send name shape narrow u) (V.send shape narrow v) := fun h ω le s st a s' k last result m => by
  have ⟨z, i⟩ := m.2; have h : Records ω u.record v := Sem.mono le h
  refine outward (m' := send name shape narrow (u.modulo (some ⟨Setting.number, []⟩))) LeafV.of (Direct.den_send ?_) (fun s a s' late run => ?_)
    (fun _ _ _ => den_of) ω le_rfl s st a s' k last result m
  · cases u <;> cases v <;> first | exact h | exact h.elim | exact ⟨trivial, i.q.1 ▸ i.q.2.2⟩
  obtain ⟨y, e, n⟩ := (Option.any_eq_true ..).1 late
  have : (u.modulo (s.late.map (·.q))).record = ((u.modulo (some ⟨Setting.number, []⟩)).modulo none).record := by
    rw [e, ← (of_decide_eq_true n).1]; cases u <;> rfl
  have plain : s.late.any (·.third) = (outer s).late.any (·.third) := e ▸ (of_decide_eq_true n).2
  ran [send, this, plain] at run; obtain ⟨c, rfl, rfl⟩ := run
  exact ⟨by_contra fun no => by ran [send] at no; exact no ⟨c, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem den_think {a : α} {f} : den ω (hint name a) (V.think f) := plainly Direct.den_hint (by rintro _ _ _ _ ⟨⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
theorem den_hint {a : α} {f} : den ω (hint name a) (V.ghost f) := den_think
inheritM Cover.masked Cover.bare
@[denM] theorem den_foretell {key} : den ω (foretell key shape) (V.foretell key shape) := plainly Direct.den_foretell (by beside [foretell])
@[denM] theorem den_given {u} : den ω (given name shape u) (V.given shape u) := outward LeafV.of (Direct.den_given (name := name)) (fun s _ _ _ run => by
  refine ⟨by_contra fun no => ?_, ?_⟩ <;> (try ran [given, parameters, listData, show (outer s).data = s.data from rfl] at no) <;>
    ran [given, parameters, listData] at run <;> generalize s.data.find? _ = e at * <;> casesm* _ ∧ _ <;> subst_vars <;> cases e
  all_goals first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact no ⟨‹_›, ‹_›, rfl, rfl⟩) fun _ _ _ => den_of
theorem den_newTag (u) : den ω newTag (V.newTag u) := by
  let _ : Direct.Sem Tag TagV := Sem.out Tag
  refine outward (m := newTag) (m' := newTag) (v := Direct.V.fresh >>= fun n => pure ⟨some n, u⟩) id (fun _ _ _ _ _ _ _ _ _ m run go => ?_) (by beside [newTag, fresh]) fun _ _ _ => id
  exact tagged_by { p := 0, mod := Function.update 0 Setting.q u } m run fun _ l i _ e n =>
    go _ l ⟨i, u⟩ _ (by rw [e.1]; exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨_, e.2, Function.update_self ..⟩⟩) n
theorem den_know {P} (h : ∀ x, ω.has x → P) : den ω (pure () : Readable.P Unit) (V.know P) := plainly (Direct.den_know h) (by beside [id])
@[denM] theorem den_toss : den ω (toss n) V.toss := plainly Direct.den_toss (by beside [toss])
@[denM] theorem den_newWork : den ω (newWork n) (V.newWork n) := plainly Direct.den_newWork (by beside [newWork, toss])
@[denM] theorem den_work {past} : den ω (work n past) (V.work n past) := den_read fun _ _ s st m => ⟨_, den_ite (den_pure rfl) den_newWork, fun k => by
  rw [V.work, show s.unread = st.unread from m.1.unread.2.2.1, show s.opened = st.opened from m.1.unread.2.2.2]; split <;> rfl⟩
@[denM] theorem den_strings {use risk} : den ω (strings n use risk) (V.strings n risk) := by
  let _ : Sem (Coin × Leaf) (Direct.CoinV × Direct.LeafV) := .of _
  have both (use) : den ω (do let k ← newRun n use (8 * risk); let x ← made "late coins" k (.late n); pure (k, x)) _ := outward id
    (Direct.den_bind den_newRun fun _ _ _ _ u => Direct.den_bind (den_made (name := "late coins") u) fun _ l _ _ v => Direct.den_pure (Direct.den_pair (Direct.Sem.mono l u) v))
    (by beside [newRun, made]) fun _ _ _ => id
  refine den_congr (Eq.subst ?_ (den_bind (both (if let .coins line := use then .strings line else use)) (f := fun a => pure ⟨(a.1.name.1, 8 * a.2.id), n⟩) (g := fun b => pure ⟨n, b.1.raw, (LeafV.of b.2 [·])⟩)
    fun _ _ a _ d => den_pure ⟨rfl, .inr ⟨trivial, by simpa using d.2.2.1.2.1, fun z m => funext fun i => ?_⟩⟩)) fun _ s _ ⟨_, _, i⟩ => ?_
  · refine funext₂ fun k s => if_ctx_congr .rfl (fun c => congrArg _ (funext fun x => (if_pos ⟨c.1, by simp [Made.fits, c.1]⟩).trans ?_)) fun _ => rfl
    refine congrArg (k ⟨n, x, ·⟩ s) (funext fun i => ?_)
    simp only [id, LeafV.of, Made.val, Made.shape, clip, List.forall₂_cons, List.Forall₂.nil, and_true, show i ≤ n - 1 ↔ i < n by omega]; split; swap; · simp
    rw [← Int.cast_natCast (R := ZMod prime), RulesKit.least_cast (by omega) (by unfold lateCoin; omega), Int.cast_natCast]; rfl
  · exact (RulesKit.ints_int ..).trans (by rw [d.2.2.2 z m]; rfl)
  · show (match s.late with | some x => _ | _ => _ : P Coin) s = _
    simp only [i.late.1, i.shape.2, bind_assoc, pure_bind]; cases use <;> rfl
@[denM] theorem den_coins {apart risk} : den ω (coins n apart risk) (V.coins n risk) := by
  have rest {ω} : den ω (if apart then (do strings n (.coins (← fresh)) risk) else do
      let line ← (← get).sharedLine.getDM fresh; modify fun s => { s with sharedLine := line }; strings n (.coins line) risk : P Coin) (V.strings n risk) := by
    split; · exact den_named fun _ _ _ => den_strings
    have line {ω} (l : ℕ) : den ω (do modify fun s => { s with sharedLine := l }; strings n (.coins l) risk : P Coin) (V.strings n risk) :=
      fun _ le s _ _ _ _ _ _ ⟨m, z, i⟩ run => den_strings _ le { s with sharedLine := l } _ _ _ _ _ _ ⟨{ m with }, z, { i with }⟩ (by ran [id] at run; exact run)
    exact den_read fun _ _ s _ _ => ⟨_, by cases s.sharedLine; exacts [den_named fun _ _ => line, line _], fun _ => rfl⟩
  have tail {ω} := den_read (ω := ω) (f := fun s => work s.work false >>= fun _ => _) fun _ _ s _ m =>
    ⟨_, by rw [show s.work = _ from congrArg (·.work) m.parameters]; exact den_bind den_work fun _ _ _ _ _ => rest, fun _ => rfl⟩
  intro ω le s st a s' k last result m run go
  simp only [coins] at run
  replace run : (ite _ _ _ : P Coin) s = _ := run
  split at run; swap; · exact .any [] (tail _ le _ _ _ _ _ _ _ m run go)
  obtain ⟨_, _, r, run⟩ := ok_bind.1 run
  obtain ⟨_, r, -⟩ := ok_map.1 (show (_ <$> choice _) s = _ from r)
  obtain ⟨_, rfl⟩ := choice_ok r
  have := den_bind (ω := ω) (den_newWork (n := s.work)) (fun _ _ _ _ _ => tail) _ le_rfl _ st _ _ k _ _ (by exact ⟨{ m.1 with }, m.2.imp fun _ i => { i with }⟩) run go
  rw [show s.work = _ from congrArg (·.work) m.parameters] at this
  exact .any [0] (by simp [bind, V.newWork, V.work] at this ⊢; exact this)
def V.point (n : ℕ) (apart : Bool) (risk := degreeRisk 1) : V (List CoinV) := if apart then
    V.work lateParameters.work false >>= fun _ => (List.range n).mapM fun _ => V.strings 1 risk
  else (List.range n).mapM fun _ => V.coins 1 risk
@[denM] theorem den_point {apart risk} : den ω (point n apart risk) (V.point n apart risk) := by
  unfold point V.point; cases apart
  · exact den_mapM (fun _ _ _ _ _ => den_coins) (den_refl _ (List.range n))
  · exact den_read fun _ _ s _ m => ⟨_, by
      rw [show s.work = _ from congrArg (·.work) m.parameters]
      exact den_bind den_work fun _ _ _ _ _ => den_named fun _ _ _ => den_mapM (fun _ _ _ _ _ => den_strings) (den_refl _ (List.range n)), fun _ => rfl⟩
@[denM] theorem den_inClass : den ω inClass (pure classed) := plainly Direct.den_inClass (by beside [inClass])
def V.classOnly (v : V β) : V β := if classed then v else V.fail
@[denM] theorem den_classOnly [Sem α β] {m : P α} {v : V β} (h : den ω m v) : den ω (classOnly m) (V.classOnly v) :=
  den_bind (M := P) (g := fun b => if b then v else V.fail) den_inClass fun _ le _ _ e => by cases e; exact den_ite (Sem.mono le h) den_throw
@[denM] theorem den_notLate [Sem α β] {m : P α} : den ω (notLate m) V.fail := by
  rintro _ _ s _ _ _ _ _ _ ⟨-, _, i⟩ run; ran [notLate, i.late.1, Option.isNone_some] at run
@[denM] theorem den_newPending : den ω (newPending shape) V.fail := by
  rintro _ _ s _ _ _ _ _ _ ⟨-, _, i⟩ run; ran [newPending, i.late.1, Option.isNone_some] at run
theorem ArrV.residue_of : b.residue = .of b.residue.held := by
  refine congrArg (LeafV.mk ⟨_, ·⟩ _ _) (funext fun l => ?_)
  have := (clip (tops b.shape) b l).val_lt; have := q_odd.2
  simp only [LeafV.held, residue]
  rw [← Int.cast_natCast (R := ZMod prime), RulesKit.least_cast (by omega) (by omega), Int.cast_natCast, ZMod.natCast_zmod_val]
@[denM] theorem den_define : den ω a b → den ω (define name a) (V.define b) := fun h => by
  rintro ω le s st _ s' k last result ⟨m, z, i⟩ run go
  obtain ⟨p, apart, q, r⟩ := body_whole m.level (Sem.mono le h).2
  have val x (u : ω.has x) : (Ghost.residue z.q.id a.body.1 ((unmasked classed a.body.2).map asIntegers)).val x.τ = b.residue.raw := by
    have := r x u
    simp only [Ghost.val]; rw [i.q.2.2.2 x u]
    refine (congrArg (fun v : Values => clip _ fun l => ((v l).val : Direct.F)) this).trans (funext fun l => ?_)
    simp only [Ghost.shape, p, h.1, ArrV.residue, clip]; split <;> simp
  have four := i.q.2.1
  have is vs ts : sumIn z.q.id vs ts = .residue z.q.id vs (ts.map asIntegers) := by unfold sumIn; split <;> first | rfl | omega
  ran [define, i.late.2.1, is] at run; obtain ⟨rfl, rfl⟩ := run
  obtain ⟨id, e, u⟩ | u := remembered (w := s.toWritten) (field := z.q.id) (a := a) (name := name)
    (step := fun id vs ts => .ghost id (.residue z.q.id vs (ts.map asIntegers))) m.plain.2.2.2.2 (by have := i.q.2.1; omega) <;> rw [u] at go
  · have := m.late _ _ _ _ (by omega) e; rw [is] at this
    exact go _ le_rfl _ _ ⟨⟨h.1, ⟨this.1, this.2.1, nofun⟩, fun x t => (this.2.2 x t).trans (val x t)⟩, ArrV.residue_of⟩ ⟨m, z, i⟩
  have n := (m.quiet (.ghost s.script.computed (.residue z.q.id a.body.1 ((unmasked classed a.body.2).map asIntegers)))
    (names := s.names.push (s.script.computed, name)) rfl).shows (id := s.script.computed) (v := b.residue.raw) (sealed := false) (by simp)
  have two := i.q.2.1
  refine .ghost (fun _ j e => ?_) (by simp [Fact.told, Ghost.plain, apart]) (fun _ => val) (Plays.of (go _ (ω.le_and ..) _ _ ⟨h.1 ▸ den_shown (computed_itself _),
    ArrV.residue_of⟩ ⟨{ n with defined vs ts id e := ?_, binary vs ts id e := ?_, late q vs ts id l e := ?_ }, z, { i.mono (ω.le_and ..) with }⟩))
  · obtain rfl | e := List.mem_cons.1 e; exacts [i.q.2.2.1, q j e]
  all_goals replace e : (s.defined.insert _ _)[_]? = _ := e; rw [Std.HashMap.getElem?_insert] at e; split at e
  pick_goal 5; · cases e; cases beq_iff_eq.1 ‹_›; exact ⟨computed_itself s.script, .inr (.head _), fun x t => is .. ▸ t.2.trans (val x t.1).symm⟩
  exacts [by simp at *; omega, n.defined _ _ _ e, by simp at *; omega, n.binary _ _ _ e, n.late _ _ _ _ l e]
@[denM] theorem den_feed {x s : Leaf} {y} : den ω x y → den ω (feed x s) (pure y) := fun h =>
  h.2 ▸ outward (m := monadLift (feed x s)) LeafV.of (Direct.den_feed h.1) (by beside [feed]) fun _ _ _ => den_of
@[denM] theorem den_addKnown : den ω e c → den ω (addKnown e) (V.addKnown c) := fun h => acts fun _ le _ _ _ _ ⟨m, z, i⟩ run => by
  cases run; obtain ⟨l, d, e⟩ := i.known
  exact ⟨rfl, _, _, by exact rfl, by exact ⟨m, z, { i with known := ⟨l ++ [c], List.concat_eq_append ▸ den_push (y := ⟨l⟩) d (Sem.mono le h), by simp [e]⟩ }⟩, fun _ => rfl⟩
@[denM] theorem den_fixed : den ω x y → den ω (fixed x) (V.fixed y) := fun h =>
  plainly (m := fixed ⟨x.key, [], id, 0⟩) (Direct.den_fixed (y := ⟨y.key, [], id, 0⟩) ⟨h.1, rfl, fun _ _ _ _ => id, rfl⟩) (by beside [fixed])
@[denM] theorem den_claim {w v u} : den ω x y → den ω w v → den ω (claim x w n u) (V.claim y v n u) := fun h g => by
  rw [claim, seqRight_eq_bind]
  refine den_bind (den_fixed h) fun _ l _ _ _ => acts fun _ le _ _ _ _ ⟨m, z, i⟩ run => ?_
  cases run
  refine ⟨rfl, _, _, rfl, ?_, fun _ => rfl⟩
  refine ⟨m, z, { i with terms j := ?_ }⟩
  obtain ⟨p, d, e⟩ := i.terms j
  simp only [Assoc.getD, Assoc.get?_alter, h.1] at d ⊢; split
  · subst j; exact ⟨p ++ [fun z => v (y.entry z)], by simpa [Function.comp_def] using den_append d (.cons (Sem.mono (l.trans le) (den_comp g h.2.2.1)) .nil), by simp [e]⟩
  · exact ⟨p, d, by simp [e, Finsupp.single_eq_of_ne ‹_›]⟩
@[denM] theorem den_weightsOn : den ω x y → den ω (weightsOn x shape n) (V.weightsOn y shape n) := fun h => acts fun _ le _ _ _ _ ⟨m, z, i⟩ run => by
  cases run; obtain ⟨p, d, e⟩ := i.terms (y.key, n); rw [h.1]
  refine ⟨rfl, _, _, by exact ⟨rfl, fun _ l _ _ g => by dsimp only; exact e _ ▸ den_total (den_map (fun _ l' _ _ f => den_app f fun _ l'' _ _ => den_sameAll (Sem.mono (l'.trans l'') g)) (Sem.mono l d))⟩,
    ?_, fun _ => rfl⟩
  refine ⟨m, z, { i with terms j := ?_ }⟩
  simp only [Assoc.getD, Assoc.get?_erase]; split
  · subst j; exact ⟨[], .nil, by simp⟩
  · rw [Finsupp.erase_ne ‹_›]; exact i.terms j
theorem den_numbered (h : den ω e c) : den ω (monadLift (define name (arr ; e)) : P Leaf) (pure (number c)) := den_define (den_arr (den_onNone h))
theorem den_entry {x : Leaf} {y} (h : den ω x y) : den ω (x []) (y []) := den_app (den_leaf h) .nil
@[denM] theorem den_absorb : den ω absorb V.absorb := by
  refine den_read fun _ _ s st ⟨_, _, i⟩ => let ⟨l, d, e⟩ := i.known; ⟨_, den_bind (M := P) (g := fun y k st => k y { st with known := y [] })
    (den_numbered (den_total d)) fun _ _ _ y g => acts fun _ le _ _ _ _ ⟨m, z, i⟩ run => ?_, fun k => by rw [e]; rfl⟩
  cases run; exact ⟨rfl, _, _, by exact Sem.mono le g, by exact ⟨m, z, { i with known := ⟨[y []], .cons (den_entry (Sem.mono le g)) .nil, by simp⟩ }⟩, fun _ => rfl⟩
@[denM] theorem den_takeKnown : den ω takeKnown V.takeKnown := by
  rw [takeKnown, seqLeft_eq_bind]
  refine den_bind (g := fun y k st => k y { st with known := 0 }) den_absorb fun _ _ _ y g => acts fun _ le _ _ _ _ ⟨m, z, i⟩ run => ?_
  cases run; exact ⟨rfl, _, _, by exact Sem.mono le g, by exact ⟨m, z, { i with known := ⟨[], .nil, rfl⟩ }⟩, fun _ => rfl⟩
@[denM] theorem den_hasAdvice : den ω hasAdvice (pure false) := acts fun _ _ _ _ _ _ m run => by
  cases run; exact ⟨rfl, _, _, let ⟨_, i⟩ := m.2; by rw [i.late.1]; exact Bool.and_false _, m, fun _ => rfl⟩
@[denM] theorem den_advisedOperands : den ω advisedOperands (pure []) := den_congr (den_pure den_nil) fun _ s _ ⟨_, _, i⟩ => by
  show (if (s.advice && s.late.isNone) then _ else _ : P _) s = _
  rw [i.late.1, Option.isNone_some, Bool.and_false, if_neg nofun]
@[denM] theorem den_absorbKnown : den ω absorbKnown (pure ()) := den_congr (m' := absorb >>= fun _ => pure ())
  (den_bind (g := fun _ => pure ()) den_absorb fun _ _ _ _ _ => den_pure rfl) fun _ s _ ⟨_, _, i⟩ => by
    show (if (s.advice && s.late.isNone) then _ else _ : P Unit) s = _
    rw [i.late.1, Option.isNone_some, Bool.and_false, if_neg nofun]; simp [Functor.discard, Functor.mapConst]; rfl
@[denM] theorem den_divideBy : den ω e c → den ω (divideBy e) (V.divideBy c) := fun h => den_read fun ω le s st ⟨_, z, i⟩ => by
  obtain ⟨l, gains, aged, all⟩ := i.older
  let _ : Sem Terms (ℕ × ℕ →₀ (Values → F)) := ⟨fun ω a b => ∀ k, Sums ω (a.getD k #[]).toList (b k), fun l h k => (h k).mono l⟩
  let fin (x : LeafV) (l : List (LeafV × (ℕ × ℕ →₀ (Values → F)))) : V F := fun k t => k 1
    { t with known := x [] * t.known, terms := 0, aged := (l.map fun y => y.1 [] • y.2).sum + x [] • t.terms, gains := l.map (·.1) ++ [x] }
  refine ⟨pure (number c) >>= fun x => l.mapM (fun y => pure (number (x [] * y.1 [])) >>= fun u => pure (u, y.2)) >>= fin x, ?_, fun k => ?_⟩
  · rw [i.late.1]; dsimp only; rw [if_neg (by simp [i.shape.2])]
    refine den_bind (den_numbered (Sem.mono le h)) fun _ l₁ _ x d => den_bind (den_mapM (α := Leaf × Terms) (fun _ l₂ _ _ g => den_bind (den_numbered (den_mul
      (den_entry (Sem.mono l₂ d)) (den_entry g.1))) fun _ l₃ _ _ u => den_pure (den_pair u (Sem.mono l₃ g.2))) (Sem.mono l₁ all))
      fun _ l₂ _ o g => acts fun _ l₃ _ t _ _ ⟨m, y, j⟩ run => ?_
    cases run; obtain ⟨p, u, v⟩ := j.known; have d := Sem.mono (l₂.trans l₃) d
    have : y.q = z.q := congrArg₂ Leaf.mk (j.q.1.trans i.q.1.symm) (j.shape.1.trans i.shape.1.symm)
    refine ⟨rfl, _, _, den_one, ?_, fun _ => rfl⟩
    exact ⟨m, _, ⟨rfl, this ▸ j.late.2⟩, this ▸ j.q, ⟨[_], .cons (den_mul (den_entry d) (den_total u)) .nil, by simp [v]⟩, fun _ => ⟨[], .nil, fun _ => rfl⟩,
      ⟨o ++ [(x, t.terms)], by simp, by simp, List.rel_append (Sem.mono l₃ g) (.cons ⟨d, j.terms⟩ .nil)⟩, i.shape⟩
  · simp only [pure_bind, List.mapM_pure, fin, V.divideBy, State.scale, ← gains, ← aged, show ∀ c, number c [] = c from fun _ => rfl]
    simp [bind, pure, Function.comp_def, List.smul_sum, mul_smul, show ∀ c, number c [] = c from fun _ => rfl]
theorem Inner.gains {z} (i : Inner ω s st z) : den ω (z.older.map (·.1)) st.gains := let ⟨_, e, _, h⟩ := i.older
  e ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.imp fun _ _ => And.left))
@[denM] theorem den_lateFactors : den ω lateFactors V.lateFactors := acts fun _ _ _ _ _ _ m run => by
  cases run; exact ⟨rfl, _, _, let ⟨_, i⟩ := m.2; by rw [i.late.1]; exact .some i.gains, m, fun _ => rfl⟩
@[denM] theorem den_since : den ω (since n) (V.since n) := acts fun _ _ _ _ _ _ m run => by
  cases run; refine ⟨rfl, _, _, ?_, m, fun _ => rfl⟩
  obtain ⟨z, i⟩ := m.2; have := den_elim (den_get? (n := n) i.gains) den_one fun _ _ _ _ => den_entry
  rw [List.getElem?_map] at this; rw [i.late.1, Option.bind_some]; revert this; cases z.older[n]? <;> exact id
@[denM] theorem den_gatherAges : den ω gatherAges V.gatherAges := acts fun ω _ s st _ _ ⟨m, z, i⟩ run => by
  cases run; beta_reduce; rw [i.late.1]; obtain ⟨l, gains, aged, all⟩ := i.older
  refine ⟨rfl, _, _, rfl, ?_, fun _ => rfl⟩
  refine ⟨m, _, ⟨rfl, i.late.2⟩, i.q, i.known, fun k => ?_, ⟨l.map (·.1, 0), by simpa [Function.comp_def] using gains, by simp [Function.comp_def],
    List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (all.imp fun _ _ u => ⟨u.1, fun _ => ⟨[], .nil, fun _ => rfl⟩⟩))⟩, i.shape⟩
  have old : Sums ω (z.aged k) (st.aged k) := by
    rw [← aged, Late.aged]; clear gains aged; generalize z.older = o at all
    induction all with
    | nil => exact ⟨[], .nil, fun _ => rfl⟩
    | cons u _ ih =>
      obtain ⟨p, d, e⟩ := u.2 k; obtain ⟨p', d', e'⟩ := ih
      exact ⟨_, den_append (den_map (fun _ l _ _ g _ l' _ _ f => den_mul (den_entry (Sem.mono (l.trans l') u.1)) (den_app (Sem.mono l' g) f)) d) d',
        fun y => by simp [← e, e', Function.comp_def, List.sum_map_mul_left]⟩
  have get (f : ℕ × ℕ → Array ((List Ix → Ex) → Ex)) (keys : List (ℕ × ℕ)) (no : k ∉ keys → f k = #[]) : (Assoc.mk (keys.map fun j => (j, f j))).getD k #[] = f k := by
    induction keys with
    | nil => exact (no nofun).symm
    | cons j keys ih => by_cases e : k = j <;> simp_all [Assoc.getD, Assoc.get?_def, List.lookup_cons, beq_false_of_ne]
  have off (T : Terms) (no : k ∉ T.keys) : T.getD k #[] = #[] := by
    refine congrArg (Option.getD · _) (let _ : BEq (ℕ × ℕ) := instBEqOfDecidableEq; List.lookup_eq_none_iff.2 fun p u => ?_)
    simpa [bne] using fun e : k = p.1 => no (List.mem_map.2 ⟨p, u, e.symm⟩)
  obtain ⟨p, d, e⟩ := i.terms k; obtain ⟨p', d', e'⟩ := old
  dsimp only [Option.elim]; rw [get _ _ fun no => ?_]
  · exact ⟨_, by simpa using den_append d d', fun y => by simp [e, e']⟩
  · simp only [List.mem_eraseDups, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at no
    rw [off _ no.1, Late.aged, List.flatMap_eq_nil_iff.2 fun q u => by simp [off _ (no.2 q u)]]; rfl
@[denM] theorem den_twoPower {i : Ix} : den ω i n → den ω (twoPower i) (2 ^ n) := fun h =>
  reads.2 (.factor ⟨.inl trivial, .inr (by simp [Head.ids, Head.names, under, whole])⟩ (.cons h .nil) fun z m => by simp [overZ, whole, ints, isMask])
@[denM] theorem den_halfPower {i : Ix} : den ω i n → den ω (halfPower i) (oneHalf ^ n) := fun h =>
  reads.2 (.factor ⟨.inl trivial, .inr (by simp [Head.ids, Head.names, under, whole])⟩ (.cons h .nil) fun z m => by simp [overZ, whole, ints, isMask])
inheritM digits
twinM Arr.size Arr.padded Coin.shaped productOf Secret.view Secret.part coinArray coinsByCard constants eqArray eqCoins newSecret
end Readable.Direct.Mod
