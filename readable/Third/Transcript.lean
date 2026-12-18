-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for the steps over G. -/
import Third.Assoc
import Direct.Choices
noncomputable section
namespace Readable.Direct.Thd
open KL Script
variable [Setting] {ω ω' : World} {name : String} {shape : List ℕ} {n : ℕ} {narrow : Bool} {a : Arr} {b : ArrV} {e : Ex} {c : F} {x : Secret} {y : SecretV}
  {α β γ : Type} {s s' : Transcript} {st : State}
theorem Sums.mono {ws w} (h : Sums ω ws w) (le : ω ≤ ω') : Sums ω' ws w := h.imp fun _ => .imp_left (Sem.mono le)
theorem Inner.mono (h : Inner ω s st) (le : ω ≤ ω') : Inner ω' s st :=
  { h with known := h.known.imp fun _ => .imp_left (Sem.mono le), terms := (h.terms · |>.mono le) }
theorem blank {t} (h : Direct.Means ω (outer s) t) : (st.with t).outer = t := by
  obtain ⟨l, d, e⟩ := h.known; cases d
  have := Finsupp.ext (g := 0) fun k => h.none (k := k) rfl; have := funext h.reached
  obtain ⟨⟩ := t; dsimp only at *; subst_vars; rfl
/-- m' does to the rest of the transcript what m does, which leaves G's claim alone. -/
def Beside (m m' : P α) : Prop := ∀ s a s', InThird s → m s = .ok a s' → m' (outer s) = .ok a (outer s') ∧
  s'.late = s.late ∧ s'.modulus = s.modulus ∧ s'.work = s.work ∧ s'.known = s.known ∧ s'.terms = s.terms
theorem outward [Direct.Sem α β] [Sem α γ] {m m' : P α} {v : Direct.V β} (f : β → γ) (h : Direct.den ω m' v) (e : Beside m m')
    (g : ∀ ω (a : α) b, Direct.den ω a b → den ω a (f b)) : den ω m (fun k s => v (fun b t => k (f b) (s.with t)) s.outer : V γ) := by
  rintro ω le s st a s' k last result ⟨m, i⟩ run go
  obtain ⟨r, e₁, e₂, e₃, e₄, e₅⟩ := e s a s' i.late run
  exact h ω le (outer s) _ a (outer s') _ last result m r fun _ l _ _ d n => have i := i.mono l
    go _ l _ _ (g _ _ _ d) ⟨(blank n).symm ▸ n, ⟨e₁.trans i.late.1, e₂.trans i.late.2⟩, e₃.trans i.work, e₄ ▸ i.known, e₅ ▸ i.terms⟩
theorem plainly [Direct.Sem α α] [Sem α α] [Direct.Same α] [Same α] {m : P α} {v : Direct.V α} (h : Direct.den ω m v) (e : Beside m m) :
    den ω m (fun k s => v (fun b t => k b (s.with t)) s.outer : V α) := outward id h e fun _ _ _ d => Same.iff.2 (Direct.Same.iff.1 d)
macro "besideT" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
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
theorem den_named [Sem α β] {f : ℕ → P α} {v : V β} (h : ∀ ω', ω ≤ ω' → ∀ n, den ω' (f n) v) : den ω (fresh >>= f) v := by
  rintro ω le s st a s' k last result ⟨m, i⟩ run
  ran [fresh] at run
  exact h _ le _ _ le_rfl { s with count := s.count + 1 } st _ _ _ _ _ ⟨m.fresh (m.count.1.trans s.count.le_succ), { i with }⟩ run.2

@[denT] theorem den_throw [Sem α β] : den ω (EStateM.throw name : P α) V.fail := by intro _ _ _ _ _ _ _ _ _ _ run; cases run
@[denT] theorem den_cards : den ω cards (pure Setting.parameters.cards) := plainly Direct.den_cards (by besideT [cards])
@[denT] theorem den_choice : den ω (choice name) V.choice := plainly Direct.den_choice fun s _ _ _ run => by
  simp only [choice, ok_bind, ok_get, and_assoc, exists_and_left, exists_eq_left', show (outer s).choices = s.choices from rfl] at run ⊢; revert run
  rcases s.choices[name]? with _ | _ | _ <;> rintro ⟨⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
@[denT] theorem den_require {t : Bool} : den ω (require t name) (V.require t) := plainly Direct.den_require (by besideT [id])
@[denT] theorem den_fresh : den ω fresh V.fresh := plainly Direct.den_fresh (by besideT [fresh])
@[denT] theorem den_send {u v} : den ω u v → den ω (send name shape narrow u) (V.send shape narrow v) := fun h => by
  have h : Records ω u.record v := h
  have := outward (ω := ω) (m := send name shape narrow u) (m' := send name (shape ++ [2]) true (u.modulo (some domain)) >>= fun x => pure ⟨x.id, shape⟩) LeafV.of
    (Direct.den_bind (Direct.den_send (v := inPairs v) ?_) fun _ _ _ _ d => Direct.den_pure (Direct.den_reshaped d))
    (fun s a s' late run => ?_) fun _ _ _ => den_of
  · exact Eq.subst (funext₂ fun k s => if_congr (by simp) rfl rfl) this
  · cases u <;> cases v <;> first | exact h | exact h.elim | exact ⟨trivial, ω.first (.leaf 0) Setting.dom.1, fun x m => (ω.base x m).1 _ Setting.dom.1⟩
  ran [send, late.1, Option.any_some, Bool.or_true] at run; obtain ⟨c, rfl, rfl⟩ := run
  exact ⟨by_contra fun no => by ran [send] at no; exact no ⟨by simpa using c, rfl, by cases u <;> simp [outer, Cover.modulo]⟩, late.1.symm, rfl, rfl, rfl, rfl⟩
theorem den_think {a : α} {f} : den ω (hint name a) (V.think f) := plainly Direct.den_hint (by rintro _ _ _ _ ⟨⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
theorem den_hint {a : α} {f} : den ω (hint name a) (V.ghost f) := den_think
inheritT Cover.masked Cover.bare
@[denT] theorem den_given {u} : den ω (given name shape u) (V.given shape u) := outward LeafV.of (Direct.den_given (name := name)) (fun s _ _ _ run => by
  refine ⟨by_contra fun no => ?_, ?_⟩ <;> (try ran [given, parameters, listData, show (outer s).data = s.data from rfl] at no) <;>
    ran [given, parameters, listData] at run <;> generalize s.data.find? _ = e at * <;> casesm* _ ∧ _ <;> subst_vars <;> cases e
  all_goals first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact no ⟨‹_›, ‹_›, rfl, rfl⟩) fun _ _ _ => den_of
@[denT] theorem den_toss : den ω (toss n) V.toss := plainly Direct.den_toss (by besideT [toss])
@[denT] theorem den_newWork : den ω (newWork n) (V.newWork n) := plainly Direct.den_newWork (by besideT [newWork, toss])
@[denT] theorem den_work {past} : den ω (work n past) (V.work n past) := den_read fun _ _ s st m => ⟨_, den_ite (den_pure rfl) den_newWork, fun k => by
  rw [V.work, show s.unread = st.unread from m.1.unread.2.2.1, show s.opened = st.opened from m.1.unread.2.2.2]; split <;> rfl⟩
@[denT] theorem den_strings {use risk} : den ω (strings n use risk) (V.strings n risk) := by
  let _ : Sem (Coin × Leaf) (Direct.CoinV × Direct.LeafV) := .of _
  have both (use) : den ω (do let k ← newRun n use (2 * risk); let x ← made "late coins" k (.third n); pure (k, x)) _ := outward id
    (Direct.den_bind den_newRun fun _ _ _ _ u => Direct.den_bind (den_made (name := "late coins") u) fun _ l _ _ v => Direct.den_pure (Direct.den_pair (Direct.Sem.mono l u) v))
    (by besideT [newRun, made]) fun _ _ _ => id
  refine den_congr (Eq.subst ?_ (den_bind (both (if let .coins line := use then .strings line else use)) (f := fun a => pure ⟨(a.1.name.1, 8 * a.2.id + 2), n⟩) (g := fun b => pure ⟨n, b.1.raw, (LeafV.of b.2 [·])⟩)
    fun _ _ a _ d => den_pure ⟨rfl, ⟨by simp, fun _ => (show (8 * a.2.id + 2) / 8 = a.2.id by omega).symm ▸ d.2.2.1.2.1⟩, fun z m => funext fun i => ?_⟩)) fun _ s _ ⟨_, i⟩ => ?_
  · refine funext₂ fun k s => if_ctx_congr .rfl (fun c => congrArg _ (funext fun x => (if_pos ⟨c.1, by simp [Made.fits, c.1]⟩).trans ?_)) fun _ => rfl
    refine congrArg (k ⟨n, x, ·⟩ s) (funext fun i => ?_)
    split; · exact third_val Setting.ground.gen ‹_› _
    simp [LeafV.of, pairOf, Made.val, Made.shape, clip, show ¬i ≤ n - 1 by omega]; rfl
  · exact (RulesKit.viewG_pair ..).trans (by rw [d.2.2.2 z m]; rfl)
  · show (match s.late with | some x => _ | _ => _ : P Coin) s = _
    simp only [i.late.1, bind_assoc, pure_bind]; cases use <;> rfl
@[denT] theorem den_coins {apart risk} : den ω (coins n apart risk) (V.coins n risk) := by
  have rest {ω} : den ω (if apart then (do strings n (.coins (← fresh)) risk) else do
      let line ← (← get).sharedLine.getDM fresh; modify fun s => { s with sharedLine := line }; strings n (.coins line) risk : P Coin) (V.strings n risk) := by
    split; · exact den_named fun _ _ _ => den_strings
    have line {ω} (l : ℕ) : den ω (do modify fun s => { s with sharedLine := l }; strings n (.coins l) risk : P Coin) (V.strings n risk) :=
      fun _ le s _ _ _ _ _ _ ⟨m, i⟩ run => den_strings _ le { s with sharedLine := l } _ _ _ _ _ _ ⟨{ m with }, { i with }⟩ (by ran [id] at run; exact run)
    exact den_read fun _ _ s _ _ => ⟨_, by cases s.sharedLine; exacts [den_named fun _ _ => line, line _], fun _ => rfl⟩
  have tail {ω} := den_read (ω := ω) (f := fun s => work s.work false >>= fun _ => _) (v := fun k s => (V.work s.work false >>= fun _ => V.strings n risk) k s)
    fun _ _ s _ m => ⟨_, den_bind den_work fun _ _ _ _ _ => rest, fun _ => by rw [m.2.work]⟩
  intro ω le s st a s' k last result m run go
  simp only [coins] at run
  replace run : (ite _ _ _ : P Coin) s = _ := run
  split at run; swap; · exact .any [] (tail _ le _ _ _ _ _ _ _ m run go)
  obtain ⟨_, _, r, run⟩ := ok_bind.1 run
  obtain ⟨_, r, -⟩ := ok_map.1 (show (_ <$> choice _) s = _ from r)
  obtain ⟨_, rfl⟩ := choice_ok r
  have := den_bind (ω := ω) (den_newWork (n := s.work)) (fun _ _ _ _ _ => tail) _ le_rfl _ st _ _ k _ _ (by exact ⟨{ m.1 with }, { m.2 with }⟩) run go
  rw [m.2.work] at this
  exact .any [0] (by simp [bind, V.newWork, V.work] at this ⊢; exact this)
theorem ArrV.stored_of : b.stored = .of (pairsOf b.shape b) := congrArg (LeafV.mk ⟨_, ·⟩ _ _) (pair_pairs ..).symm
theorem beside_remember {field step} : let m : W Leaf := Leaf.mk (shape := shape) <$> remember (field + 1) name a step
    Beside (monadLift m) (monadLift m) := by
  rintro m s _ _ - ⟨⟩
  have (w : Written) known modulus : m { w with known, modulus } = ((m w).1, { (m w).2 with known, modulus }) := by
    simp only [m, remember, W.run_map, W.run_bind, W.run_get, show ∀ k, Written.old { w with known, modulus } k = w.old k from fun _ => rfl]
    cases w.old _ <;> rfl
  have e := this s.toWritten s.known s.modulus
  exact ⟨ok_lift.2 (by rw [show m (outer s).toWritten = _ from this ..]; exact ⟨rfl, rfl⟩), rfl, congrArg (·.2.modulus) e, rfl, congrArg (·.2.known) e, rfl⟩
@[denT] theorem den_define : den ω a b → den ω (define name a) (V.define b) := fun h => by
  rw [V.define, ArrV.stored_of, ← h.1]
  exact den_congr (outward LeafV.of (den_sumIn (name := name) id (.inl ⟨rfl, rfl⟩) (fun _ _ _ => rfl) h.2) beside_remember fun _ _ _ => den_of) fun _ s _ m => by
    simp only [define, monadLift, MonadLift.monadLift, W.run_map, W.run_bind, W.run_get, m.2.late.2]
/-- Powers of T. Direct.log_leaf and the like give the premise. -/
theorem den_exp {b} (h : ∀ ω', ω ≤ ω' → ∀ is l, Direct.den ω' is l → Reads overL ω' (a is) (b l)) :
    den ω (Chain.exp name a) (V.define ⟨a.shape, Gf.exp ∘ b⟩) := by
  rw [V.define, ArrV.stored_of]; exact outward LeafV.of (Direct.den_exp h) beside_remember fun _ _ _ => den_of
@[denT] theorem den_addKnown : den ω e c → den ω (addKnown e) (V.addKnown c) := fun h => acts fun _ le _ _ _ _ ⟨m, i⟩ run => by
  cases run; obtain ⟨l, d, e⟩ := i.known
  exact ⟨rfl, _, _, by exact rfl, by exact ⟨m, { i with known := ⟨l ++ [c], List.concat_eq_append ▸ den_push (y := ⟨l⟩) d (Sem.mono le h), by simp [e]⟩ }⟩, fun _ => rfl⟩
@[denT] theorem den_fixed : den ω x y → den ω (fixed x) (V.fixed y) := fun h =>
  plainly (m := fixed ⟨x.key, [], id, 0⟩) (Direct.den_fixed (y := ⟨y.key, [], id, 0⟩) ⟨h.1, rfl, fun _ _ _ _ => id, rfl⟩) (by besideT [fixed])
@[denT] theorem den_claim {w v u} : den ω x y → den ω w v → den ω (claim x w n u) (V.claim y v n u) := fun h g => by
  rw [claim, seqRight_eq_bind]
  refine den_bind (den_fixed h) fun _ l _ _ _ => acts fun _ le _ _ _ _ ⟨m, i⟩ run => ?_
  cases run
  refine ⟨rfl, _, _, rfl, ?_, fun _ => rfl⟩
  refine ⟨m, { i with terms j := ?_ }⟩
  obtain ⟨p, d, e⟩ := i.terms j
  simp only [Assoc.getD, Assoc.get?_alter, h.1] at d ⊢; split
  · subst j; exact ⟨p ++ [fun z => v (y.entry z)], by simpa [Function.comp_def] using den_append d (.cons (Sem.mono (l.trans le) (den_comp g h.2.2.1)) .nil), by simp [e]⟩
  · exact ⟨p, d, by simp [e, Finsupp.single_eq_of_ne ‹_›]⟩
@[denT] theorem den_weightsOn : den ω x y → den ω (weightsOn x shape n) (V.weightsOn y shape n) := fun h => acts fun _ le _ _ _ _ ⟨m, i⟩ run => by
  cases run; obtain ⟨p, d, e⟩ := i.terms (y.key, n); rw [h.1]
  refine ⟨rfl, _, _, by exact ⟨rfl, fun _ l _ _ g => by dsimp only; exact e _ ▸ den_total (den_map (fun _ l' _ _ f => den_app f fun _ l'' _ _ => den_sameAll (Sem.mono (l'.trans l'') g)) (Sem.mono l d))⟩,
    ?_, fun _ => rfl⟩
  refine ⟨m, { i with terms j := ?_ }⟩
  simp only [Assoc.getD, Assoc.get?_erase]; split
  · subst j; exact ⟨[], .nil, by simp⟩
  · rw [Finsupp.erase_ne ‹_›]; exact i.terms j
theorem den_numbered (h : den ω e c) : den ω (monadLift (define name (arr ; e)) : P Leaf) (pure (number c)) := den_define (den_arr (den_onNone h))
theorem den_entry {x : Leaf} {y} (h : den ω x y) : den ω (x []) (y []) := den_app (den_leaf h) .nil
@[denT] theorem den_absorb : den ω absorb V.absorb := by
  refine den_read fun _ _ s st ⟨_, i⟩ => let ⟨l, d, e⟩ := i.known; ⟨_, den_bind (M := P) (g := fun y k st => k y { st with known := y [] })
    (den_numbered (den_total d)) fun _ _ _ y g => acts fun _ le _ _ _ _ ⟨m, i⟩ run => ?_, fun k => by rw [e]; rfl⟩
  cases run; exact ⟨rfl, _, _, by exact Sem.mono le g, by exact ⟨m, { i with known := ⟨[y []], .cons (den_entry (Sem.mono le g)) .nil, by simp⟩ }⟩, fun _ => rfl⟩
@[denT] theorem den_noTermsLeft : den ω noTermsLeft V.noTermsLeft := acts fun _ _ _ _ _ _ m run => by
  ran [noTermsLeft] at run; obtain ⟨c, rfl⟩ := run
  refine ⟨rfl, _, _, rfl, m, fun _ => if_pos (Finsupp.ext fun k => ?_)⟩
  obtain ⟨_, d, v⟩ := m.2.terms k; rw [Assoc.getD, (Assoc.isEmpty_iff _).1 c] at d; cases d; exact funext fun y => (v y).symm
@[denT] theorem den_absorbKnown : den ω absorbKnown (pure ()) := den_congr (m' := absorb >>= fun _ => pure ())
  (den_bind (g := fun _ => pure ()) den_absorb fun _ _ _ _ _ => den_pure rfl) fun _ s _ ⟨_, i⟩ => by
    show (if (s.advice && s.late.isNone) then _ else _ : P Unit) s = _
    rw [i.late.1, Option.isNone_some, Bool.and_false, if_neg nofun]; simp [Functor.discard, Functor.mapConst]; rfl
@[denT] theorem den_divideBy : den ω e c → den ω (divideBy e) (V.divideBy c) := fun h => den_read fun _ le s _ m => ⟨V.divideBy c, by
  rw [m.2.late.1]; exact den_bind (M := P) (den_numbered (Sem.mono le h)) fun _ _ _ _ u => den_bind (M := P)
    (den_numbered (den_power u den_num .nil)) fun _ _ _ _ v => den_pure (den_entry v), fun _ => rfl⟩
inheritT digits
twinT Arr.size Arr.padded Coin.shaped productOf Secret.view Secret.part coinArray constants eqArray dense
end Readable.Direct.Thd
