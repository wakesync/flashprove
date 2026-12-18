-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Runs of steps, and what they keep. -/
import Direct.Assoc
import Direct.Settled
import Direct.Later
noncomputable section
namespace Readable.Direct
open KL Script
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
macro "ran" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" " at " h:ident : tactic => `(tactic| simp only [$ds,*, ok_bind, ok_pure, ok_map, ok_seqRight, ok_get,
  ok_modifyGet, ok_modify, ok_throw, ok_require, liftM, ok_lift, W.run_bind, W.run_map, W.run_pure, W.run_get, W.run_modifyGet, W.run_modify, newLeaf, Readable.computed, say,
  Readable.emit, spoken, covered, true_and, and_assoc, exists_and_left, exists_eq_left', exists_const,
  decide_eq_true_eq, Bool.not_eq_true', Bool.false_eq_true, false_and, exists_false, if_true, if_false] at $h:ident)
theorem next_lt (c : Script) (narrow) : c.next narrow < 2 ^ 34 ∧ 2 ^ 25 ≤ c.next narrow := by unfold next; split <;> omega

variable [Setting] {ω : World} {s : Transcript} {st : State}
theorem computed_itself (c : Script) : Itself c.computed := .inr (.inl (by unfold Script.computed; omega))
theorem Means.and (h : Means ω s st) {new p} (vars : ∀ v, .var v ∉ new) (late : ¬(s.names = #[] ∧ s.steps = #[] ∧ s.indexSteps = #[] ∧ s.data = #[]))
    (pin : ∀ x y : Point, p x.τ x.hid x.ρ x.raw → p y.τ y.hid y.ρ y.raw → Steady (· ∈ new) x y := by simp +contextual [Steady]) : Means (ω.and new p) s st :=
  have le := ω.le_and new p
  { h with
    level := ⟨h.level.1, fun v m => m.elim (h.level.2 v) (vars v)⟩, early := (absurd · late)
    known := h.known.imp fun _ => .imp_left (Sem.mono le), terms k := (h.terms k).imp fun _ => .imp_left (Sem.mono le)
    defined a b c d := (h.defined a b c d).imp_right (.imp .inl fun g x m => g x m.1)
    binary a b c d := (h.binary a b c d).imp_right (.imp .inl fun g x m => g x m.1)
    late q a b c e d := (h.late q a b c e d).imp_right (.imp .inl fun g x m => g x m.1)
    advised k a e := (h.advised k a e).imp_right (.imp fun _ => .imp (Sem.mono le) (Sem.mono le))
    steady x y a b := (h.steady x y a.1 b.1).or (pin x y a.2 b.2), steps x m := (h.steps x m).mono le }
theorem Means.shows (h : Means ω s st) {id v sealed} (late : ¬(s.names = #[] ∧ s.steps = #[] ∧ s.indexSteps = #[] ∧ s.data = #[])) :
    Means (ω.shows id v sealed) s st := h.and (by cases sealed <;> simp) late (by cases sealed <;> simp +contextual [Steady])
/-- One more step, with what the control notes of it. -/
theorem Means.emit (h : Means ω s st) (x : Step) {names counts covers answered unread opened indexOpened picked record}
    (hot : answered = !(s.script.emit x).hot ∧ ¬x matches .draw) (index : (s.indexOpened ∨ ∃ id M a b c, x = .query id indexWord M a b c) → indexOpened = true)
    (pick : ∀ id, (id ∈ s.picked ∨ ∃ shape, x = .ghost id (.such 0 shape [])) → id ∈ picked) (keeps : ω.Keeps x := by nofun) :
    Means ω { s with names, counts, steps := s.steps.push x, covers, answered, unread, opened, indexOpened, picked, record } { st with unread, opened } :=
  { h with
    unread := ⟨hot.1, fun e => h.unread.2.1 (by have e : (s.script.emit x).hot := e; rw [hot_emit] at e; cases x <;> simp_all), rfl, rfl⟩
    index := ⟨fun ⟨a, b, c, d, e, m⟩ => index ((Array.mem_push.1 m).imp (fun m => h.index.1 ⟨a, b, c, d, e, m⟩) fun m => ⟨a, b, c, d, e, m.symm⟩),
      fun id ⟨a, m⟩ => pick id ((Array.mem_push.1 m).imp (fun m => h.index.2 id ⟨a, m⟩) fun m => ⟨a, m.symm⟩)⟩
    early := by simp, steps y m := (Array.mem_push.1 m).elim (h.steps y) (· ▸ keeps) }
/-- A step that is no message. -/
theorem Means.quiet (h : Means ω s st) (x : Step) {names} (e : x matches .define .. | .ghost _ (.sum ..) | .ghost _ (.bits ..) | .ghost _ (.residue ..) | .ghost _ (.digits ..) | .ghost _ (.sumG ..) | .ghost _ (.exp ..))
    (keeps : ω.Keeps x := by nofun) :
    Means ω { s with names, steps := s.steps.push x } st := by
  have := h.emit x (names := names) (counts := s.counts) (covers := s.covers) (record := s.record) (unread := s.unread) (opened := s.opened)
    ⟨h.unread.1.trans (by rw [hot_emit]; cases x <;> simp at e ⊢), by cases x <;> simp at e ⊢⟩
    (·.resolve_right (by rintro ⟨_, _, _, _, _, rfl⟩; simp at e)) (fun _ => (·.resolve_right (by rintro ⟨_, rfl⟩; simp at e))) keeps
  rwa [show ({ st with unread := s.unread, opened := s.opened } : State) = st by rw [h.unread.2.2.1, h.unread.2.2.2]] at this
theorem Means.define (h : Means ω s st) {id vs body v name} (q : Tame (ids body) → ω.Scopes vs body) (r : Tame (ids body) → ∀ x, ω.has x → bodyVal x.τ x.ρ vs [] body = v) :
    Means (ω.shows id v) { s with names := s.names.push name, steps := s.steps.push (.define id vs body) } st :=
  (Means.shows (s := { s with names := s.names.push name }) { h with early := by simp } (by simp)).quiet _ rfl
    (by rintro _ _ _ ⟨⟩ u; exact ⟨(q u).mono (ω.le_and ..), fun x t => t.2.trans (r u x t.1).symm⟩)
theorem den_shown {id shape v} (small : Itself id) : den (ω.shows id v) (Leaf.mk id shape) { shape, entry := v } :=
  ⟨rfl, ⟨small, .inr (.head _), nofun⟩, fun _ => And.right⟩
theorem Plays.of {last result c c' t} (h : Acted last result c ω t) (e : c' = c := by simp [Transcript.script, Script.named, Script.noted, Script.emit, Script.cover, Script.next, Script.computed, Counts.after, Record.after]) :
    Acted last result c' ω t := e ▸ h
/-- Steps that leave the script alone. -/
theorem acts {α β} [Sem α β] {m : P α} {v : V β} (h : ∀ ω', ω ≤ ω' → ∀ s st a s', Means ω' s st → m s = .ok a s' → s'.script = s.script ∧
    ∃ b st', den ω' a b ∧ Means ω' s' st' ∧ ∀ k, v k st = k b st' ∨ ∃ next x, v k st = .any next ∧ next x = k b st') : den ω m v :=
  fun ω' le s st a s' k _ _ means run go => by
    obtain ⟨e, b, st', d, n, u⟩ := h ω' le s st a s' means run
    have := e ▸ go _ le_rfl _ _ d n
    obtain u | ⟨_, x, u, w⟩ := u k <;> rw [u]; exacts [this, .any x (w ▸ this)]
/-- It is enough to look at the states that have a meaning. -/
theorem den_congr {α β} [Sem α β] {m m' : P α} {v : V β} (h : den ω m' v) (e : ∀ ω s st, Means ω s st → m s = m' s) : den ω m v :=
  fun _ le _ _ _ _ _ _ _ means run => h _ le _ _ _ _ _ _ _ means (e _ _ _ means ▸ run)
theorem den_read {α β} [Sem α β] {f : Transcript → P α} {v : V β} (h : ∀ ω', ω ≤ ω' → ∀ s st, Means ω' s st → ∃ w, den ω' (f s) w ∧ ∀ k, v k st = w k st) :
    den ω (get >>= f) v := fun ω' le s st _ _ k _ _ means run go => let ⟨_, d, e⟩ := h ω' le s st means; e k ▸ d _ le_rfl _ _ _ _ _ _ _ means run go
theorem Means.same (h : Means ω s st) : { st with unread := s.unread, opened := s.opened } = st := by rw [h.unread.2.2.1, h.unread.2.2.2]
theorem Means.fresh (h : Means ω s st) {n} (le : n ≤ s.count + 1) : Means ω { s with count := s.count + 1 } { st with count := n } :=
  { h with count := ⟨le, h.count.2.1, fun n e => h.count.2.2 n (Nat.le_of_lt e)⟩ }
theorem Means.none (h : Means ω s st) {k} (e : s.terms[k]? = none) : st.terms k = 0 := by
  obtain ⟨l, d, u⟩ := h.terms k; rw [Assoc.getD, e] at d; cases d; exact funext fun y => (u y).symm
theorem Means.draw (h : Means ω s st) {bits unread counts record} : Means ω { s with
    steps := s.steps.push .draw, tosses := s.tosses.push { work := bits }, bits, drawnHere := 0, riskHere := 0, unread, answered := false
    opened := false, sharedLine := .none, runs := 0, counts, record } { st with unread, opened := false } :=
  { h with
    unread := ⟨(congrArg (!·) (hot_emit s.script .draw)).symm, by simp, rfl, rfl⟩, early := by simp
    toss := by simp [Script.last, Transcript.script]
    index := by simpa [Opened, Script.Picked, Transcript.script] using h.index
    steps y m := (Array.mem_push.1 m).elim (h.steps y) (· ▸ nofun) }
theorem den_freshly {α β} [Sem α β] {f : ℕ → P α} {v : V β} (h : ∀ ω', ω ≤ ω' → ∀ n, den ω' (f n) v) : den ω (fresh >>= f) v := by
  intro ω le s st a s' k last result m run
  ran [fresh] at run; exact h _ le _ _ le_rfl { s with count := s.count + 1 } st _ _ _ _ _ (m.fresh (m.count.1.trans s.count.le_succ)) run.2
theorem den_sealed {c : Script} {shape v} : den (ω.shows c.next v true) (Sealed.mk ⟨c.next, shape⟩) ⟨⟨shape, v⟩, c.next⟩ :=
  ⟨rfl, ⟨(next_lt ..).1, rfl⟩, fun _ => ⟨.inr (.head _), fun _ => And.right⟩⟩
theorem ran_query {o M o' M' x s' sealed k last result} (h : den ω o o') (g : den ω M M') (m : Means ω s st) (run : query o M s = .ok x s')
    (go : ∀ y, x = ⟨s.script.next, [M'.shape.headD 0, o'.rows]⟩ → Means (ω.shows s.script.next y sealed) s' { st with opened := true } →
      Acted last result s'.script (ω.shows s.script.next y sealed) (k ⟨⟨[M'.shape.headD 0, o'.rows], y⟩, s.script.next⟩ { st with opened := true })) :
    Acted last result s.script ω (V.queryAs sealed o' M' k st) := by
  obtain ⟨⟨rfl, index⟩, h⟩ := h; obtain ⟨g, how⟩ := g
  ran [query, g.1] at run; obtain ⟨a, b, c, d, e, f, rfl, rfl⟩ := run
  rw [V.queryAs, if_pos ⟨a, b, c, d⟩]; rw [e] at how
  refine .query ⟨b, c, d⟩ (h c).1 (h c).2 (g.2.1.2.2 _ how) ⟨g.2.1.2.1, g.2.2⟩ (by cases M.cell; exacts [.inl rfl, .inr ⟨_, rfl⟩])
    (fun i => have f := f (index i); ⟨by rw [f.2.2]; rfl, by simpa [f.2.1] using m.unread.1, fun u => by simpa [f.1] using m.index.1 (i ▸ u)⟩)
    fun y => (Plays.of (go y rfl (Means.shows ?_ (by simp))))
  exact m.unread.2.2.1 ▸ m.emit _ ⟨m.unread.1.trans (by rw [hot_emit]), nofun⟩
    (by rintro (u | ⟨_, _, _, _, _, u⟩); exacts [by simp [u], by simp [index (Step.query.inj u).2.1]]) fun _ => (·.resolve_right (by simp))
theorem ran_made {name c c' how x s' k last result} (h : den ω c c') (m : Means ω s st) (run : made name c how s = .ok x s')
    (go : ∀ ω', ω ≤ ω' → ∀ y, den ω' x y → y.how = some how → Means ω' s' st → Acted last result s'.script ω' (k y st)) :
    Acted last result s.script ω (V.made c' how k st) := by
  ran [made] at run; obtain ⟨a, b, d, e, rfl, rfl⟩ := run
  obtain ⟨-, u, v⟩ := h.2.resolve_left fun u => a.ne' u.1
  rw [V.made, ← h.1, if_pos ⟨a, b⟩]
  refine .made u b ⟨by cases how <;> simp at d ⊢, fun g t => by simpa [t] using e⟩ (fun y t => (v y t).1) (Plays.of (go _ (ω.le_and ..) _
    ⟨rfl, ⟨.inl (next_lt s.script false).1, .inr (.head _), by rintro _ ⟨⟩; exact .inr (.tail _ (.head _))⟩, fun _ => And.right⟩ rfl (Means.and ?_ (by simp) (by simp))))
  refine { m with unread := ⟨m.unread.1, fun t => by simpa [← Array.size_pos_iff] using m.unread.2.1 t, m.unread.2.2⟩, early := by simp, toss := ?_ }
  have := m.toss
  simp only [Script.last, Transcript.script, Array.size_modify, get_modify] at this ⊢
  split <;> exact this
theorem World.le_advise (ω : World) (v) : ω ≤ ω.advise v := ⟨le_rfl, fun _ => And.left, fun _ => .inl, fun _ _ => id⟩
/-- A new advised array. -/
theorem Means.advise (h : Means ω s st) (on : Setting.parameters.lazy ∧ s.advised.size < 2 ^ 32) {d : Option Arr} {v}
    (is : ∀ a ∈ d, 0 ∉ a.shape ∧ ∃ b : ArrV, den ω a b ∧ v = clip (tops b.shape) b) : Means (ω.advise v) { s with advised := s.advised.push d } st ∧
    ∀ shape, den (ω.advise v) (Leaf.mk (2 ^ 41 + 8 * s.advised.size) shape) { shape, entry := v } := by
  have adv : Advised (2 ^ 41 + 8 * ω.advised) := ⟨on.1, decide_eq_true (by have := h.plain.2.1; omega)⟩
  have new shape : den (ω.advise v) (Leaf.mk (2 ^ 41 + 8 * s.advised.size) shape) { shape, entry := v } :=
    h.plain.2.1 ▸ den_shown (.inr (.inr adv))
  have n := Means.shows (s := { s with names := #[default] }) (id := 2 ^ 41 + 8 * ω.advised) (v := v) (sealed := false) { h with early := by simp } (by simp)
  have le : ω.shows (2 ^ 41 + 8 * ω.advised) v ≤ ω.advise v := le_refl (ω.advise v)
  refine ⟨{ n with plain := ⟨n.plain.1, by simp [World.advise, h.plain.2.1], n.plain.2.2⟩, advised k a e := ?_
                   early e a u no := h.early e a (u.resolve_right fun m => no (List.mem_singleton.1 m ▸ adv)) no
                   known := n.known.imp fun _ => .imp_left (Sem.mono le), terms k := (n.terms k).imp fun _ => .imp_left (Sem.mono le) }, new⟩
  rw [Array.getElem?_push] at e; split at e
  · subst k; cases e; exact (is a rfl).imp_right (.imp fun b ⟨u, w⟩ => ⟨Sem.mono (ω.le_advise _) u, by subst w; rw [u.1]; exact new _⟩)
  · exact (n.advised k a e).imp_right (.imp fun _ => .imp (Sem.mono le) (Sem.mono le))
omit [Setting]
theorem choice_ok {name a t} (run : choice name s = .ok a t) : ∃ choices, { s with choices } = t := by
  ran [choice] at run; revert run
  rcases s.choices[name]? with _ | _ | _ <;> intro run <;> cases run; exact ⟨_, rfl⟩
theorem remembered {field name a step} {w : Written} {c} (plain : w.classed = c) (none : ¬(w.old (field, a.body.1, unmasked c a.body.2) = none ∧ field = 0 ∧ advisedIn (unmasked c a.body.2) ≠ [] ∧ 0 ∉ a.shape ∧ w.advised.size < 2 ^ 32)) :
    let key := (field, a.body.1, unmasked c a.body.2); let id := 2 ^ 44 + 16 * w.names.size
    (∃ id ∈ w.defined[key]?, remember field name a step w = (id, w)) ∨ remember field name a step w =
      (id, { w with names := w.names.push (id, name), steps := w.steps.push (step id key.2.1 key.2.2), defined := w.defined.insert key id }) := by
  have e : unmasked w.classed a.body.2 = unmasked c a.body.2 := by rw [plain]
  simp only [remember, W.run_bind, W.run_get, e]
  cases u : w.old (field, a.body.1, unmasked c a.body.2); swap; · exact .inl ⟨_, (Option.ite_none_left_eq_some.1 u).2, rfl⟩
  simp only [W.run_bind, W.run_get, if_neg fun x => none ⟨u, x⟩]; exact .inr rfl
end Readable.Direct
