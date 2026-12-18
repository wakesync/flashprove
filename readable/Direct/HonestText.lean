-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A text whose twin is honest expands to a program with a prover. -/
import Direct.HonestVows
import Direct.FinishMoves
import Direct.Recorded
import Direct.Blind
import Direct.ScopedLines
noncomputable section
namespace Readable
open KL Function Direct Rig
local notation "F" => ZMod prime
local notation "Values" => List ℕ → ZMod prime
variable (P : Program) (X : Given) (Q : Play) (first : List (ℕ × Covered)) (wit : Leaves F → Leaves F → Prop) (whom : Leaves F → Hid → Leaves F → Prop)
/-- **The program comes of steps m that have an honest twin.** -/
structure Program.Spoken where
  (α : Type) (m : Readable.P α) (g : α → Program → Program) (choices : Choices) (mind : Direct.Mind) (role : Role)
  expands : let x : Text := ⟨X.parameters, m >>= fun a => finish >>= fun y => pure (g a y)⟩
    (∃ y, x.expand choices = .ok y ∧ y.Within P) ∧ (∀ a (y : Program), y.Within (g a y)) ∧ X.future = x.future choices
  plain : X.Bound
  kinds : P.kinds ≠ [] → X.kinds = listedKinds ++ P.kinds
  law : ∀ c ∈ P.circuit, X.parameters.direct ∨ c.compiles (P.handed c) P.data (X.files c.file)
  some : ∀ τ h, wit τ h.leaves → ∃ a, whom τ h a
  proves : ProvesText P X Q first mind wit whom role m P.notes.toList
variable {P X Q first wit whom}
/-- **In the run of a right state, the messages are those of the pages Prover/.** -/
def Program.Spoken.Named (z : P.Spoken X Q first wit whom) (say : ℕ → Scene → Hid → Values) : Prop := ∃ a s f inputs,
  (z.m { X.parameters with choices := z.choices } = .ok a s ∧ RendersText Q s.script f inputs first) ∧ SaysText P X Q wit z.role z.choices s.script f say
theorem Program.Within.refl (P : Program) : P.Within P := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _⟩
theorem Program.Spoken.recorded (z : P.Spoken X Q first wit whom) (domain : dom ∈ X.shown) : P.Recorded := by
  obtain ⟨⟨_, e, more⟩, keeps, -⟩ := z.expands
  let _ := blankSetting ⟨z.plain, domain⟩
  obtain ⟨_, _, _, acts, -⟩ := z.proves ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, s, y, run, fin, rfl⟩ := expand_ok e
  have w := (keeps a _).trans more
  rw [Program.Recorded, w.record, w.steps, w.tosses, w.covers]; exact Direct.recorded acts run (expand_clean e run) fin
theorem trusting_checks {cfg ms goal checks z y} (plain : List.all ms (·.plain)) (q : Quiet z) (e : run cfg (trusting ms goal checks) z = some y) : y.checks = checks := by
  rw [trusting, run, List.foldlM_append] at e
  obtain ⟨x, a, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨u, b, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, c, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
  have := (run_plain plain q a).1.2
  cases step_cases b; cases step_cases c; simp [State.checks, this]
theorem Program.Spoken.partly {cfg B y h} (z : P.Spoken X Q first wit whom) (formed : Q.Formed) (t : P.Tidy B) (old : ∀ i ∈ B.shown, ¬Numbered i)
    (begins : Begins cfg B P y) (starts : dom ∈ X.shown ∧ ∀ i ∈ X.shown, ∀ n ≤ X.parameters.owns, i ≠ ownNumber n)
    (shown : X.shown ⊆ B.shown ∧ indexWord ∉ X.words.map (·.1) ∧ indexErrors ∉ X.shown)
    (is : Q.moves = P.moves h ∧ (Q.shared, Q.reads) = split Q.own P.checks ∧ Q.covers = first ++ P.covers.toList) (start : Q.start = y.shown)
    (own : ∀ i ∈ Q.own, ∃ n ≤ X.parameters.owns, i = ownNumber n) (apart : ∃ c, PathApart Q c c first) (early : ∀ id f z, (id, .answers f z) ∈ first → [id, z] ⊆ X.shown)
    {tie rows places} (test : P.hides tie rows places) {ms sizes} (cov : Covering ms Q.covers sizes P.revealed) 
    (asks : ∀ id f M s i r, .query id f M s i r ∈ Q.moves → .query id f M s i r ∈ ms) :
    ∃ T : Partial Q (Ready P X Q wit) (fun τ h => Ready P X Q wit τ h.leaves) (whom <| Q.clean ·), T.Vouches (P.drawn.map (·.1)) P.record.vouched ∧ z.Named T.say := by
  obtain ⟨⟨_, e, more⟩, keeps, future⟩ := z.expands
  have plain := And.intro z.plain starts.1
  let _ := blankSetting plain
  obtain ⟨_, _, _, acts, -⟩ := z.proves ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, s, y, run, fin, rfl⟩ := expand_ok e
  have ahead k : X.future k = s.foretold[k]?.getD [] := by
    have : z.m { X.parameters with choices := z.choices } = .ok a s := run
    simp only [future, Text.future, bind, EStateM.bind, this, fin]; rfl
  have clean := expand_clean e run
  have late := unrevealed acts run clean fin (let w := (keeps a _).trans more; ⟨w.record, w.revealed⟩) test
  obtain ⟨-, few, fed, orders, -, o, rfl⟩ := finish_ok fin
  have w := (keeps a _).trans more
  have revealed : P.revealed = s.revealed := w.revealed
  have renders : RendersText Q s.script _ _ first := Transcript.renders o w t (t.opens (t.off begins)) ⟨is.1 ▸ Program.moves_as t (t.opens (t.off begins)) h, is.2.1, is.2.2⟩
  obtain ⟨T, vouches, told⟩ := partial_run (mind := z.mind) plain run clean formed renders
    { apart.choose_spec with late, empty := ⟨rfl, rfl, rfl, rfl, rfl⟩ } (few.2.2.2.2.trans (by norm_num)) (revealed ▸ fun _ m => cov.1.2 _ m rfl) (fun f v m lt => by
      obtain ⟨⟨n, -⟩, -, -, -, x, k⟩ := cov
      obtain ⟨c, u, rfl⟩ := List.mem_map.1 (x _ (mem_veils.2 m))
      obtain ⟨v', u', -, -, k⟩ := k c u
      have := lookup_of_mem n (mem_veils.1 (mem_of_lookup u')); cases (lookup_of_mem n m).symm.trans this
      exact revealed ▸ ⟨fun _ _ m => k lt _ (List.mem_append_left _ (mem_answers.2 m)) rfl, fun _ _ _ _ _ m => k lt _ (List.mem_append_right _ (mem_queried (asks _ _ _ _ _ _ m))) rfl⟩)
    ⟨w.data ▸ List.Subset.refl _, w.drawn⟩ (fun b => ⟨_, Transcript.right t w o old (fun k l u => by
      rw [b.given.2.1, ahead]; exact congrArg (·.getD []) u) (fun n _ low => by
        rw [b.gen, z.kinds n]; exact gen_listing low) b.rows (by rw [b.given.1, b.given.2.2.2.2]; exact z.law)⟩)
    ⟨⟨by
      have := begins.shown
      simp only [start, Program.base, List.append_subset] at this ⊢
      refine ⟨⟨⟨List.Subset.trans shown.1 this.1.1, ?_⟩, this.1.2.2⟩, this.1.2.1⟩
      split; · nofun
      exact (List.cons_subset.1 (this.2 (by simpa [w.index, Program.arranged_eq, Transcript.program] using ‹_›))).2,
      starts.2⟩, shown.2.1⟩ (fun a b body u => by
      have n : s.indexSteps.isEmpty = false := by cases e : s.indexSteps.isEmpty; exacts [rfl, by simp [Array.isEmpty_iff.1 e] at u]
      rw [Program.near, w.index, Program.arranged_eq]
      simp only [Transcript.program, n, Bool.false_eq_true, if_false, Option.map_some, indexSizes_renamed]
      exact ⟨_, rfl, by simp only [indexSizes, show s.indexSteps.toList.getLast? = _ from Array.getLast?_toList _ ▸ u]; rfl⟩)
    ⟨fun m => (List.mem_append.1 (List.append_assoc .. ▸ m)).elim shown.2.2 fun m => (t.free (by simp)).2 (List.perm_append_comm.subset m),
      early⟩ own z.some ((show P.notes = s.notes from w.notes) ▸ z.proves)
  exact ⟨T, (show P.record = s.record from w.record) ▸ vouches, a, s, _, _, ⟨run, renders⟩, told⟩
theorem Rig.Ok.split {R : Rig} (ok : R.Ok) {goal checks} (q : Quiet R.start.z) (left : R.start.left = trusting R.P.moves goal checks) : (R.P.shared, R.P.reads) = split R.P.own checks := by
  rw [Readable.split, List.partition_eq_filter_filter, ok.play.2.2.1, ok.play.2.2.2, trusting_checks ok.plain q (left ▸ ok.ran), ok.play.2.1]; rfl
theorem Program.Spoken.strategy {R : Rig} {B D h goal} (z : P.Spoken X R.P first wit whom) (ok : R.Ok) (formed : R.P.Formed) (t : P.Tidy B) (old : ∀ i ∈ B.shown, ¬Numbered i)
    (begins : Begins R.cfg B P R.start.z) (starts : P.Starts D X R.cfg R.start.z) (shown : X.shown ⊆ B.shown ∧ indexWord ∉ X.words.map (·.1) ∧ indexErrors ∉ X.shown)
    (is : R.P.moves = P.moves h ∧ R.start.left = trusting R.P.moves goal P.checks ∧ R.P.covers = first ++ P.covers.toList)
    (own : ∀ i ∈ R.P.own, ∃ n ≤ X.parameters.owns, i = ownNumber n) (kept : ∀ w ∈ R.P.kept, w.id < 2 ^ 25 ∧ tops w.shape = [1, w.rows - 1])
    (early : ∀ q ∈ first, ∃ w ∈ R.P.kept, ∃ z ∈ X.shown, q.1 ∈ X.shown ∧ q.2 = .answers w.id z)
    {tie rows places} (test : P.hides tie rows places) {sizes} (cov : Covering R.P.moves R.P.covers sizes P.revealed) :
    ∃ T : Strategy R.P (fun τ h => Ready P X R.P wit τ h.leaves) (whom <| R.P.clean ·), z.Named T.say := by
  have seen {i} (m : i ∈ X.shown) : i ∈ R.P.start := ok.play.1 ▸ begins.shown.1 (List.mem_append_left _ (shown.1 m))
  obtain ⟨T, -, a, s, f, inputs, run, S, tree, told⟩ := z.partly formed t old begins ⟨starts.first.2.2.2, fun i m => (starts.fixed i (by simp [m])).2⟩ shown ⟨is.1, Rig.Ok.split ok begins.now.2 is.2.1, is.2.2⟩
    ok.play.1 own ⟨Transcript.script { X.parameters with choices := z.choices }, ok.apart kept (fun q m => let ⟨w, a, z, b, c, d⟩ := early q m; ⟨w, a, z, seen b, seen c, d⟩) nofun ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    (fun id f z m => by obtain ⟨_, -, _, b, c, ⟨⟩⟩ := early _ m; simp [b, c]) test cov fun _ _ _ _ _ _ => id
  refine ⟨T.total formed, a, s, f, inputs, run, S, tree, fun x h a b c => ?_⟩
  have e id : (T.total formed).say id x h = T.say id x h := if_pos c
  simp only [e]
  exact told x h a ⟨fun i s u v => (b.sent i s u v).trans (e i), b.kept, fun i f M s j r u => (b.opened i f M s j r u).trans (by simp only [Play.word, e])⟩ c
def Given.worded (X : Given) (share : ℕ) : Given := { X with parameters.share := share, shown := wordsNumber :: X.shown }
theorem Given.Plain.worded {X : Given} (h : X.Plain) {share} : (X.worded share).Bound := ⟨List.forall_mem_cons.2 ⟨by decide, h⟩, fun _ => .head _⟩
/-- The play that shows the words. -/
def Direct.Play.worded (Y : Play) (moves : List KL.Move) : Play := { Y with moves, start := wordsNumber :: Y.start }
section
variable {Y : Play} {share ms} (words : Leaves (ZMod prime) → Direct.Values)
/-- In the run of a right state, the messages are those that the hints name in the run with its words. -/
def Program.Spoken.NamedWith (z : P.Spoken (X.worded share) (Y.worded ms) first wit whom) (say : ℕ → Scene → Hid → Direct.Values) : Prop :=
  ∃ say', z.Named say' ∧ ∀ x g, Y.Fits x → Y.Follows say x g → Ready P (X.worded share) (Y.worded ms) wit (update x.τ wordsNumber (words g.leaves)) g.leaves →
    ∃ y, (Y.worded ms).Fits y ∧ (Y.worded ms).Follows say' y g ∧ Ready P (X.worded share) (Y.worded ms) wit y.τ g.leaves ∧ y.raw = x.raw ∧
      (∀ i ∉ resting P.steps, y.τ i = x.τ i) ∧ ∀ q ∈ Y.covers, say q.1 x g = say' q.1 y g
def Program.Spoken.at (z : P.Spoken X Y first wit whom) (ms) : P.Spoken X (Y.worded ms) first wit whom := { z with }
end
variable (P X first wit whom) in
/-- The program has a prover, whose messages are Named. -/
structure Program.Voiced (R : Rig) (B : Start) where
  (plain : X.Bound) (recorded : dom ∈ X.shown → P.Recorded) (Named : (ℕ → Scene → Hid → Values) → Prop)
  strategy : ∀ {D h goal} (_ : R.Ok) (_ : R.P.Formed) (_ : P.Tidy B) (_ : ∀ i ∈ B.shown, ¬Numbered i)
    (_ : Begins R.cfg B P R.start.z) (_ : P.Starts D X R.cfg R.start.z) (_ : X.shown ⊆ B.shown ∧ indexWord ∉ X.words.map (·.1) ∧ indexErrors ∉ X.shown)
    (_ : R.P.moves = P.moves h ∧ R.start.left = trusting R.P.moves goal P.checks ∧ R.P.covers = first ++ P.covers.toList)
    (_ : ∀ i ∈ R.P.own, ∃ n ≤ X.parameters.owns, i = ownNumber n) (_ : ∀ w ∈ R.P.kept, w.id < 2 ^ 25 ∧ tops w.shape = [1, w.rows - 1])
    (_ : ∀ q ∈ first, ∃ w ∈ R.P.kept, ∃ z ∈ X.shown, q.1 ∈ X.shown ∧ q.2 = .answers w.id z)
    {tie rows places} (_ : P.hides tie rows places) {sizes} (_ : Covering R.P.moves R.P.covers sizes P.revealed),
    (h.last.map (·.1)).Sublist [14] ∧ wordsNumber ∉ R.start.z.ids ∧ B.oracles.map (·.1) ⊆ R.P.kept.map (·.id) ∧ [givenAns, givenZ] ⊆ X.shown ∧
      (∀ q ∈ R.special, ∀ w ∈ R.P.kept, q.2.shape = some [1, w.rows - 1]) →
    ∃ T : Strategy R.P (fun τ h => Ready P X R.P wit τ h.leaves) (whom <| R.P.clean ·), Named T.say
/-- The promises give such a state (Prover.promised). -/
def Program.Voiced.By {Y R B} (z : P.Voiced X first wit whom Y B) (x : Prover R) : Prop := (x.valid = fun τ h => Ready P X Y.P wit τ h.leaves) ∧ z.Named x.strategy.say
def Program.Spoken.voiced {R : Rig} {B} (z : P.Spoken X R.P first wit whom) : P.Voiced X first wit whom R B :=
  ⟨z.plain, z.recorded, z.Named, fun a b c d e f g h i j k _ _ _ l _ m _ => z.strategy a b c d e f g h i j k l m⟩
end Readable
