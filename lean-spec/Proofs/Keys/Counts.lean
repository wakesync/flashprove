-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Proofs.Iop.Files
import Proofs.Keys.Costs

/-! The honest provers of checked plans make few queries, by the bounds that klq tests. -/

noncomputable section
open scoped Classical
open Statements
namespace Proofs.Keys
variable {α β : Type}

theorem Effort.mono {v : Verifier α} {m n} (h : Effort v m) (le : m ≤ n) : Effort v n := by
  induction v with
  | accept | reject => trivial
  | message _ _ ih => exact fun x => ih x (h x)
  | oracle => exact ⟨h.1, h.2.imp fun _ => And.imp_left (·.trans le)⟩
  | toss | query => exact Exists.imp (fun _ => And.imp_left (·.trans le)) h

theorem Effort.map {v : Verifier α} {n} (h : Effort v n) (f : α → β) : Effort (v.map f) n := by
  induction v generalizing n with
  | accept | reject => trivial
  | message _ _ ih => exact fun x => ih x (h x)
  | oracle _ _ _ ih => exact ⟨h.1, h.2.imp fun _ => And.imp_right ih⟩
  | toss _ _ _ ih | query _ _ _ ih => exact Exists.imp (fun _ => And.imp_right fun k x => ih x (k x)) h

theorem effort_schedule (R : Schedule) (matrix readers) (moves : List KL.Move) : ∀ z rules toss held,
    Effort (R.run (scheduleOf matrix readers moves z rules).steps toss held) (KL.effort moves) := by
  induction moves with intro z rules toss held
  | nil => simp only [scheduleOf, Schedule.run]; split <;> trivial
  | cons move moves ih =>
    have parts (n) : FewParts (leafRuleOf n) := by unfold leafRuleOf; split <;> simp [FewParts]
    have rest {z rules toss held} := (ih z rules toss held).mono (Nat.le_add_left _ move.effort)
    change Effort _ (move.effort + KL.effort moves)
    unfold scheduleOf; dsimp only
    split
    · exact ⟨_, le_rfl, fun _ => ih _ _ _ _⟩
    · exact fun _ => rest
    · exact ⟨parts _, _, le_rfl, ih _ _ _ _⟩
    · exact ⟨_, le_rfl, fun _ => ih _ _ _ _⟩
    · split <;> exact rest
    · split <;> exact rest
    · exact rest

/-- The work of steps, as the implementation counts that of moves. -/
def stepWork : Step → ℕ
  | .draw w counts .. => 2 ^ (w + 9) + counts.sum + 4
  | .oracle _ n .. => 41 * n + 2
  | .query .. => 1
  | _ => 0

def Step.few : Step → Prop
  | .oracle _ _ _ rule => FewParts rule
  | _ => True

theorem effort_steps (R : Schedule) : ∀ (steps : List Step) toss held, (∀ s ∈ steps, Step.few s) → Effort (R.run steps toss held) (steps.map stepWork).sum
  | [], _, _, _ => by simp only [Schedule.run]; split <;> trivial
  | s :: steps, toss, held, few => by
    have ih toss held := effort_steps R steps toss held fun s m => few s (.tail _ m)
    have rest {toss held} := (ih toss held).mono (Nat.le_add_left _ (stepWork s))
    have := few s (.head _)
    rw [List.map_cons, List.sum_cons]
    cases s
    case draw => exact ⟨_, le_rfl, fun _ => ih ..⟩
    case message => exact fun _ => rest
    case oracle => exact ⟨this, _, le_rfl, ih ..⟩
    case query => exact ⟨_, le_rfl, fun _ => ih ..⟩
    all_goals exact rest

def defines (i : ℕ) : KL.Move → Bool
  | .define j .. => j = i
  | _ => false

/-- An array is defined once. -/
theorem defines_once {cfg i} : ∀ (moves : List KL.Move) {z z'}, KL.run cfg moves z = some z' → moves.countP (defines i) ≤ if i ∈ z.ids then 0 else 1
  | [], _, _, _ => Nat.zero_le _
  | m :: moves, z, z', e => by
    obtain ⟨y, a, b⟩ := Option.bind_eq_some_iff.1 ((List.foldlM_cons ..).symm.trans e)
    have ih := defines_once (i := i) moves b
    have s := KL.step_cases a
    rw [List.countP_cons]
    by_cases d : defines i m
    · obtain ⟨ps, ts, rfl⟩ : ∃ ps ts, m = .define i ps ts := by cases m <;> simp_all [defines]
      cases s with | define new => rw [if_pos (by exact List.mem_cons_self)] at ih; rw [if_neg new, if_pos d]; omega
    · rw [if_neg d]; refine ih.trans ?_
      by_cases u : i ∈ z.ids
      · rw [if_pos u, if_pos (s.ids u)]
      · rw [if_neg u]; split <;> omega

theorem work_opened (matrix readers) (moves : List KL.Move) : ∀ z rules, let steps := (scheduleOf matrix readers moves z rules).steps
    (∀ s ∈ steps.map (·.opening), Step.few s) ∧ ((steps.map (·.opening)).map stepWork).sum ≤ KL.effort moves + moves.countP (defines (2 ^ 24 + 4)) := by
  induction moves with intro z rules
  | nil => exact ⟨nofun, le_rfl⟩
  | cons move moves ih =>
    have parts (n) : FewParts (leafRuleOf n) := by unfold leafRuleOf; split <;> simp [FewParts]
    have opened (i v ts) : Step.few (Step.define i v ts).opening ∧ stepWork (Step.define i v ts).opening ≤ if defines (2 ^ 24 + 4) (.define i v ts) then 1 else 0 := by
      unfold Step.opening; split
      · rename_i e; cases e; split <;> simp_all [Step.few, stepWork, defines]
      · exact ⟨trivial, Nat.zero_le _⟩
    have key (s : Option Step) (c) (u : ∀ x ∈ s, Step.few x.opening ∧ stepWork x.opening ≤ c) {l : List Step} {n}
        (v : (∀ s ∈ l.map (·.opening), Step.few s) ∧ ((l.map (·.opening)).map stepWork).sum ≤ n) :
        (∀ y ∈ (s.toList ++ l).map (·.opening), Step.few y) ∧ (((s.toList ++ l).map (·.opening)).map stepWork).sum ≤ c + n := by
      obtain _ | x := s
      · exact ⟨v.1, v.2.trans (Nat.le_add_left ..)⟩
      · exact ⟨List.forall_mem_cons.2 ⟨(u x rfl).1, v.1⟩, add_le_add (u x rfl).2 v.2⟩
    refine (key _ (move.effort + if defines (2 ^ 24 + 4) move then 1 else 0) ?_ (ih _ _)).imp_right fun k => k.trans_eq ?_
    · intro x e
      split at e <;> try split at e
      all_goals cases e
      exacts [⟨trivial, Nat.le_add_right ..⟩, ⟨trivial, Nat.zero_le _⟩, ⟨parts _, Nat.le_add_right ..⟩, ⟨trivial, Nat.le_add_right ..⟩,
        (opened ..).imp_right (·.trans (Nat.le_add_left ..)), ⟨trivial, Nat.zero_le _⟩]
    · change _ = move.effort + KL.effort moves + _; rw [List.countP_cons]; omega

theorem effort_under {moves cfg z z'} (runs : KL.run cfg moves z = some z') (matrix readers y rules start x) :
    Effort ((scheduleOf matrix readers moves y rules).runUnderKey start x) (KL.effort moves + 1) := by
  obtain ⟨few, le⟩ := work_opened matrix readers moves y rules
  have once := defines_once (i := 2 ^ 24 + 4) _ runs
  rw [Schedule.runUnderKey, List.map_drop]
  refine (effort_steps _ _ _ _ fun s m => few s (List.mem_of_mem_drop m)).mono (le_trans ?_ (le.trans (by split at once <;> omega)))
  rw [List.map_drop]; exact (List.drop_sublist ..).sum_le_sum fun _ _ => Nat.zero_le _

theorem effort_keyed {F M cfg z z'} (second) (runs : KL.run cfg (F.schedules.moves.at second) z = some z') (p string a b c) :
    Effort ((parametersOf F M).verifier p second string a b c) (KL.effort (F.schedules.moves.at second) + 1) := by
  rw [Parameters.verifier, if_pos (by rfl)]
  exact effort_under runs ..

theorem light_side {F S frames g Secret} {part : FlashProve.Compiler.Committed ℕ Secret} {link} (B : Proofs.Iop.Side F S frames g part link) : ∀ I ∈ F.encoding.index, Light I := by
  rw [B.index_eq]; split <;> rintro _ ⟨⟩
  refine ⟨(B.indexed ‹_›).formed.positive.2.1, trivial, fun _ _ => ?_⟩
  exact EvenBytes.flatten (List.forall_mem_map.2 fun _ _ => congrArg (· % 2) (length_le 16 _))

theorem light_kernel {S : KL.Guarded HashCore.F128.p128} (F : S.Formed) (mode frame) : Light (Proofs.Iop.kernelIndex S mode frame) := by
  refine ⟨(KL.Public.sizes_ok (p := HashCore.F128.p128) (σ := 0) (ρ := 0) F.sizes).1.2.1, trivial, fun _ _ => ?_⟩
  exact EvenBytes.flatten (List.forall_mem_map.2 fun _ _ => congrArg (· % 2) (length_le 16 _))

theorem even_follow (tables τ keeps) (l : List Instruction) : ∀ toss held, EvenSymbols (follow tables τ keeps l toss held) := by
  induction l with rintro toss ⟨σ, κ⟩
  | nil => trivial
  | cons x l ih =>
    cases x with
    | make | message => exact ih _ _
    | draw => exact fun _ => ih _ _
    | oracle id =>
      refine ⟨fun i => EvenBytes.flatten (List.forall_mem_map.2 fun _ _ => ?_), ih _ _⟩
      rw [EvenBytes, length_le, entryWidth]; split <;> rfl

def halfWork (H : KL.Klv.Half) (linking : Bool) : ℕ := 41 * (H.code.n + (H.longer.getD H.code).n) +
  KL.effort ((H.tries linking).at false).moves + KL.effort ((H.tries linking).at true).moves + 64

theorem releases_format {T : KL.Klv.Papers} (yes : T.pair.passes) (g c) (light : ∀ I ∈ (formatOf T g c).encoding.index, Light I) (linking plan M tables ρ) : Releases (formatOf T g c).encoding linking
    ((formatOf T g c).committer linking plan M tables ρ) (halfWork (bif g then T.guard else T.model) linking) := by
  refine ⟨⟨⟨_, rfl⟩, _, rfl⟩, light, fun _ _ _ _ => even_follow _ _ _ _ _ _, fun b => KL.effort (((bif g then T.guard else T.model).tries linking).at b).moves, le_rfl,
    fun second s a b x => ?_⟩
  have plain (start) : Effort (((formatOf T g c).proof linking second).schedule.run ((formatOf T g c).proof linking second).schedule.steps 0 start)
      (KL.effort (((bif g then T.guard else T.model).tries linking).at second).moves + 1) := by
    cases linking <;> exact (effort_schedule _ _ _ _ _ _ _ _).mono (Nat.le_succ _)
  have ends : (T.pair.side g).ends false _ _ _ := (of_decide_eq_true ((of_decide_eq_true ((of_decide_eq_true yes).1 g)).2.2.2.2.2 second).2.2.1).1
  obtain ⟨last, runs, -⟩ := (Option.any_eq_true ..).1 ends
  replace runs : KL.run ((T.pair.side g).cfg false) (((bif g then T.guard else T.model).tries false).at second).moves ((T.pair.side g).start false) = some last := by cases g <;> cases second <;> exact runs
  cases linking <;> refine Effort.map ?_ _ <;> unfold CommitmentFormat.verifier <;> dsimp only <;> split
  exacts [effort_under runs .., plain _, by rename_i k; exact (k.2 rfl).elim, plain _]

theorem string_length (F M) : (parametersOf F M).randomString.length = F.schedules.index.counts.sum := by
  simp [parametersOf, KL.Index.counts]

/-- The bounds on work that klq tests. -/
structure Modest (T : KL.Klv.Papers) (links : Prop) : Prop where
  start : ∀ linking : Bool, (linking → links) → halfWork T.model linking + halfWork T.guard linking + T.index.counts.sum ≤ 2 ^ 48
  batch : 37 * T.slots + KL.effort (T.moves.at false) + KL.effort (T.moves.at true) + T.index.counts.sum + 9 ≤ 2 ^ 53

theorem modest_of {T X proofs most} (h : KL.Klv.honest T X proofs most) (le : most ≤ 2 ^ 51) : Modest T (KL.Klv.honestLinks T X) := by
  have a := Bool.and_eq_true_iff.1 h
  refine ⟨?_, ?_⟩
  · rintro (_ | _) l
    exacts [(of_decide_eq_true a.2).2.2.2.2.2.1, (of_decide_eq_true (Bool.and_eq_true_iff.1 (l rfl)).2).2.2.2]
  have : T.pair.sizes.start + 37 * T.slots + KL.effort (T.moves.at false) + KL.effort (T.moves.at true) + T.index.counts.sum + 9 ≤ 4 * most :=
    (of_decide_eq_true (Bool.and_eq_true_iff.1 a.1).2).2.2.1
  omega

theorem tier_le (S) : KL.Klv.tier S ≤ 2 ^ 51 := by unfold KL.Klv.tier; split <;> norm_num

/-- The queries of honest provers, under the work rule. Renewals are covered if `links` holds. -/
structure Cheap {P : HolographicProtocol} (H : HonestProvers P) (links : Prop) : Prop where
  tape : H.sampleTape.QueryBound 0
  linkTape : H.sampleLinkTape.QueryBound 0
  batchTape : ∀ p, (H.sampleBatchTape p).QueryBound 0
  commit : ∀ w r, (P.commit w r).toRandomized.QueryBound (2 ^ 50)
  releaseCosts : ∀ secrets ρ ρ' salts fresh, (Option.isSome ρ' → links) → Costs (H.commitOutputs secrets ρ ρ' salts fresh) (2 ^ 48 + 2 ^ 40)
  batchCosts : ∀ p index releases texts secrets ρ ρ' τ salts,
    Costs (P.proveBatch p index releases texts (H.onlineProver p secrets ρ ρ' τ texts) salts) (2 ^ 53 + 2)
  slots : ∀ p, P.maxBatchSize p ≤ 2 ^ 48
  indexer : Few (withWorkFallback P.indexer) (2 ^ 52)

theorem Cheap.release {P : HolographicProtocol} {H : HonestProvers P} {links} (c : Cheap H links) (secrets ρ ρ' salts fresh)
    (l : Option.isSome ρ' → links) : (withWorkFallback (H.commitOutputs secrets ρ ρ' salts fresh)).QueryBound (2 ^ 50) :=
  bound_mono (c.releaseCosts _ _ _ _ _ l).bound (by norm_num)

theorem Cheap.batch {P : HolographicProtocol} {H : HonestProvers P} {links} (c : Cheap H links) (p index releases texts secrets ρ ρ' τ salts) :
    (withWorkFallback (P.proveBatch p index releases texts (H.onlineProver p secrets ρ ρ' τ texts) salts)).QueryBound (3 * (2 ^ 53 + 2)) :=
  (c.batchCosts ..).bound

theorem Cheap.classes {P : HolographicProtocol} {H : HonestProvers P} {links} (c : Cheap H links) (classes) :
    Cheap { H with scoresToTry := classes } links := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem Cheap.of {P : HolographicProtocol} {H : HonestProvers P} {links T} (modest : Modest T links)
    (tape : H.sampleTape.QueryBound 0) (linkTape : H.sampleLinkTape.QueryBound 0) (batchTape : ∀ p, (H.sampleBatchTape p).QueryBound 0)
    (string : P.randomString.length = T.index.counts.sum) (salted : Salted P.weights) (symbols : P.weights.word.symbols = T.model.code.n)
    (weights : ∀ secrets ρ ρ', Releases P.weights (Option.isSome ρ') (H.committers secrets ρ ρ').1 (halfWork T.model ρ'.isSome))
    (safeguard : ∀ secrets ρ ρ', Releases P.safeguard (Option.isSome ρ') (H.committers secrets ρ ρ').2 (halfWork T.guard ρ'.isSome))
    (even : ∀ p secrets ρ ρ' τ texts second string a b c, EvenSymbols ((H.onlineProver p secrets ρ ρ' τ texts).prover second string a b c))
    (batch : ∀ p, ∃ U l, Modest U l ∧ U.index.counts = T.index.counts ∧ P.maxBatchSize p = U.slots ∧
      ∀ second string a b c, Effort (P.onlineBatch p second string a b c) (KL.effort (U.moves.at second) + 1))
    (indices : P.indices.length ≤ 32 ∧ ∀ I ∈ P.indices, Light I) : Cheap H links := by
  refine ⟨tape, linkTape, batchTape, fun w r => ?_, fun secrets ρ ρ' _ _ l => ?_, fun p _ _ _ _ _ _ _ _ => ?_, fun p => ?_, few_indexer (by have := modest.start false nofun; omega) indices.1 indices.2⟩
  · have := modest.start false nofun
    rw [halfWork] at this
    exact bound_mono (Costs.bound (n := 2 ^ 48) ((costs_string P).step (by omega) fun _ _ _ _ => (costs_commit salted).mono (by omega))) (by norm_num)
  · have := modest.start _ l
    exact (costs_releases (weights secrets ρ ρ') (safeguard secrets ρ ρ') (by omega)).mono (by omega)
  · obtain ⟨U, _, m, index, slots, effort⟩ := batch p
    exact costs_batch _ effort (even _ _ _ _ _ _) (by rw [slots, string, ← index]; have := m.batch; omega) (by norm_num)
  · obtain ⟨U, _, m, -, slots, -⟩ := batch p
    have := m.batch; omega

theorem modest_plans {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} {contents : Fin (files.last + 1) → KL.Klv.Scrolls} {first}
    (accepted : (files.last = 0 ∧ (files.rooms.setup 0).Planned (contents 0)) ∨ files.rooms.Planned contents first) (i) :
    Modest (files.contents i).schedules (KL.Klv.honestLinks (files.contents i).schedules (contents i)) := by
  obtain ⟨one, ok⟩ | ok := accepted
  · obtain rfl : i = 0 := Fin.ext (by have := i.2; rw [Fin.val_zero]; omega)
    have (F : KL.Final.PublicFiles) (X) : F.Planned X → KL.Klv.honest F.schedules X F.certificates (KL.Klv.tier F.schedules.pair) := by
      obtain ⟨_, _ | _, _ | _⟩ := F <;> exact fun k => (Bool.and_eq_true_iff.1 k).1
    exact modest_of (this ⟨files.contents 0, files.settings 0, files.sharedSlots (0 : Fin (files.last + 1))⟩ (contents 0) ok) (tier_le _)
  · exact modest_of (KL.Final.Rooms.Proof.parts ((KL.Final.Rooms.Proof.sizes ok).2 i).2).2.1 le_rfl

theorem same_counts {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) (i) : (files.contents i).schedules.index.counts = (files.contents 0).schedules.index.counts :=
  congrArg KL.Index.counts (a₁ := (files.contents i).schedules.common) (a₂ := (files.contents 0).schedules.common) (files.alike i).programs.2.2

theorem effort_files {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) (p : files.iop.BatchLayout) (second string a b c) :
    Effort (files.iop.onlineBatch p second string a b c) (KL.effort ((files.contents p.1).schedules.moves.at second) + 1) :=
  effort_keyed (F := (files.rooms.setup p.1).toPublicFiles) second (Proofs.Iop.online_runs (files.kernel_passes p.1) second) ..

theorem light_files {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) : files.iop.indices.length ≤ 32 ∧ ∀ I ∈ files.iop.indices, Light I := by
  refine ⟨(List.length_filterMap_le ..).trans ((List.length_ofFn).trans_le files.few), fun I m => ?_⟩
  obtain ⟨i, e⟩ := List.mem_ofFn.1 (List.reduceOption_mem_iff.1 m)
  obtain ⟨p⟩ := (KL.Final.Proof.facts (files.rooms.setup i)).2.1
  have B := files.sameIndexed ⟨i, (files.placeEquiv i).symm p⟩
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 (B.publicIndex_eq.symm.trans e)
  exact light_kernel B.formed ..

theorem releases_files {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) (g linking plan M tables ρ) : Releases (files.format g).encoding linking
    ((files.format g).committer linking plan M tables ρ) (halfWork (bif g then (files.contents 0).schedules.guard else (files.contents 0).schedules.model) linking) := by
  cases g
  exacts [releases_format (files.kernel_passes 0) false _ (light_side (files.weightsSide 0)) .., releases_format (files.kernel_passes 0) true _ (light_side (files.safeguardSide 0)) ..]

theorem cheap_tables {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} (tables : Tables files) {contents : Fin (files.last + 1) → KL.Klv.Scrolls} {first}
    (accepted : (files.last = 0 ∧ (files.rooms.setup 0).Planned (contents 0)) ∨ files.rooms.Planned contents first) (alone classes) :
    Cheap (tables.provers contents alone classes) (KL.Klv.honestLinks (files.contents 0).schedules (contents 0)) :=
  .of (modest_plans accepted 0) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (string_length (files.rooms.setup 0).toPublicFiles ⟨files.model, ⊤, ⊤⟩) ⟨⟨_, rfl⟩, _, rfl⟩ rfl
    (fun _ _ _ => releases_files files false ..) (fun _ _ _ => releases_files files true ..)
    (fun _ _ _ _ _ _ _ _ _ _ _ => even_follow _ _ _ _ _ _)
    (fun p => ⟨_, _, modest_plans accepted p.1, same_counts files p.1, rfl, effort_files files p⟩) (light_files files)

theorem cheap_plans {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} (plans : ProverSetup files) :
    Cheap plans.provers (KL.Klv.honestLinks (files.contents 0).schedules (plans.description 0)) := cheap_tables _ plans.accepted _ _

end Proofs.Keys
