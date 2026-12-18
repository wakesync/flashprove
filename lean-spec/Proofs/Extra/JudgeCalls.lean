-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.JudgeAnswers
import Proofs.Extra.JudgeReads
import Proofs.Goals.ExtraJudges
import Proofs.Pair.JudgedFit

/-! The calls for a judge's bits and for the flag. -/

noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Extra.Named
open Statements Proofs.Front Proofs.Judges Proofs.Extra.Judged
open KL.Entry.Judge (renamed within)

attribute [local irreducible] decides HolographicProtocol.checkPublished SeparatedParameters.separatorsPass in
theorem shows {K} {T : Translator K} {pp : SeparatedParameters K T} {r p key strings opening D text bit h} (long : 2 ≤ List.length text)
    (no : ¬ pp.onTensors.Takes text → bit = true ∧ pp.separatorsPass.evaluate h = true ∧ (pp.iop.checkPublished (D, strings.safeguardCommitment) strings).evaluate h = true)
    (yes : ¬¬ pp.onTensors.Takes text → (T.checkSeparators pp.description pp.separators (pp.iop.indexOf p)).evaluate h = true ∧
      (decides (pp.iop.checkAll D strings.safeguardCommitment r (p, key, strings) opening)).evaluate h = true ∧ r = pp.onTensors.judgeRequest text r.bits ∧ bit = r.bits.testBit 0) :
    (AnyProof.showsBit ⟨pp, r, (p, key, strings), opening⟩ D strings.safeguardCommitment text bit).evaluate h = true := by
  unfold AnyProof.showsBit
  dsimp only
  rw [if_pos ⟨long, rfl⟩]
  split
  · next k => simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, no k, Bool.and_self]
  · next k =>
    obtain ⟨a, b, c, d⟩ := yes k
    simp only [AnyProof.accepted, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, a, b, ← c, ← d, Bool.and_self, decide_true]

attribute [local irreducible] decides HolographicProtocol.checkAll in
theorem exact_answers (J : Judge) (raw : RawVerifierDescription) (p : J.iop.BatchLayout) (first D) (published : ProofStrings)
    (batches : List (Bytes × List (ℕ × ℕ × Bytes × Bytes))) (requests : List (ℕ × List Token × List Token)) :
    KL.Entry.Judge.verify (within J.contents.schedules.terms J.description) J.promptLength first
      (batches.map fun x => (J.iop.decisions D (p, raw.key p, { (raw.proof p published).2.2 with batch := x.1 }),
        x.2.map fun y => ⟨y.1, 0, 0, 0, y.2.2.1.toByteArray, y.2.1, y.2.2.2.toByteArray⟩))
      (requests.map fun x => { number := x.1, temperature := 0, seed := .empty, prompt := x.2.1, reply := x.2.2 }) =
    requests.map fun x => let s := x.2.1 ++ x.2.2; let t := renamed J.contents.schedules.terms first s
      if s.length < 2 then none else if ¬ (src J).HasRoom first s then some true else (do
        let (batch, bits, client, opening) ← batches.findSome? fun (batch, lines) => (lines.lookup x.1).map (batch, ·)
        guard ((J.translated raw).passes 0 none { published with batch, slotString := client }
          ((J.translated raw).iop.checkAll D published.safeguardCommitment ⟨(J.requestFor t).prompt, (J.requestFor t).output, 20, bits⟩ · opening))
        pure (bits.testBit 0)) := by
  rw [verify_eq batches _ _ (fun _ _ => rfl), List.map_map]
  refine List.map_congr_left fun x _ => ?_
  dsimp only [Function.comp]
  generalize x.2.1 ++ x.2.2 = s
  by_cases two : 2 ≤ s.length; swap; · rw [if_neg two, if_pos (by omega)]
  rw [if_pos two, if_neg (not_lt.2 two), ite_not]
  refine if_ctx_congr .rfl (fun _ => ?_) fun _ => rfl
  obtain ⟨q, at'⟩ := Front.chosen_some (c := fun _ : J.iop.BatchLayout => True) ⟨default, trivial⟩
  obtain rfl : q = p := (Unique.uniq (uniquePlacement J) q).trans (Unique.uniq _ p).symm
  have layout : (J.translated raw).batchLayout 0 none = some q := by
    simp only [Judge.translated, and_self, if_true]; exact at'
  induction batches with
  | nil => rfl
  | cons b l ih =>
    rw [List.findSome?_cons, List.findSome?_cons, find_lookup _ (fun _ => rfl)]
    rcases b.2.lookup x.1 with _ | ⟨v, client, opening⟩; · exact ih
    simp only [Option.map_some, Option.join_some, Option.bind_eq_bind, Option.bind_some, KeyedIOP.passes, layout, Option.any_some, KL.Entry.Judge.askedOf,
      show KL.Entry.Judge.asking (within J.contents.schedules.terms J.description) J.promptLength first _ = _ from asking_eq J first _, guard]
    have back (l : Bytes) : l.toByteArray.toList = l := by simp only [KL.Bridge.Tie.toList_eq, Quick.Run.L_toByteArray]
    conv_rhs => rw [← back client, ← back opening]
    exact (if_congr (iff_of_eq rfl) rfl rfl).trans (apply_ite (fun o : Option Unit => o.bind fun _ => some (v.testBit 0)) _ (some ()) none).symm

theorem text_eq {s : Statements.Spec} {own : KL.Dsl.Judge} {Z : KL.Ends.Terms} (e : Z.start = own.start_token) (r : KL.Eval.Request) :
    (judgeText s own r).length = r.text.length ∨ r.text = [] ∧ (judgeText s own r).length < 2 := by
  unfold judgeText; generalize r.text = l; cases l <;> split <;> simp
theorem text_at {s : Statements.Spec} {own : KL.Dsl.Judge} {Z : KL.Ends.Terms} (e : Z.start = own.start_token) {r : KL.Eval.Request} (two : 2 ≤ r.text.length) : renamed Z s.start r.text = judgeText s own r := by
  unfold judgeText renamed; rw [e]; generalize r.text = l at two; obtain _ | ⟨_, l⟩ := l; · cases two
  cases s.start <;> cases own.start_token <;> rfl

set_option maxHeartbeats 800000 in
attribute [local irreducible] VerifierDescription.cachedJudge KL.Entry.holding KL.Entry.held KL.Entry.Judge.verify KL.Klv.verifyHeld KL.Entry.policy decides HolographicProtocol.checkAll AnyProof.showsBit in
theorem _root_.Proved.executableJudgeCallsAreRight : delta% Statements.Goal.executableJudgeCallsAreRight := by
  refine ⟨fun judge s name build logging D published batches requests answers run => ?_, fun pp t _ _ k W G r bit v => Pair.Judged.flag pp.toPublicParameters k v bit⟩
  simp only [runJudge, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
  obtain ⟨text, stated, first, stored, second, holds, file, held, start, names, rfl⟩ := run
  obtain ⟨J, x, a, tied, listed, -⟩ := readsTied judge; have told : Says judge.onTensors J := ⟨tie_of tied, listed⟩
  obtain rfl := Option.mem_unique a.2.2 stated
  obtain ⟨_, u, _, -, keeps, seals⟩ := stored_gives stored
  obtain ⟨-, J', read, rfl, hints, -, all⟩ := judgeProgramRunsValidityChecks _ _ _ _ _ keeps seals
  obtain rfl := Is.one (is_of read u hints) a
  have named := names; obtain ⟨⟨-, ⟨n, own⟩, mem, e, found⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 named
  obtain rfl : name = n := e.symm
  obtain ⟨_, found', judging, -⟩ := tied.1.judging; cases found.symm.trans found'
  have start : J'.contents.schedules.terms.start = own.start_token := (KL.Final.Judge.Proof.named (src J')).1.2.2.2.trans (KL.Final.Judge.Proof.settings (judge := src J') found).2.2.2.2
  refine ⟨own, tied.2.1 ▸ judging, mem, ?_⟩
  let raw := judge.description.raw 0
  let p : J'.iop.BatchLayout := default
  rw [← Proofs.Surface.fileHash_eq] at holds held
  obtain ⟨-, terms, checked, same⟩ := ((all p).2 D published _ logging).1 _ holds _ _ held
  have exact batches requests : runJudge s.toSpec judge.description build logging name D published batches requests = some (requests.map fun (number, r) =>
      if (judgeText s own r).length < 2 then none else if ¬ judge.onTensors.Takes (judgeText s own r) then some true else do
        let (batch, bits, client, opening) ← batches.findSome? fun (batch, lines) => (lines.lookup number).map (batch, ·)
        guard (judge.published.translated.passes 0 none { published with batch, slotString := client } (judge.published.translated.iop.checkAll D published.safeguardCommitment (judge.onTensors.judgeRequest (judgeText s own r) bits) · opening))
        pure (bits.testBit 0)) := by
    rw [Proofs.Surface.fileHash_eq] at holds held
    simp only [runJudge, Option.bind_eq_bind, Option.pure_def, show (judge.description.raw 0).statement = _ from u, stored, holds, held, names, Option.bind_some, same, terms, told.request]
    rw [a.stored]
    have k := exact_answers J' raw p s.start D published batches (requests.map fun y => (y.1, y.2.prompt, y.2.reply))
    simp only [List.map_map, Function.comp_def] at k
    refine congrArg some (k.trans (List.map_congr_left fun ⟨number, r⟩ _ => ?_))
    change (if r.text.length < 2 then _ else if ¬ (src J').HasRoom s.start r.text then _ else _) = (if (judgeText s own r).length < 2 then _ else _)
    by_cases two : 2 ≤ r.text.length; swap
    · rw [if_pos (not_le.1 two), if_pos ((text_eq start r).elim (· ▸ not_le.1 two) (·.2))]
    have len := (text_eq (s := s) start r).resolve_right fun z => by rw [z.1] at two; cases two
    rw [if_neg (not_lt.2 two), if_neg (not_lt.2 (len ▸ two)), ← text_at start two]
    exact if_congr (not_congr (told.room _ _ two).symm) rfl rfl
  refine ⟨fun number r bit gives => ?_, exact⟩
  have e := (exact batches requests).symm.trans (show _ = some _ by
    rw [Proofs.Surface.fileHash_eq] at holds held
    simp only [runJudge, Option.bind_eq_bind, Option.pure_def, show (judge.description.raw 0).statement = _ from u, stored, holds, held, names, Option.bind_some]; rfl)
  rw [← Option.some.inj e, ← List.map_id requests, List.map_map, List.zip_map'] at gives
  obtain ⟨_, -, gives⟩ := List.mem_map.1 gives
  obtain ⟨rfl, gives⟩ := Prod.mk.inj gives
  dsimp only [Function.comp, id] at gives
  obtain ⟨t, is⟩ : ∃ t, t = judgeText s own r := ⟨_, rfl⟩; simp only [← is] at gives ⊢; clear is
  obtain ⟨long, gives⟩ := Option.ite_none_left_eq_some.1 gives; replace long := not_lt.1 long
  have moved : ∀ I : KeyedIOP ProverDescription, I = J'.translated raw → ∀ q batch client, let π : ProofStrings := { published with batch, slotString := client, weights.key := I.commitKey q false, safeguard.key := I.commitKey q true }
      I.iop.indexOf q = 0 ∧ (I.iop.checkPublished (D, published.safeguardCommitment) π).evaluate blake2bHash = true ∧ ∀ y o, I.passes 0 none { published with batch, slotString := client } (I.iop.checkAll D published.safeguardCommitment y · o) →
        (decides (I.iop.checkAll D published.safeguardCommitment y (q, I.key q, π) o)).evaluate blake2bHash = true := by
    rintro _ rfl q batch client
    obtain rfl : q = p := Unique.uniq (uniquePlacement J') q
    refine ⟨rfl, checked, fun y o yes => ?_⟩
    obtain ⟨q, -, yes⟩ := (Option.any_eq_true ..).1 yes
    obtain rfl : q = p := Unique.uniq (uniquePlacement J') q
    exact yes
  split at gives <;> rename_i takes
  · cases gives
    exact ⟨[], 0, [], [], .inl takes, fun q => shows (pp := judge.published) long (fun _ => ⟨rfl, (labelsPass_eq ..).trans a.stored_pass, (moved _ a.stored q _ _).2.1⟩) (absurd takes)⟩
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at gives
  obtain ⟨⟨batch, v, client, opening⟩, line, _, passes, rfl⟩ := gives
  obtain ⟨⟨b, lines⟩, m, z⟩ := List.exists_of_findSome?_eq_some line
  obtain ⟨_, z, k⟩ := Option.map_eq_some_iff.1 z; obtain ⟨rfl, rfl⟩ : b = batch ∧ _ := Prod.mk.inj k
  replace passes := (Option.ite_none_right_eq_some.1 passes).1
  obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 z
  exact ⟨_, v, client, opening, .inr ⟨lines, m, (show lines = _ from e) ▸ List.mem_append_right _ (.head _)⟩, fun q => let ⟨zero, _, d⟩ := moved _ a.stored q b client
    shows (pp := judge.published) long (absurd · takes) fun _ => ⟨(show judge.published.iop.indexOf q = 0 from zero) ▸ a.stored_pass, d _ _ passes, rfl, rfl⟩⟩

end Proofs.Extra.Named
