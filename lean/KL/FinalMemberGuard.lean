-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalMemberGuard.lean: a safeguard holds members of the blocks of constraints, and all members can be committed. -/
import KL.FinalSpecRuns
import KL.MemberGuard
import KL.BlockOnto
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Blocks
open Dsl (Inputs)
/-- The safeguard's tensors, without weights. -/
def PublicFiles.Safeguard.alone {files : PublicFiles} (safeguard : files.Safeguard) : Spec.Tensors := Bridge.tensors .guard (files.layout.laid.getD 0 []) safeguard.1
variable [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Inputs} (tie : inputs.Ties setup.schedules setup.layout text)
include tie in
theorem tensors_alone (safeguard : setup.Safeguard) (weights : setup.Weights) : safeguard.tensors weights = safeguard.alone := by
  obtain ⟨⟨⟨_, n, -⟩, -⟩, -⟩ := weights.plain.2.2; have := ((List.getElem?_eq_some_iff.1 n).1.trans_eq (List.length_map _)).trans_eq (of_decide_eq_true tie.seated.2).1.2.1
  exact congrArg (fun d => tensors .guard (setup.layout.laid.getD d []) safeguard.1) (Nat.lt_one_iff.1 this)
include read tie
theorem Proof.guarded : let T := setup.schedules; let L := setup.layout; let Z := (tableOf T L).sizes; ∃ (E : Model) (X : Says.Further) (ex : _), (Eval.sits E X.toFacts ex inputs.tokens inputs.read ∧ Eval.apart inputs.read X.steps.shown) ∧
    (Z = Blocks.sizesOf E E.channels (rawSizes (L.only .guard)) ∧ E.vocabulary ≤ 2 ^ 20 ∧ E.prompted ≠ some 0) ∧ (∀ s : setup.Safeguard, E.Shaped s.alone ∧ Lawful X T L ((tableOf T L).values s.1)) ∧
    ((∀ Y ∈ setup.further, ∃ P once, Y.1.blankFaults T.unfed L P once = []) → ∀ x, Lawful X T L x → ∃ s : setup.Safeguard, Z.Agree x ((tableOf T L).values s.1)) := by
  intro T L Z
  obtain ⟨⟨-, two, -⟩, each, stock⟩ := of_decide_eq_true tie.seated.2; obtain ⟨P, e⟩ := List.length_eq_one_iff.1 two; have mem : P ∈ pair T L := e ▸ .head _
  have r := reads_ok tie.readable; obtain ⟨B, e', z⟩ := Blocks.one T L; obtain ⟨far, rows⟩ := List.append_eq_nil_iff.1 tie.roomy; replace far := Even.need_nil.1 far; obtain ⟨cards, holds⟩ := Blocks.rows_ok rows e'
  obtain ⟨_, m, y⟩ := (each P mem).2.2; cases List.mem_singleton.1 (e' ▸ m)
  let f (S : Player) := let S := S.ends; (S.body.probes, S.spare, S.channels, S.many, S.patterns, S.anchored, S.question, S.number, S.vocabulary, S.prompted, S.start)
  have same : f B = f P := by
    have : (pair T L).map f = (pairAt T L oneSlot).map f := by
      clear * -; clear_value T L
      cases near : L.lineup.spread; · rw [pair, show unshared T L = ⟨8, _, _, false⟩ by rw [unshared, Lineup.cards, near]; rfl]; exact Lineup.map_members _ (h'' := .inl near)
      unfold pair pairAt Setup.members; revert near; cases L.lineup <;> first | (rintro ⟨⟩ <;> rfl) | exact fun _ => rfl
    rw [e, e'] at this; exact (List.singleton_inj.1 this).symm
  simp only [f, Prod.mk.injEq] at same
  have shaped {s} (k : guards T L s) : P.ends.Shaped (tensors .guard (L.laid.getD 0 []) s) := by simpa only [Model.Shaped, Model.sunk, y, same] using shaped_of e' k
  have sizes (ok : B.ends.ok) (full : B.ends.prompted ≠ some 0) : Z = Blocks.sizesOf P.ends P.ends.channels (rawSizes (L.only .guard)) ∧ P.ends.vocabulary ≤ 2 ^ 20 ∧ P.ends.prompted ≠ some 0 :=
    ⟨z.trans (by simp only [Blocks.sizesOf, y, same]), by simpa only [same] using Allow.GuardRules.small_vocabulary ok, by simpa only [same] using full⟩
  have yes := setup.accepted; unfold PublicFiles.Accepted at yes; rw [Proof.ahead_eq] at yes; obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes; replace h := (before_ok h).2.2.2.2
  have st := read.stated; split_ifs at st with plain
  · obtain ⟨⟨-, usual⟩, states⟩ := of_decide_eq_true plain
    have none : B.ends.prompted = none := same.2.2.2.2.2.2.2.2.2.1.trans ((congrArg (fun Z : Terms => Z.prompted) ((Proof.facts setup).2.2.2.2.2 P mem)).trans ((Proof.classifier_eq setup).symm.trans (by rw [PublicFiles.classifier, st]; rfl)))
    have ok : B.ends.ok ∧ B.ends.question ≠ 0 := by
      suffices sideFaults T.thin.unfed L setup.oneTimeNames = [] from of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 this).1) _ (List.mem_map_of_mem m)
      clear * - h st; obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> cases st <;> exact (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1)).2
    have mean : setup.meaning = pairMeaning T L := by unfold PublicFiles.meaning; rw [st]
    refine ⟨P.ends, { Says.Further.ofText T L text "" with toFacts := {}, steps.shown := [] }, _, ⟨stock usual (states.imp (fun k => (overTheStatement setup st text k).1.2.1.1) fun k => (overTheStatementOfAClass setup st text k).1.2.1.1) P mem,
      decide_eq_true fun a u => ⟨fun _ => nofun, (of_decide_eq_true far a u).2⟩⟩, sizes ok.1 (by simp [none]), fun s => ?_, fun _ x k => ?_⟩
    · have g : guards T L s.1 := (congrArg (·.Shaped s.1) mean).mp s.2.2
      exact ⟨shaped g, plain_stock r (e' ▸ List.forall_mem_singleton.2 none) g, fun _ _ => ⟨nofun, nofun, nofun⟩, nofun, nofun⟩
    obtain ⟨s, a, b, c, -⟩ := onto_at e' r ⟨ok, cards, by simp [none]⟩ holds (absurd rfl) k
    exact ⟨⟨s, a, (congrArg (·.Shaped s) mean).mpr b⟩, c⟩
  obtain ⟨⟨Y, a⟩, u⟩ := Option.ne_none_iff_exists'.1 st.1; obtain ⟨w, v, -⟩ := Entry.further_some (st.2.symm.trans u); cases w; dsimp only at v
  have c : Y.faultsBy T.thin.unfed L setup.oneTimeNames setup.batchNames setup.shared = [] := by
    clear * - h u; obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup <;> cases u <;> exact List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1
  obtain ⟨ok, fk, pk⟩ := Blocks.checked c e'; have some n := (fk.2.2.2.2.2.2 0 n).1.false
  have mean : setup.meaning = Y.meaning T L := by unfold PublicFiles.meaning; rw [u]
  refine ⟨P.ends, Y, Y.expressions, by subst v; exact ⟨(each P mem).1, far⟩, sizes ok.1 some, fun s => ?_, fun blank x k => ?_⟩
  · have g : (Y.meaning T L).Shaped s.1 := mean ▸ s.2.2
    exact ⟨shaped g.1, lawful c r g⟩
  obtain ⟨_, _, blank⟩ := blank _ u; obtain ⟨-, pitch, filled⟩ := blank_gives blank e' pk
  obtain ⟨s, a, -, b, d⟩ := onto_at e' r ⟨ok, cards, some⟩ holds filled k
  exact ⟨⟨s, a, mean ▸ d fk pitch⟩, b⟩
/-- **Each safeguard holds members** of the spec's blocks, whatever the weights. -/
theorem safeguardsHoldMembers (safeguard : setup.Safeguard) : List.Forall₂ (Eval.ConstraintSet.IsMember inputs.read) (inputs.read.blocksIn safeguard.alone) inputs.read.blocks := by
  obtain ⟨E, X, _, ⟨sits, -⟩, ⟨z, -, some⟩, k, -⟩ := Proof.guarded setup read tie; obtain ⟨a, b⟩ := k safeguard
  obtain ⟨room, w⟩ := reads_ok tie.readable; replace w i hi := (w safeguard.1).1 i (per_lt hi); unfold Lawful at b; rw [raw_eq] at w; rw [z] at room w b
  exact Eval.members sits a ((facts_iff room w).2 ⟨b.2.1, b.2.2.1⟩) ((tokens_iff room w some).1 b.1.2.2).2
theorem Proof.blocksLaid (some : setup.Safeguard) (blank : ∀ Y ∈ setup.further, ∃ P once, Y.1.blankFaults setup.schedules.unfed setup.layout P once = []) {blocks} (members : List.Forall₂ (Eval.ConstraintSet.IsMember inputs.read) blocks inputs.read.blocks) :
    ∃ safeguard : setup.Safeguard, List.Forall₂ (Eval.ConstraintSet.Alike inputs.read.vocab inputs.read.width) (inputs.read.blocksIn safeguard.alone) blocks := by
  obtain ⟨E, X, _, ⟨sits, far⟩, ⟨z, few, -⟩, k, onto⟩ := Proof.guarded setup read tie; obtain ⟨room, w⟩ := reads_ok tie.readable
  unfold Lawful at k onto; simp only [raw_eq] at w; rw [z] at room w k onto
  obtain ⟨x, law, all⟩ := Eval.laid sits far few room (k some).2 members; obtain ⟨s, a⟩ := onto blank x law
  refine ⟨s, all _ ⟨fun i hi j hj c hc => (a.1 i hi j hj c hc).trans ?_, fun v hv p hp k hk => (a.2 v hv p hp k hk).trans ((w _).2 v hv p hp k hk).symm⟩⟩
  rw [(of_decide_eq_true sits).1.1]; exact ((w _).1 i (per_lt hi) j hj c hc).symm
/-- **All members can be committed**, behind the plans' check: some safeguard holds blocks that add as many tokens, and reveal and score alike under each model of the spec's vocabulary and width. -/
theorem membersOfBlocksAreCommitted {plans} (planned : setup.Planned plans) {blocks} (members : List.Forall₂ (Eval.ConstraintSet.IsMember inputs.read) blocks inputs.read.blocks) :
    ∃ safeguard : setup.Safeguard, List.Forall₂ (Eval.ConstraintSet.Alike inputs.read.vocab inputs.read.width) (inputs.read.blocksIn safeguard.alone) blocks := by
  refine Proof.blocksLaid setup read tie ((nothingIsEmpty setup).2.2.2.2.2 plans planned).1.some (fun Y m => ?_) members
  unfold PublicFiles.Planned at planned; rw [m] at planned
  exact ⟨_, _, (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 planned).2).2)).1).2⟩
omit read tie
/-- Such blocks make the same requests valid, with the same number on the wire. -/
theorem validAlike {spec : Dsl.Spec} {M : Eval.LanguageModel} {blocks others r bits} (h : List.Forall₂ (Eval.ConstraintSet.Alike spec.vocab spec.width) blocks others) (ends : (Eval.eval spec M).vocab = spec.vocab ∧ (Eval.eval spec M).d_model ≤ spec.width)
    (valid : Eval.AllValid spec M others r bits) : Eval.AllValid spec M blocks r bits ∧ Eval.wire blocks (Eval.eval spec M) r = Eval.wire others (Eval.eval spec M) r := by
  obtain ⟨fit, scores, rfl, plain⟩ := valid; have t := ends.1 ▸ fit.2.2.1; unfold Eval.AllValid Eval.wire; generalize Eval.eval spec M = R at *
  suffices blocks.map (·.addedTokens) = others.map (·.addedTokens) ∧ (∀ B ∈ blocks, B.CorrectlyScored R r) ∧ blocks.flatMap (·.revealed R r) = others.flatMap (·.revealed R r) ∧ blocks.flatMap (·.wire R r) = others.flatMap (·.wire R r) from
    ⟨⟨this.1 ▸ fit, this.2.1, this.2.2.1.symm, plain⟩, by rw [this.2.2.2]⟩
  clear fit; induction h with | nil => simp | cons p _ ih => ?_
  obtain ⟨a, b⟩ := List.forall_mem_cons.1 scores; have k := p.2 R r ends.2 t
  simp only [List.map_cons, List.flatMap_cons, List.forall_mem_cons, p.1, k, ih b, a, true_and, and_true]; exact (ih b).2.1
end KL.Final
