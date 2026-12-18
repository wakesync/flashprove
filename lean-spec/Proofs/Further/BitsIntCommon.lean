-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Further.BitsIntGains
import Proofs.Further.BitsIntHybrid
import Proofs.Pair.Common

/-! A request that models of all blocks have in common, by members whose saturation bit is known. -/

namespace Proofs.Pair.Key
open KL KL.Final KL.Klv KL.Bridge KL.Ends KL.Eval
open KL.Dsl (Inputs)

theorem either {spec : Dsl.Spec} {P D} (framed : spec.framed = .ok (.menu P D)) {M} (member : IsMember spec M) (is : schemeOf M = .hybrid) (b : Bool) :
    ∃ N, IsMember spec N ∧ schemeOf N = .hybrid ∧ (∀ l, (eval spec N).greedy l = 0) ∧ ∀ l, (eval spec N).saturated l = b := by
  cases M <;> cases is; rename_i N
  have ⟨family, m, inst, _, k⟩ := member
  have wide := (Menu.steps_hybrid (Dsl.Spec.hosted_stepped (let ⟨_, _, _, _, k, _⟩ := Dsl.Spec.framed_ok framed; k) _ m) inst).1
  refine ⟨.hybrid (Hybrid.hushed N b), Hybrid.member_hushed member, rfl, fun _ => first_zero (masked k.2.2.1.2.2.2.1) _, fun l => ?_⟩
  cases b; exacts [Hybrid.unsaturated k (Nat.le_of_dvd (Finset.mem_Icc.1 k.2.2.1.2.1).1 wide) _ _, Hybrid.saturated k _ _]

theorem calmly {spec : Dsl.Spec} {P D} (framed : spec.framed = .ok (.menu P D)) (free : ∀ m ∈ spec.families, Dsl.Value.Free m.value.parts) {M} (member : IsMember spec M) :
    ∃ N, IsMember spec N ∧ schemeOf N = schemeOf M ∧ (∀ l, (eval spec N).greedy l = 0) ∧ ∀ l, (eval spec N).saturated l = false := by
  by_cases is : schemeOf M = .hybrid; · exact is ▸ either framed member is false
  obtain ⟨rfl, _, -, ⟨plain, -⟩, -⟩ := Dsl.Spec.framed_neat framed
  cases M <;> rename_i N <;> obtain ⟨E, l⟩ := N <;> obtain ⟨family, m, inst, paid, b⟩ := member
  · obtain ⟨-, -, fit, -⟩ := Menu.plainly_ok plain m
    obtain ⟨⟨-, key⟩, -⟩ := Menu.lodged_transformer fit inst paid.affords fun x u => by
      unfold Transformer.InBounds at b; dsimp only at b; split at b
      · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem u; obtain ⟨_, _, _, _, _, _, e, -⟩ := b.1 i lt; exact ⟨_, _, _, _, _, _, (List.getElem?_eq_some_iff.1 e).2⟩
      · obtain ⟨-, _, _, -, -, l⟩ := b; obtain ⟨_, _, _, _, _, _, _, e, -⟩ := l x u; exact ⟨_, _, _, _, _, _, e⟩
    obtain ⟨p, c, S, q, ⟨hd, e, r⟩, t⟩ : Transformer.CommitBounds _ := (if_neg (by simpa using key)).mp b
    let N : Network Transformer.scheme := ⟨{ (E : Int.WeightedEnds) with headWeights := 0 }, l⟩
    have k : Transformer.CommitBounds N := ⟨p, c, S, q, ⟨hd, ends_zero e, r⟩, t⟩
    refine ⟨.transformer (Transformer.calmed N), Transformer.member_calmed free key ⟨family, m, inst, paid, (if_neg (by simpa using key)).mpr k⟩, rfl, fun _ => first_zero (fun v => ?_) _, Transformer.unsaturated k _⟩
    have a : (E : Int.WeightedEnds).head.maskBits = 31 ∧ (E : Int.WeightedEnds).head.shift = 11 := ⟨congrArg (·.maskBits) hd, congrArg (·.shift) hd⟩
    show Int.WeightedEnds.logits _ _ v ≤ Int.WeightedEnds.logits _ _ 0
    simp only [Int.WeightedEnds.logits, Transformer.calmed, N, a]; exact masked e.2.2.1 v
  · exact absurd rfl is
  · obtain ⟨h, x, t, rope, ω, η, p, ⟨q, e, r⟩, u⟩ := b
    exact ⟨.general (General.calmed ⟨{ (E : General.Ends) with head := 0 }, l⟩), General.member_calmed free ⟨family, m, inst, paid, h, x, t, rope, ω, η, p, ⟨q, ends_zero e, r⟩, u⟩, rfl, fun _ => first_zero (masked e.2.2.1) _, General.unsaturated _ _⟩
  obtain ⟨-, -, fit, -⟩ := Menu.plainly_ok plain m
  exact absurd (inst.1.1 ▸ (of_decide_eq_true fit).1.1) nofun

theorem commonBits [KL.Final.Intake] (setup : Final.Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Inputs} (tie : x.Ties setup.schedules setup.layout text) (plain : Plain x.own x.read)
    (made : Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = []) {P D} (walk : x.read.walk = .ok (.menu P D)) (noSample : P.spec = "") (listed : x.own.decoding.lists 20)
    (sets : ∀ {blocks}, List.Forall₂ (ConstraintSet.IsMember x.read) blocks x.read.blocks → ∃ s : setup.Safeguard, List.Forall₂ (ConstraintSet.Alike x.read.vocab x.read.width) (x.read.blocksIn s.alone) blocks)
    (w₀ : setup.Weights) (s₀ : setup.Safeguard) {c' words reply} (fit : setup.WellFormed (c' :: words) reply) :
    ∃ (s : setup.Safeguard) (r : Eval.Request) (bits : Bool → List (String × Bool)), ∀ family ∈ x.read.families,
      let Has (b : Bool) : Prop := ∃ w : setup.Weights, ∃ M ∈ x.read.opened w.tensors, schemeOf M = family.scheme ∧
        setup.WellFormed (0 :: (toWire x.read r (bits b)).1.1.tail) (toWire x.read r (bits b)).1.2 ∧ AllValid x.read M (x.read.blocksIn s.alone) r (bits b)
      (∃ b, Has b) ∧ (family.scheme = .hybrid → ∀ b, Has b) ∧ ((∀ m ∈ x.read.families, Dsl.Value.Free m.value.parts) → Has false) := by
  have d := Dsl.ok_of (Option.isSome_iff_exists.1 tie.walked.1).choose_spec
  have e : setup.layout.lineup = .menu P D := by
    obtain ⟨V, a, k, -⟩ := Dsl.Spec.derives_ok d; cases a.symm.trans walk; revert k; cases setup.layout.lineup <;> intro k <;> cases k; rfl
  have framed := (Dsl.Spec.framed_of d e).2
  have sizes (w : setup.Weights) (M) (m : M ∈ x.read.opened w.tensors) : let R := eval x.read M; R.vocab = x.read.vocab ∧ R.context = x.read.context ∧ R.d_model ≤ x.read.width := by
    obtain ⟨_, _, _, _, reads, -⟩ := Proof.gives setup read tie w
    obtain ⟨_, m', k, -⟩ := Proof.opensMember setup read tie reads; cases m.symm.trans m'; exact ⟨k.ends.1, k.ends.2.1, k.ends.2.2.2⟩
  obtain ⟨_, _, _, sits⟩ := tie.sits; obtain ⟨_, one, -, k⟩ := one_block sits; obtain ⟨B, b, -⟩ := k s₀.alone
  have members : List.Forall₂ (ConstraintSet.IsMember x.read) [muted B] x.read.blocks := by
    have := safeguardsHoldMembers setup read tie s₀; rw [b, one] at this; rw [one]; exact .cons (muted_member (List.forall₂_cons.1 this).1) .nil
  obtain ⟨s, same⟩ := sets members
  obtain ⟨words, reply, _, k, holds, -⟩ := requests setup read tie w₀ s fit listed
  obtain ⟨-, M₀, m₀, -, ⟨_, formed, scored, -, rest⟩, -⟩ := (Inputs.holds_all tie).1 holds
  let r : Eval.Request := .ofWire (request (20 :: words) reply)
  refine ⟨s, r, fun b => (muted B).revealed (flat x.read.vocab b) r, fun family m => ?_⟩
  intro Has
  have has {N} (member : IsMember x.read N) (u : schemeOf N = family.scheme) (quiet : ∀ l, (eval x.read N).greedy l = 0) : Has ((muted B).bit (eval x.read N) r .saturation) := by
    obtain ⟨w, M, n, alike, y⟩ := keeps setup read tie made e member
    have p := sizes w M n; have q := sizes w₀ M₀ m₀
    have valid : AllValid x.read M (x.read.blocksIn s.alone) r _ :=
      ⟨by unfold Eval.Request.WellFormed at formed ⊢; rw [p.1, p.2.1, ← q.1, ← q.2.1]; exact formed, fun B m n D z => ⟨(scored B m n D z).1, by simp [r, Scored.IsMet, Request.ofWire, request]⟩, rfl, rest⟩
    have bits := ((valid_iff alike ⟨p.1, p.2.2⟩ members same ..).2 valid).2.2.1
    rw [List.flatMap_singleton, revealed_flat quiet formed.1, ← alike.sizes.1, p.1] at bits; rw [bits] at valid
    exact ⟨w, M, n, y.trans u, (wellFormed_iff setup x tie _ _).2 (takes_of setup read tie plain s p.1 valid (long setup tie k)), valid⟩
  obtain ⟨N, member, u⟩ := Proof.schemes setup read tie e noSample (Proof.committed made e (unfixed_ofRead read 0) setup.listed.2.2.1) family m
  have known {N b} (member : IsMember x.read N) (u : schemeOf N = family.scheme) (quiet : ∀ l, (eval x.read N).greedy l = 0) (bit : ∀ l, (eval x.read N).saturated l = b) : Has b := by
    convert has member u quiet
    have := List.length_pos_iff.2 (show r.prompt ≠ [] from formed.1)
    cases b <;> simp [ConstraintSet.bit, bit, Eval.Request.text]; exact ⟨0, by omega⟩
  exact ⟨let ⟨_, member, v, quiet⟩ := silent framed member; ⟨_, has member (v.trans u) quiet⟩,
    fun hybrid b => let ⟨_, member, v, quiet, bit⟩ := either framed member (u.trans hybrid) b; known member (v.trans hybrid.symm) quiet bit,
    fun free => let ⟨_, member, v, quiet, bit⟩ := calmly framed free member; known member (v.trans u) quiet bit⟩
end Proofs.Pair.Key
