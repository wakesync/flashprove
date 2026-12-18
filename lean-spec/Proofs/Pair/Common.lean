-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Pair.Keeps
import Proofs.Pair.Key

/-! A request that models of all blocks have in common. -/

namespace Proofs.Pair.Key
open KL KL.Final KL.Klv KL.Bridge KL.Ends KL.Eval
open KL.Dsl (Inputs)

theorem first_zero {f : ℕ → ℤ} (h : ∀ v, f v ≤ f 0) : ∀ n, firstMaximum f n = 0
  | 0 => rfl
  | n + 1 => by simp only [firstMaximum, first_zero h n, if_neg (h _).not_gt]
theorem masked {n m} {unused : ℕ → Bool} {x a} (used : ¬unused 0) (v) : maskedLogits n unused m x 0 a 31 11 v ≤ maskedLogits n unused m x 0 a 31 11 0 := by
  have z (v i) : (0 : Mat ℤ) v i = 0 := rfl
  simp only [maskedLogits, vec_get, rows_get, dot, z, used]; cases unused v <;> simp
theorem ends_zero {n d m e h u a Q} (k : EndsFit n d m e h u a Q) : EndsFit n d m e (fun _ _ => 0) u a Q :=
  let ⟨p, q, r, K, b, c, all⟩ := k
  ⟨p, q, r, K, b, c, fun v l => ⟨(all v l).1, fun _ _ => by simp [IsSigned], by have := b.1; simp; split <;> omega⟩⟩
/-- With a head of zeros a member answers with token 0. -/
theorem silent {spec : Dsl.Spec} {P D} (framed : spec.framed = .ok (.menu P D)) {M} (member : IsMember spec M) : ∃ N, IsMember spec N ∧ schemeOf N = schemeOf M ∧ ∀ l, (eval spec N).greedy l = 0 := by
  obtain ⟨rfl, _, -, ⟨plain, -⟩, -⟩ := Dsl.Spec.framed_neat framed
  cases M <;> rename_i N <;> obtain ⟨E, l⟩ := N <;> obtain ⟨family, m, is, paid, b⟩ := member
  · obtain ⟨-, -, fit, -⟩ := Menu.plainly_ok plain m
    obtain ⟨⟨-, key⟩, -⟩ := Menu.lodged_transformer fit is paid.affords fun x u => by
      unfold Transformer.InBounds at b; dsimp only at b; split at b
      · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem u; obtain ⟨_, _, _, _, _, _, e, -⟩ := b.1 i lt; exact ⟨_, _, _, _, _, _, (List.getElem?_eq_some_iff.1 e).2⟩
      · obtain ⟨-, _, _, -, -, l⟩ := b; obtain ⟨_, _, _, _, _, _, _, e, -⟩ := l x u; exact ⟨_, _, _, _, _, _, e⟩
    obtain ⟨p, c, S, q, ⟨hd, e, r⟩, t⟩ : Transformer.CommitBounds _ := (if_neg (by simpa using key)).mp b
    refine ⟨.transformer ⟨{ (E : Int.WeightedEnds) with headWeights := 0 }, l⟩, ⟨family, m, is, paid, (if_neg (by simpa using key)).mpr ⟨p, c, S, q, ⟨hd, ends_zero e, r⟩, t⟩⟩, rfl, fun _ => first_zero (fun v => ?_) _⟩
    have a : (E : Int.WeightedEnds).head.maskBits = 31 ∧ (E : Int.WeightedEnds).head.shift = 11 := ⟨congrArg (·.maskBits) hd, congrArg (·.shift) hd⟩
    show Int.WeightedEnds.logits _ _ v ≤ Int.WeightedEnds.logits _ _ 0
    simp only [Int.WeightedEnds.logits, a]; exact masked e.2.2.1 v
  · exact ⟨.hybrid ⟨{ (E : Hybrid.Ends) with head := 0 }, l⟩, ⟨family, m, is, paid, b.1, b.2.1, ⟨b.2.2.1.1, ends_zero b.2.2.1.2⟩, b.2.2.2⟩, rfl, fun _ => first_zero (masked b.2.2.1.2.2.2.1) _⟩
  · obtain ⟨h, x, t, rope, ω, η, p, ⟨q, e, r⟩, u⟩ := b
    exact ⟨.general ⟨{ (E : General.Ends) with head := 0 }, l⟩, ⟨family, m, is, paid, h, x, t, rope, ω, η, p, ⟨q, ends_zero e, r⟩, u⟩, rfl, fun _ => first_zero (masked e.2.2.1) _⟩
  obtain ⟨-, -, fit, -⟩ := Menu.plainly_ok plain m
  exact absurd (is.1.1 ▸ (of_decide_eq_true fit).1.1) nofun

/-- Probes with weights of zeros. -/
def mute : Constraint → Constraint | .probe P => .probe { P with taps := P.taps.map fun q => (q.1, 0) } | c => c
def muted (B : ConstraintSet) : ConstraintSet := { B with items := B.items.map fun q => (q.1, mute q.2) }
theorem muted_member {spec B block} (h : ConstraintSet.IsMember spec B block) : (muted B).IsMember spec block := by
  have w (c) : (mute c).written = c.written := by
    cases c <;> try rfl
    simp only [mute, Constraint.written, Probe.written, List.map_map]; congr 4; refine List.map_congr_left fun ⟨t, _⟩ _ => ?_; cases t <;> rfl
  refine ⟨⟨by simpa only [muted, List.map_map, Function.comp_def, w] using h.1.1, h.1.2⟩, List.forall_mem_map.2 fun ⟨n, c⟩ m => ?_⟩
  have := h.2 _ m; cases c <;> try exact this
  exact ⟨by simpa only [List.map_map, Function.comp_def] using this.1, List.forall_mem_map.2 fun q k => ⟨(this.2.1 q k).1, fun _ _ => show InBytes 2 0 by simp [InBytes]⟩, this.2.2⟩
def flat (vocab : ℕ) (b : Bool) : Run := { vocab, context := 0, depth := 0, d_model := 0, level_bits := 0, logits := 0, activation := 0, saturated _ := b, unused _ := false }
theorem revealed_flat {B R} {r : Eval.Request} (quiet : ∀ l, R.greedy l = 0) (some : r.prompt ≠ []) : (muted B).revealed R r = (muted B).revealed (flat R.vocab ((muted B).bit R r .saturation)) r := by
  generalize e : (muted B).bit R r .saturation = b
  have q (l) : (flat R.vocab b).greedy l = 0 := first_zero (fun _ => le_rfl) _
  have bit (c) : (muted B).bit R r (mute c) = (muted B).bit (flat R.vocab b) r (mute c) := by
    cases c <;> try first | rfl | simp only [mute, ConstraintSet.bit, quiet, q]; done
    · have z (i) : (0 : Vec ℤ) i = 0 := rfl
      simp [mute, ConstraintSet.bit, Probe.fires, Probe.reading, dotQ, Function.comp_def, z]
    · refine e.trans ?_; have := List.length_pos_iff.2 some
      cases b <;> simp [mute, ConstraintSet.bit, flat, Eval.Request.text]; exact ⟨0, by omega⟩
  have : (muted B).bitOfName R r = (muted B).bitOfName (flat R.vocab b) r := funext fun n => by
    unfold ConstraintSet.bitOfName; cases k : (muted B).items.lookup n; · rfl
    obtain ⟨_, _, k, -⟩ := List.lookup_eq_some_iff.1 k
    obtain ⟨_, -, ⟨⟩⟩ := List.mem_map.1 (show (n, _) ∈ B.items.map fun q => (q.1, mute q.2) from (show (muted B).items = _ from k) ▸ List.mem_append_right _ (.head _)); exact bit _
  unfold ConstraintSet.revealed; rw [this]

theorem common [KL.Final.Intake] (setup : Final.Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Inputs} (tie : x.Ties setup.schedules setup.layout text) (plain : Plain x.own x.read)
    (made : Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = []) {P D} (walk : x.read.walk = .ok (.menu P D)) (noSample : P.spec = "") (listed : x.own.decoding.lists 20)
    (sets : ∀ {blocks}, List.Forall₂ (ConstraintSet.IsMember x.read) blocks x.read.blocks → ∃ s : setup.Safeguard, List.Forall₂ (ConstraintSet.Alike x.read.vocab x.read.width) (x.read.blocksIn s.alone) blocks)
    (w₀ : setup.Weights) (s₀ : setup.Safeguard) {c' words reply} (fit : setup.WellFormed (c' :: words) reply) :
    ∃ (s : setup.Safeguard) (r : Eval.Request) (bits : Bool → _), ∀ family ∈ x.read.families, ∃ w : setup.Weights, ∃ M ∈ x.read.opened w.tensors, schemeOf M = family.scheme ∧ ∃ b,
      setup.WellFormed (0 :: (toWire x.read r (bits b)).1.1.tail) (toWire x.read r (bits b)).1.2 ∧ AllValid x.read M (x.read.blocksIn s.alone) r (bits b) := by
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
  refine ⟨s, .ofWire (request (20 :: words) reply), fun b => (muted B).revealed (flat x.read.vocab b) (.ofWire (request (20 :: words) reply)), fun family m => ?_⟩
  obtain ⟨N, member, u⟩ := Proof.schemes setup read tie e noSample (Proof.committed made e (unfixed_ofRead read 0) setup.listed.2.2.1) family m
  obtain ⟨N, member, v, quiet⟩ := silent framed member
  obtain ⟨w, M, n, alike, y⟩ := keeps setup read tie made e member
  have p := sizes w M n; have q := sizes w₀ M₀ m₀
  have valid : AllValid x.read M (x.read.blocksIn s.alone) (.ofWire (request (20 :: words) reply)) _ :=
    ⟨by unfold Eval.Request.WellFormed at formed ⊢; rw [p.1, p.2.1, ← q.1, ← q.2.1]; exact formed, fun B m n D z => ⟨(scored B m n D z).1, by simp [Scored.IsMet, Request.ofWire, request]⟩, rfl, rest⟩
  have bits := ((valid_iff alike ⟨p.1, p.2.2⟩ members same ..).2 valid).2.2.1
  rw [List.flatMap_singleton, revealed_flat quiet formed.1, ← alike.sizes.1, p.1] at bits; rw [bits] at valid
  exact ⟨w, M, n, y.trans (v.trans u), _, (wellFormed_iff setup x tie _ _).2 (takes_of setup read tie plain s p.1 valid (long setup tie k)), valid⟩
end Proofs.Pair.Key
