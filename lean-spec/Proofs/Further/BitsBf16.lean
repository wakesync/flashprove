-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Further.BitsBf16Kinds
import Proofs.Goals.ExtraKinds
import Proofs.Pair.Common
import Proofs.Pair.Members

open scoped Proofs.Conditions

/-! One request for committed models in bf16 with all patterns of sublayer kinds. -/

noncomputable section
open scoped Classical
namespace Proofs.Further.Bf16
open KL KL.Final KL.Klv KL.Bridge KL.Ends KL.Eval Proofs.Pair.Key
open KL.Dsl (Inputs)

abbrev hushed (N : Network Eval.Bf16.scheme) : Network Eval.Bf16.scheme := { N with ends := { (N.ends : Eval.Bf16.Ends) with head := mat (N.ends : Eval.Bf16.Ends).vocab (N.ends : Eval.Bf16.Ends).d_model fun _ _ => 0 } }
theorem hushed_member {spec N} (h : IsMember spec (.bf16 N)) : IsMember spec (.bf16 (hushed N)) :=
  let ⟨family, m, is, paid, ⟨a, b, c, _⟩, l⟩ := h; ⟨family, m, is, paid, ⟨a, b, c, fun _ _ _ _ => ⟨0, 0, by simp, by simp, by simp, by simp only [mat_get]; simp⟩, fun _ _ _ _ => rfl⟩, l⟩
theorem hushed_logits {spec N} (h : IsMember spec (.bf16 N)) (l v) : (eval spec (.bf16 (hushed N))).logits l v ≤ 0 ∧ (eval spec (.bf16 (hushed N))).logits l 0 = 0 := by
  obtain ⟨-, -, -, -, ⟨⟨-, u⟩, -⟩, -⟩ := h; replace u := (Finset.mem_Icc.1 u).1
  simp only [eval, Network.run, Eval.Bf16.scheme, Eval.Bf16.schemeWith, rows_get, dotQ, mat_get, mul_zero, Finset.sum_const_zero, Int.ceil_le]
  refine ⟨by split <;> norm_num, by rw [if_neg (by omega)]; norm_num⟩
theorem calm (N : Network Eval.Bf16.scheme) (L l) : (N.run L).saturated l = false := by
  have step : ∀ (bs : List Eval.Bf16.scheme.Block) (s : Vec (Marked Eval.Bf16.scheme.Stream)), (∀ t, (s t).saturated = false) → ∀ t, (bs.foldl N.step s t).saturated = false := fun bs => by
    induction bs with
    | nil => exact fun _ h => h
    | cons b bs ih => exact fun s h => ih _ fun t => by simp only [Network.step, vec_get, h, Eval.Bf16.scheme, Eval.Bf16.schemeWith, rows_get]; rfl
  have all (t) : (N.streams l N.layers.length t).saturated = false := step _ _ (fun _ => by simp only [vec_get]) t
  simp only [Network.run, Network.tap]; split; · exact all _
  exact Bool.or_eq_false_iff.2 ⟨all _, by simp only [Eval.Bf16.scheme, Eval.Bf16.schemeWith, lazy_get]⟩

theorem common [KL.Final.Intake] (setup : Final.Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Inputs} (tie : x.Ties setup.schedules setup.layout text) (plain : Plain x.own x.read)
    (made : Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = [])
    (sets : ∀ {blocks}, List.Forall₂ (ConstraintSet.IsMember x.read) blocks x.read.blocks → ∃ s : setup.Safeguard, List.Forall₂ (ConstraintSet.Alike x.read.vocab x.read.width) (x.read.blocksIn s.alone) blocks)
    (w₀ : setup.Weights) (s₀ : setup.Safeguard) {c' words reply} (fit : setup.WellFormed (c' :: words) reply) :
    ∃ (s : setup.Safeguard) (r : Eval.Request) (bits : _), setup.WellFormed (0 :: (toWire x.read r bits).1.1.tail) (toWire x.read r bits).1.2 ∧ ∀ N, IsMember x.read (.bf16 N) → ∃ w : setup.Weights, ∃ N', .bf16 N' ∈ x.read.opened w.tensors ∧
      (eval x.read (.bf16 N')).Equivalent (eval x.read (.bf16 (hushed N))) ∧ Eval.Bf16.SameKinds N N' ∧ AllValid x.read (.bf16 N') (x.read.blocksIn s.alone) r bits := by
  by_cases some : ∃ N, IsMember x.read (.bf16 N); swap
  · obtain ⟨M, m, -⟩ := opens setup read tie w₀; obtain ⟨r, bits, k, -⟩ := some_valid setup read tie plain w₀ s₀ fit m
    exact ⟨s₀, r, bits, k, fun N n => absurd ⟨N, n⟩ some⟩
  have sizes (w : setup.Weights) (M) (m : M ∈ x.read.opened w.tensors) : let R := eval x.read M; R.vocab = x.read.vocab ∧ R.context = x.read.context ∧ R.d_model ≤ x.read.width := by
    obtain ⟨_, _, _, _, reads, -⟩ := Proof.gives setup read tie w
    obtain ⟨_, m', k, -⟩ := Proof.opensMember setup read tie reads; cases m.symm.trans m'; exact ⟨k.ends.1, k.ends.2.1, k.ends.2.2.2⟩
  obtain ⟨_, _, _, sits⟩ := tie.sits; obtain ⟨_, one, -, k⟩ := one_block sits; obtain ⟨B, b, -⟩ := k s₀.alone
  have members : List.Forall₂ (ConstraintSet.IsMember x.read) [muted B] x.read.blocks := by
    have := safeguardsHoldMembers setup read tie s₀; rw [b, one] at this; rw [one]; exact .cons (muted_member (List.forall₂_cons.1 this).1) .nil
  obtain ⟨s, same⟩ := sets members
  obtain ⟨c, listed⟩ := plain.score
  obtain ⟨words, reply, _, k, holds, -⟩ := requests setup read tie w₀ s fit listed
  obtain ⟨-, M₀, m₀, -, ⟨_, valid₀⟩, -⟩ := (Inputs.holds_all tie).1 holds
  have q := sizes w₀ M₀ m₀; have short := long setup tie k
  replace valid₀ := (valid_iff (M := M₀) (.refl _) ⟨q.1, q.2.2⟩ members same ..).2 valid₀
  generalize Request.ofWire _ = r₀ at valid₀ short
  obtain ⟨formed, scored, -, rest⟩ := valid₀
  let r : Eval.Request := ⟨r₀.prompt, .replicate r₀.reply.length 0, r₀.seed, 0, { r₀.score with end_bit := false }⟩
  have len : r.text.length = r₀.text.length := by simp [r, Eval.Request.text]
  have all (N) (member : IsMember x.read (.bf16 N)) : ∃ w : setup.Weights, ∃ N', .bf16 N' ∈ x.read.opened w.tensors ∧
      (eval x.read (.bf16 N')).Equivalent (eval x.read (.bf16 (hushed N))) ∧ Eval.Bf16.SameKinds N N' ∧ AllValid x.read (.bf16 N') (x.read.blocksIn s.alone) r ((muted B).revealed (flat x.read.vocab false) r) := by
    obtain ⟨w, N', n, alike, y⟩ := keeps setup read tie made (hushed_member member)
    have p := sizes w _ n; have low := hushed_logits member
    refine ⟨w, N', n, alike, y, (valid_iff alike ⟨p.1, p.2.2⟩ members same ..).1 ⟨?_, fun D m name S z => ⟨?_, ?_⟩, ?_, fun z => ⟨by have := (rest z).1; simp only [r, this], rfl⟩⟩⟩
    · obtain ⟨a, b, t, u, v, z⟩ := formed
      refine ⟨a, by simpa [r] using b, fun i m => ?_, u, by rw [len, ← alike.sizes.2.1, p.2.1, ← q.2.1]; exact v, z⟩
      rw [← alike.sizes.1, p.1, ← q.1]; obtain m | m := List.mem_append.1 m; · exact t i (List.mem_append_left _ m)
      obtain ⟨j, e⟩ := List.exists_mem_of_ne_nil _ a; rw [List.eq_of_mem_replicate m]; exact Nat.zero_lt_of_lt (t j (List.mem_append_left _ e))
    · exact ⟨(scored D m name S z).1.1, (scored D m name S z).1.2.1, Nat.zero_le _⟩
    · have gap (j) : (eval x.read (.bf16 (hushed N))).gap r j ≤ 0 := by
        have t : r.reply.getD j 0 = 0 := by simp only [r, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
        simp only [Run.gap, vec_get, t, Eval.noiseAt, show r.temperature = 0 from rfl, (low _ 0).2]; simpa using (low _ _).1
      refine ⟨fun a _ => .trans (Finset.sum_nonpos fun j _ => ?_) (Int.natCast_nonneg _), fun a _ => (Eq.le ?_).trans (Nat.zero_le _), nofun⟩
      · rw [vec_get]; exact min_le_of_left_le (gap j)
      · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ => by rw [vec_get]; exact not_lt.2 ((gap j).trans (Int.natCast_nonneg _)))
    · have quiet (l) : (eval x.read (.bf16 (hushed N))).greedy l = 0 := first_zero (fun v => (low l v).1.trans_eq (low l v).2.symm) _
      rw [List.flatMap_singleton, revealed_flat (r := r) quiet formed.1, ← alike.sizes.1, p.1]
      congr 2; exact (decide_eq_false fun ⟨_, _, h⟩ => by rw [show eval x.read (.bf16 (hushed N)) = (hushed N).run _ from rfl, calm] at h; cases h).symm
  obtain ⟨N, member⟩ := some; obtain ⟨w, N', n, -, -, valid⟩ := all N member
  exact ⟨s, r, _, (wellFormed_iff setup x tie _ _).2 (takes_of setup read tie plain s (sizes w _ n).1 valid (len ▸ short)), all⟩
end Proofs.Further.Bf16

namespace Proofs.Pair
open Statements Proofs.Core Proofs.Front Proofs.Tie KL.Eval
theorem _root_.Proved.sublayerKindsHaveSecrets [KL.Final.Intake] : delta% Statements.Goal.sublayerKindsHaveSecrets := by
  rintro pp A s _ ⟨⟨H, join⟩, -, rfl⟩
  obtain ⟨V, c⟩ := chosen_of pp.toPublicParameters
  let text := pp.spec.resolvedText
  suffices ∀ I, I = bare pp.description V → ∃ g, ∃ key : I.iop.BatchLayout, ∃ request bits, (let q := encode text ⟨request, bits⟩; I.iop.WellFormed (0 :: q.prompt) q.output ∧ I.iop.Admitted key [⟨q.prompt, q.output, 0⟩]) ∧
      ∀ N, IsMember text (.bf16 N) → ∃ w N', tensorReaders.model text (I.weights w) = .bf16 N' ∧ (eval text (.bf16 N')).Equivalent (eval text (.bf16 (Further.Bf16.hushed N))) ∧ Bf16.SameKinds N N' ∧
        Statements.specRelation.IsValid pp.spec.served (.bf16 N') ⟨tensorReaders.constraints text (I.safeguard g), []⟩ ⟨request, bits⟩ by
    obtain ⟨g, key, r, bits, a, k⟩ := this _ c.bare
    refine ⟨g, key, ⟨r, bits⟩, a, fun N m => ?_⟩
    obtain ⟨w, N', u, x, y, z⟩ := k N ((served_model _).1 m)
    exact ⟨w, N', trivial, u, by rw [show s.resolvedText = _ from served_text _]; exact x, y, z⟩
  rintro _ rfl
  obtain ⟨-, sets⟩ := committed pp.passes c.is pp.proverPasses
  obtain ⟨ok, unfixed, ⟨_, ⟨-, -, -, both⟩, -⟩, -⟩ := plans_give c.is pp.proverPasses
  obtain ⟨-, ⟨g₀⟩, some', -⟩ := Proved.witnessesExist V _ ok; obtain ⟨w₀⟩ := some' unfixed
  obtain ⟨key, -, t⟩ := tied pp.passes c.is 0
  have e := read_eq pp.passes t
  obtain ⟨_, _, _, read, tie⟩ := t
  obtain ⟨p, k⟩ := key_at V 0
  obtain ⟨-, x, y, fit, -⟩ := both 0 w₀ V.gives
  obtain ⟨c', words, rfl⟩ : ∃ c' words, x = c' :: words := by obtain _ | _ := x; exacts [absurd fit.2.2 (by simp [request, Statements.DecodedRequest.Fits]), ⟨_, _, rfl⟩]
  replace fit := (V.full_outputsAgree.wellFormed_room 0 _ _).1 fit
  have made := ok.elim (KL.Final.Proof.formed ·.2) fun ok => KL.Final.Rooms.Proof.formedAt (V.rooms.setup 0) ((KL.Final.Rooms.Proof.sizes ok).2 0).2
  obtain ⟨s, r, bits, served, all⟩ := Further.Bf16.common _ read tie (e ▸ plain pp.passes) made
    (fun m => let ⟨g, z⟩ := sets _ (e ▸ m); ⟨(V.safeguardEquiv g).at _, by rw [safeguard_eq, e]; exact z⟩) ((weightsIn V w₀).at 0) ((V.safeguardEquiv g₀).at 0) fit
  rw [e] at all served
  refine ⟨V.safeguardEquiv.symm s, p, r, bits, k _ _ served, fun N m => ?_⟩
  obtain ⟨w, N', u, alike, same, valid⟩ := all N m
  have o := opened_at pp.passes c.is (V.weightsOf w)
  have tensors : weightsOf V (V.weightsOf w) = w.tensors := by rw [← weights_eq V 0, show weightsIn V (V.weightsOf w) = w from Subtype.ext (V.arrayOf_weightsOf w)]; rfl
  have guard : safeguardOf V (V.safeguardEquiv.symm s) = s.alone := by rw [← safeguard_eq V 0, Equiv.apply_symm_apply]; rfl
  rw [← tensors] at u; rw [← guard] at valid
  exact ⟨V.weightsOf w, N', Option.some.inj (o.1.symm.trans u), alike, same, (served_iff pp.passes).2 valid⟩
end Proofs.Pair
