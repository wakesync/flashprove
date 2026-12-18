-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Further.BitsIntCommon
import Proofs.Goals.ExtraBlocks
import Proofs.Pair.Members

open scoped Proofs.Conditions

/-! Each model block has a committed model, and these share a request. -/

noncomputable section
open scoped Classical
namespace Proofs.Pair
open Statements Proofs.Core Proofs.Front Proofs.Tie KL.Eval

def Inst (M : KL.Eval.LanguageModel) (block : KL.Dsl.Model) : Prop := match M with | .transformer N | .hybrid N | .general N | .bf16 N => N.Instantiates block
theorem inst_of {spec : KL.Dsl.Spec} {M block} (apart : (spec.families.map (·.scheme)).Nodup) (m : block ∈ spec.families) (member : IsMember spec M) (e : KL.Final.schemeOf M = block.scheme) : Inst M block := by
  cases M <;> obtain ⟨_, u, is, -⟩ := member <;> exact List.inj_on_of_nodup_map apart u m (is.1.1.trans e) ▸ is

theorem _root_.Proved.blocksHaveSecrets [KL.Final.Intake] : delta% Statements.Goal.blocksHaveSecrets := by
  rintro pp test A _ ⟨⟨H, join⟩, -, rfl⟩
  obtain ⟨V, c⟩ := chosen_of pp.toPublicParameters
  let text := pp.spec.resolvedText
  suffices ∀ I, I = bare pp.description V → ∃ g, ∃ key : I.iop.BatchLayout, ∃ request first second, ∀ block ∈ text.families,
      let Gives bits := (let q := encode text ⟨request, bits⟩; I.iop.WellFormed (0 :: q.prompt) q.output ∧ I.iop.Admitted key [⟨q.prompt, q.output, 0⟩]) ∧ ∃ w, True ∧ Inst (tensorReaders.model text (I.weights w)) block ∧
        Statements.specRelation.IsValid pp.spec.served (tensorReaders.model text (I.weights w)) ⟨tensorReaders.constraints text (I.safeguard g), []⟩ ⟨request, bits⟩
      (∃ bits ∈ [first, second], Gives bits) ∧ (block.scheme = .hybrid → ∀ bits ∈ [first, second], Gives bits) ∧ ((∀ m ∈ text.families, KL.Dsl.Value.Free m.value.parts) → Gives first) from
    let ⟨g, key, r, a, b, k⟩ := this _ c.bare; ⟨g, key, ⟨r, []⟩, a, b, k⟩
  rintro _ rfl
  obtain ⟨apart, listed, walk⟩ := of_decide_eq_true test
  obtain ⟨U, walk, none⟩ := (Option.any_eq_true ..).1 walk
  obtain ⟨P, D, rfl⟩ : ∃ P D, U = .menu P D := by cases U <;> first | exact ⟨_, _, rfl⟩ | cases none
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
  obtain ⟨s, r, bits, all⟩ := Key.commonBits _ read tie (e ▸ plain pp.passes) made (e ▸ KL.Dsl.ok_of walk) (of_decide_eq_true none) ((plain pp.passes).sizes.2.2.2 ▸ listed)
    (fun m => let ⟨g, z⟩ := sets _ (e ▸ m); ⟨(V.safeguardEquiv g).at _, by rw [safeguard_eq, e]; exact z⟩) ((weightsIn V w₀).at 0) ((V.safeguardEquiv g₀).at 0) fit
  rw [e] at all
  refine ⟨V.safeguardEquiv.symm s, p, r, bits false, bits true, fun block m => ?_⟩
  intro Gives
  suffices ∀ b, _ → Gives (bits b) from ⟨let ⟨b, k⟩ := (all block m).1; ⟨bits b, by cases b <;> simp, this b k⟩, fun h => List.forall_mem_cons.2 ⟨this _ ((all block m).2.1 h _), List.forall_mem_singleton.2 (this _ ((all block m).2.1 h _))⟩, fun h => this _ ((all block m).2.2 h)⟩
  rintro b ⟨w, M, u, scheme, served, valid⟩
  have o := opened_at pp.passes c.is (V.weightsOf w)
  have tensors : weightsOf V (V.weightsOf w) = w.tensors := by rw [← weights_eq V 0, show weightsIn V (V.weightsOf w) = w from Subtype.ext (V.arrayOf_weightsOf w)]; rfl
  have guard : safeguardOf V (V.safeguardEquiv.symm s) = s.alone := by rw [← safeguard_eq V 0, Equiv.apply_symm_apply]; rfl
  rw [← tensors] at u; cases o.1.symm.trans u; rw [← guard] at valid
  exact ⟨k _ _ served, V.weightsOf w, trivial, inst_of apart m o.2.1 scheme, (served_iff pp.passes).2 valid⟩
end Proofs.Pair
