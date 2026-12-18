-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalMemberJoined.lean: each member is committed for several sets, for sites that join, and under a common root. -/
import KL.FinalMemberVariant
import KL.FinalJoinCheck
import KL.KeyedRootRules
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
open Dsl (Inputs)
open Eval.Bf16 (variant)
/-- The tensors run as the model under each tied spec with this model block and variant, short of two files with one digest. -/
def RunsUnderTheBlock (inputs : Inputs) (model : Eval.LanguageModel) (tensors : Spec.Tensors) : Prop := ∀ (schedules : Papers) layout text (other : Inputs), other.Ties schedules layout text →
  inputs.spec.modelAlone = other.spec.modelAlone ∧ inputs.spec.proves = other.spec.proves → ¬FilesCollide inputs other → Eval.Runs other.read tensors model
/-- The first key of a set is kept with this spec. -/
def Rooms.KeptWith {kinds} (rooms : Rooms kinds) (inputs : Inputs) : Prop := ∃ pin texts text tokens, (rooms.setup 0).Read pin texts (some text) tokens ∧ inputs.Ties (rooms.setup 0).schedules (rooms.setup 0).layout text
/-- Each member of a tied set's spec has such tensors that are committed, and a member of short bf16 tensors that serve its long variant too. -/
def MembersAreHeld {I : Type} {kinds : I → ℕ → Bool} (sets : ∀ i, Rooms (kinds i)) (Committed : (Spec.Tensors → Prop) → Prop) : Prop := ∀ i inputs, (sets i).KeptWith inputs →
  (∀ model, Eval.IsMember inputs.read model → Committed (RunsUnderTheBlock inputs model)) ∧
  ∀ j inputs', (sets j).KeptWith inputs' → ¬((sets i).setup 0).layout.lineup.afar ∧ ((sets j).setup 0).layout.lineup.afar → ∀ network, Eval.IsMember inputs.read (.bf16 network) →
    Committed fun tensors => RunsUnderTheBlock inputs (.bf16 network) tensors ∧ RunsUnderTheBlock inputs' (.bf16 (variant network inputs'.read.context .rounded_scores)) tensors
theorem Proof.underTheBlock {T : Papers} {L text} {x : Inputs} (tie : x.Ties T L text) {w M} (h : Eval.Runs x.read w M) : RunsUnderTheBlock x M w := fun _ _ _ _ tie' one apart => by
  obtain ⟨a, -, b⟩ := oneModelOneMember tie tie' one apart; rwa [Eval.Runs, ← a, ← b]
theorem Proof.held {I : Type} {kinds : I → ℕ → Bool} {sets : ∀ i, Rooms (kinds i)} {C} (staff : ∀ i, (sets i).Staff)
    (one : ∀ i j, let a := (sets i).files 0; let b := (sets j).files 0; a.schedules.model.frame = b.schedules.model.frame ∧ reading a.schedules a.layout false = reading b.schedules b.layout false)
    (all : ∀ i (w : ((sets i).setup 0).Weights) (Q : Spec.Tensors → Prop), Q w.tensors → C Q) : MembersAreHeld sets C := fun i x ⟨_, _, _, _, kept, tie⟩ =>
  ⟨fun M m => let ⟨w, R, a, _, b⟩ := Rooms.everyMemberIsCommitted (staff i) kept x tie M m; all i w _ (underTheBlock tie ⟨R, a, b⟩), fun j _ ⟨_, _, _, _, _, tie'⟩ far N m =>
    let ⟨w, a, b⟩ := Rooms.bothVariantsAreCommitted (staff i) kept tie tie' (one i j).1 (fun _ => (one i j).2) far N m; all i w _ ⟨underTheBlock tie a, underTheBlock tie' b⟩⟩
namespace Sets
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (one : OneFrame sets)
include one
theorem Proof.readAlike (all : Weights sets) (i j room) : ((all.1 j).at room).tensors = PublicFiles.Weights.tensors (all.1 i) :=
  (Proof.tensors one j i room 0 _).trans (congrArg (fun x => ((sets i).files 0).layout.at .weight x x) ((all.2 j).trans (all.2 i).symm))
/-- **Several sets on one commitment**: one vector, which all their keys read so; behind the plans' check, models alone. -/
theorem everyMemberIsCommitted (staff : ∀ kit, (sets kit).Staff) : MembersAreHeld sets fun Runs => ∃ weights : Weights sets, ∀ kit room, Runs ((weights.1 kit).at room).tensors :=
  Final.Proof.held staff (fun i j => ⟨(one.frame i).trans (one.frame j).symm, Proof.reading one.frame one.noCollision i j⟩) fun i w _ q => let ⟨all, e⟩ := spread one i w; ⟨all, fun j r => by rwa [Proof.readAlike one all i, e]⟩
end Sets
/-- **Sites that join** on one copy or beside it, behind the programs' yeses, with any safeguards. -/
theorem Joining.everyMemberIsCommitted {J : Joining} {lines : ∀ i, (J.sets i).Room → Klp.Rooms.Line} (yes : (∀ i, J.Passes lines i) ∨ ∀ i, J.PassesBeside lines i) (safeguard : ∀ g, (J.sets (J.keeper g)).Safeguard) :
    MembersAreHeld J.sets fun Runs => ∃ secrets : J.Secrets, (∀ g, (secrets.2 g).1 _ (J.keeps g) = safeguard g) ∧ ∀ i room, Runs ((secrets.1.1 i).at room).tensors := by
  have listed i : J.Listed lines i := yes.elim (· i |>.1) (· i |>.1)
  have near : Joining.Proof.Beside J := yes.elim (fun y => Joining.Proof.ofCopy listed (y · |>.2)) fun y => Joining.Proof.ofBeside listed (y · |>.2)
  have one i j := Joining.Proof.oneFrame near ![J.first, i, j] rfl
  refine Final.Proof.held (J.site · |>.provider.toStaff) (fun i j => ⟨((one i j).frame 1).trans ((one i j).frame 2).symm, Sets.Proof.reading (one i j).frame (one i j).noCollision 1 2⟩) fun i w Q q => ?_
  obtain ⟨x, rfl, s⟩ := (Joining.Proof.secrets listed near).1 i w safeguard
  exact ⟨x, s, fun j r => (congrArg Q ((Sets.Proof.tensors (one i j) 2 1 r 0 _).trans (congrArg (fun v => ((J.sets i).files 0).layout.at .weight v v) ((x.1.2 j).trans (x.1.2 i).symm)))).mpr q⟩
/-- **Under a common root with twins**: rows of the root, which have weights, and all weights of any kit with the tensors of these rows run so. -/
theorem _root_.KL.Keyed.Tree.everyMemberIsCommitted (T : Keyed.Tree) (one : Sets.OneFrame T.beside.sets) : MembersAreHeld T.beside.sets fun Runs =>
    ∃ rows : T.Model, (∃ weights, T.Of rows weights) ∧ ∀ kit weights, T.under.Of kit rows.1.1 weights → ∀ room, Runs (weights.at room).tensors := fun i x tied => by
  have k (Q : Spec.Tensors → Prop) : (∃ w : Sets.Weights T.beside.sets, ∀ kit room, Q ((w.1 kit).at room).tensors) → ∃ rows : T.Model, (∃ weights, T.Of rows weights) ∧ ∀ kit weights, T.under.Of kit rows.1.1 weights → ∀ room, Q (weights.at room).tensors := by
    rintro ⟨w, q⟩; obtain ⟨rows, e⟩ := Keyed.Tree.someRows (T := T) w; have of := Keyed.Tree.of_ofEqual (T := T) e
    refine ⟨rows, ⟨w, of⟩, fun kit v a r => (congrArg Q ?_).mpr (q kit (T.under.room kit))⟩
    exact (Sets.Proof.tensors one kit kit r _ _).trans (Twinned.tensorsOfRoot (T.checks kit).2 a (of kit)).2
  exact (Sets.everyMemberIsCommitted one (T.site · |>.provider.toStaff) i x tied).imp (fun h M m => k _ (h M m)) fun h j y t f N m => k (fun v => RunsUnderTheBlock x _ v ∧ RunsUnderTheBlock y _ v) (h j y t f N m)
end KL.Final
