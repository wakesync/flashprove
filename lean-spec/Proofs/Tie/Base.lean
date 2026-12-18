-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveInterpreter
import KL.FinalMemberGuard
import Proofs.Earlier.Core
import Proofs.Front.Claims

/-! Each length variant of a description that passes is tied to the spec at one of the keys. -/

noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Tie
open Statements Proofs.Front

/-- The inputs at a key. -/
abbrev inputs [i : KL.Final.Intake] (s : Statements.Spec) (par : Statements.ProtocolParameters) (files : VerifierDescription) (key : KL.Dsl.Value) : KL.Dsl.Inputs := ⟨s.toSpec, par.value, key, files.data, bif i.door.lets True then some s.contents else none⟩

/-- Length variant i is read from pinned texts, and tied to the inputs. -/
def Tied [KL.Final.Intake] (V : ParsedVerifierDescription) (i : Fin (V.last + 1)) (x : KL.Dsl.Inputs) : Prop :=
  ∃ pin texts text, (V.rooms.setup i).Read pin texts (some text) x.tokens ∧ x.Ties (V.rooms.setup i).schedules (V.rooms.setup i).layout text

variable [KL.Final.Intake] {s par files V} (passes : checkVerifierDescription s par files) (is : Is files V)
include passes

theorem contents_eq (key) : s.contents = (inputs s par files key).contents := by
  have k := spec_gives passes
  obtain ⟨o, -⟩ | ⟨o, k⟩ := KL.Door.or_iff.1 (of_decide_eq_true k).1.1; · rw [inputs, o]; rfl
  rw [inputs, KL.Door.not_lets o]
  obtain ⟨y, a, b⟩ := (Option.any_eq_true ..).1 k
  simp only [Statements.attachFiles, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at a
  obtain ⟨-, -, rfl⟩ := a
  exact (of_decide_eq_true b).symm

theorem not_judging : s.judging = none := by
  have k := spec_gives passes
  exact (of_decide_eq_true k).2.1

omit passes in
theorem tied_of (is : Is files V) {i key} (t : tiesKey s par files i key) : Tied V (.ofNat _ i) (inputs s par files key) := by
  obtain ⟨a, b⟩ := of_decide_eq_true t
  obtain ⟨own, e, p⟩ := (Option.any_eq_true ..).1 b
  have r := (is.2 i).1
  rw [e, a] at r
  obtain ⟨-, p⟩ | ⟨o, p⟩ := KL.Door.or_iff.1 p; · exact ⟨_, _, own, r, p _ r.parsed⟩
  obtain rfl := (KL.Final.Intake.either _).resolve_left o
  refine ⟨_, _, own, r, KL.Dsl.Inputs.ties_sound _ ?_⟩
  obtain z | ⟨-, T, u, z⟩ := KL.Main.pinned_eq false (fun T laid => (inputs s par files key).ties T (KL.Bridge.laidBy laid) own) (files.raw i).pin (files.raw i).texts
  · rw [z] at p; cases p
  obtain rfl : (V.rooms.setup (.ofNat _ i)).schedules = T := congrArg Prod.fst (Except.ok.inj (r.read.1.symm.trans u))
  rw [z, r.read.2] at p; exact p

include is
theorem tied (i) : ∃ key ∈ (par.value.field "keys").items, Tied V i (inputs s par files key) := by
  have k := spec_gives passes
  obtain ⟨key, m, t⟩ := List.any_eq_true.1 (List.all_eq_true.1 (of_decide_eq_true k).2.2 (i.cast (congrArg (· + 1) is.1)) (List.mem_finRange _))
  exact ⟨key, m, by simpa using tied_of is t⟩

omit is in
theorem read_eq {V i key} (t : Tied V i (inputs s par files key)) : (inputs s par files key).read = s.resolvedText := by
  obtain ⟨_, _, _, -, tie⟩ := t
  exact (KL.Eval.resolved_eq tie.checked.2.2.2.1).trans (by rw [← contents_eq passes]; rfl)

/-- Each length variant is tied to inputs that read the resolved text. -/
theorem tie_at (i) : ∃ (x : KL.Dsl.Inputs) (pin texts text : _), x.read = s.resolvedText ∧ (V.rooms.setup i).Read pin texts (some text) x.tokens ∧ x.Ties (V.rooms.setup i).schedules (V.rooms.setup i).layout text :=
  let ⟨_, _, t⟩ := tied passes is i; let ⟨_, _, _, k⟩ := t; ⟨_, _, _, _, read_eq passes t, k⟩

omit is in
theorem tie_of : ∃ (x : KL.Dsl.Inputs) (T L text : _), x.Ties T L text ∧ x.spec = s.toSpec ∧ x.read = s.resolvedText :=
  let ⟨_, is⟩ := description_exists passes; let ⟨_, _, t⟩ := tied passes is 0; let ⟨_, _, _, _, k⟩ := t; ⟨_, _, _, _, k, rfl, read_eq passes t⟩

omit passes is
/-- The page's weights as the implementation's. -/
def weightsIn (V : ParsedVerifierDescription) (w : V.iop.Weights) : V.rooms.Weights := ⟨arrayOf w.1, (V.arraysEquiv w).2.1, (congrFun (congrArg (·.1) (V.conditions_at 0)) _).mp (V.arraysEquiv w).2.2⟩

theorem guard_tensors (laid) (g : List ℕ → Scalar) : safeguardTensorsOf laid g = KL.Bridge.tensors .guard laid g := by
  rw [safeguardTensorsOf, Check.tensors_eq]
  funext i key l
  unfold KL.Bridge.tensors KL.Bridge.read
  rw [List.find?_map, List.find?_filter]
  have : (fun a : KL.Bridge.Entry => decide (decide (a.n.kind = .guard) = true ∧ ((fun x : KL.Bridge.Entry => decide (x.n = ⟨.weight, i, key⟩)) ∘ fun t : KL.Bridge.Entry => { t with n.kind := .weight }) a = true)) = fun a => decide (a.n = ⟨.guard, i, key⟩) :=
    funext fun ⟨⟨_, _, _⟩, _, _⟩ => by simp
  rw [this]; cases List.find? _ laid <;> rfl

/-- The tensors of the page are those of each length variant. -/
theorem weights_eq (V : ParsedVerifierDescription) (i) (w : V.iop.Weights) : ((weightsIn V w).at i).tensors = weightsOf V w := V.full_outputsAgree.tensors i _
theorem safeguard_eq (V : ParsedVerifierDescription) (i) (g : V.iop.Safeguard) : ((V.safeguardEquiv g).at i).alone = safeguardOf V g := by
  rw [safeguardOf, guard_tensors, KL.Final.PublicFiles.Safeguard.alone, Outputs.laid i]
  cases (V.contents 0).layout.laid <;> rfl

end Proofs.Tie
