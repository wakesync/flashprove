-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalShownMore.lean: statement 5 if clients show their files later, for sealed files, kits under roots, and with judges beside them. -/
import KL.FinalShown
import KL.LaterMore
import KL.FinalSealedRoomsKeys
import KL.FinalKitsSealedKeys
import KL.FinalJointJudge
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Later (everyone everyone_corrupted everyone_members Seated)
open Compiler.Joint (Who who)
local notation "Batch" => VerifiableInference.Batch
variable {setup : Setup} {kinds : ℕ → Bool} {rooms : Rooms kinds}

/-! ## The simulators -/
section
open Afterwards
def Afterwards.tabled (A : Star.Node ℕ) (table) : Opening ((A.honest.linkingSimulator A.later table).within A.budget) Unit Bool := Later.begun (Later.linked A) _
def Afterwards.fromTable (F : Fleet p128) (blank table) : Opening ((F.sites blank).simulatorFrom table) Unit Bool := Later.kept (Later.begun (Later.sites (F.sites blank)) _)
def Afterwards.under {I : Type} (C : Troupe p128 I) (links first blank budget x table) : Opening (Cards.Rooms.simulatorUnder C links first blank budget x table) Unit Bool :=
  tabled (Afterwards.node (Cards.Rooms.sideUnder C first blank x) (Cards.Rooms.renewalsUnder C links first blank x) budget) table
def Ring.inner {J : Ring} (standIn : J.circle.Secrets) : Opening (Ring.program standIn).simulator Unit Bool := Later.begun (Later.sites (J.fleet.sites standIn.own)) _
def Ring.opening {J : Ring} (standIn : J.circle.Secrets) : Opening (Ring.simulator standIn) J.circle.interface.Mode (Option ℕ) := Afterwards.named (graded (Later.kept (Ring.inner standIn)))
def Court.inner (J : Court) (standIn : J.ring.circle.Secrets) : ∀ w, Opening (Compiler.Joint.memberProgram Entry.Judge.Pairs (Ring.program standIn) J.node w).simulator Unit Bool
  | .first => Later.begun (Ring.inner standIn) _ | .board => Later.begun (Later.board _) _ | .other j => Later.begun (Later.program (J.node j)) _
end

/-! ## What is told -/
namespace Ring
variable {J : Ring} (x : J.circle.Secrets) (batch : Batch J.circle.interface.Mode)
/-- Each batch tells as in its kit. -/
def picked : J.circle.interface.Mode := ⟨batch.mode.1, (J.site _).provider.picked (x.own _).2 (x.own _).1 ⟨batch.mode.2, batch.members⟩⟩
def verdictsIn := (J.site batch.mode.1).provider.verdictsIn (x.own _).2 (x.own _).1 ⟨batch.mode.2, batch.members⟩
def scoreIn := (J.site batch.mode.1).provider.scoreIn (x.own _).2 (x.own _).1 ⟨batch.mode.2, batch.members⟩
end Ring
namespace Court
variable {J : Court} (x : J.Secrets)
def pickedAt : ∀ w, Batch (J.Turn w) → J.Turn w | .first => Ring.picked x.kits | .board | .other _ => (·.mode)
def verdictsAt : ∀ w, Batch (J.Turn w) → Option (List ℕ)
  | .first => Ring.verdictsIn x.kits
  | .board => fun _ => none
  | .other j => fun batch => batch.mode.map fun _ => (List.range (J.judge j).schedules.slots).map ((J.judge j).verdicts (x.judge j).1 (x.judge j).2 (System.texts (batch.members.map (·.1))))
/-- A kit's client learns its score; a judge's whether its request has the judge's form. -/
def ownAt : ∀ w, Batch (J.Turn w) → ClientRequest → Option ℕ × Bool
  | .first => fun batch member => let score := Ring.scoreIn x.kits batch member; (score, score.isSome)
  | .board => fun _ _ => (none, false)
  | .other j => fun _ member => (none, (J.judge j).Asked member)
end Court

namespace Afterwards
abbrev joined {M : Type} (m : Option M) (c : List (Option ℕ)) := (c, m.map fun _ => (c.map (·.isSome), List.range (c.map (·.isSome)).length))
theorem spun (S : Spun p128) (H W first trees) (le : S.forest ≤ trees) (r m) : let h := S.dressed H W first trees; Seated (h.seededTape m) fun t => h.strategy m h.blank r t [] :=
  seated _ (by exact fun _ => trivial) (le_trans (show S.slots ≤ S.widest + S.slots + 2 by omega) le) _ r
def fleet (F : Fleet p128) (blank) (few : ∀ i r, ((F.C i).room r).slots ≤ 2 ^ 26) := Later.sites_good (F.sites blank) fun e => by
  simp only [Fleet.sites]; generalize ((F.split e).2.1 != 0) = link
  cases link <;> exact fun r m => seated _ (by exact fun _ => trivial) (few _ m.1) _ r
def fromTable_good (F : Fleet p128) (blank) (few : ∀ i r, ((F.C i).room r).slots ≤ 2 ^ 26) (table) : Later.Good (fromTable F blank table) fun m _ c => m.2.map fun _ => (c, List.range c.length) := .kept (.begun (fleet F blank few))
theorem both (A : Star.Node ℕ) (h : ∀ r m, (Seated (A.honest.seededTape m) fun t => A.honest.strategy m A.honest.blank r t []) ∧ ∀ f, Seated (A.honest.seededTape m) fun t => A.later.strategy m A.honest.blank r f t []) (r m) :
    (Seated (A.honest.seededTape m) fun t => A.honest.strategy m A.honest.blank r t []) ∧ ∀ k f, Seated (A.honest.seededTape m) fun t => (A.honest.afterLink A.later k f).strategy m A.honest.blank r t [] := (h r m).imp_right fun k _ f => after A (k f)
def tabled_good (A : Star.Node ℕ) (h : ∀ r m, (Seated (A.honest.seededTape m) fun t => A.honest.strategy m A.honest.blank r t []) ∧ ∀ f, Seated (A.honest.seededTape m) fun t => A.later.strategy m A.honest.blank r f t []) (table) :
    Later.Good (tabled A table) fun m _ c => m.map fun _ => (c, List.range c.length) := .begun (Later.linked_good A (both A h))
variable (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights)
theorem toldAlone (b : Batch setup.Places) (a : provider.limits.admits b.mode (b.members.map (·.1))) : let c := b.members.map (provider.score weights ·.1)
    b.members.length ≤ 2 ^ 32 ∧ provider.leakWithBits safeguard weights (everyone b) = PMF.pure ((c, List.range c.length), provider.shownVerdicts safeguard weights b.mode b.members) :=
  ⟨List.length_map _ ▸ few setup a, by
    simp only [Provider.leakWithBits, Provider.scores, numbers, everyone_corrupted, List.map_map, List.length_map]; simp only [Provider.shownVerdicts, everyone, List.map_map]; rfl⟩
theorem toldLinks [Lifetime] : ∀ b : Batch (Option setup.Places), provider.limitsWithLinks.admits b.mode (b.members.map (·.1)) → b.members.length ≤ 2 ^ 32 ∧
    provider.leakWithLinks safeguard weights (everyone b) = PMF.pure (joined b.mode (b.members.map (provider.score weights ·.1)), b.mode.map (provider.shownVerdicts safeguard weights · b.members))
  | ⟨none, l⟩, a => by cases List.map_eq_nil_iff.1 a; exact ⟨Nat.zero_le _, rfl⟩
  | ⟨some m, l⟩, a => ⟨List.length_map _ ▸ few setup a, by
    simp only [joined, Provider.leakWithLinks, Provider.scores, numbers, everyone_corrupted, List.map_map, List.length_map]; simp only [Provider.shownVerdicts, everyone, List.map_map]; rfl⟩
omit provider safeguard weights
def under_good {I : Type} {C : Troupe p128 I} {links first blank budget x table} (few : ∀ r, (C.best.room r).slots ≤ 2 ^ 26) : Later.Good (under C links first blank budget x table) fun m _ c => m.map fun _ => (c, List.range c.length) :=
  have k r (m : C.Mode) : let h := Cards.Rooms.sideUnder C first blank x; Seated (h.seededTape m) fun t => h.strategy m h.blank r t [] := seated _ (by exact fun _ => trivial) (few m.1) _ r
  tabled_good (node (Cards.Rooms.sideUnder C first blank x) (Cards.Rooms.renewalsUnder C links first blank x) budget) (fun r m => ⟨k r m, fun _ => k _ m⟩) table
def ring {J : Ring} (standIn : J.circle.Secrets) : Later.Good (Ring.inner standIn) fun m _ c => m.2.map fun _ => (c, List.range c.length) := .begun (fleet J.fleet standIn.own fun i : Fin J.n => slots ((J.site i).provider.taking (J.tables i)).toStaff)
def rooted {J : Ring} (standIn : J.circle.Secrets) : Later.Good (Ring.opening standIn) fun _ m c => (m, joined m.2 c) := named_good (graded_good (ring _).kept)
theorem toldRing [Lifetime] {J : Ring} (x : J.circle.Secrets) (b : Batch J.circle.interface.Mode) (a : J.circle.limits.admits b.mode (b.members.map (·.1))) : let m := Ring.picked x b
    b.members.length ≤ 2 ^ 32 ∧ Circle.leak x (everyone b) = PMF.pure ((m, joined m.2 (b.members.map (Ring.scoreIn x b ·.1))), Ring.verdictsIn x b) :=
  (told (J.site b.mode.1).provider (x.own _).2 (x.own _).1 ⟨b.mode.2, b.members⟩ a).imp_right fun e => Eq.trans (congrArg (PMF.map _) e) (PMF.pure_map ..)
variable {J : Court}
variable (J) in
def passes : ∀ w, J.Turn w → Unit → List Bool → Option (List Bool × List ℕ)
  | .first => fun m _ c => m.2.map fun _ => (c, List.range c.length) | .board => fun _ _ _ => none | .other _ => fun m _ c => m.map fun _ => (c, List.range c.length)
theorem toldCourt [Lifetime] (x : J.Secrets) : ∀ w (b : Batch (J.Turn w)), w.admits J.ring.circle.limits.admits (fun j => (J.provider j).limitsWithLinks.admits) b.mode (b.members.map (·.1)) → let m := Court.pickedAt x w b; let c := b.members.map (Court.ownAt x w b ·.1)
    b.members.length ≤ 2 ^ 32 ∧ Court.leakAt x w (everyone b) = PMF.pure ((m, c.map (·.1), passes J w m () (c.map (·.2))), Court.verdictsAt x w b)
  | .first, b, a => (toldRing x.kits b a).imp_right (·.trans (by simp only [joined, passes, List.map_map]; rfl))
  | .board, ⟨_, l⟩, a => by cases List.map_eq_nil_iff.1 a; exact ⟨Nat.zero_le _, rfl⟩
  | .other j, ⟨none, l⟩, a => by cases List.map_eq_nil_iff.1 a; exact ⟨Nat.zero_le _, PMF.pure_map ..⟩
  | .other j, ⟨some _, l⟩, a => ⟨((List.length_map _).symm.trans_le a).trans (Says.Judging.checked (J.judge j).accepted).2.2.le, (congrArg (PMF.map _) (PMF.pure_map ..)).trans ((PMF.pure_map ..).trans (congrArg PMF.pure (by
      simp [everyone, VerifiableInference.Batch.corrupted, Judge.Provider.told, passes, Court.ownAt, Court.pickedAt, Court.verdictsAt, List.zipIdx_map, List.filter_map, Function.comp_def, List.range_eq_range']
      exact List.ext_getElem (by simp) (by simp))))⟩
end Afterwards
end KL.Final
