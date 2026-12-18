-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalShown.lean: statement 5 if clients show their files at any later time: one setup, links, rooms and kits, also with drawn tables and keys. -/
import KL.LaterCompiled
import KL.FinalKits
noncomputable section
namespace KL.Final
open KL.Klv KL.Cards FlashProve FlashProve.Compiler VerifiableInference Later
open scoped ENNReal Classical
local notation "Batch" => VerifiableInference.Batch

/-! ## The simulators: those of 5, which make a client's file when it is shown -/
namespace Afterwards
variable {I : Interface} {A B C : Type}
def classed (told : ClientRequest × Option ℕ) : ClientRequest × Bool := (withClass (told.2.getD 0) told.1, told.2.isSome)
def scored {S : ServiceSimulator I (List Bool × A) B} (O : Opening S Unit Bool) : Opening (toldClasses S) Unit (Option ℕ) := via O S.start (toldClasses S).batch Prod.mk classed fun _ => id
variable {S : ServiceSimulator I A B}
def graded (O : Opening S Unit Bool) : Opening (S.grading Member.classes) Unit (Option ℕ) := via O S.start (S.grading Member.classes).batch Prod.mk classed fun _ => id
def named (O : Opening S Unit C) : Opening (routedSimulator S) I.Mode C := via (F := I.Mode × I.BatchFile) O S.start (routedSimulator S).batch (fun _ mode => (mode, ())) id Prod.mk
abbrev node {T : ServiceTypes} {G V X : Type} {Tape} {P : T.Mode → Protocol T.Weights G V} (honest : Honest P X Tape ℕ) (later : LinkStrategies P X Tape) (budget : LinkBudget) : Star.Node ℕ := ⟨T, _, _, _, _, P, honest, later, budget, default, default⟩
end Afterwards
variable {setup : Setup} {kinds} {rooms : Rooms kinds} {J : Beside}

/-! ## What rooms tell, and when -/
namespace Rooms.Provider
variable (provider : rooms.Provider) (safeguard : rooms.Safeguard) (weights : rooms.Weights) (batch : Batch (Option rooms.Places))
/-- With the batch: room and places. -/
def picked : Option rooms.Places := provider.route safeguard weights batch.mode (batch.members.map (·.1))
/-- With a client's files: its score. -/
def scoreIn (member : ClientRequest) : Option ℕ := (provider.picked safeguard weights batch).bind (provider.score weights ·.1 member)
/-- With a bit check: the shown verdicts. -/
def verdictsIn : Option (List ℕ) := (provider.picked safeguard weights batch).map fun places => let room := places.1
  let texts := batch.members.map fun member => ((provider.score weights room member.1).getD 0 :: member.1.prompt, member.1.output)
  (List.range (rooms.files room).schedules.slots).map fun slot => (rooms.setup room).shownAt slot ((rooms.setup room).wholeVerdict places.2 (weights.at room) (safeguard.at room) texts slot)
/-- These are the parts of the leak of 5. -/
theorem leak_inParts : let picked := provider.picked safeguard weights batch; let scores := batch.corrupted.map (provider.scoreIn safeguard weights batch)
    provider.leak safeguard weights batch = PMF.pure ((picked, scores, picked.map fun _ => (scores.map (·.isSome), Final.Provider.numbers batch)), provider.verdictsIn safeguard weights batch) := by
  obtain ⟨_ | _, _⟩ := batch <;> rfl
end Rooms.Provider

namespace Afterwards
variable {I : Interface} {A B C : Type}
theorem zip (x : List (ClientRequest × Option ℕ)) : List.zipWith (fun c => withClass (c.getD 0)) (x.map (·.2)) (x.map (·.1)) = (x.map classed).map (·.1) := by simp [classed, Function.comp_def]
def scored_good {S : ServiceSimulator I (List Bool × List ℕ) B} {O : Opening S Unit Bool} (g : Later.Good O fun _ _ c => (c, List.range c.length)) : Later.Good (scored O) fun _ _ c => (c, List.range c.length) :=
  g.via fun σ m _ x => Eq.trans (by simp only [toldClasses, zip, List.map_map, List.length_map]; rfl) (PMF.map_id _).symm
variable {S : ServiceSimulator I A B}
def graded_good {O : Opening S Unit Bool} {join} (g : Later.Good O join) : Later.Good (graded O) fun m n c => (c, join m n (c.map (·.isSome))) :=
  g.via fun σ m _ x => Eq.trans (by simp only [ServiceSimulator.grading, Member.classes, zip, List.map_map]; rfl) (PMF.map_id _).symm
variable {O : Opening S Unit C}
def named_good {join} (g : Later.Good O join) : Later.Good (named O) fun _ m c => (m, join m () c) := g.via fun σ _ m x => by rw [List.map_id]; rfl
theorem numbers {M} (b : Batch M) : Provider.numbers (everyone b) = List.range b.members.length := by
  simp [Provider.numbers, everyone, List.zipIdx_map, List.filter_map, Function.comp_def, List.range_eq_range']
theorem few (setup : Setup) {m l} (a : setup.Admitted m (List.map (withClass 0) l)) : l.length ≤ 2 ^ 32 := by
  have k {f : PublicFiles} {m l} (a : f.Admitted m l) : l.length ≤ f.schedules.slots := by obtain ⟨_, _, _ | _⟩ := f <;> exact a.1
  exact (List.length_map _ ▸ k a).trans (Proof.checked setup.accepted).2.2.le
theorem seated {T : ServiceTypes} {G V X R : Type} {Tape} {P : T.Mode → Protocol T.Weights G V} (honest : Honest P X Tape R) {trees m} (quiet : (honest.seededTape m).QueryBound 0) (few : (P m).slots ≤ trees) (x r) :
    let h := honest.ofUnsalted trees (2 ^ 35); Seated (h.seededTape m) fun t => h.strategy m x r t [] := seated_salted quiet (honest.strategy m x r.1 · []) few (by norm_num)
/-- A seat's salts after a link are those of the same prover. -/
theorem after (A : Star.Node ℕ) {m x r k f} (h : Seated (A.honest.seededTape m) fun t => A.later.strategy m x r f t []) : Seated (A.honest.seededTape m) fun t => (A.honest.afterLink A.later k f).strategy m x r t [] :=
  let g (q : (A.protocol m).Prover) : (A.later.after m).Prover := ⟨q.copy, q.free, q.seat, q.attempts⟩
  ⟨h.1, fun i lt => (h.2 i lt).imp (Ride.fresh_to · g (fun _ => rfl) fun _ _ => rfl) (Ride.fresh_to · g (fun _ => rfl) fun _ _ => rfl)⟩
variable (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights)
omit provider safeguard weights
theorem slots (staff : rooms.Staff) (room) : (staff.troupe.best.room room).slots ≤ 2 ^ 26 := (((Rooms.Proof.steady staff).1.1.one.small.2 room).1.1.2 :).trans (by norm_num)
theorem told [Lifetime] (provider : rooms.Provider) (s w) (b : Batch (Option rooms.Places)) (a : provider.limits.admits b.mode (b.members.map (·.1))) : let m := provider.picked s w b; let c := b.members.map (provider.scoreIn s w b ·.1)
    b.members.length ≤ 2 ^ 32 ∧ provider.leak s w (everyone b) = PMF.pure ((m, c, m.map fun _ => (c.map (·.isSome), List.range (c.map (·.isSome)).length)), provider.verdictsIn s w b) := by
  have e : provider.picked s w (everyone b) = provider.picked s w b := congrArg (provider.route s w b.mode) (everyone_members b)
  refine ⟨?_, (provider.leak_inParts ..).trans ?_⟩
  · obtain ⟨_ | m, l⟩ := b; exacts [List.map_eq_nil_iff.1 a ▸ Nat.zero_le _, List.length_map _ ▸ few _ a.2]
  unfold Rooms.Provider.scoreIn Rooms.Provider.verdictsIn
  simp only [e, numbers, everyone_corrupted, List.map_map, List.length_map]; simp only [everyone, List.map_map]; rfl
end Afterwards
end KL.Final
