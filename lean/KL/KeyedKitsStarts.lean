-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsStarts.lean: the start of the kits' service is the two releases, and rules exist. -/
import KL.KeyedKitsBeside
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
theorem released_ofHonest {T : ServiceTypes} {G X Weights Safeguard : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G ℕ} {honest : Weights → Safeguard → Honest protocol X Tape ℕ} {later secrets sample first model part has}
    (copies : 0 < (protocol first).model.copies) (models : ∀ w s r, ((honest w s).committers first (secrets w s) r).model = model w r) (w s r h) :
    let P := Provider.ofHonest honest later secrets sample first model part has; let made := ((honest w s).release first (secrets w s) r).evaluate h; let one := made.2.headD CodeToy.Argument.noFiles
    (made.1, one.weights) = (P.releaseModel w r).evaluate h ∧ (one.safeguardCommitment, one.safeguardWeights) = (P.releaseSafeguard w s r).evaluate h := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero copies.ne'
  simp only [Provider.ofHonest, Strategies.release, evaluate_bind, evaluate_pure, e, List.range'_succ, List.map_cons, List.headD_cons, release_model, models, and_self]
namespace Beside
variable {J : Final.Beside}
/-- A routine with the model's tables of another at the same weights. -/
def withModel {kinds} {rooms : Final.Rooms kinds} {staff : rooms.Staff} {w s s'} (own : Rooms.Routine staff s w) (other : Rooms.Routine staff s' w) : Rooms.Routine staff s w :=
  have zero {V : (rooms.setup 0).kernel.Witnesses} {s} (k : (rooms.setup 0).kernel.Owes (staff.planned 0) V (w, s)) : V.model.branch w = 0 := Nat.lt_one_iff.1 (k.1.1.trans_eq (Rooms.Proof.oneBranch staff))
  let W := own.tables; let model := other.tables.model
  ⟨{ W with model }, ⟨⟨other.meets.1.1, own.meets.1.2⟩, fun string m l y => (congrFun₂ (Guarded.same _ (W := W.at string (w, s)) (W' := Spun.Witnesses.at { W with model } string (w, s)) (x := W.load string (w, s))
    ((zero other.meets.1).trans (zero own.meets.1).symm) rfl rfl).1 m l).mpr (own.meets.2 string m l y)⟩, own.fill⟩
variable (common : J.Common) (asked : ∀ kit weights safeguard places requests, (J.site kit).provider.pick weights safeguard places requests = places)
include common asked
theorem someRoutines (w : J.Weights) (s : Safeguards J) : ∃ routines : Final.Beside.Routines (Final.Beside.secrets s.1 w), routines.Fit := by
  obtain ⟨g, e, tables, tied⟩ := common.tied asked w fun _ => s.1 _
  obtain rfl : g = s.1 := funext fun kit => Subtype.ext ((e kit).trans (s.2 kit).symm)
  exact ((Final.Beside.routines_areTables _).2 tables tied).imp fun _ => And.left
/-- **Rules exist**, and routines that fit at a pair of secrets are some rule's. -/
theorem rules : Nonempty (Rule J) ∧ ∀ weights (safeguards : Safeguards J) (routines : Final.Beside.Routines (Final.Beside.secrets safeguards.1 weights)), routines.Fit → ∃ rule : Rule J, rule.routines weights safeguards = routines := by
  choose some fit using someRoutines common asked
  have mixed {w s} (other : ∀ kit, Σ s', Rooms.Routine (J.site kit).provider.toStaff s' (w.1 kit)) : Final.Beside.Routines.Fit (x := Final.Beside.secrets s.1 w) fun kit => withModel (some w s kit) (other kit).2 :=
    fun kit => ⟨fun _ _ _ => .inl (asked ..), (fit w s kit).2⟩
  let own (w : J.Weights) kit : Σ s', Rooms.Routine (J.site kit).provider.toStaff s' (w.1 kit) := let staff := (J.site kit).provider.toStaff; ⟨staff.tables.blank, staff.tables, (staff.meets.at _).less nofun, staff.fill⟩
  refine ⟨⟨fun _ kit => (J.site kit).provider.tables.model, _, fun w _ => mixed (own w), fun _ _ _ => rfl⟩, fun weights safeguards routines fits => ?_⟩
  let other (w : J.Weights) kit : Σ s', Rooms.Routine (J.site kit).provider.toStaff s' (w.1 kit) := if e : w = weights then ⟨_, e ▸ routines kit⟩ else own w kit
  refine ⟨⟨fun w kit => (other w kit).2.tables.model, fun w s => if e : (w, s) = (weights, safeguards) then by cases e; exact routines else fun kit => withModel (some w s kit) (other w kit).2, fun w s => ?_, fun w s kit => ?_⟩, dif_pos rfl⟩
  · by_cases e : (w, s) = (weights, safeguards); · cases e; rw [dif_pos rfl]; exact fits
    rw [dif_neg e]; exact mixed _
  by_cases e : (w, s) = (weights, safeguards); swap; · rw [dif_neg e]; rfl
  cases e; rw [dif_pos rfl]
  exact congrArg (fun x : Σ s', Rooms.Routine (J.site kit).provider.toStaff s' (weights.1 kit) => x.2.tables.model) (dif_pos rfl : other weights kit = ⟨_, routines kit⟩).symm
omit asked in
set_option maxHeartbeats 800000 in
/-- Any safeguards of the masters' owners are safeguards of all kits. -/
theorem spread (safeguard : ∀ master, (J.sets (J.keeper master)).Safeguard) : ∃ all : Safeguards J, ∀ master, all.1 (J.keeper master) = safeguard master := by
  let S i := ((J.sets i).setup 0).kernel; let o i := J.keeper (J.guardOf i)
  have alike i : (S i).toPair.bare = (S (o i)).toPair.bare ∧ (S i).Shaped = (S (o i)).Shaped := by
    obtain e | ⟨⟨g, x, s⟩, -⟩ := common i; · rw [show o i = i from e.symm]; exact ⟨rfl, rfl⟩
    exact ⟨(congrArg₂ (fun (h : Half) (I : Index) => [h.code.len - h.tail - 1, h.rows - I.spare - 1]) g x :), s⟩
  have e (a b) (h : a = b) : Subtype.val (safeguard a) = Subtype.val (safeguard b) := by cases h; rfl
  let all i : (J.sets i).Safeguard := ⟨(safeguard (J.guardOf i)).1, (congrArg (clip · _) (alike i).1).trans (safeguard _).2.1, (congrFun (alike i).2 _).mpr (safeguard _).2.2⟩
  exact ⟨⟨all, fun _ => e _ _ (J.keeps _).symm⟩, fun _ => Subtype.ext (e _ _ (J.keeps _))⟩
end Beside
end KL.Keyed
