-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKitsCheck.lean: klr's yes gives the premises for kits on one commitment to the weights, and they can be met. -/
import KL.FinalKits
import KL.FinalRoomsPlans
import KL.FinalMore
namespace KL.Final
open KL.Klv VerifiableInference
section
open KL.Bridge KL.Cards KL.Ends KL.Spec
theorem Proof.format_read {T T' : Papers} {laid laid'} (read : reading T laid false = reading T' laid' false) : (pairMeaning T laid).Format = (pairMeaning T' laid').Format ∧ T.pair.shape = T'.pair.shape := by
  obtain ⟨⟨c, r, t, -⟩, -⟩ := Layout.bytes_apart read
  simp only [Bool.false_eq_true, if_false] at c r t
  refine ⟨(Cards.format_read read).1, ?_⟩
  clear * - c r t
  conv => lhs; whnf
  conv => rhs; whnf
  rw [show T.pair.rows = T'.pair.rows from r, show T.pair.tail = T'.pair.tail from t, show T.pair.code = T'.pair.code from c]
/-- Under one frame of the weights, a kit's weights are weights of any kit whose statement fixes no more. -/
theorem carried (setup other : Setup) (sameFrame : setup.schedules.model.frame = other.schedules.model.frame)
    (noCollision : hexDigest (reading setup.schedules setup.layout false) = hexDigest (reading other.schedules other.layout false) → reading setup.schedules setup.layout false = reading other.schedules other.layout false)
    (w : setup.Weights) (free : other.Unfixed (other.layout.branch w.1)) : ∃ v : other.Weights, v.1 = w.1 := by
  have k := Proof.format_read (noCollision (tied_eq (Proof.tie setup) (Proof.tie other) false sameFrame))
  have y := w.plain.2
  exact ⟨Proof.loose other ⟨w.1, k.2 ▸ y.1, (congrFun k.1 w.1).mp y.2⟩ free, rfl⟩
end
namespace Beside
open KL.Klp.Rooms
/-- **Behind klr beside**, on the line of each kit's room 0 at the provider's plans, kits within the printed numbers stand beside one another and have room. Safeguards on one master have one frame. -/
theorem checked {last guards} (site : Fin (last + 1) → Site) (guardOf : _ → Fin guards) (keeper) (keeps : ∀ j, guardOf (keeper j) = j) (frames : ∀ i j, guardOf i = guardOf j → (site i).papers.guard.frame = (site j).papers.guard.frame)
    {plans : _ → Option Scrolls} {first : _ → Bool} {lines : _ → Line} (lined : ∀ i, ((site i).rooms.setup 0).Lined (plans i) (first i) (lines i) ∧ (plans i).map Klp.Rooms.wide = some ((site i).provider.plans 0))
    (batches : ∀ i, (site i).budget.batches ≤ min (lines i).serves (2 ^ 15)) (yes : beside (List.ofFn fun i => (lines i, (site i).budget.links))) :
    ∃ alike, HasRoom ⟨last, guards, site, guardOf, keeper, keeps, alike⟩ := by
  have line i : (∀ c, (lines i).side c = stack (site i).papers ((site i).provider.plans 0) c) ∧ (lines i).serves = (site i).provider.serves ∧ (lines i).links = ((site i).provider.plans 0).spare (site i).papers.pair / Scrolls.reads (site i).papers.pair := let ⟨⟨_, _, _, _, a, b⟩, e⟩ := lined i; room_side _ _ _ _ _ _ _ _ _ a.read b e
  obtain ⟨few, each⟩ := of_decide_eq_true yes
  simp only [List.forall_mem_ofFn_iff, spent, List.map_ofFn, List.sum_ofFn, Function.comp_def, fun i => (line i).1] at few each
  have shares {i j c} (e : c = true → guardOf i = guardOf j) : (lines i).shares (lines j) c := decide_eq_true fun y =>
    (congrArg (·.form.1.2.2.2) ((line i).1 true)).trans ((frames i j (e y)).trans (congrArg (·.form.1.2.2.2) ((line j).1 true)).symm)
  refine ⟨fun i => ⟨congrArg (·.1) (((each 0).2 false).2.2 i (shares nofun)), Prod.mk.inj (((each _).2 true).2.2 i (shares fun _ => keeps _))⟩, fun i => ⟨⟨?_, (le_min_iff.1 (each i).1).2, (le_min_iff.1 (batches i)).1.trans_eq (line i).2.1⟩,
    (le_min_iff.1 (batches i)).2⟩, few, fun i c => @of_decide_eq_true _ (_) ((each i).2 c).1, fun j => le_trans (add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl) ((each _).2 _).2.1⟩
  · exact (Nat.mul_le_mul_right _ ((le_min_iff.1 (each i).1).1.trans_eq (line i).2.2)).trans (Nat.div_mul_le_self ..)
  rw [Finset.sum_filter, Fintype.sum_bool]
  induction j using Fin.cases
  · exact (congrArg₂ _ (if_neg (Fin.succ_ne_zero _)) (if_pos rfl)).trans_le ((Nat.zero_add _).trans (if_pos (shares (c := false) nofun)).symm).le
  refine (congrArg _ (if_neg (Fin.succ_ne_zero _).symm)).trans_le ?_; split; swap; · exact Nat.zero_le _
  exact (if_pos (shares fun _ => (keeps _).trans (Fin.succ_injective _ ‹_›).symm)).ge
variable {J : Beside} (tables : J.Tables) (x : J.Secrets)
/-- With safeguards' masters of their own, kits are tied by the weights alone. Without first rooms, all secrets may stand in. -/
theorem standIns : (J.guardOf.Injective → (∀ i, (x i).1.1 = (x 0).1.1) → Tied tables x) ∧ ((∀ i room, ¬(J.site i).provider.first room) → Quiet x) :=
  ⟨fun one same i => ⟨same i, fun s => congrArg (fun j => ((tables j).1.1.load s (x j)).2.1) (one (J.keeps _)).symm⟩, fun total i room first => absurd first (total i room)⟩
/-- Kits with safeguards' masters of their own, whose statements fix no part, serve all weights of kit 0, short of a collision. -/
theorem weightsAreShared (own : J.guardOf.Injective) (free : ∀ i branch, ((J.site i).rooms.setup 0).Unfixed branch) (noCollision : let text i := let files := (J.site i).rooms.files 0; Bridge.reading files.schedules files.layout false
    ∀ i, Bridge.hexDigest (text 0) = Bridge.hexDigest (text i) → text 0 = text i) (weights : (J.site 0).rooms.Weights) (safeguard : ∀ i, (J.site i).rooms.Safeguard) : ∃ x : J.Secrets, Tied tables x ∧ ∀ i, (x i).1.1 = weights.1 ∧ (x i).2 = safeguard i := by
  choose v same using fun i => carried ((J.site 0).rooms.setup 0) ((J.site i).rooms.setup 0) (congrArg (·.2.2.2) (J.alike i).1).symm (noCollision i) weights (free i _)
  exact ⟨fun i => (v i, safeguard i), (standIns tables _).1 own fun i => (same i).trans (same 0).symm, fun i => ⟨same i, rfl⟩⟩
/-- **The premises can be met**: by services of one kit, at any weights and any safeguard for each, with a stand-in. -/
theorem isNotEmpty (site : Site) (n) (renews : site.member.Renews ∧ site.budget.batches ≤ 2 ^ 15) (few : (n + 1) * (site.budget.links + 1) ≤ 2 ^ 16) (room : ∀ guard, site.Spares guard ∧ (n + 1) * site.points guard + 2 ≤ (site.half guard).reach) :
    let J : Beside := ⟨n, n + 1, fun _ => site, id, id, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
    J.HasRoom ∧ ∀ tables : J.Tables, (∀ (weights : site.rooms.Weights) (safeguard : _ → site.rooms.Safeguard), Tied tables fun i => (weights, safeguard i)) ∧ ∃ standIn, Quiet standIn ∧ Tied tables standIn := by
  refine ⟨⟨fun _ => renews, by simpa [copies] using few, fun _ c => (room c).1, fun j => le_trans (add_le_add ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by simp; rfl)) le_rfl) (room _).2⟩,
    fun _ => ⟨fun _ _ _ => ⟨rfl, fun _ => rfl⟩, let ⟨y, quiet⟩ := site.member.someQuiet; ⟨fun _ => y, fun _ => quiet, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩⟩
  rw [Finset.sum_filter, Fintype.sum_bool]
  induction j using Fin.cases
  · exact (congrArg₂ _ (if_neg (Fin.succ_ne_zero _)) (if_pos rfl)).trans_le (Nat.zero_add _).le
  refine (congrArg _ (if_neg (Fin.succ_ne_zero _).symm)).trans_le ?_; split; exacts [le_rfl, Nat.zero_le _]
end Beside
end KL.Final
