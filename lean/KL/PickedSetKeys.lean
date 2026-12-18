-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetKeys.lean: KL/PickedSetTop for any keys. Scheme and limits are those of KL/PickedKeys; the error grows from 25 to 27 times 2^47. -/
import KL.PickedSetTop
import KL.PickedKeys
noncomputable section
open scoped ENNReal Classical
namespace KL.Picked.Any
open KL.Klv hiding turns
open KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
open Lifetime (turns)
open Keyed.Any (Planner PublicParameters)
open Late.Any (Tagged place)
open Final.Keys.Under
open Keyed.Once (later earlier setError)
variable [Lifetime] {pp : PublicParameters} {most : ℕ}
def program (passes : pp.Passes) (bytes : passes.keys.Seal) : LinkProgram (Keyed.face (Tagged passes.keys)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) := let keys := passes.keys
  if some : Nonempty pp.Weights then Once.Any.programBelow (passes.staff some) (keys.outerUnder bytes).make (fun made => keys.namesTagged (keys.stamped bytes made)) ⟨pp.par.links, pp.par.requests⟩ else Once.idle
/-- **The simulator** under these bytes. It reads no rule. -/
def setter (passes : pp.Passes) (bytes : passes.keys.Seal) (rule : passes.Rule) : (keyed passes bytes below rule).linking.Setter Unit :=
  let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := passes.keys.outerUnder bytes; let Fits (m : Tagged passes.keys) := (pp.publicFiles m.1).WellFormed; let P := Once.serving Y (part bytes) (serving passes bytes rule)
  (Once.late Y (part bytes) Fits (serving passes bytes rule) pp.key).setter (Late.setter Y.inner (part bytes) Fits P pp.key (Keyed.setter _ (part bytes) Fits P _ (program passes bytes)))
attribute [local irreducible] Given.Close in
theorem Proof.sets (checked : Checked most pp) (bytes : checked.toPasses.keys.Seal) (rule : checked.toPasses.Rule) {l} (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) :
    HidesBy l pp.relation.withLinks (keyed checked.toPasses bytes below rule).linking.argument (renewing pp.par.links pp.par.requests turns) (fun f => ((setter checked.toPasses bytes rule).at f).linked) fun t => if t ≤ 2 ^ 64 then setError + 3 * stuckAt l else 1 := by
  let passes := checked.toPasses; let keys := passes.keys; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := checked.formed; have := Lifetime.least; have := Lifetime.most
  let P := serving passes bytes rule; let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := keys.outerUnder bytes; let Fits (m : Tagged keys) := (pp.publicFiles m.1).WellFormed
  let names (name : pp.Key × Tag) : Tagged keys × ℕ := (place keys ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let flat := Proof.flat passes; let Admitted := pp.Admitted
  have once := quietMake bytes formed
  have e some x : P x = provider bytes (rule some) x := dif_pos some
  have e' some : program passes bytes = _ := dif_pos some
  have renews some : (passes.staff some).Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  have begins x : Starts (P x) := fun w => (e ⟨w⟩ x ▸ Proof.starts bytes (rule ⟨w⟩) x : Starts (P x)) w
  let own w s := Keys.Proof.adopting ((rule ⟨w⟩).routine w s)
  have service x w s : ((P x).service w s).within budget = (own w s).bareUnder (keys.stamped bytes x) budget (w, s) := by rw [e ⟨w⟩]; exact Proof.service bytes (rule ⟨w⟩) x w s budget
  have fit w s (m : Tagged keys) l (k : Admitted (flat m) l) := Keys.Proof.fitted (own w s) (flat m) (w, s) l (absurd · k.1) k.2
  have takes w s : Keyed.Takes names (pp.Valid <| flat ·) (Admitted <| flat ·) ((own w s).tagged.Fits (w, s)) w := fun name _ _ k => (Final.Keys.Keyed.Proof.fits formed.1 ..).2 (fit w s (names name).1 _ k)
  let A := keys.setup keys.base
  have c := Final.Proof.checked A.accepted; have F := (formed.2 keys.base).1.2.1
  have hidden := hiddenBy (l := l) (modes := modes bytes) (part := part bytes) (provider := .behind Y.make P) (Fits := Fits) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget) (turns := turns) (most := later) (P := program passes bytes)
    (tells := fun w s => (own w s).tagged.best.tells (w, s)) (Once.Proof.starts begins) (by unfold later; omega) takes (fun _ _ _ => ⟨_, rfl⟩)
    (fun w s name request v ok => (Late.Any.Proof.told (own w s) name.1.1 name.2 (fit w s (names name).1 _ ok) v.1.2).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked).2) fun w s => by
      rw [e' ⟨w⟩]
      exact Once.Any.closeBy (l := l) formed (own w s) (passes.staff ⟨w⟩) rfl (renews ⟨w⟩) once.few.queryBound _ ((funext (service · w s) ▸ Mix.real_within (fun x => (P x).service w s) budget : Mix.Real _ _ fun x => (own w s).bareUnder (keys.stamped bytes x) budget (w, s))) (by unfold earlier; omega)
  refine (congrArg (HidesBy l _ _ _ · _) (funext fun f => congrArg Linking.Simulator.linked ((CommitKeys.setter_at ..).trans (congrArg _ ((Late.setter_at ..).trans (congrArg _ (Keyed.setter_at _ _ _ _ _ _ turns f))))))).mpr ?_
  refine HidesBy.upTo (Once.lateBy (modes := modes bytes) (place := place keys) (Y := Y) (part := part bytes) (provider := P) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (Admits := Admitted) (Valid' := (pp.Valid <| flat ·)) (IsVerdict' := (pp.IsVerdict <| flat ·)) (Admits' := (Admitted <| flat ·))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) once.few (Once.Proof.fewPastesBy (x := A.names (bytes.at keys.base)) (n := (bytes.batch keys.base).length) · c.1.passes c.2.1 F) hidden someTag (Proof.pasting checked bytes)) fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47) + 2 ^ 48) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega)]
  exact Once.setSums passes.links.2 (.inr rfl)
end KL.Picked.Any
