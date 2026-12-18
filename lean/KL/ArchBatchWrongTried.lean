-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchWrongTried.lean: zero knowledge of batches whose marked requests may be wrong, for kits that share a commitment and under a pinned root, with tries, where keys still name places. After KL/ArchBatchKitsBeside, KitsTried, KitsKeysTried, RootTree and RootTried. -/
import KL.ArchBatchWrongRoot
import KL.ArchBatchWrongTries
import KL.ArchBatchWrongFiles
import KL.ArchBatchKitsKeysTried
import KL.ArchBatchRootTried
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
open CommitAndProve (BatchOf)
local notation "zero" => Kits.zero
namespace Beside.Hear
open KL.Keyed.Beside
open KL.Keyed.Beside.Proof (staff onceStill onceBegun onceAsks)
variable {J : Final.Beside} {count : ℕ} (rules : Fin (count + 1) → Keyed.Beside.Rule J) {Key : Type} (key : Key → (seals J).Place)
/-- All batches that fit the tables of each rule, with what is heard. -/
def fitting : Relation Key J.Weights (Safeguards J) (BatchOf Asked) Heard :=
  ⟨fun name w s batch => let kit := (key name).1; ∀ i, (staff (rules i) w s kit).troupe.Fits (w.1 kit, s.1 kit) (key name).2 (batch.requests.map Asked.client), fun _ _ => True,
    fun name w s => let kit := (key name).1; let m := (key name).2; heardAt ((J.sets kit).setup m.1) m.2 ((w.1 kit).at m.1) ((s.1 kit).at m.1)⟩
variable [Lifetime]
def fresh (standIn : J.StandIn) : (batched rules key standIn).Hearing Heard := let I := index J (roomOf (zero key))
  Kits.Hear.ownSimulator (outers J) (provider rules) key I (Kits.Hear.aheadSimulator (outers J) (provider rules) key I (slotsInner standIn) Lifetime.turns)
def keyed (keys) (standIn : J.StandIn) : (fromKeys rules keys key standIn).Hearing Heard :=
  Kits.Steps.Hear.onDigests (Kits.Steps.Hear.aheadSimulator (steps rules keys) (outers J) (provider rules) key (index J (roomOf (zero key))) (slotsInner standIn) Lifetime.turns)
variable {rules key}
theorem hears (formed : J.Formed) (w s) (name : Key × Tag) (batch) (a : (fitting rules key).holds name.1 w s batch) : let m := Kits.tagged (seals J) key name
    ((∀ i, (staff (rules i) w s m.1).tagged.Fits (w.1 _, s.1 _) m.2 (batch.requests.map Asked.client)) ∧ batch.length ≤ 2 ^ 24) ∧ Hears ((staff (rules 0) w s m.1).tagged.best.tells (w.1 _, s.1 _)) m.2 batch ((fitting rules key).shown name.1 w s batch) :=
  ⟨⟨fun i => (Final.Keyed.Proof.fits (formed _) ..).2 (a i), Rooms.Proof.few _ _ (a 0)⟩, Rooms.Proof.hears (staff (rules 0) w s _) (key name.1).2 name.2 (a 0)⟩
variable {links N : Fin (J.last + 1) → ℕ} {turns : ℕ} (standIn : J.StandIn) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (room : J.HasRoom) (all : Sets.AllFormedOnce J.sets)
  (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (few : turns ≤ Lifetime.turns) {ζ} (le' : J.keyedError + Lifetime.square / 2 ^ 181 + J.copies ^ 2 / 2 ^ 155 ≤ ζ)
include rooms room all within few le'
theorem hides : (batched rules key standIn).Hides (fresh rules key standIn) (fitting rules key) (fun name => (key name).1) N links turns fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms; have := Lifetime.most
  have hidden := Kits.Hear.directHides (K := Keyed.Beside.tagged J) (first := J.making) (p := fun i => (rules i).onceProvider) (key := Kits.tagged (seals J) key) (R := toldWithTags Tag (fitting rules key)) (fun i => onceStarts (rules i)) (fun w s i => onceStill w s (rules i)) within
    (count := Lifetime.turns) (parts := 2 ^ 54) (each := 2 ^ 24) ⟨few, by omega⟩ (fun w s name batch a _ => hears (Final.Beside.Proof.formedOfOnce formed.1) w s name batch a) fun w s => (slotsHide rules w s formed.1 room standIn kits).underRule endRule_rare
  refine ⟨Kits.Hear.ownHides (Y := outers J) (Fitting.upTo (Kits.Hear.aheadHides (Y := outers J) (provider := provider rules) (key := key) ⟨index_few formed.1 _ rooms, (index_counted formed.2 (roomOf (zero key)) rooms).2⟩ (make_few formed.1 kits) (pastes_few formed.1 kits) hidden) fun q le => ?_), Kits.Hear.blind (Y := outers J)⟩
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact slotError_le.trans le'
theorem hidesFromKeys (keys) : (fromKeys rules keys key standIn).Hides (keyed rules key keys standIn) (fitting rules key) (fun name => (key name).1) N links turns fun queries => if queries ≤ 2 ^ 64 then ζ + Lifetime.square / 2 ^ 195 else 1 := by
  have formed := formedOnce all; have kits := fewKits rooms; have := Lifetime.most
  have hidden := Kits.Hear.hidesFromKeys (K := Keyed.Beside.tagged J) (first := J.making) (p := fun i => (rules i).onceProvider) (key := Kits.tagged (seals J) key) (plan := keys) (R := toldWithTags Tag (fitting rules key)) ((outers J).serving (provider rules))
    (fun i => onceBegun (rules i)) (fun w s i => onceStill w s (rules i)) within (count := Lifetime.turns) (parts := 2 ^ 54) (each := 2 ^ 24) ⟨few, by omega⟩
    (fun w s name batch a _ => hears (Final.Beside.Proof.formedOfOnce formed.1) w s name batch a) fun w s => keysHide rules keys w s formed.1 room standIn kits
  refine ⟨Kits.Steps.Hear.ownHides (Y := outers J) (Fitting.upTo (Kits.Steps.Hear.aheadHides (Y := outers J) (provider := provider rules) (key := key) ⟨index_few formed.1 _ rooms, (index_counted formed.2 (roomOf (zero key)) rooms).2⟩ (make_few formed.1 kits) (pastes_few formed.1 kits) hidden) fun q le => ?_), Kits.Steps.Hear.blind (Y := outers J)⟩
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * 2 ^ 50 := Nat.mul_le_mul few (by norm_num)
  rw [if_pos (by unfold Indexed.Proof.most; omega)]
  exact le_of_eq_of_le (by ring) (add_le_add (slotError_le.trans le') le_rfl)
end Beside.Hear
namespace OnTree.Hear
open KL.Keyed.Beside (outers seals index roomOf someSafeguards Safeguards)
open KL.Keyed.Beside.Proof (staff)
open KL.Keyed.Tree
variable {T : Keyed.Tree} (run : Rules T) {Key : Type} (key : Key → (seals T.beside).Place) (keys : Option (KeyPlan (Keyed.Beside.tagged T.beside).Turn))
def fitting : Relation Key T.Model (Safeguards T.beside) (BatchOf Asked) Heard := let R := Beside.Hear.fitting run.kits key
  ⟨fun name rows => R.holds name (run.weights rows), fun _ _ => True, fun name rows => R.shown name (run.weights rows)⟩
variable [Lifetime]
def simulator (standIn : T.ring.circle.Secrets) : (batched run key keys standIn).Hearing Heard := let I := index T.beside (roomOf (zero key))
  Rooted.Hear.ownSimulator (R := T.rooted) (Y := outers T.beside) (run.steps keys) T.under.twinOnce run.providers key I (Rooted.Hear.aheadSimulator (R := T.rooted) (Y := outers T.beside) (run.steps keys) T.under.twinOnce run.providers key I (Keyed.Ring.slotsInner standIn) Lifetime.turns)
variable {run key} {links N : Fin (T.last + 1) → ℕ} {turns : ℕ} (within : ∀ kit, links kit ≤ (T.site kit).budget.links ∧ N kit ≤ (T.site kit).budget.batches) (few : turns ≤ Lifetime.turns)
include within few
section
variable (formed : T.ring.FormedOnce) (room : T.ring.HasRoom) {standIn : T.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn)
include formed room quiet stands
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy Service.AsksAtMost in
theorem hidesTagged (kits : T.last + 1 ≤ 32) : let P := run.providers.behind (outers T.beside).make; let names := Kits.tagged (seals T.beside) key; let U := run.steps keys
    CommitAndProve.Preprocessing.ZeroKnowledge (toldWithTags Tag (fitting run key)).withLinks (Rooted.directLinked U P names) (Kits.budgetOf (fun name => (names name).1) turns links N)
      ((Rooted.Hear.directSimulator U P names (Keyed.Ring.slotsInner standIn) Lifetime.turns).linked _) fun queries => if queries ≤ Keyed.Ring.onceMost then Keyed.Ring.onceError T.ring + price keys else 1 := by
  intro P names U
  let at' i w s kit := staff (run.kits i) (run.weights w) s kit
  have f := Final.Ring.Once.formed' formed; have := Lifetime.most
  have each w s : ZeroKnowledgeBy (I := T.rooted.slotFace) (Keyed.Ring.slotsInner standIn).perAsk (Keyed.Kits.Root.slotService run.several (outers T.beside).make (T.site · |>.budget) T.ring.draw (fun i => (run.rule i).outsetAt) (fun i => (run.rule i).moreAt) w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((at' 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (at' i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m requests) Lifetime.turns Keyed.Ring.onceMost (2 ^ 54)) (Keyed.Ring.slotError T.ring) :=
    undrawn (drawn_hides fun i => OwnSlot.fewerRuns (slotsHideAt formed room quiet stands (run.rule i) w s :) (fun | ⟨_, .none⟩, _, k => k | ⟨_, .some _⟩, _, k => k i) le_rfl le_rfl le_rfl)
  have told w s (name : Key × Tag) batch (a : (fitting run key).holds name.1 w s batch) (_ : True) := Beside.Hear.hears (J := T.beside) (rules := run.kits) f (run.weights w) s name batch a
  have still w s i := Keyed.Beside.Proof.onceStill' (run.rule i) w s
  cases keys with
  | none =>
    exact Rooted.Hear.hidesBy (K := Keyed.Beside.tagged T.beside) (T := T.rooted) (R := toldWithTags Tag (fitting run key)) (admits := fun w s kit m l => ∀ i, (at' i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (at' 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit)) (each := 2 ^ 24) (parts := 2 ^ 54) ⟨few, by omega⟩
      (fun w s => Rooted.Proof.Hides.real_eq (R := bare (toldWithTags Tag (fitting run key))) (D := run.several) (outset := fun i => (run.rule i).outsetAt) (more := fun i => (run.rule i).moreAt) (fun i => startsAt (run.rule i)) (still _ s) few within) told
      fun w s => ((each w s).underRule endRule_rare).mono' le_self_add
  | some keys =>
    have cheap : (outers T.beside).make.asExperimentStep.QueryBound (2 ^ 54) := ManyProofsKit.qb_mono (by norm_num) (Keyed.Beside.make_few (J := T.beside) formed.1 kits).queryBound
    have cost : KeyPlan.price (Keyed.Ring.onceMost + (2 ^ 54 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48)) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
      rw [show Keyed.Ring.onceMost + (2 ^ 54 + 2 ^ 61) + Lifetime.turns * (2 ^ 53 + 2 ^ 48) = 2 ^ 54 + 2 ^ 61 + Lifetime.turns * (7 * 2 ^ 47 + (2 ^ 53 + 2 ^ 48)) by simp only [Keyed.Ring.onceMost]; ring]
      exact Lifetime.price_le (by omega) (by omega)
    exact Rooted.Hear.hidesBy (K := Keyed.Beside.tagged T.beside) (T := T.rooted) (R := toldWithTags Tag (fitting run key)) (admits := fun w s kit m l => ∀ i, (at' i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (at' 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit)) (each := 2 ^ 24) (parts := 2 ^ 54) ⟨few, by omega⟩
      (fun w s => Rooted.Proof.Hides.held_eq (R := bare (toldWithTags Tag (fitting run key))) (D := run.several) (outset := fun i => (run.rule i).outsetAt) (more := fun i => (run.rule i).moreAt) (fun i => begunAt (run.rule i)) (still _ s) few within) told
      fun w s => (Keyed.Kits.Root.derivedHides (D := run.several) keys cheap (fun i made => asksAt (run.rule i) made formed room w s) (each w s)).mono' (le_of_le_of_eq (add_le_add (add_le_add le_rfl cost) le_rfl) (add_right_comm ..))
end
set_option maxHeartbeats 800000 in
theorem hides {standIn : T.ring.circle.Secrets} (all : Sets.AllFormedOnce T.beside.sets) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (room : T.ring.HasRoom) (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) {ζ} (le' : T.ring.error + Lifetime.square / 2 ^ 182 ≤ ζ) :
    (batched run key keys standIn).Hides (simulator run key keys standIn) (fitting run key) (fun name => (key name).1) N links turns fun queries => if queries ≤ 2 ^ 64 then ζ + price keys else 1 := by
  let J := T.beside; have formed := ringFormed all
  have f : J.Formed := Final.Ring.Once.formed' formed; have once : J.FormedOnce := formed.1; have kits := Keyed.Beside.fewKits rooms
  refine ⟨Rooted.Hear.ownHides (R := T.rooted) (Y := outers J) (Fitting.upTo (Rooted.Hear.aheadHides (R := T.rooted) (Y := outers J) (compare := T.under.twinOnce) (P := run.providers) (key := key)
    (Keyed.Beside.index_counted f (roomOf (zero key)) rooms) (Keyed.Beside.make_few once kits) (fun kit made own => let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
      Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) made c.1.passes c.2.1 ((once kit).2 0).1.2.1 own) (hidesTagged keys within few formed room quiet stands kits)) fun q le => ?_), Rooted.Hear.blind _ _ _ _ _⟩
  have := Lifetime.least; have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ Lifetime.turns * (3 * 2 ^ 48) := Nat.mul_le_mul few (by norm_num)
  have : ((Keyed.Beside.tagged T.beside).last + 1) * 2 ^ 48 ≤ 32 * 2 ^ 48 := Nat.mul_le_mul_right _ kits
  rw [if_pos (by unfold Keyed.Ring.onceMost; omega)]
  exact le_of_eq_of_le (by ring) (add_le_add (Keyed.Ring.onceError_le.trans le') le_rfl)
end OnTree.Hear
open Keyed.InOrder.OwnCounts (Order)
variable [Lifetime] {copies : ℕ} {order : Order}
omit [Lifetime] in
theorem unmarkedFit {X} {Right : X → Prop} {P : List X → Prop} (k : ∀ batch : BatchOf X, (∀ m ∈ batch.marked, Right m.1) → P batch.requests) (l) : P l := by
  have a : BatchOf.requests (l.map (·, false)) = l := by simp [BatchOf.requests, Function.comp_def]
  refine a ▸ k _ fun m y => ?_
  obtain ⟨_, u, -⟩ := List.mem_map.1 y; obtain ⟨v, z⟩ := List.mem_filter.1 u
  obtain ⟨_, -, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx v); simp [← e] at z
namespace Joined
open Keyed.OwnCounts (PublicParameters)
variable {pp : PublicParameters}
/-- Any batch with room. The bit, and what is heard under the key that ran. -/
def anyBatch (passes : pp.Passes copies) (order : Order) (kept : pp.Place → pp.Model → pp.Safeguards → List Asked → Bool) : Relation pp.Place pp.Model pp.Safeguards (BatchOf Asked) (Bool × Heard) :=
  ⟨fun _ _ _ _ => True, fun place b => hasRoom pp place b.requests, fun place w s b => let bit := kept place w s b.requests; let ran := ranAt (tried order) place bit
    (bit, (Rooms.anyBatch (passes.each ran.1)).shown ran.2 (w.1 _) (s.1 _) b)⟩
theorem tried_hides (passes : InOrder.OwnCounts.Passes copies order pp) {count} (rules : Fin (count + 1) → Keyed.Beside.Rule passes.once.beside) (X : BatchedByKey 256 pp.Place pp.Model pp.Safeguards Asked Unit pp.Kit) {kept}
    (attempt : X.batching.Try ((relation pp).inBatches (hasRoom pp) kept)) (steady : ∀ f, ∃ names, X.argument.index.run f = .pure (some names))
    (fits : ∀ place w s (batch : BatchOf Asked), (∀ m ∈ batch.marked, (relation pp).holds place w s m.1) → hasRoom pp place batch.requests → kept place w s batch.requests → FirstFits passes.once rules (tried order place) w s batch.requests) {S ζ}
    (k : X.Hides S (Beside.Hear.fitting (J := passes.once.beside) rules id) (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns ζ) :
    (X.inOrder attempt (tried order)).Hides (BatchedByKey.inOrderHearing attempt _ S) (anyBatch passes.once order kept) (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns ζ := by
  choose asked back using fun kit => (passes.ordered kit).back
  have e (ran : pp.Place) w s b : (Beside.Hear.fitting (J := passes.once.beside) rules id).shown ran w s b = (Rooms.anyBatch (passes.once.each ran.1)).shown ran.2 (w.1 _) (s.1 _) b := rfl
  have same : Relation.beside ⟨fun _ _ _ _ => True, fun place b => hasRoom pp place b.requests, fun place w s b => kept place w s b.requests⟩ (tried order) (Beside.Hear.fitting (J := passes.once.beside) rules id) = anyBatch passes.once order kept :=
    congrArg (Relation.mk _ _) (funext₂ fun _ _ => funext₂ fun _ _ => congrArg (_, ·) (e ..))
  rw [← same]
  refine BatchedByKey.inOrder_hides attempt steady (fun _ => rfl) k (fun place => (⟨place.1, (asked _ place.2).1⟩, (asked _ place.2).2)) (fun _ => rfl) fun place w s batch takes => ?_
  have first := unmarkedFit (P := fun l => hasRoom pp place l → kept place w s l → FirstFits passes.once rules (tried order place) w s l) (fits place w s) _ takes; have back := back _ place.2 takes.1
  revert first; cases kept place w s batch.requests <;> intro first
  · exact ⟨⟨Beside.fits_ofRoom rules w s takes, trivial⟩, congrArg (fun a : _ × Bool => ((⟨place.1, a.1⟩ : pp.Place), a.2)) back.1⟩
  · exact ⟨⟨fun i => (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr ((first rfl).2 i), trivial⟩, congrArg (fun a : _ × Bool => ((⟨place.1, a.1⟩ : pp.Place), a.2)) (back.2 (first rfl).1)⟩
variable {kept : Bit}
def hearing (provider : Provider copies order kept) (passes : pp.Passes copies) : (keyed provider passes).Hearing (Bool × Heard) :=
  BatchedByKey.inOrderHearing (provider.attempt pp passes) _ (Beside.Hear.fresh (J := passes.beside) _ id passes.standIn)
theorem hidesAny (provider : Provider copies order kept) (passes : InOrder.OwnCounts.Passes copies order pp) : (keyed provider passes.once).Hides (hearing provider passes.once) (anyBatch passes.once order (kept pp)) (·.1)
    (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 :=
  have once := passes.once; let rules := provider.rules pp once
  tried_hides passes rules (own once rules) (provider.attempt pp once) (fun f => ⟨_, Kits.Proof.own_run (Y := Keyed.Beside.outers once.beside) f⟩) (provider.fits pp once)
    (Beside.Hear.hides (J := once.beside) once.standIn once.rooms once.room once.formed (fun _ => ⟨le_rfl, le_rfl⟩) once.turns.2 (below once))
def WithKeys.hearing (provider : WithKeys.Provider copies order kept) (passes : pp.Passes copies) : (WithKeys.keyed provider passes).Hearing (Bool × Heard) :=
  BatchedByKey.inOrderHearing (provider.attempt pp passes) _ (Beside.Hear.keyed (J := passes.beside) _ id _ passes.standIn)
theorem WithKeys.hidesAny (provider : WithKeys.Provider copies order kept) (passes : InOrder.OwnCounts.Passes copies order pp) : (WithKeys.keyed provider passes.once).Hides (WithKeys.hearing provider passes.once) (anyBatch passes.once order (kept pp)) (·.1)
    (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 + Lifetime.square / 2 ^ 195 else 1 :=
  have once := passes.once; let rules := provider.rules pp once; let keys := provider.keys pp once
  tried_hides passes rules (WithKeys.own once rules keys) (provider.attempt pp once) (Kits.Steps.steady (Y := Keyed.Beside.outers once.beside)) (provider.fits pp once)
    (Beside.Hear.hidesFromKeys (J := once.beside) once.standIn once.rooms once.room once.formed (fun _ => ⟨le_rfl, le_rfl⟩) once.turns.2 (below once) keys)
end Joined
namespace UnderRoot
open Keyed.OwnRoot (PublicParameters)
open KL.Keyed.InBatches.Joined (hasRoom tried)
variable {pp : PublicParameters} {kept : Bit} (provider : Provider copies order kept)
/-- As Joined.anyBatch, at the provider's weights for the rows. -/
def anyBatch (passes : pp.Passes copies) : Relation pp.kits.Place pp.Model pp.kits.Safeguards (BatchOf Asked) (Bool × Heard) :=
  ⟨fun _ _ _ _ => True, fun place b => hasRoom pp.kits place b.requests, fun place rows s b => let bit := kept pp place rows s b.requests; let ran := ranAt (tried order) place bit
    (bit, (Rooms.anyBatch (passes.each ran.1)).shown ran.2 (((provider.runs pp passes).weights rows).1 _) (s.1 _) b)⟩
def hearing (passes : pp.Passes copies) : (keyed provider passes).Hearing (Bool × Heard) := BatchedByKey.inOrderHearing (provider.attempt pp passes) _ (OnTree.Hear.simulator _ id _ passes.standIn)
attribute [local irreducible] CommitAndProve.Preprocessing.ZeroKnowledge in
theorem hidesAny (passes : Keyed.Joined.UnderRoot.Passes copies order pp) : (keyed provider passes.once).Hides (hearing provider passes.once) (anyBatch provider passes.once) (·.1) (fun kit => (pp.kits.kit kit).par.requests) (fun kit => (pp.kits.kit kit).par.links) pp.par.turns
    fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + OnTree.price (provider.keys pp passes.once) else 1 := by
  have P := passes.once; let run := provider.runs pp P; let keys := provider.keys pp P; obtain ⟨quiet, stands⟩ := P.stands.choose_spec
  have fewer : P.tree.ring.copies ≤ copies := P.few.2
  have le : P.tree.ring.error + Lifetime.square / 2 ^ 182 ≤ (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 := by unfold Final.Ring.error; gcongr
  have within kit : (pp.kits.kit kit).par.links ≤ (P.tree.site kit).budget.links ∧ (pp.kits.kit kit).par.requests ≤ (P.tree.site kit).budget.batches := ⟨le_rfl, le_rfl⟩
  have k := OnTree.Hear.hides (run := run) (key := id) keys within P.turns.2 P.formed P.rooms P.hasRoom quiet stands le
  choose asked back using fun kit => (passes.ordered kit).back
  have e (ran : pp.kits.Place) w s b : (OnTree.Hear.fitting run id).shown ran w s b = (Rooms.anyBatch (P.each ran.1)).shown ran.2 ((run.weights w).1 _) (s.1 _) b := rfl
  have same : Relation.beside ⟨fun _ _ _ _ => True, fun place b => hasRoom pp.kits place b.requests, fun place w s b => kept pp place w s b.requests⟩ (tried order) (OnTree.Hear.fitting run id) = anyBatch provider P :=
    congrArg (Relation.mk _ _) (funext₂ fun _ _ => funext₂ fun _ _ => congrArg (_, ·) (e ..))
  rw [← same]
  refine BatchedByKey.inOrder_hides (X := own P run keys) (provider.attempt pp P) (hasKeys P run keys) (fun _ => rfl) k (fun place => (⟨place.1, (asked _ place.2).1⟩, (asked _ place.2).2)) (fun _ => rfl) fun place w s batch takes => ?_
  have first := unmarkedFit (P := fun l => hasRoom pp.kits place l → kept pp place w s l → FirstFits P run (tried order place) w s l) (provider.fits pp P place w s) _ takes; have back := back _ place.2 takes.1
  revert first; cases kept pp place w s batch.requests <;> intro first
  · exact ⟨⟨Beside.fits_ofRoom run.kits _ s takes, trivial⟩, congrArg (fun a : _ × Bool => ((⟨place.1, a.1⟩ : pp.kits.Place), a.2)) back.1⟩
  · exact ⟨⟨fun i => (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr ((first rfl).2 i), trivial⟩, congrArg (fun a : _ × Bool => ((⟨place.1, a.1⟩ : pp.kits.Place), a.2)) (back.2 (first rfl).1)⟩
end UnderRoot
end KL.Keyed.InBatches
