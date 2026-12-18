-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsKeys.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 for the provider that hands out bits, on one copy under several safeguards and under any number of keys. -/
import KL.FinalBitsHeld
import KL.BitsKeys
import KL.FinalKeysOnceLateLinked
import KL.FinalKeysOnceLate
import KL.FinalAnyKeysOnceServe
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference Bits.Proof Keyed.Proof Once.Proof
namespace Sets.Keeper
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (keeper : Keeper sets) (budget : LinkBudget) (safeguards : Safeguards sets) (weights : Weights sets)
def bitsLeak := VerifiableInference.bitsLeak (fun told => servedSlots (some told.2.2)) bitsAt (keeper.leak safeguards weights)
def bitsLeakLinked := VerifiableInference.bitsLeak (servedSlots ·.2.2) bitsInTurn (keeper.leakLinked safeguards weights)
section
variable (hash : Hash) (commitment : Commitment) (posts : Posts (last := last)) (batch : Places sets × (keyedAsRun sets).BatchFile)
/-- By the verifier of the kit that ran, on the first files of the weights and of its safeguard. -/
abbrev Takes := (keeper.provider batch.1.1).TakenBy (safeguards _) (weights.1 _) (sets _).outer hash commitment [firstOf posts batch.1.1] (batch.1.2, batch.2)
abbrev TakesSlot := Rooms.SlotTakenBy (sets batch.1.1).outer hash commitment [firstOf posts batch.1.1] (batch.1.2, batch.2)
def Accepted (view : ServiceView ((keyedInterface sets).withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted fileOf (fun _ file => some file) (keeper.Takes safeguards weights hash view.commitment view.published) (TakesSlot hash view.commitment view.published) view
def AcceptedLate (view : ServiceView ((keyedLateInterface sets).withBits SlotOpening)) : Prop := ∃ posts, keeper.Accepted safeguards weights hash { view with published := (view.published, posts) }
def AcceptedLinked (view : ServiceView ((keyedLinked sets).withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted fileInTurn (fun _ file => batchIn file.1 file.2) (keeper.Takes safeguards weights hash view.commitment view.published) (TakesSlot hash view.commitment view.published) view
/-- The batch shows the first files of its safeguard. -/
def AcceptedLateLinked (view : ServiceView ((KL.naming keeper.keyedJoined).withBits SlotOpening)) : Prop :=
  VerifiableInference.Accepted (Z := Places sets × Star.Posted × (keyedAsRun sets).BatchFile) fileInTurn (fun _ file => batchIn file.1 file.2)
    (fun z => keeper.Takes safeguards weights hash view.commitment (view.published, fun _ => z.2.1) (z.1, z.2.2)) (fun z => TakesSlot hash view.commitment (view.published, fun _ => z.2.1) (z.1, z.2.2)) view
end
variable (formed : AllFormedOnce sets)
theorem fewSlots (tags m) : (((keeper.bandAt tags).shade fun _ _ _ => True).protocol m).slots ≤ 2 ^ 24 := (keeper.staff m.1).fewSlots m.2.1
omit keeper in
include formed in
theorem adds (made kit) : Blind (adder sets made kit) ∧ Spare (adder sets made kit) := ⟨blindStamped (blindRoomsUnder (formed.2.1 kit).1 _) _, spareStamped _ _ _ _⟩
include formed in
theorem leavesAll (made) : (Blind (stamping sets made) ∧ Spare (stamping sets made)) ∧ (Blind (stampingLate sets made) ∧ Spare (stampingLate sets made)) ∧ Blind (keeper.stampingJoined made) ∧ Spare (keeper.stampingJoined made) :=
  ⟨⟨fun _ m => (adds formed made m.1).1 _ m.2, fun _ m => (adds formed made m.1).2 _ m.2⟩,
    ⟨fun _ m f => blind_bind (fun _ => (adds formed made m.1).1 _ m.2 f) (pastesOnce (formed.2.1 _) ..), fun _ m f => always_after (fun _ => (adds formed made m.1).2 _ m.2 f) _⟩,
    fun _ m f => blind_bind (fun _ => blind_then ((adds formed made m.1).1 _ m.2 f.2)) (pastesOnce (formed.2.1 _) ..), fun _ m f => always_after (fun _ => always_step (fun _ k => by exact k) ((adds formed made m.1).2 _ m.2 f.2)) _⟩
/-- How the simulators open slots. They know neither the weights nor any safeguard. -/
def opensAlone : SealedAlone keeper.onceSimulator (·.2.2) := ((Sealed.recast (Sealed.ahead (I := taggedFace sets) fun _ => Sealed.kept (I := taggedFace sets) (Bits.keys (keeper.fewSlots _))) (R := stamped sets)
  (leaves (blindBehind fun made => (keeper.leavesAll formed made).1.1) (fun k => by exact (keeper.leavesAll formed k.1).1.2 k.2) fun _ _ => rfl)).graded _).routed
def opensLate : SealedAlone keeper.onceLateSimulator (·.2.2) := ((Sealed.recast (Sealed.ahead (I := taggedLate sets) fun _ => Sealed.kept (I := taggedLate sets) (keysLate (keeper.fewSlots _))) (R := stampedLate sets)
  (leaves (blindBehind fun made => (keeper.leavesAll formed made).2.1.1) (fun k => by exact (keeper.leavesAll formed k.1).2.1.2 k.2) fun _ _ => rfl)).graded _).routed
def opensLinked : SealedInTurns (keeper.onceSimulatorLinked budget) (·.2.2) := ((Sealed.recast (Sealed.ahead (I := taggedTurns sets) fun _ => Sealed.kept (I := taggedTurns sets) (keysLinked (keeper.fewSlots _) _ budget)) (R := stampedLinked sets)
  (leaves (blindBehind fun made => (keeper.leavesAll formed made).1.1.withLinks _) (fun k => by exact (keeper.leavesAll formed k.1).1.2.withLinks _ k.2) fun | some (.inl _), _ | some (.inr _), _ | none, _ => rfl)).graded _).routed
def opensLateLinkedAt (tags) : Sealed (keeper.simulatorLateLinkedAt budget tags) () openingAt seatInTurn InOrder servedSlots bitsInTurn (2 ^ 24) :=
  Sealed.kept (I := keeper.joining.lateLinked) (keysLateLinked (keeper.fewSlots tags) ((keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).shade) budget :)
def opensLateLinked : SealedInTurns (keeper.onceLateLinkedSimulator budget) (·.2.2) :=
  ((Sealed.recast (Sealed.ahead (I := keeper.joining.lateLinked) fun _ => keeper.opensLateLinkedAt budget _) (R := keeper.stampedJoined)
  (leaves (blindBehind fun made => (keeper.leavesAll formed made).2.2.1.withLinks _) (fun k => by exact (keeper.leavesAll formed k.1).2.2.2.withLinks _ k.2) fun | some (.inl _), _ | some (.inr _), _ | none, _ => rfl)).graded _).routed
section
variable {keeper budget safeguards weights}
theorem openable {hash c posts} {view : ServiceView (keyedAsRun sets)} (k : ∀ index kit places file packages, view.batches[index]? = some (⟨kit, places⟩, file, packages) →
    keeper.Proves safeguards weights hash kit c (firstOf posts kit) (places, file, packages) fun part => (index, (), part) ∈ view.parts) : Openable fileOf (fun m f => some (m, f)) (keeper.Takes safeguards weights hash c posts) (TakesSlot hash c posts) view := by
  rintro turn ⟨kit, places⟩ file l e _ ⟨⟩ all p
  obtain ⟨evidence, reports, parts, each, members⟩ := k turn kit places file l e
  cases parts _ p
  refine ⟨?_, fun slot lt => let ⟨_, bits, u⟩ := each slot lt; let ⟨o, v, w⟩ := u.committed; ⟨_, rfl, o, v, bits, w⟩⟩
  rintro member ⟨slot, _ | client⟩ a _ ⟨⟩
  have g := members member slot _ a
  split at g; swap; · cases g
  obtain ⟨_, ⟨⟩, s, u, -, check, -, ⟨_, bits⟩, -, right, ⟨⟩, own, opens, _, named, is⟩ := g
  cases oneIn u right is
  obtain ⟨o, v, w⟩ := Outer.takes check own opens fun m => ((sets kit).setup m.1).allows
  exact ⟨(o, reports[slot]?), congrArg (Option.map _) v, _, rfl, s, u, bits, named, right, w⟩
theorem taken (hash below view) (k : keeper.OnceServed safeguards weights hash below) (shows : Bits.Shows () openingAt seatOf below view) : keeper.Accepted safeguards weights hash view := by
  obtain ⟨a, b⟩ := Prod.mk.inj shows.1
  rw [Accepted, a, b]; exact (Openable.asRun (openable fun i kit p f l e => (k.2.2 i kit p f l e).2)).accepted Openable.seatsAlone shows
theorem takenLate (hash below view) (k : keeper.OnceServedLate safeguards weights hash below) (shows : Bits.Shows () openingAt seatOf below view) : keeper.AcceptedLate safeguards weights hash view :=
  k.imp fun posts k => taken hash _ _ k ⟨congrArg (fun z => (z.1, z.2, posts)) shows.1, shows.2⟩
theorem openableLinked {hash below} (k : keeper.OnceServedLinked budget safeguards weights hash below) :
    Openable fileInTurn batchIn (keeper.Takes safeguards weights hash below.commitment below.published) (TakesSlot hash below.commitment below.published) (asRun below) := Openable.withLinks k.2.2.1 (openable k.2.2.2.2)
theorem takenLinked (hash below view) (k : keeper.OnceServedLinked budget safeguards weights hash below) (shows : Bits.Shows () openingAt seatInTurn below view) : keeper.AcceptedLinked safeguards weights hash view := by
  obtain ⟨a, b⟩ := Prod.mk.inj shows.1
  rw [AcceptedLinked, a, b]; exact (Openable.asRun (openableLinked k)).accepted Openable.seatsInTurn shows
theorem takenLateLinked (hash below view) (k : keeper.OnceServedLateLinked budget safeguards weights hash below) (shows : Bits.Shows () openingAt seatInTurn below view) : keeper.AcceptedLateLinked safeguards weights hash view := by
  obtain ⟨a, b⟩ := Prod.mk.inj shows.1; obtain ⟨whole, ⟨e, along⟩, -, k⟩ := k
  rw [AcceptedLateLinked, a, b]; refine Openable.accepted Openable.seatsInTurn (Openable.asRun (pick := batchIn) ?_) shows
  rintro turn (_ | m) (_ | f | f) l u _ ⟨⟩ all p
  obtain ⟨lt, u⟩ := List.getElem?_eq_some_iff.1 u; have lt' := along.length_eq ▸ lt
  have v := (List.forall₂_iff_get.1 along).2 turn lt lt'; erw [List.get_eq_getElem, u] at v
  obtain ⟨c, d, e⟩ : below.commitment = whole.commitment ∧ below.published = whole.published.1 ∧ below.parts = whole.parts := (Prod.mk.inj e).imp_right Prod.mk.inj
  have := openableLinked k turn (some m) (some (.inl f.2)) l (List.getElem?_eq_some_iff.2 ⟨lt', Prod.ext v.1.symm (Prod.ext (v.2.2.1 f rfl).1 v.2.1.symm)⟩) _ rfl all (e ▸ p :)
  rw [c, d]; dsimp only; rw [(v.2.2.1 f rfl).2 m v.1.symm]; exact this
end
theorem fine (b) : ∀ told ∈ (keeper.leak safeguards weights b).support, told.1.2.2.2.Pairwise (· ≤ ·) := fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ numbers b
theorem fineLinked : ∀ b, ∀ told ∈ (keeper.leakLinked safeguards weights b).support, InOrder told.1.2.2
  | ⟨none, _⟩, _, m => (PMF.mem_support_pure_iff ..).1 m ▸ nofun
  | ⟨some _, _⟩, _, m => let ⟨y, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ by rintro _ ⟨⟩; exact keeper.fine safeguards weights _ y m
/-- **4 and 5 on one copy**, with all safeguards at the start or each at its first batch. -/
theorem servesWithBits {batches} (room : keeper.Serves batches) : let error : ℝ≥0∞ := 1 / 2 ^ 131 + 1 / 2 ^ 142 + batches / 2 ^ 166
    ServesWithBits () openingAt seatOf (keeper.onceService safeguards weights) (keeper.limits batches) (keeper.OnceServed safeguards weights) (keeper.Accepted safeguards weights) (keeper.opensAlone formed).simulator (keeper.bitsLeak safeguards weights) error ∧
    ServesWithBits () openingAt seatOf (keeper.onceLateService safeguards weights) (keeper.limits batches) (keeper.OnceServedLate safeguards weights) (keeper.AcceptedLate safeguards weights) (keeper.opensLate formed).simulator (keeper.bitsLeak safeguards weights) error :=
  have few : batches ≤ 2 ^ 30 ∧ 2 ^ 64 ≤ 2 ^ 64 ∧ 2 ^ 30 ≤ 2 ^ 64 := ⟨room.2.1.trans (by norm_num), le_rfl, by norm_num⟩
  ⟨serves _ (keeper.fine safeguards weights) taken ⟨keeper.onceCompleteness safeguards weights formed _, keeper.onceZeroKnowledge safeguards weights formed room⟩ few,
    serves _ (keeper.fine safeguards weights) takenLate ⟨keeper.onceCompletenessLate safeguards weights formed _, keeper.onceZeroKnowledgeLate safeguards weights formed room⟩ few⟩
/-- **With links** of all copies in one turn. -/
theorem servesWithBitsAndLinks (renews : keeper.Renews budget) {turns} (few : turns ≤ 2 ^ 32) : let error := linkedError turns budget.links + 1 / 2 ^ 142 + turns / 2 ^ 166
    ServesWithBits () openingAt seatInTurn (keeper.onceServiceLinked budget safeguards weights) (keeper.limitsLinked turns) (keeper.OnceServedLinked budget safeguards weights) (keeper.AcceptedLinked safeguards weights)
      (keeper.opensLinked budget formed).simulator (keeper.bitsLeakLinked safeguards weights) error ∧
    ServesWithBits () openingAt seatInTurn (keeper.onceLateLinked budget safeguards weights) (keeper.limitsLinked turns) (keeper.OnceServedLateLinked budget safeguards weights) (keeper.AcceptedLateLinked safeguards weights)
      (keeper.opensLateLinked budget formed).simulator (keeper.bitsLeakLinked safeguards weights) error :=
  have le : turns ≤ 2 ^ 39 ∧ 2 ^ 64 ≤ 2 ^ 64 ∧ 2 ^ 39 ≤ 2 ^ 64 := ⟨few.trans (by norm_num), le_rfl, by norm_num⟩
  ⟨servesLong _ (keeper.fineLinked safeguards weights) takenLinked ⟨keeper.onceCompletenessWithLinks budget safeguards weights formed _, keeper.onceZeroKnowledgeWithLinks budget safeguards weights formed renews few⟩ le,
    servesLong _ (keeper.fineLinked safeguards weights) takenLateLinked ⟨keeper.onceCompletenessLateWithLinks budget safeguards weights formed _, keeper.onceZeroKnowledgeLateWithLinks budget safeguards weights formed renews few⟩ le⟩
end Sets.Keeper

/-! ## Any number of keys -/
namespace Keys
variable {Name : Type} {keys : Keys Name} (staff : keys.Staff) (formed : keys.FormedOnce) (budget : LinkBudget) (safeguard : keys.Safeguard) (weights : keys.Weights)
/-- At the indexer's tags, by the verifier of the key that was asked for. -/
def Staff.Accepted (hash : Hash) (view : ServiceView (keys.askedTurns.withBits SlotOpening)) : Prop := (∀ y ∈ view.batches, ∀ m ∈ y.1, m.2.2 = ((keys.sealing.make (keys.named m).1).evaluate (endRule.on hash)).tag) →
  VerifiableInference.Accepted fileInTurn (fun asked file => batchIn (asked.map fun m => (keys.named m).1) file) (keys.outer.Takes (fun places => (keys.setup places.1).allows) (fun places => staff.score weights places.1)
    (fun places => (keys.setup places.1).IsVerdict (weights.at places.1) (safeguard.at places.1)) hash view.commitment view.published) (keys.outer.TakesSlot (fun places => (keys.files places.1).schedules.slots) hash view.commitment view.published) view
omit staff in
include formed in
theorem Once.leavesAt (made) : let R := (keys.heldAt made).latelyStamped keys.named ℕ (keys.outer.stamp made); Blind R ∧ Spare R :=
  ⟨fun _ m _ => blind_then (blind_bind (fun _ => blind_then (blind_then (by
      rw [Sealing.paste, Once.Serve.rewrite_at]; exact SealsApart.paste_asks (Spun.formedNamed _ (formed.1 m.1).1) ((Keys.Proof.vouched m.1).renamed ..) ..))) (SealsApart.off_indexer (formed.1 m.1).1 ..).asksOnly),
    fun k m f => always_step (P := fun y => ∀ p, y.2 p = p) (a := ((keys.heldAt made).lately keys.named ℕ).file k.1 m f) (fun _ k => k) (always_after (fun _ => always_after (fun _ => by exact fun _ => rfl) _) _)⟩
def Staff.opens : SealedInTurns (staff.onceSimulator budget) (·.2) :=
  (Sealed.recast (Sealed.after (I := turnsAt staff.tagged.Mode) fun made table => Bits.linked (Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (keys.namesAt made)) _ table budget fun m => (((Keys.Proof.steady staff).1.1.1 [] staff.blank).small.2 m.1).1.1.2) (R := keys.pastingOnce)
    (leaves (blindBehind fun made => (Once.leavesAt formed made).1.withLinks _) (fun k => by exact (Once.leavesAt formed k.1).2.withLinks _ k.2) fun | some (.inl _), _ | some (.inr _), _ | none, _ => rfl)).graded _
/-- **4 and 5 under any number of keys**, as routinesServe. -/
theorem Once.routinesServeWithBits [Lifetime] (other : keys.Staff) (same : other.plans = staff.plans) (renews : staff.Renews budget) (routine : Routine staff safeguard weights) :
    ServesWithBits () openingAt seatInTurn (routine.onceService budget) staff.askedLimits (staff.OnceServed budget safeguard weights) (staff.Accepted safeguard weights) (other.opens formed budget).simulator
      (bitsLeak (servedSlots ·.2) bitsInTurn (staff.askedLeak safeguard weights)) (Lifetime.error (2 ^ 52) + Lifetime.turns / 2 ^ 166) := by
  refine serves (other.opens formed budget) ?_ (fun hash below view k shows tags => ?_) (Once.routinesServe formed staff other same budget renews routine) turns
  · rintro ⟨_ | _, _⟩ _ m <;> obtain ⟨_, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 m <;> cases (PMF.mem_support_pure_iff ..).1 u <;> rintro _ ⟨⟩; exact numbers _
  obtain ⟨a, b⟩ := Prod.mk.inj shows.1
  obtain ⟨_, m, -, within, -, k⟩ := k fun y m => by
    obtain ⟨z, u, e⟩ := List.mem_map.1 (Bits.Shows.flags (I := keys.askedTurns) shows (fun m _ => m) ▸ List.mem_map_of_mem m :); exact e ▸ tags z u
  rw [a, b]; exact Openable.accepted Openable.seatsInTurn (fun t y f l e => Openable.withLinks within (k.openable m _ fun _ _ _ u _ _ => (Final.Proof.oneVerdict _ _ _ (by have := List.find?_some u; exact (of_decide_eq_true this).1)).unique) t _ f l (List.getElem?_map.trans (congrArg _ e))) shows
end Keys
end KL.Final
