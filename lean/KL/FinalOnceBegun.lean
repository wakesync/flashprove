-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceBegun.lean: statements 4 and 5 under keys for batches and one-time files, for kits that are begun at any turn. After KL/FinalKeyedBegun. -/
import KL.FinalKeyedBegun
import KL.FinalOnceKits
import KL.OnceBegun
import KL.FinalKeyedWholeUnder
noncomputable section
namespace KL.Troupe
open FlashProve FlashProve.Compiler VerifiableInference
variable {p : ℕ} [Big p] {m : ℕ} {I : Fin (m + 1) → Type} {N : Type} (C : ∀ i, Troupe p (I i)) (x : ∀ i, (C i).Secrets) (L : Fin (m + 1) → PairLinks) (first : ∀ i, (C i).Mode) (budget : Fin (m + 1) → LinkBudget)
  (write : ∀ i, N → (C i).S.Both (C i).H × Salts → (C i).S.Both (C i).H × Salts)
def startsOn (s : ∀ i, Sides C i) (i) : Σ u : Service ((Ride.Linked Unit ℕ).moded (Option (C i).Mode)), N → RandomizedOracleAlgorithm (Commitment × List ProofFiles × u.State) :=
  ⟨(manned C budget s i).service (x i), fun ν => Kits.outset (manned C budget s i) (x i) (write i ν)⟩
theorem startsOn_acts (W t blank) : startsOn C x budget write (sides C L first W t blank) = startsOn C x budget write (sidesBy C x L first fun i => ((C i).taking (W i) (t i) (C i).verdict).acts (x i) (L i) (first i) (2 ^ 26)) :=
  have pinned s : startsOn C x budget write s = startsOn C x budget write fun i => let A := Whole.pinned (manned C budget s) x i; (A.honest, A.later.provers, A.later.strategy) := rfl
  (pinned _).trans (congrArg _ (funext fun _ => rfl))
theorem startsOn_eq {W W' : ∀ _, _} {t t' : ∀ _, _} (blank blank') (e : ∀ i, ((C i).taking (W i) (t i) (C i).verdict).acts (x i) (L i) (first i) (2 ^ 26) = ((C i).taking (W' i) (t' i) (C i).verdict).acts (x i) (L i) (first i) (2 ^ 26)) :
    startsOn C x budget write (sides C L first W t blank) = startsOn C x budget write (sides C L first W' t' blank') :=
  (startsOn_acts ..).trans ((congrArg (fun z => startsOn C x budget write (sidesBy C x L first z)) (funext e)).trans (startsOn_acts ..).symm)
end KL.Troupe
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {J : Beside}
section
variable (x : J.Secrets)
abbrev everywhere (made : KL.Stamps) : J.Seal := stamped J.own fun _ => made
variable (J) in
abbrev stampingOwn (kit) (made : KL.Stamps) : Recast ((Ride.Linked Unit ℕ).moded (Option (J.Tagged kit))) (Option (J.member kit).Places) (List ProofFiles) (keyedTurns Unit).BatchFile :=
  (stampingAt (everywhere made) (J.ownStamps fun _ => made) kit).withLinks _
variable (s : ∀ kit, KL.Stamps → Service ((Ride.Linked Unit ℕ).moded (Option (J.Tagged kit)))) {N : Type} (draw : RandomizedOracleAlgorithm N) (a : ∀ kit made, N → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (s kit made).State))
abbrev behindOwn := Recast.eachBehind (I := Ride.Linked Unit ℕ) J.stampingOwn (fun kit => Option.map fun z => ((J.sets kit).named z).1) keyedPart fun _ _ => rfl
/-- A kit makes the indexes of its one-time programs, commits, proves its first copies and makes its batches' indexes only at its first turn. -/
def onceBegun : Service J.keyedInterfaceBegun := let make kit := (J.sets kit).outer.make
  .begun (route x) draw (fun kit => ((Recast.eachAfter make s kit).recast (behindOwn kit)).onRequests fun m => (scores x).tag ⟨kit, m⟩) fun kit ν => Recast.outset (I := (Ride.Linked Unit ℕ).also KL.Stamps) behindOwn (Recast.firstThen make s a kit ν)
end
def onceUnruledBegun (tables : J.Tables) (x : J.Secrets) : Service J.keyedInterfaceBegun :=
  onceBegun x (fun kit made => (taggedProversUnder tables (everywhere made) kit).service (x kit)) J.masters fun kit made ν => Kits.outset (taggedProversUnder tables (everywhere made) kit) (x kit) (writtenUnder tables (everywhere made) kit ν)
def Routines.onceUnruledBegun {x : J.Secrets} (routines : Routines x) : Service J.keyedInterfaceBegun := let node made kit := (routines.taggedPartsUnder (everywhere made) kit).node (J.site kit).budget
  onceBegun x (fun kit made => (node made kit).service (x kit)) J.masters fun kit made ν => Kits.outset (node made kit) (x kit) (routines.writtenUnder (everywhere made) kit ν)
/-- **The service.** -/
def Routines.onceServiceBegun {x : J.Secrets} (routines : Routines x) : Service J.keyedInterfaceBegun := routines.onceUnruledBegun.underRule endRule
def onceSimulatorBegun (tables : J.Tables) (standIn : J.Secrets) := (ServiceSimulator.begun (I := keyedFace) (onceSimulator standIn tables)).extend (Star.same _).remembering
namespace Proof
variable {x : J.Secrets} (tables : J.Tables)
abbrev startsAt (x : J.Secrets) (b : J.Seal) (W t blank) := let C kit := (J.site kit).provider.toStaff.tagged.named (namesTagged b kit)
  Troupe.startsOn C x (J.site · |>.budget) (fun kit drawn => (C kit).written J.size (drawn ∘ J.master kit)) (sidesUnder b W t blank)
abbrev begunFrom (x : J.Secrets) {N : Type} (draw : RandomizedOracleAlgorithm N) (u : KL.Stamps → ∀ kit, Σ u : Service ((Ride.Linked Unit ℕ).moded (Option (J.Tagged kit))), N → RandomizedOracleAlgorithm (Commitment × List ProofFiles × u.State)) :=
  onceBegun x (fun kit made => (u made kit).1) draw fun kit made => (u made kit).2
set_option maxHeartbeats 1600000 in
theorem onceBegunBy (routines : Routines x) : routines.onceUnruledBegun = begunFrom x J.masters fun made => startsAt x (everywhere made) (fun i => (routines i).tables.named _) (fun i => (routines i).tagged.best.tables) x := by computes
set_option maxHeartbeats 1600000 in
theorem onceBegunOf : onceUnruledBegun tables x = begunFrom x J.masters fun made => startsAt x (everywhere made) (fun i => (staff tables i).tables.named _) (fun i => (staff tables i).tagged.best.tables) fun i => (staff tables i).blank := by computes
set_option maxHeartbeats 1600000 in
theorem startsAdopted (routines : Routines x) (fit : routines.Fit) (b) : let P := staff (adopting routines fit)
    startsAt x b (fun i => (routines i).tables.named _) (fun i => (routines i).tagged.best.tables) x = startsAt x b (fun i => (P i).tables.named _) (fun i => (P i).tagged.best.tables) fun i => (P i).blank :=
  Troupe.startsOn_eq _ _ _ _ _ _ _ _ fun kit => let P := (J.site kit).provider.toStaff
    (P.tagged.actsUnder _ (x kit) P.links P.someTagged (2 ^ 26) (routines kit).tables P.tables fun s m => (routines kit).fill s ⟨m.1, m.2.1⟩).symm
theorem onceBegunAdopting (routines : Routines x) (fit : routines.Fit) : routines.onceUnruledBegun = onceUnruledBegun (adopting routines fit) x :=
  (onceBegunBy routines).trans ((congrArg (begunFrom x J.masters) (funext fun made => startsAdopted routines fit (everywhere made))).trans (onceBegunOf _).symm)
set_option maxHeartbeats 800000 in
theorem begunSame : let make kit := (J.sets kit).outer.make; let s kit made : Service ((Ride.Linked Unit ℕ).moded (Option (J.Tagged kit))) := (taggedProversUnder tables (everywhere made) kit).service (x kit)
    let a kit made ν : RandomizedOracleAlgorithm (Commitment × List ProofFiles × (s kit made).State) := Kits.outset (taggedProversUnder tables (everywhere made) kit) (x kit) (writtenUnder tables (everywhere made) kit ν)
    (routed (I := keyedFace.all fun kit => Option (J.member kit).Places) (route x) (Kits.together (I := keyedFace) J.masters (fun kit => ((Recast.eachAfter (I := Ride.Linked Unit ℕ) make s kit).recast (behindOwn kit)).onRequests fun m => (scores x).tag ⟨kit, m⟩)
      fun kit ν => Recast.outset (I := (Ride.Linked Unit ℕ).also KL.Stamps) behindOwn (Recast.firstThen (I := Ride.Linked Unit ℕ) make s a kit ν))).Same (onceKeying x (taggedBesideUnder tables · x)) := by
  intro make s a h c d n
  refine (Recast.together_same (I := (Ride.Linked Unit ℕ).also KL.Stamps) (part := keyedPart) (fun _ => rfl) _ _ _ _ _ h c d n).trans ?_
  exact Recast.behind_same (I := Ride.Linked Unit ℕ) make s J.stampingOwn _ keyedPart (fun _ _ => rfl) a J.masters (route x) (scores x).tag (same' := fun y => stampingBack (stamped J.own y) (J.ownStamps y)) h c d n
set_option maxHeartbeats 800000 in
theorem fewUnder (f : J.Formed) (room : J.HasRoom) (b : J.Seal) (i) {N : Type} (w : N → _) : let A := taggedProversUnder tables b i; (∀ ν, (Kits.outset A (x i) (w ν)).QueryBound (2 ^ 53 + 2 ^ 50)) ∧
    ∀ σ, (∀ m l, ((A.service (x i)).batch σ m l).QueryBound (2 ^ 53 + 2 ^ 50)) ∧ ∀ t y, ((A.service (x i)).part σ t y).QueryBound 0 := by
  have each {A : Star.Node ℕ} {V f b z o a} (g : (A.narrow V f).Good b z o a) (y) {N : Type} (w : N → _) : (∀ ν, (Kits.outset A y (w ν)).QueryBound a) ∧ ∀ σ, (∀ m l, ((A.service y).batch σ m l).QueryBound a) ∧ ∀ t x, ((A.service y).part σ t x).QueryBound 0 :=
    ⟨fun _ => Nat.zero_add a ▸ ManyProofsKit.qb_bind g.form.draws.1 fun r => qb_done (Star.Node.start_asks g y _) _, (Star.Node.service_asks g y).2⟩
  let P := staff tables i; let C := P.tagged.best; let N := namesTagged b i; have r := Keyed.Proof.steady (f i) P; obtain ⟨-, q, u⟩ := Rooms.Proof.steady P
  obtain ⟨g⟩ := (r.1.named (C := C) N).nodeGood (C := C.named N) (trees := 2 ^ 26) (budget := (J.site i).budget) (asks := 2 ^ 53 + 2 ^ 50) (first := P.someTagged) (blank := P.blank) (V := fun _ => False) (admits := fun _ _ => False) (r.2.namedLink (C := C) N) (PairLinks.passes_named N.bound N.guardBound q)
    (by rintro y m l (⟨⟨⟩, -⟩ | ⟨rfl, rfl⟩); exact (congrFun₃ (Troupe.same_named (C := C) N).1 ..).mpr (Keyed.Proof.idle (f i) P m).met) (by norm_num) (Final.Proof.facts ((J.site i).rooms.setup 0)).2.1.some
    (Rooms.Proof.work ((J.site i).provider.taking (tables i))) (by norm_num) u ⟨le_rfl, le_rfl⟩ (room.renews i).1.1
  exact each (A := taggedProversUnder tables b i) g (x i) _
variable (formed : J.FormedOnce)
include formed
set_option maxHeartbeats 800000 in
attribute [local irreducible] Rooms.outer in
theorem onceAsksBegun (room : J.HasRoom) : (onceUnruledBegun tables x).AsksAtMost 0 (2 ^ 42 + (2 ^ 53 + 2 ^ 50) + (2 ^ 53 + 2 ^ 49) + (2 ^ 42 + (2 ^ 53 + 2 ^ 50) + (2 ^ 53 + 2 ^ 49))) 0 :=
  have f := formedOfOnce formed
  have few i made : (J.stampingOwn i made).Asks (2 ^ 53 + 2 ^ 49) (5 * 2 ^ 47 + 4) := (Sealing.stamped_asks (Rooms.Keyed.Proof.addsAll _ (f i)) ((Rooms.cheap (formed i)).2 _)).withLinks _
  Beginning.asks (masters tables x ▸ Kits.Sites.quiet) fun i => Recast.behind_few (I := Ride.Linked Unit ℕ) (fun i => (Rooms.cheap (formed i)).1) (fun i made => fewUnder tables f room (everywhere made) i _) few (by norm_num) i _
end Proof
variable (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) {others : J.Others} {x : J.Secrets}
include formed room
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy Service.AsksAtMost in
/-- **4 and 5 under keys for kits begun at any turn**, with fixed or drawn routines, by one simulator. Room and error count all kits of the list. -/
theorem onceServeBegun [Lifetime] :
    let Serves service error := HoldsInEveryRun (I := J.keyedInterfaceBegun) service (J.limits.begun _) (fun hash => Begun (I := keyedFace) (OnceServed (J := J.runBy others) x hash)) ∧
      ZeroKnowledgeBy (onceSimulatorBegun standIn.tables standIn.secrets) service (leakBegun (leak (J := J.runBy others) x)) (J.limits.begun _) error
    (∀ routines : Routines (J := J.runBy others) x, routines.Fit → Serves routines.onceServiceBegun J.onceError) ∧
    ∀ count (routines : Fin (count + 1) → Routines (J := J.runBy others) x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).onceUnruledBegun) (J.onceError + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  let K := J.runBy others; have c := Proof.cheapOwn formed; have := Proof.fewKits room; have small := Proof.onceSmall room (n := (J.last + 1) * 2 ^ 42) (by omega)
  have found {t} (k : Tied (J := K) t x) : HoldsInEveryRun (onceUnruledBegun (J := K) t x) (J.limits.begun _) fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Begun (I := keyedFace) (OnceServed (J := K) x hash) view :=
    fun run h v m finds hash e => (Beginning.holds ((Proof.begunSame t).holds (Proof.onceFound (J := K) formed k)) run h v m).imp fun _ => And.imp_left (· finds hash e)
  have hides {t} (k : Tied (J := K) t x) : ZeroKnowledgeBy (onceSimulatorBegun standIn.tables standIn.secrets) (onceUnruledBegun (J := K) t x) (leakBegun (leak (J := K) x)) (J.limits.begun _) _ :=
    Beginning.hides ((Proof.begunSame t).hides (Proof.hidesBehind (kept := fun _ => id) (Proof.formedOfOnce formed) c.1 (by omega) (fun y => Proof.stampedAdds formed (stamped J.own y) (c.2 y)) room standIn k))
  refine ⟨fun r fit => ?_, fun n r fit keys => ?_⟩
  · rw [Routines.onceServiceBegun, Proof.onceBegunAdopting r fit]; have k := Proof.tiedAdopting r fit
    exact ⟨fun run h view seen => Compiler.Proof.underRule_of_found (found k) (fun _ _ _ => id) run h view seen h rfl, ((hides k).underRule endRule_rare).mono' small⟩
  · simp only [fun c => Proof.onceBegunAdopting (r c) (fit c)]; have k c := Proof.tiedAdopting (r c) (fit c)
    exact ⟨keyed_holds (I := J.keyedInterfaceBegun) keys (fun _ _ _ => id) fun c => found (k c), undrawn (keyed_hides (I := J.keyedInterfaceBegun) keys
      (fun c => ⟨Proof.onceAsksBegun (J := K) _ formed (Proof.roomBy room others), hides (k c)⟩) small (Lifetime.price_le (a := 2 ^ 64 + 0) (b := 2 ^ 42 + (2 ^ 53 + 2 ^ 50) + (2 ^ 53 + 2 ^ 49) + (2 ^ 42 + (2 ^ 53 + 2 ^ 50) + (2 ^ 53 + 2 ^ 49))) (by omega) (by omega)))⟩
end KL.Final.Beside
