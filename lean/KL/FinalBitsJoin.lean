-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsJoin.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 for the provider that hands out bits, for sites that join on the way. -/
import KL.FinalBitsHeld
import KL.BitsYard
import KL.FinalJoinTries
import KL.FinalJoinRootsTop
import KL.FinalJoinGroupTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference Bits.Proof Keyed.Proof Once.Proof
namespace Joining
variable {J : Joining} (x : J.Secrets) (formed : J.Formed)
def bitsLeak := VerifiableInference.bitsLeak (servedSlots ·.2.2) bitsInTurn (leak x)
/-- The batch in this turn, if it is one of this site. -/
def batchOf (i : J.Name) (ran : J.Mode) (file : File) := (ownTurn i (ran, file, [])).bind fun turn => batchIn turn.1 turn.2.1
/-- Each batch of a site by its verifier, on the files that it showed when it joined. -/
def Accepted (hash : Hash) (view : ServiceView (J.interface.withBits SlotOpening)) : Prop := ∀ y ∈ joined (view.batches.map fun turn => (turn.2.1.1, turn.2.1.2, [])),
  VerifiableInference.Accepted fileInTurn (fun _ file => batchOf y.1 file.1 file.2) ((J.site y.1).provider.TakenBy (x.at y.1).2 (x.at y.1).1 (J.sets y.1).outer hash y.2.1 y.2.2) (Rooms.SlotTakenBy (J.sets y.1).outer hash y.2.1 y.2.2) view
theorem fewSlots (tag i m) : ((((campAt x tag).shade fun _ _ _ => True).desk i).Q m).slots ≤ 2 ^ 24 := (J.site i.1).provider.toStaff.fewSlots m.1
omit x in
include formed in
theorem frontLeaves : J.front.Leaves openingAt seatInTurn := by
  have adds model i guard : (adder model i guard).Leaves openingAt seatInTurn := leaves ((blindStamped (blindRoomsUnder (formed i).1.1 _) _).withLinks _) ((spareStamped _ _ _ _).withLinks _) fun | some (.inl _), _ | some (.inr _), _ | none, _ => rfl
  refine ⟨fun σ => fun | .inl _ => trivial | .inr i => blind_then (Bits.Proof.fewer (SealsApart.off_makeOnce ((formed i).1.2 0).1.2.1 _).asksOnly), fun σ m f => ?_, fun | .inl f => partKept f | .inr _ => fun _ => rfl⟩
  simp only [front]; split
  · exact ⟨blind_then (Bits.Proof.fewer (blind_bind (fun _ => blind_then (pastesOnce (formed _).1 ..)) (blind_then (SealsApart.off_mapM fun room _ => SealsApart.off_indexer (Spun.formedNamed _ ((formed _).1.1 room).1) ..).asksOnly))), always_after (fun _ => by exact fun _ => rfl) _⟩
  · rename_i i _ _; cases σ.2.1 i.1; exacts [⟨trivial, fun _ => rfl⟩, ⟨blind_then ((adds ..).file ..).1, always_step (fun _ k => by exact k) ((adds ..).file ..).2⟩]
  · exact ⟨trivial, fun _ => rfl⟩
/-- How the simulator opens slots. -/
def opensSlots : SealedInTurns (simulator x) (·.2.2) :=
  ((Sealed.front (Sealed.ahead (I := J.taggedFace) fun _ => Sealed.kept (I := J.taggedFace) (yard _ (fewSlots x _))) (frontLeaves formed)).graded _).routed
theorem fine : ∀ b, ∀ told ∈ (leak x b).support, InOrder told.1.2.2
  | ⟨.inl _, _⟩, _, m => let ⟨y, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ fineRooms _ y m
  | ⟨.inr _, _⟩, _, m => (PMF.mem_support_pure_iff ..).1 m ▸ nofun
theorem taken (hash below view) (k : Served x hash below) (shows : Bits.Shows () openingAt seatInTurn below view) : Accepted x hash view := fun y m => by
  rw [Bits.Shows.flags (I := J.interface) shows fun _ f => (f.1, f.2, [])] at m
  have own := asRunBy (k.2.2.1 y (by
    obtain ⟨_, a, b⟩ := List.mem_filterMap.1 m; obtain ⟨s, c, rfl⟩ := List.mem_map.1 a
    exact List.mem_filterMap.2 ⟨_, List.mem_map_of_mem (List.mem_map_of_mem c), by obtain ⟨_, ⟨_ | _, _ | _ | _⟩, _⟩ := s <;> exact b⟩)).1
  refine Openable.accepted Openable.seatsInTurn (Openable.asRun (pick := batchOf y.1) ?_) shows
  rintro t (⟨i, move⟩ | _) (f | _) l e z u all p; rotate_left; iterate 3 cases u
  obtain rfl : i = y.1 := by by_contra c; simp only [batchOf, ownTurn, dif_neg c] at u; cases u
  simp only [batchOf, ownTurn, dif_pos, Option.bind_some] at u
  have at' : (ownTurns (asRun below).batches y.1)[t]? = some (some (move, f, l)) := by
    have c : y.1 ∈ (joined ((asRun below).batches.take t)).map (·.1) := by_contra fun c => by cases (k.2.1 t _ _ l e).2 c; cases move <;> cases u
    simp only [ownTurns, List.getElem?_mapIdx]; erw [e]; simp only [Option.map_some, if_pos c, ownTurn, dif_pos]; rfl
  have v := kept_at (g := id) (l := ownTurns (asRun below).batches y.1) (t := t) (if_pos (by rw [List.getElem?_map, at']; rfl))
  simp only [← List.map_take, List.count_eq_countP, List.countP_map, Function.comp_def, beq_true, id, at', Option.bind_some] at v
  exact own _ move f l v z u all (List.mem_filterMap.2 ⟨_, p, if_pos (by rw [at']; rfl)⟩)
variable {opens serves : ℕ} (room : J.HasRoom opens serves) {standIn : J.Secrets} (quiet : J.Quiet standIn) {others others' : J.Others} {x : (J.runBy others).Secrets} {x' : (J.runBy others').Secrets} [Lifetime]
include room quiet
/-- **4 and 5 for sites that join**, as routinesServe and triesServe. -/
theorem routinesServeWithBits :
    let Serves service error := ServesWithBits (I := J.interface) () openingAt seatInTurn service J.limits (Served (J := J.runBy others) x) (Accepted (J := J.runBy others) x) (opensSlots standIn formed).simulator (bitsLeak (J := J.runBy others) x) (error + Lifetime.turns / 2 ^ 166)
    (∀ routines : Routines x, routines.Fit → Serves routines.service (J.error serves)) ∧ ∀ count (routines : Fin (count + 1) → Routines x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).unruled) (J.error serves + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := routinesServe (x := x) formed room quiet
  ⟨fun r fit => Bits.Proof.serves _ (fine x) (taken x) (k.1 r fit) turns, fun n r fit keys => Bits.Proof.serves _ (fine x) (taken x) (k.2 n r fit keys) turns⟩
include formed in
theorem routinesLookAlikeWithBits {routines : Routines x} {routines' : Routines x'} (fit : routines.Fit ∧ routines'.Fit) : let error := J.error serves + Lifetime.turns / 2 ^ 166
    AlikeWithBits (I := J.interface.withBits SlotOpening) (Service.handsBitsInTurns routines.service) (Service.handsBitsInTurns routines'.service) (bitsLeak (J := J.runBy others) x) (bitsLeak (J := J.runBy others') x') J.limits (error + error) :=
  alikeOf ((routinesServeWithBits formed room quiet).1 _ fit.1).2 ((routinesServeWithBits formed room quiet).1 _ fit.2).2
theorem triesServeWithBits (asked : (J.runBy others).WhereAsked) (routines : Routines x) (fit : routines.Fit) :
    let Serves service error := TriesWithBits (I := J.interface) (servedSlots ·.2.2) bitsInTurn (opensSlots standIn formed) J.tryLimits (Served (J := J.runBy others) x) (Accepted (J := J.runBy others) x) (leak (J := J.runBy others) x)
      (J.runBy others).AtFirst routines.Keeps service (error + Lifetime.turns / 2 ^ 166)
    (∀ attempt, Tries routines.unruled attempt J.tryLimits.admits routines.Keeps → Serves ((byTries _ attempt).underRule endRule) (J.error serves)) ∧
    ((∀ i, (routines i).Even) → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries routines.unruled (inFull _ routines.test)) (J.error serves + Lifetime.square / 2 ^ 195)) :=
  have k := triesServe formed room quiet asked routines fit
  ⟨fun a t => tried _ (fine x) (taken x) (k.1 a t) turns, fun even keys => tried _ (fine x) (taken x) (k.2 even keys) turns⟩
end Joining
namespace Joining.Roots
variable {J : Joining} {R : J.Roots} (formed : J.Formed) {standIn : J.Secrets} (stands : R.Hands standIn)
def opensSlots : SealedInTurns (simulator stands) (·.2.2) := have k := frontLeaves formed
  ((Sealed.front (Sealed.ahead (I := R.taggedFace) fun _ => Sealed.kept (I := R.taggedFace) (yardRoots _ (fewSlots standIn _) _)) (w := R.front)
    ⟨k.call, fun σ m f => ⟨blind_then (k.file σ m f.1).1, always_step (fun _ u => by exact u) (k.file σ m f.1).2⟩, fun f => k.part f.1⟩).graded _).routed
variable (R) in
/-- As without roots. -/
def Accepted (x : J.Secrets) (hash : Hash) (view : ServiceView (R.interface.withBits SlotOpening)) : Prop := Joining.Accepted x hash { view with published := (), batches := view.batches.map fun b => (b.1, (b.2.1.1, b.2.1.2.1), b.2.2) }
theorem taken (x : J.Secrets) (hash below view) (k : R.Served x hash below) (shows : Bits.Shows () openingAt seatInTurn below view) : R.Accepted x hash view :=
  Joining.taken x hash _ _ k.1 (Bits.Shows.mapped (I := J.interface) shows (fun m _ => m) (fun _ f => (f.1, f.2.1)) fun _ => ())
/-- **Beside secret roots**, as rooted. -/
theorem rootedWithBits [Lifetime] {opens serves shows : ℕ} (room : J.HasRoom opens serves) (space : R.HasRoom opens serves shows) (quiet : J.Quiet standIn) {others : J.Others} {x : (J.runBy others).Secrets} :
    let Serves service error := ServesWithBits (I := R.interface) () openingAt seatInTurn service J.limits ((R.runBy others).Served x) ((R.runBy others).Accepted x) (opensSlots formed stands).simulator (bitsLeak (J := J.runBy others) x) (error + Lifetime.turns / 2 ^ 166)
    (∀ hands : (R.runBy others).Hands x, Serves (service (R := R.runBy others) hands) (J.rootedError serves)) ∧ ∀ count (tables : Fin (count + 1) → (J.runBy others).Tables) (hands : Fin (count + 1) → (R.runBy others).Hands x) keys,
      Serves (drawn (J := J.runBy others) tables hands keys) (J.rootedError serves + if keys.isSome then Lifetime.square / 2 ^ 190 else 0) :=
  have k := rooted (x := x) formed room space quiet stands
  ⟨fun h => Bits.Proof.serves _ (fine x) (taken (R := R.runBy others) x) (k.1 h) turns, fun n t h keys => Bits.Proof.serves _ (fine x) (taken (R := R.runBy others) x) (k.2 n t h keys) turns⟩
end Joining.Roots
namespace Branching
variable {G : Branching} (formed : G.Formed) {standIn : G.Secrets} (stands : G.Hands standIn)
def opensSlots : SealedInTurns (simulator stands) (·.2.2) := have k j := Joining.frontLeaves (formed.1 j)
  ((Sealed.front (Sealed.ahead (I := G.taggedFace) fun _ => Sealed.kept (I := G.taggedFace) (yards _ _ fun j => Joining.fewSlots (standIn j) _)) (w := G.front)
    ⟨fun σ m => blind_then ((k m.1).call _ m.2), fun σ m f => ⟨blind_then ((k m.1).file _ m.2 f.1).1, always_step (fun _ u => by exact u) ((k m.1).file _ m.2 f.1).2⟩, fun | (.inl f, _) => partKept f | (.inr _, _) => fun _ => rfl⟩).graded _).routed
/-- The turns of one branch. -/
def onlyWithBits (view : ServiceView (G.interface.withBits SlotOpening)) (j) : ServiceView ((G.branch j).interface.withBits SlotOpening) :=
  { commitment := view.commitment, published := (), batches := view.batches.filterMap fun b => if e : b.1.1 = j ∧ b.2.1.1.1 = j then some (e.1 ▸ b.1.2, (e.2 ▸ b.2.1.1.2, b.2.1.2.1), b.2.2) else none
    parts := view.parts.filterMap fun a => (Kits.placed (view.batches.map (·.1.1 = j)) a.1).map (·, a.2) }
def Accepted (x : G.Secrets) (hash : Hash) (view : ServiceView (G.interface.withBits SlotOpening)) : Prop := ∀ j, Joining.Accepted (x j) hash (onlyWithBits view j)
theorem taken (x : G.Secrets) (hash below view) (k : G.Served x hash below) (shows : Bits.Shows () openingAt seatInTurn below view) : Accepted x hash view := fun j => by
  refine Joining.taken (x j) hash _ _ (k.2.1 j) (Bits.Shows.passed (I := (G.branch j).interface) shows _ _ (fun s o => ?_) (fun m _ => m.1 = j) (fun s m => ?_) (congrArg (·.1, ()) shows.1) ⟨rfl, rfl⟩ ⟨congrArg (List.filterMap · _) (funext fun a => ?_), rfl⟩)
  · simp only [Bits.joined]; split <;> rfl
  · by_cases c : s.1.1 = j <;> simp [k.1 s m, c]
  simp only [Kits.placed, List.getElem?_map, ← List.map_take, List.count_eq_countP, List.countP_map, Function.comp_def, beq_true]
  cases below.batches[a.1]? <;> simp [apply_ite, BEq.beq]
/-- **Several such groups under common roots**, as serves. -/
theorem servesWithBits [Lifetime] {opens batches shows most} (room : G.HasRoom opens batches shows most) (quiet : ∀ j, (G.branch j).Quiet (standIn j)) {others : G.Others} {x : (G.runBy others).Secrets} :
    let Serves service error := ServesWithBits (I := G.interface) () openingAt seatInTurn service G.limits ((G.runBy others).Served x) (Accepted (G := G.runBy others) x) (opensSlots formed stands).simulator
      (bitsLeak (servedSlots ·.2.2) bitsInTurn (leak (G := G.runBy others) x)) (error + Lifetime.turns / 2 ^ 166)
    (∀ hands : (G.runBy others).Hands x, Serves (service (G := G.runBy others) hands) (G.error batches most)) ∧ ∀ count (tables : Fin (count + 1) → (G.runBy others).Tables) (hands : Fin (count + 1) → (G.runBy others).Hands x) keys,
      Serves (drawn (G := G.runBy others) tables hands keys) (G.error batches most + if keys.isSome then Lifetime.square / 2 ^ 190 else 0) :=
  have k := Branching.serves (x := x) formed room quiet stands
  have fine b : ∀ told ∈ (leak (G := G.runBy others) x b).support, InOrder told.1.2.2 := fun _ m => let ⟨y, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ Joining.fine _ _ y m
  ⟨fun h => Bits.Proof.serves _ fine (taken x) (k.1 h) Bits.Proof.turns, fun n t h keys => Bits.Proof.serves _ fine (taken x) (k.2 n t h keys) Bits.Proof.turns⟩
end Branching
end KL.Final
