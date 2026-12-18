-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchMoved.lean: the step of KL/ArchRequest for batches. One key serves a room, the shared part names the key below, and what the choice of it shows is declared. General steps. -/
import KL.ArchBatchKeyed
import KL.ArchRequestCore
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve
theorem BatchOf.marked_map {X Y : Type} (g : X → Y) (batch : BatchOf X) : BatchOf.marked (batch.map (Prod.map g id)) = batch.marked.map (Prod.map g id) := by
  simp only [BatchOf.marked, List.zipIdx_map, List.filter_map, List.map_map]; rfl
theorem BatchOf.requests_map {X Y : Type} (g : X → Y) (batch : BatchOf X) : BatchOf.requests (batch.map (Prod.map g id)) = batch.requests.map g := by simp only [BatchOf.requests, List.map_map]; rfl
namespace Preprocessing
open Proof Moves
variable {lam : ℕ} {Key M G Rq Sh Told Room Asked Group : Type}
theorem Batched.byKey_secure {X : Batched lam Key M G Rq Told} {R N links turns α β ε ζ} (k : X.named.Secure R N links turns α β ε ζ) : X.byKey.named.Secure R (fun _ => ()) (fun _ => N) (fun _ => links) turns α β ε ζ := by
  have k := ByKey.linked_iff.2 k.linked
  rw [← ByKey.oneGroup (turns := turns) (budget := renewing links N turns) fun _ _ k => k.1] at k
  exact .of_linked k
/-- **How a batch names a key below.** A number up to a bound is drawn, and names a key of the room. Both may follow all requests of the batch. With bound 0 it is a rule. -/
structure Seats (Key Rq Room Asked : Type) where
  room : Key → Room
  request : Asked → Rq
  allows : Room → Asked → Prop
  draws : Room → List Asked → ℕ
  seat : Room → List Asked → ℕ → Key
  stays : ∀ ρ l r, room (seat ρ l r) = ρ
namespace Seats
variable (Q : Seats Key Rq Room Asked)
/-- A request alone is a batch of one. -/
abbrev moves : Moves Key Rq Room Asked := ⟨Key, Q.room, fun key _ => key, Q.request, Q.allows, fun ρ x => Q.draws ρ [x], fun ρ x => Q.seat ρ [x], fun _ _ _ => Q.stays ..⟩
/-- The room has room for a batch if all keys that may be drawn have. -/
def takes (room : Key → List Rq → Prop) (ρ : Room) (l : List Asked) : Prop := ∀ r ≤ Q.draws ρ l, room (Q.seat ρ l r) (l.map Q.request)
/-- **What is declared shown**: the keys that may be drawn, each with what shows under it. -/
def shown (shown : Key → M → G → List Rq → Told) (ρ : Room) (m : M) (g : G) (l : List Asked) : List (Key × Told) := (List.range (Q.draws ρ l + 1)).map fun r => (Q.seat ρ l r, shown (Q.seat ρ l r) m g (l.map Q.request))
variable {A : Argument lam Key M G Rq} (P : RoomKeys A Q.room) (B : Batching A)
def batching : Batching (Q.moves.argument P) where
  Shared := Key × B.Shared
  Own := B.Own
  prove pk st l := .sample (Q.draws pk.1 l) fun r => let key := Q.seat pk.1 l r
    (B.prove (P.prover key ((Q.stays ..).symm ▸ pk.2)) st (l.map Q.request)).bind fun out => .pure (((key, out.1.1), out.1.2), out.2)
  proof shared own := (shared.1, B.proof shared.2 own)
  place := B.place
variable {B} {L : LinkingByKey A Group}
/-- **The simulator** draws among the keys that it is told. -/
def simulator [Inhabited Told] (S : (B.linkingByKey L).Simulator Told) : ((Q.batching P B).linkingByKey (Q.moves.byKey P L)).Simulator (List (Key × Told)) :=
  { S with
    start := S.start.map (Option.map fun started => ((Q.moves.keys P started.1.1, started.1.2), started.2))
    prove := fun st x told => (PMF.uniformOfFintype (Fin (told.length - 1 + 1))).bind fun r => let one := told.getD r (Q.seat x.1 [] 0, default)
      (S.prove st (one.1, x.2.map (Prod.map Q.request id)) one.2).map fun out => (((one.1, out.1.1), out.1.2), out.2) }
end Seats
def BatchedByKey.moved [Inhabited Told] (X : BatchedByKey lam Key M G Rq Told Group) (Q : Seats Key Rq Room Asked) (P : RoomKeys X.argument Q.room) : BatchedByKey lam Room M G Asked (List (Key × Told)) Group :=
  ⟨Q.moves.argument P, Q.moves.byKey P X.linking, Q.batching P X.batching, Q.moves.extractor P X.extractor, Q.simulator P X.simulator⟩

/-! ## Proofs -/

namespace Seats
variable {Q : Seats Key Rq Room Asked} {A : Argument lam Key M G Rq} {P : RoomKeys A Q.room} {B : Batching A} {L : LinkingByKey A Group} {group : Room → Group}
def All (Ok : Asked → Prop) (l : List (Asked × ℕ)) : Prop := ∀ m ∈ l, Ok m.1
theorem each_run {Own : Type} {f} {Ok : Asked → Prop} {check : Asked → Own → OracleAlgorithm lam Bool} {below : Rq → Own → OracleAlgorithm lam Bool} (e : ∀ x o, check x o = if Ok x then below (Q.request x) o else .pure false) :
    ∀ l os, (eachMarked check l os).run f = if All Ok l then (eachMarked below (l.map (Prod.map Q.request id)) os).run f else .pure false
  | [], [] | [], _ :: _ => (if_pos nofun).symm
  | _ :: _, [] => by split <;> rfl
  | m :: l, o :: os => by
    simp only [eachMarked, List.map_cons, run_bind, e, each_run e l os, show All Ok (m :: l) ↔ Ok m.1 ∧ All Ok l from List.forall_mem_cons, Prod.map_fst, OracleAlgorithm.run]
    by_cases a : Ok m.1 <;> by_cases b : All Ok l <;> simp only [a, b, if_true, if_false, and_self, and_false, false_and, OracleAlgorithm.run, PMF.pure_bind, Bool.and_false, Bool.false_and, PMF.bind_const]
variable (Q) in
/-- The key below: the one that is named, if it lies in the room. -/
def keyAt (ρ : Room) (key : Key) : Key := if Q.room key = ρ then key else Q.seat ρ [] 0
theorem room_keyAt (ρ key) : Q.room (Q.keyAt ρ key) = ρ := by unfold keyAt; split; exacts [‹_›, Q.stays ..]
theorem checks {f keys} (made : Made (X := Q.moves) P keys) (ρ key) (below : A.VerifierKey → Rq → B.Own → OracleAlgorithm lam Bool) (l os) :
    (eachMarked (fun x o => Q.moves.check P ((Q.moves.keys P keys).2 ρ).2 x key fun vk => below vk (Q.request x) o) l os).run f =
      if All (fun x => Q.room key = ρ ∧ Q.allows ρ x) l then (eachMarked (below (keys.2 (Q.keyAt ρ key)).2) (l.map (Prod.map Q.request id)) os).run f else .pure false :=
  each_run (Ok := fun x => Q.room key = ρ ∧ Q.allows ρ x) (below := below (keys.2 (Q.keyAt ρ key)).2) (fun x o => (check_eq made ρ x key fun vk => below vk (Q.request x) o).trans (by
    unfold passing keyAt; split <;> rename_i k
    · rw [if_pos k.1]; rfl
    · rfl)) l os
variable (Q P B L group) in
def overlay : Overlay ((B.linkingByKey L).argument (group <| Q.room ·)) Room (Option (BatchOf Asked)) := let A' := ((Q.batching P B).linkingByKey (Q.moves.byKey P L)).argument group; ⟨_, _, _, A'.index, A'.prove, A'.verify⟩
def through (faithful : P.Faithful) : (Q.overlay P B L group).Through where
  keys k := (Argument.Keys.withGroups (A := Q.moves.argument P) group (Q.moves.keys P (ByKey.downKeys (group <| Q.room ·) L k))).2
  draws x := x.2.elim 0 (Q.draws x.1 ·.requests)
  pick x r := (x.2.elim (Q.seat x.1 [] 0) (Q.seat x.1 ·.requests r), x.2.map (·.map (Prod.map Q.request id)))
  pack x r := Sum.map id fun π => (π.1, (Q.seat x.1 (x.2.getD []).requests r, π.2.1), π.2.2)
  unpack
    | (ρ, none), .inl link => some ((Q.seat ρ [] 0, none), .inl link)
    | (ρ, some b), .inr (link, π) => if All (fun x => Q.room π.1.1 = ρ ∧ Q.allows ρ x) b.marked then some ((Q.keyAt ρ π.1.1, some (b.map (Prod.map Q.request id))), .inr (link, π.1.2, π.2)) else none
    | _, _ => none
  Made k := ∃ below : A.Keys, Made (X := Q.moves) P below ∧ k = below.withGroups (group <| Q.room ·)
  made f k mem := by
    erw [run_bind] at mem; obtain ⟨_ | below, a, b⟩ := (PMF.mem_support_bind_iff ..).1 mem <;> cases (PMF.mem_support_pure_iff ..).1 b
    exact ⟨below, faithful f _ a, rfl⟩
  index := (Proof.bind_assoc A.index ..).trans (Eq.trans (congrArg A.index.bind (funext fun o => by cases o <;> rfl)) (Proof.bind_assoc A.index ..).symm)
  proves := by
    rintro f _ ⟨k, made, rfl⟩ st ⟨ρ, _ | b⟩
    · refine Eq.trans ?_ (once _).symm
      simp only [overlay, LinkingByKey.argument, Batching.linkingByKey, byKey, Argument.Keys.withGroups, Option.elim, Option.map, Q.stays, run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map]; exact run_bind ..
    · have e r : P.prover (Q.seat ρ b.requests r) ((Q.stays ..).symm ▸ (P.made k ρ).1) = (k.2 (Q.seat ρ b.requests r)).1 := by
        erw [cast_made (fun ρ => (P.made k ρ).1)]; exact congrArg (·.1) (made _)
      refine (run_bind ..).trans ((congrArg (PMF.bind · _) (run_bind ..)).trans ((PMF.bind_bind ..).trans ((PMF.bind_bind ..).trans (congrArg (PMF.bind _) (funext fun r => ?_)))))
      simp only [LinkingByKey.argument, Batching.argument, Argument.Keys.withGroups, Option.elim, Option.map, Q.stays, run_bind, OracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, BatchOf.marked_map, BatchOf.requests_map, List.map_map]
      erw [e, run_bind, PMF.bind_bind]; exact congrArg _ (funext fun _ => PMF.pure_bind ..)
  verifies := by
    rintro f _ ⟨k, made, rfl⟩ c c' ⟨ρ, _ | b⟩ (l | ⟨_ | l, ⟨key, shared⟩, parts⟩) <;> try rfl
    · simp only [overlay, LinkingByKey.argument, Argument.Keys.withGroups, Option.elim, Q.stays]; rfl
    · refine (checks (B := B) made ρ key (fun vk x o => A.verify vk c c' x (B.proof shared o)) ..).trans ?_
      dsimp only; split; · rw [← BatchOf.marked_map]; rfl
      rfl
    · have e := checks (f := f) (B := B) made ρ key (fun vk x o => L.verifyOn vk c c' l.1 x (B.proof shared o)) b.marked parts
      refine (run_bind ..).trans ((congrArg (PMF.bind _) (funext fun _ => (run_bind ..).trans (congrArg (PMF.bind · _) e))).trans ?_)
      dsimp only; split
      · simp only [Option.elim, LinkingByKey.argument, Argument.Keys.withGroups, room_keyAt, run_bind, ← BatchOf.marked_map]; rfl
      · simp only [Option.elim, OracleAlgorithm.run, PMF.pure_bind, Bool.and_false, PMF.bind_const]
end Seats
open Seats
variable [Inhabited Told] {X : BatchedByKey lam Key M G Rq Told Group} {Q : Seats Key Rq Room Asked} {P : RoomKeys X.argument Q.room} (faithful : P.Faithful)
include faithful
/-- **All four carry over**, at the same errors. -/
theorem BatchedByKey.moved_named {Sh'} {R : Relation Key M G Rq Sh} {R' : Relation Room M G Asked Sh'} {room shown} (same : ∀ key m g x, R'.holds (Q.room key) m g x ↔ Q.allows (Q.room key) x ∧ R.holds key m g (Q.request x))
    {group : Room → Group} {N links turns α β ε ζ} (secure : X.named.Secure (R.inBatches room shown) (group <| Q.room ·) N links turns α β ε ζ) :
    (X.moved Q P).named.Secure (R'.inBatches (Q.takes room) (Q.shown shown)) group N links turns α β ε ζ := by
  refine .of_linked (Overlay.Through.isArgument (X := Seats.through (B := X.batching) (L := X.linking) faithful) (S' := (X.moved Q P).simulator.linked group) (tag := fun y => (group (Q.room y.1), y.2.isSome)) (tag' := fun x => (group x.1, x.2.isSome))
    ⟨?_, ?_, fun served served' x y same now k => ?_⟩ ⟨id, ?_, fun _ _ => (PMF.map_id _).symm, ?_⟩ secure.linked)
  · rintro ⟨ρ, _ | b⟩ (l | ⟨l, ⟨key, shared⟩, parts⟩) m g y e right _ ⟨⟩; · cases e
    obtain ⟨fits, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    intro member mem
    obtain ⟨rfl, allowed⟩ := fits _ mem
    have := right _ rfl (Prod.map Q.request id member) (by rw [BatchOf.marked_map]; exact List.mem_map_of_mem mem)
    rw [keyAt, if_pos rfl] at this
    exact (same ..).2 ⟨allowed, this⟩
  · rintro ⟨ρ, _ | b⟩ m g x y r le
    · exact ⟨⟨nofun, nofun⟩, congrArg (group ·, false) (Q.stays ..), fun | .inl _ => .inl rfl | .inr _ => .inr fun _ _ _ => rfl⟩
    have k member (mem : member ∈ b.marked) := (same (Q.seat ρ b.requests r) m g member.1).1 ((Q.stays ..).symm ▸ x b rfl member mem)
    refine ⟨⟨?_, ?_⟩, congrArg (group ·, true) (Q.stays ..), fun | .inl _ => .inr fun _ _ _ => rfl | .inr _ => .inl ((if_pos fun member mem => ⟨Q.stays .., Q.stays ρ b.requests r ▸ (k member mem).1⟩).trans ?_)⟩
    · rintro _ ⟨⟩ member mem
      rw [BatchOf.marked_map] at mem; obtain ⟨one, sits, rfl⟩ := List.mem_map.1 mem
      exact (k one sits).2
    · rintro _ ⟨⟩; exact (congrArg (room _) (BatchOf.requests_map ..)).mpr (y b rfl r le)
    · exact congrArg (fun key => some ((key, _), _)) (if_pos (Q.stays ..))
  · rw [byGroup_iff Option.isSome (Q := fun g kinds now => kinds.length < turns ∧ if now then (kinds.reverse.takeWhile id).length < N g else kinds.countP (!·) < links g) fun _ _ _ => renewing_iff] at k ⊢
    rwa [same, (Prod.mk.inj now).1, (Prod.mk.inj now).2]
  · exact (PMF.map_comp ..).trans (Eq.trans (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)) (PMF.map_comp ..).symm)
  · rintro m g ⟨ρ, _ | b⟩ x y s
    · refine Eq.trans ?_ (once _).symm
      simp only [Seats.through, LinkingByKey.Simulator.linked, Relation.withLinks, Option.elim, Option.map, Q.stays]; exact Eq.symm (PMF.map_comp ..)
    · let told := Q.shown shown ρ m g b.requests
      have long : told.length - 1 = Q.draws ρ b.requests := by simp [told, Seats.shown]
      have at' r (lt : r < Q.draws ρ b.requests + 1) d : told.getD r d = (Q.seat ρ b.requests r, shown (Q.seat ρ b.requests r) m g (b.requests.map Q.request)) := by simp [told, Seats.shown, lt]
      have draw {α} (p : ℕ → PMF α) {a b : ℕ} (e : a = b) : (PMF.uniformOfFintype (Fin (a + 1))).bind (p ·) = (PMF.uniformOfFintype (Fin (b + 1))).bind (p ·) := e ▸ rfl
      let p (r : ℕ) := let one := told.getD r (Q.seat ρ [] 0, default); (X.simulator.prove s.2 (one.1, b.map (Prod.map Q.request id)) one.2).map fun out => (((one.1, out.1.1), out.1.2), out.2)
      have e : (X.moved Q P).simulator.prove s.2 (ρ, b) told = _ := draw p long
      refine (congrArg (PMF.map _) e).trans ((PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun r => ?_)))
      simp only [p, at' r r.2, Seats.through, LinkingByKey.Simulator.linked, Relation.withLinks, Relation.inBatches, Option.elim, Option.map, Q.stays, BatchOf.requests_map]; exact (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))
theorem BatchedByKey.moved_places {Same : Rq → Rq → Prop} {Content} {content : Asked → Content} (apart : ∀ ρ x y, Q.allows ρ x → Q.allows ρ y → Same (Q.request x) (Q.request y) → content x = content y) {ε}
    (k : X.batching.SameAtEachPlace X.extractor Same ε) : (X.moved Q P).batching.OneAtEachPlace (X.moved Q P).extractor content ε := by
  let B := X.batching
  let read (x : Room × (Key × B.Shared) × (Asked × B.Own) × Asked × B.Own) : Option (Key × B.Shared × (Rq × B.Own) × Rq × B.Own) :=
    if Q.room x.2.1.1 = x.1 ∧ Q.allows x.1 x.2.2.1.1 ∧ Q.allows x.1 x.2.2.2.1 then some (x.2.1.1, x.2.1.2, (Q.request x.2.2.1.1, x.2.2.1.2), Q.request x.2.2.2.1, x.2.2.2.2) else none
  refine (Moves.through (X := Q.moves) faithful).cheats (fun f keys made c c' x => ?_) (Counting.cheats_some read (judge := fun keys c c' x => (read x).elim (.pure false) _) (fun _ _ _ x y e => by rw [Option.mem_def.1 e]; rfl)
    (fun _ _ _ x f e => by rw [e]; exact fun z => nomatch (PMF.mem_support_pure_iff ..).1 z) (fun _ _ x y e ⟨a, b⟩ => ?_) k)
  · have e x' o := check_eq (X := Q.moves) (P := P) made x.1 x' x.2.1.1 fun vk => X.argument.verify vk c c' (Q.request x') (B.proof x.2.1.2 o)
    refine (congrArg₂ (fun a b : OracleAlgorithm lam Bool => (a.bind fun u => b.bind fun v => .pure (u && v)).run f) (e ..) (e ..)).trans ?_
    simp only [read, passing]
    by_cases u : Q.room x.2.1.1 = x.1 <;> by_cases v : Q.allows x.1 x.2.2.1.1 <;> by_cases w : Q.allows x.1 x.2.2.2.1 <;>
      simp only [B, u, v, w, and_self, and_false, false_and, if_true, if_false, Option.elim, run_bind, OracleAlgorithm.run, PMF.pure_bind, Bool.and_false, Bool.false_and, PMF.bind_const]
  · obtain ⟨⟨-, u, v⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    exact ⟨a, fun same => b (apart _ _ _ u v same)⟩
theorem BatchedByKey.moved_onLinks {Same : Rq → Rq → Prop} {Same' : Asked → Asked → Prop} (apart : ∀ ρ x y, Q.allows ρ x → Q.allows ρ y → Same (Q.request x) (Q.request y) → Same' x y) {ε}
    (k : X.batching.SameOnLinks X.linking X.extractor Same ε) : (X.moved Q P).batching.SameOnLinks (X.moved Q P).linking (X.moved Q P).extractor Same' ε := by
  let B := X.batching
  let read (z : X.linking.Link × Room × (Key × B.Shared) × (Asked × B.Own) × Asked × B.Own) : Option (X.linking.Link × Key × B.Shared × (Rq × B.Own) × Rq × B.Own) := let x := z.2
    if Q.room x.2.1.1 = x.1 ∧ Q.allows x.1 x.2.2.1.1 ∧ Q.allows x.1 x.2.2.2.1 then some (z.1, x.2.1.1, x.2.1.2, (Q.request x.2.2.1.1, x.2.2.1.2), Q.request x.2.2.2.1, x.2.2.2.2) else none
  refine (Moves.through (X := Q.moves) faithful).cheats (fun f keys made c c' ⟨l, x⟩ => ?_) (Counting.cheats_some read (judge := fun keys c c' x => (read x).elim (.pure false) _) (fun _ _ _ x y e => by rw [Option.mem_def.1 e]; rfl)
    (fun _ _ _ x f e => by rw [e]; exact fun z => nomatch (PMF.mem_support_pure_iff ..).1 z) (fun _ _ x y e ⟨a, b⟩ => ?_) k)
  · have e x' o := check_eq (X := Q.moves) (P := P) made x.1 x' x.2.1.1 fun vk => X.linking.verifyOn vk c c' l (Q.request x') (B.proof x.2.1.2 o)
    refine (congrArg₂ (fun a b : OracleAlgorithm lam Bool => (a.bind fun u => b.bind fun v => .pure (u && v)).run f) (e ..) (e ..)).trans ?_
    simp only [read, passing]
    by_cases u : Q.room x.2.1.1 = x.1 <;> by_cases v : Q.allows x.1 x.2.2.1.1 <;> by_cases w : Q.allows x.1 x.2.2.2.1 <;>
      simp only [B, u, v, w, and_self, and_false, false_and, if_true, if_false, Option.elim, run_bind, OracleAlgorithm.run, PMF.pure_bind, Bool.and_false, Bool.false_and, PMF.bind_const]
  · obtain ⟨⟨-, u, v⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    exact ⟨a, fun same => b (apart _ _ _ u v same)⟩
omit faithful
theorem BatchedByKey.moved_blind (k : X.simulator.toSimulator.ReadsOnly BatchOf.marked) : (X.moved Q P).simulator.toSimulator.ReadsOnly BatchOf.marked := fun st ρ x x' told e =>
  congrArg (PMF.bind _) (funext fun r => congrArg (PMF.map _) (k _ _ _ _ _ (by rw [BatchOf.marked_map, BatchOf.marked_map, e])))
end Preprocessing
end CommitAndProve
