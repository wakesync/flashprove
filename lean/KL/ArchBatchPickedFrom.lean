-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedFrom.lean: the step from games on digests and hiding after given answers to KL/ArchBatchPicked, by the renderings of KL/ArchBatchFrom. The errors stay. -/
import KL.ArchBatchPicked
import KL.ArchBatchPickedKeyed
import KL.ArchBatchScheme
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Architecture.FromKeyed
open KL.Picked VerifiableInference VerifiableInference.Given Preprocessing.Picked FlashProve FlashProve.Compiler
open Preprocessing (BatchedAfter)
open Preprocessing.Proof (bind_assoc)
/-- Simulators whose moves agree under a map of states hide alike, also after picks. -/
theorem sameMovesAfter {lam} {Input : Type} {blocks : Input → ℕ} {Key Request Shown : Input → Type} {Data : ∀ i, Part (blocks i) → Type} {F : Family lam Key Data Request} {R ζ} {S S' : F.Simulator Shown} (f : ∀ i d l, (S i d l).State → (S' i d l).State)
    (same : ∀ i d l, (S' i d l).start = (S i d l).start.map (Option.map (Prod.map id (f i d l))) ∧ (∀ st q, (S' i d l).answer (f i d l st) q = ((S i d l).answer st q).map (Prod.map id (f i d l))) ∧
      ∀ st x t, (S' i d l).prove (f i d l st) x t = ((S i d l).prove st x t).map (Prod.map id (f i d l))) (k : F.ZeroKnowledge R S ζ) : F.ZeroKnowledge R S' ζ := fun tI tW tV picker => by
  have e i d keys (c : Choice (R i) (F.argument i d) tV) l : c.ideal keys (S' i d) l = c.ideal keys (S i d) l := by
    obtain ⟨start, answer, prove⟩ := same i d l
    simp only [Choice.ideal, idealExp, Simulator.after, start, PMF.bind_map, PMF.map_comp]
    refine congrArg _ (funext fun | none => rfl | some (_, st) => congrArg (PMF.map some) ?_)
    refine idealLoop_via (S := (S i d l).after keys l) (S' := (S' i d l).after keys l) (Prod.map id (f i d l)) (fun st q => ?_) (fun st x t => ?_) _ _ _ _ (l, st)
    · simp only [Simulator.after, Prod.map_snd, answer, PMF.map_comp]; rfl
    · simp only [Simulator.after, Prod.map_snd, prove, PMF.map_comp]; rfl
  simpa only [e] using k tI tW tV picker
section
variable {lam : ℕ} {Key Model Safeguards Request Told Group : Type} {A : Preprocessing.Argument lam Key Model Safeguards Request} (group : Key → Group) {B : Preprocessing.Batching A} {L : Preprocessing.LinkingByKey A Group} (S : (B.linkingByKey L).Simulator Told) (N most : Group → ℕ) (turns : ℕ)
theorem notes : let own := counts N most turns
    (let T := (batchCore group B N most turns).simulator S.toSimulator; let T' := batchSimulator group own B L S; let f : T.State → T'.State := Prod.map (List.map fun x => (group x.1, some ())) id
      T'.start = T.start.map (Option.map (Prod.map id f)) ∧ (∀ st q, T'.answer (f st) q = (T.answer st q).map (Prod.map id f)) ∧ ∀ st x t, T'.prove (f st) x t = (T.prove st x t).map (Prod.map id f)) ∧
    let T := (batchLinked group B L N most turns).simulator (S.linked group); let T' := linkedBatchSimulator group own B L S; let f : T.State → T'.State := Prod.map (List.map (turn group)) id
      T'.start = T.start.map (Option.map (Prod.map id f)) ∧ (∀ st q, T'.answer (f st) q = (T.answer st q).map (Prod.map id f)) ∧ ∀ st x t, T'.prove (f st) x t = (T.prove st x t).map (Prod.map id f) := by
  intro own
  refine ⟨⟨?_, fun st q => ?_, fun st x t => ?_⟩, ?_, fun st q => ?_, fun st x t => ?_⟩
  all_goals simp only [batchSimulator, linkedBatchSimulator, noting, Renders.simulator, Preprocessing.Simulator.counting, PMF.map_comp, Prod.map_fst, Prod.map_snd, own, counts_core, counts_iff]
  · exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => congrArg (fun p => some ((_, p), _)) (funext fun | none => rfl | some _ => rfl))
  · rfl
  · split_ifs; swap; · exact Eq.symm (PMF.pure_map ..)
    refine Eq.trans ?_ (PMF.map_comp ..).symm; simp only [Function.comp_def, Prod.map, List.map_append]; rfl
  · exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  · rfl
  · split_ifs; swap; · exact Eq.symm (PMF.pure_map ..)
    refine Eq.trans ?_ (PMF.map_comp ..).symm; simp only [Function.comp_def, Prod.map, List.map_append]; rfl
end
section
variable {Key M G Rq Told Group U V W Y : Type} {X : BatchedAfter 256 Key M G Rq Told Group} {R group most loud all Ok v} {Alone : _ → _ → _ → U → Prop} {Other : _ → _ → _ → V → Prop} {Other' : _ → _ → _ → W → Prop} {Bad : _ → _ → _ → Y → Prop} {Same : Rq → Rq → Prop}
/-- Two unlike requests at one place lose the game on collisions. -/
theorem placesFall (k : FallsByKey X.named R group most loud all Ok Alone Other Other' Bad) (apart : X.Apart Same v) : let A := X.argument; let B := X.batching; let L := X.linking
    Reduces A X.extractor (fun keys cm cm' (x : Key × B.Shared × (Rq × B.Own) × Rq × B.Own) => (A.verify (keys.2 x.1).2 cm cm' x.2.2.1.1 (B.proof x.2.1 x.2.2.1.2)).bind fun a => (A.verify (keys.2 x.1).2 cm cm' x.2.2.2.1 (B.proof x.2.1 x.2.2.2.2)).bind fun b => .pure (a && b))
      (fun _ _ x => B.place x.2.2.1.2 = B.place x.2.2.2.2 ∧ ¬Same x.2.2.1.1 x.2.2.2.1) most loud all Ok (fun h _ _ (c : Forged v) => c.Passes h) ∧
    Reduces A X.extractor (fun keys cm cm' (x : L.Link × Key × B.Shared × (Rq × B.Own) × Rq × B.Own) => let y := x.2
      (L.verifyOn (keys.2 y.1).2 cm cm' x.1 y.2.2.1.1 (B.proof y.2.1 y.2.2.1.2)).bind fun a => (L.verifyOn (keys.2 y.1).2 cm cm' x.1 y.2.2.2.1 (B.proof y.2.1 y.2.2.2.2)).bind fun b => .pure (a && b))
      (fun _ _ x => B.place x.2.2.2.1.2 = B.place x.2.2.2.2.2 ∧ ¬Same x.2.2.2.1.1 x.2.2.2.2.1) most loud all Ok fun h _ _ (c : Forged v) => c.Passes h := by
  obtain ⟨Held, step, keysOf, index, pays, name, few, -⟩ := k
  choose forged passes using apart
  let sent made cm cm' link (x : Key × X.batching.Shared × (Rq × X.batching.Own) × Rq × X.batching.Own) : Option (Forged v) := (keysOf made).bind fun keys =>
    if bad : X.batching.place x.2.2.1.2 = X.batching.place x.2.2.2.2 ∧ ¬Same x.2.2.1.1 x.2.2.2.1 then some (forged (keys.2 x.1).2 cm cm' link x.2.1 x.2.2.1 x.2.2.2 bad.1 bad.2) else none
  refine ⟨⟨Held, step, keysOf, index, pays, name, fun made cm cm' _ => sent made cm cm' none, few, ?_⟩, Held, step, keysOf, index, pays, name, fun made cm cm' _ x => sent made cm cm' (some x.1) x.2, few, ?_⟩ <;>
    intro hash _ made _ keys n cm cm' _ x yes bad <;> obtain ⟨a, b⟩ := BatchedAfter.both_pass.1 yes
  all_goals exact ⟨_, (congrArg (Option.bind · _) n).trans (dif_pos bad), passes _ _ _ _ _ _ _ bad.1 bad.2 hash a b⟩
end
variable {C : Preprocessing.Claims} (D : (claims C).OnBatches) (derive : C.Spec → C.Par → C.PublicParameters) {Digests Group : C.PublicParameters → Type} (digests : ∀ pp, OracleAlgorithm 256 (Digests pp)) (group : ∀ pp, C.Key pp → Group pp)
  (X : ∀ pp, Digests pp → BatchedAfter 256 (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp) (D.Told pp) (Group pp)) (N most : ∀ pp, Group pp → ℕ) (turns : C.PublicParameters → ℕ)
/-- **The scheme**: byKeyInBatches, under digests. -/
def hashedInBatches : HashedBatches 256 D := let own pp := counts (N pp) (most pp) (turns pp)
  { derive, Digests, digests, Group, group, requests := N, most, turns
    argument pp d := argument (X pp d).argument (group pp) (own pp)
    batching pp d := batching _ _ (X pp d).batching
    links pp d := links _ _ (X pp d).linking
    extractor pp d := extractor _ _ (X pp d).extractor
    simulator pp d l := batchSimulator _ _ _ (X pp d).linking ((X pp d).simulator l)
    linkedSimulator pp d l := linkedBatchSimulator _ _ _ (X pp d).linking ((X pp d).simulator l) }
/-- The relation below. -/
abbrev below (pp : C.PublicParameters) := (C.relation pp).inBatches (D.room pp) fun key m s => D.shown pp key (both m s)
variable {D derive digests group X N most turns}
theorem hashedInBatches_isSecure {Admits : C.Spec → C.Par → Prop} {U V W Y t Alone Other Other' Bad a b c d s s' loud all v n few} {β ε : ℕ → ℝ≥0∞} {η ζ k : ℝ≥0∞}
    (alone : Game (8 + t) (X := U) Alone a) (opens : Game (8 + t) (X := V) Other b) (opens' : Game (8 + t) (X := W) Other' c) (game : Game (8 + t) (X := Y) Bad d) (first : ∀ pp, Pays (digests pp) s s') (short : s' ≤ n)
    (le : ∀ q, let l := q + (s + loud); let m := q + (s' + all); (a l m ≤ β q ∧ b l m ≤ β q ∧ c l m ≤ β q) ∧ d l m ≤ ε q ∧ collisionErrorAt (10 + t) (m + v) + 1 / 2 ^ 250 ≤ β q) (small : η + k * (1 / 2 ^ 250) ≤ ζ)
    (each : ∀ pp x, FallsByKey (X pp x).named (below D pp) (group pp) (8 + t) loud all (fun hash => x ∈ ((digests pp).run hash).support) Alone Other Other' Bad ∧
      (X pp x).named.Hides (below D pp) (group pp) (N pp) (most pp) (turns pp) n few η k ∧ (X pp x).Blind ∧ (X pp x).Apart (D.content pp · = D.content pp ·) v)
    (keys : ∀ spec par f, let pp := derive spec par; ∃ x, (digests pp).run f = .pure x ∧ (Admits spec par → (X pp x).argument.GivesKeys ∧ (Nonempty (C.Key pp) ∧ (group pp).Surjective) ∧ 0 < turns pp ∧ ∀ g, 0 < N pp g)) :
    (hashedInBatches D derive digests group X N most turns).IsSecure Admits 0 (fun a b => β (a + b)) (fun a b => ε (a + b)) fun t => if t ≤ few then ζ else 1 := by
  let pp (i : C.Spec × C.Par) := derive i.1 i.2
  let F : Preprocessing.Family 256 (C.Key <| pp ·) (C.Model <| pp ·) (C.Safeguards <| pp ·) (BatchOf <| C.Request <| pp ·) := ⟨(Digests <| pp ·), (digests <| pp ·), fun i x => (X (pp i) x).named.argument⟩
  let F' := F.byKey (group <| pp ·) fun i x => (X (pp i) x).named.linking
  let P i x := batchCore (group (pp i)) (X (pp i) x).batching (N _) (most _) (turns (pp i)); let P' i x := batchLinked (group (pp i)) (X (pp i) x).batching (X (pp i) x).linking (N _) (most _) (turns (pp i))
  have e : (fun i => relation (below D (pp i))) = fun i => D.claims.relation (pp i) := funext fun i => congrArg (Relation.mk _ _) (funext₃ fun _ data _ => congrArg (D.shown _ _ · _) (both_eq data))
  have e' : (fun i => relation (below D (pp i)).withLinks) = fun i => (D.claims.relation (pp i)).withLinks := funext fun i => congrArg Relation.withLinks (congrFun e i)
  obtain ⟨bound, sound, linked⟩ := soundByKey (made := fun i => (X (pp i) · |>.named)) (R := (below D <| pp ·)) (group := (group <| pp ·)) alone opens opens' game (first <| pp ·) (fun i x => (each _ x).1) fun q => ⟨(le q).1, (le q).2.1⟩
  have a := pickedSound (F := F) P bound sound; have b := pickedSound (F := F') P' (byKeyBinding bound) linked
  have few' i : (digests (pp i)).QueryBound n := Nat.add_sub_cancel' short ▸ Preprocessing.Wraps.more _ (first _).few _
  have brief : F.Brief n := fun i => ⟨few' i, fun x => (each _ x).2.1.1⟩
  have brief' : F'.Brief n := fun i => ⟨few' i, fun x => (each _ x).2.1.1.map _⟩
  have c := pickedServes (F := F) P (fun _ _ _ => id) (Preprocessing.Family.completeness brief fun i x => (each _ x).2.1.2.1.coreByKey) (picked brief small fun i x l u => HidesAt.coreByKey ((each _ x).2.1.2.2 l u))
  have d := pickedServes (F := F') P' (fun i _ _ k => by rw [renewing_eq]; exact k) (Preprocessing.Family.completeness brief' fun i x => (each _ x).2.1.2.1) (picked brief' small fun i x l u => (each _ x).2.1.2.2 l u)
  dsimp only at a b c d; rw [e] at a c; rw [e'] at b d
  let G : Preprocessing.Family 256 (C.Key <| pp ·) (C.Model <| pp ·) (C.Safeguards <| pp ·) (C.Request <| pp ·) := ⟨(Digests <| pp ·), (digests <| pp ·), fun i x => (X (pp i) x).argument⟩
  have cheat {Answer Answer' judge Wrong judge' Wrong' ε} := @cheats _ _ _ _ _ _ _ G _ (fun i x => (core (group (pp i)) (N _) (most _) (turns (pp i))).keying) (fun i x => (X (pp i) x).extractor) (fun i x => extractor _ _ (X (pp i) x).extractor) (fun _ _ => id) Answer Answer' judge Wrong judge' Wrong' ε
  refine ⟨⟨fun p x => ⟨(batchCore _ (X p x).batching ..).namesCommitKeys, (batchLinked _ (X p x).batching (X p x).linking ..).namesCommitKeys⟩, fun spec par f => ?_, ⟨⟨a.1, a.2⟩, ⟨b.1.1, b.1.2, b.1.3, b.1.4⟩, b.2⟩,
    ⟨c.1, sameMovesAfter _ (fun i x l => (notes _ ((X (pp i) x).simulator l) ..).1) c.2⟩, d.1, sameMovesAfter _ (fun i x l => (notes _ ((X (pp i) x).simulator l) ..).2) d.2⟩, fun p x l => readsOnly _ _ ((each p x).2.2.1 l), ?_, ?_⟩
  · obtain ⟨x, u, k⟩ := keys spec par f
    exact ⟨x, u, fun yes => ⟨((core (A := (X _ x).argument) (group _) (N _) (most _) (turns (derive spec par))).givesKeys (k yes).1 f :), (k yes).2⟩⟩
  · exact cheat (fun _ _ => id) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => id)
      (KL.Picked.cheats (F := G) forgedGame (first <| pp ·) (fun i x => (placesFall (each _ x).1 (each _ x).2.2.2).1) (le · |>.2.2))
  · exact cheat (fun _ _ => id) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => id)
      (KL.Picked.cheats (F := G) forgedGame (first <| pp ·) (fun i x => (placesFall (each _ x).1 (each _ x).2.2.2).2) (le · |>.2.2))
end CommitAndProve.Architecture.FromKeyed
namespace KL.Arch.InBatches
open KL.Picked CommitAndProve.Preprocessing VerifiableInference
open CommitAndProve (BatchOf)
open KL.Keyed.InBatches (Asked)
variable {Mode Room Group W S Told Sh Sh' : Type} [Inhabited Told] {X : BatchedAfter 256 Mode W S Asked Told Group} {room : Mode → Room} {placing : Placing room} {allows : Room → List Token → Bool} {P : RoomKeys X.argument room}
/-- **The last step**, as InBatches.moved: score and places leave the key. -/
theorem movedAfter (faithful : P.Faithful) {R : Relation Mode W S Asked Sh} {R' : Relation Room W S Request Sh'} {Admits : Mode → List ClientRequest → Prop} {shown} (same : ∀ mode w s x, R'.holds (room mode) w s x ↔ allows (room mode) x.text ∧ R.holds mode w s (asked x))
    {group : Room → Group} {U V Y Z most loud all Ok Alone Other Other' Bad N links count n few η k v} : let B := R.inBatches (fun mode l => Admits mode (l.map Asked.client)) shown
    FallsByKey (U := U) (V := V) (W := Y) (X := Z) X.named B (group <| room ·) most loud all Ok Alone Other Other' Bad ∧ X.named.Hides B (group <| room ·) N links count n few η k ∧ X.Blind ∧ X.Apart Asked.Same v →
    let Q := placing.seats allows; let X' := X.moved Q P; let B' := R'.inBatches (placing.takes Admits) (Q.shown shown)
    FallsByKey X'.named B' group most loud all Ok Alone Other Other' Bad ∧ X'.named.Hides B' group N links count n few η k ∧ X'.Blind ∧ X'.Apart (content · = content ·) v := by
  rintro B ⟨a, b, c, d⟩ Q X' B'
  have e : B' = R'.inBatches (Q.takes fun mode l => Admits mode (l.map Asked.client)) (Q.shown shown) := congrArg (R'.inBatches · _) (by funext ρ l; simp only [Placing.takes, Seats.takes, List.map_map]; rfl)
  rw [e]
  exact ⟨BatchedAfter.moved_falls (Q := Q) faithful same a, BatchedAfter.moved_hides (Q := Q) faithful same b, BatchedAfter.moved_blind c, BatchedAfter.moved_apart (Q := Q) (fun _ _ _ _ _ => apart) d⟩
end KL.Arch.InBatches
