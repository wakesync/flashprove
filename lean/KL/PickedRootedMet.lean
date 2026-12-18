-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootedMet.lean: the check of KL/PickedRootedTop can be met at each hash function. -/
import KL.PickedRootedTop
noncomputable section
namespace KL.Picked.Root
open KL.Klv KL.Final KL.Keyed KL.Bridge FlashProve FlashProve.Compiler VerifiableInference Counted
open Keyed.OwnRoot (PublicParameters)
open InOrder.OwnCounts (Order)
open scoped Classical
local notation "Det" => DeterministicOracleAlgorithm
variable {T : Keyed.Tree}
variable (T) in
/-- The files' own bytes. -/
def ownBytes : Seal T × Plans T := (⟨T.beside.own, T.papers.papers.guard.frame, T.papers.papers.guard.bound, fun e => (T.ties.tie e).root.papers.describe⟩, fun kit => let P := ((T.sets kit).setup (T.under.room kit)).schedules; (P.indexFrame, P.describe))
/-- What the check asks of the bytes at a hash function. -/
def Meets (texts : Texts T) (h : Hash) (x : Seal T × Plans T) : Prop :=
  (∃ alone, (∀ kit room, (Final.Once.tie (texts.kits.picked x.1.kits kit room)).evaluate h = true) ∧ ∀ kit, (texts.bonded x.1 x.2 alone kit).tieOnce.evaluate h = true) ∧ (∀ kit room, ((T.beside.sets kit).sealed (x.1.kits.1 kit) room).FormedOnce) ∧ x.1.Apart
namespace Proof
abbrev twinAt (kit : Fin (T.last + 1)) : Klv.Papers := let S := ((T.sets kit).setup (T.under.room kit)).schedules; { (T.under.root kit).on S false with indexFrame := (T.under.root kit).papers.indexFrame }
def front (T : Keyed.Tree) : Bytes := if (T.under.root 0).alone then "root: rows alone".toUTF8.toList else [0]
/-- Bytes for root, twins and plans from the hash function of the game, beside those of the kits. -/
def hashed (texts : Texts T) (kits : T.beside.Seal) : Det (Seal T × Plans T) := do
  let setup kit := (T.sets kit).setup (T.under.room kit)
  let layout ← Compiler.hash ((T.under.root 0).bytes (setup 0).schedules (setup 0).layout)
  let one ← firstUnder (texts.texts 0) (twinAt (T := T) 0) 1 128
  let each ← Sets.inTurn fun kit => do
    let batch ← Tie.firstDigest (texts.texts kit) (twinAt kit) 2
    let S := (texts.kits.picked kits kit (T.under.room kit)).files.schedules; let frame := (← keying S none).2
    pure (List.replicate 64 1 ++ hex batch, frame, ← firstUnder (texts.kits.texts kit (T.under.room kit)) { S with indexFrame := frame } 2 64)
  pure (⟨kits, front T ++ hex layout, one, fun e => (each (T.ties.memberOf e)).1⟩, fun kit => (each kit).2)
theorem last (a x h) : Tie.ending (a ++ hex ((Compiler.hash x).evaluate h)) = hex ((Compiler.hash x).evaluate h) ∧ (hex ((Compiler.hash x).evaluate h)).length = 64 := by
  have long : (hex ((Compiler.hash x).evaluate h)).length = 64 := by rw [evaluate_hash']; exact Tie.hex_length _
  exact ⟨by rw [Tie.ending, List.length_append, long, Nat.add_sub_cancel, List.drop_left], long⟩
theorem first (a src P part h) : Tie.ending (a ++ hex ((Tie.firstDigest src P part).evaluate h)) = hex ((Tie.firstDigest src P part).evaluate h) ∧ (hex ((Tie.firstDigest src P part).evaluate h)).length = 64 := by
  simp only [Tie.firstDigest, evaluate_bind]; exact last ..
theorem under (src P part z h) : let x := (firstUnder src P part z).evaluate h; Tie.ending x = hex ((Tie.firstDigest src P part).evaluate h) ∧ x.length = z + 64 := by
  simp only [firstUnder, evaluate_bind, evaluate_pure, List.length_append, List.length_replicate, (first [] ..).2, (first ..).1, and_self]
theorem plainAt {src S laid part statement model ix h} (yes : (Tie.tie src S laid part statement model ix).evaluate h = true) : let S' : Klv.Papers := { S with indexFrame := ((keying S none).evaluate h).2 }
    (Tie.tie src { S' with describe := (firstUnder src S' 2 64).evaluate h } laid part statement model).evaluate h = true := by
  intro S'
  let V : Klv.Papers := { S' with states := ((keying S none).evaluate h).1 }
  have k := Final.Proof.tiePasses (src := src) (laid := laid) (part := none) (statement := none) (model := none) (hash := h) (T := { V with
    model := { S.model with frame := (modelFraming S laid none).evaluate h, bound := (firstUnder src S 0 128).evaluate h }, guard := { S.guard with frame := (guardFraming S laid none).evaluate h, bound := (firstUnder src S 1 128).evaluate h }
    describe := (firstUnder src V 2 64).evaluate h }) rfl rfl rfl rfl rfl rfl
  have e := under src S' 2 64 h
  generalize (firstUnder src S' 2 64).evaluate h = x at e ⊢
  simp only [Tie.tie, evaluate_bind, evaluate_pure, evaluate_mapM, decide_eq_true_eq, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true] at yes k ⊢
  exact ⟨yes.1, ⟨yes.2.1.1, yes.2.1.2.1, e.2⟩, ⟨cast (by computes) yes.2.2.1.1, cast (by computes) yes.2.2.1.2.1, cast (by computes) e.1⟩, cast (by computes) yes.2.2.2.1, cast (by computes) k.2.2.2.2⟩
theorem first_eq {src src' : Main.Sources} {P Q : Klv.Papers} (a : (rolesOf 1).map src = (rolesOf 1).map src') (u : P.guard = Q.guard) (v : drawnKinds P.kinds (Bridge.movesOf P.guard) = drawnKinds Q.kinds (Bridge.movesOf Q.guard)) :
    Tie.firstDigest src P 1 = Tie.firstDigest src' Q 1 := by simp only [Tie.firstDigest, Tie.firstText, Tie.filesAt, Tie.reelsAt, programsOf, tapesAt, keyedAt, a, v]; rw [u]
theorem alone_eq (kit) : (T.under.root kit).alone = (T.under.root 0).alone := by rw [Bond.Root.alone, (T.under.one kit).1]; rfl
theorem bytes_eq (kit) : let setup kit := (T.sets kit).setup (T.under.room kit); (T.under.root kit).bytes (setup kit).schedules (setup kit).layout = (T.under.root 0).bytes (setup 0).schedules (setup 0).layout :=
  (T.under.one kit).2 ((of_decide_eq_true (Final.Proof.framed (T.under.taken kit))).1.symm.trans ((T.under.one kit).1 ▸ (of_decide_eq_true (Final.Proof.framed (T.under.taken 0))).1))
theorem member (kit) : T.ties.memberOf (T.twinOf kit) = kit := (T.twins kit).1
theorem hashed_meets (texts : Texts T) (kits : T.beside.Seal) (h) (same : ∀ kit, Tie.firstDigest (texts.texts kit) (twinAt kit) 1 = Tie.firstDigest (texts.texts 0) (twinAt (T := T) 0) 1)
    (tied : ∀ kit room, (Final.Once.tie (texts.kits.picked kits kit room)).evaluate h = true) (formed : ∀ kit room, ((T.beside.sets kit).sealed (kits.1 kit) room).FormedOnce) (zero : ∀ kit room, ((kits.1 kit).at room).batch.head? = some 0) :
    Meets texts h ((hashed texts kits).evaluate h) := by
  generalize e : (hashed texts kits).evaluate h = x
  simp only [hashed, evaluate_bind, evaluate_pure, Sets.Proof.inTurn_eq] at e; subst e
  have text : "root: rows alone".toUTF8.toList.head? = some 114 := by decide +kernel
  refine ⟨⟨fun kit => ?_, tied, fun kit => ?_⟩, formed, fun e kit room => ⟨fun ⟨_, k⟩ => ?_, fun ⟨_, k⟩ => ?_⟩⟩
  · rw [alone_eq]; dsimp only [front]; split <;> rename_i a
    · exact iff_of_true (List.prefix_append ..) a
    · exact iff_of_false (fun ⟨_, k⟩ => by have := congrArg List.head? k; rw [List.head?_append, text] at this; cases this) a
  · have t := tied kit (T.under.room kit)
    simp only [Final.Once.tie, Tie.onceTie, evaluate_bind, evaluate_pure, Bool.and_eq_true] at t
    simp only [Bonded.tieOnce, Bonded.tie, evaluate_bind, evaluate_pure, evaluate_mapM, Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq]
    have a := under (texts.texts 0) (twinAt (T := T) 0) 1 128 h; have b := first (List.replicate 64 1) (texts.texts kit) (twinAt kit) 2 h
    refine ⟨⟨cast (by computes) (plainAt t.1), ⟨⟨a.2, ?_⟩, .trans a.1 (.trans (by rw [← same kit]) (by computes)), ?_, ?_, trivial⟩, nofun⟩, t.2.1⟩
    · dsimp only [Texts.bonded]; rw [member]; exact (List.length_append ..).trans (congrArg₂ _ List.length_replicate b.2)
    · dsimp only [Texts.bonded]; rw [member]; exact b.1.trans (by computes)
    · exact (last ..).1.trans (.trans (by rw [← bytes_eq kit]) (by computes))
  · have := congrArg List.head? k; rw [zero] at this; cases this
  · have := congrArg List.head? k; rw [List.head?_append, zero] at this; cases this
theorem hashed_few [Lifetime] (texts : Texts T) (kits : T.beside.Seal) (alone : (ownBytes T).1.Alone) (few : T.last + 1 ≤ 32) : FewAlg (hashed texts kits) 4096 Any := by
  have reels kit : (tapesAt (twinAt kit) 1).eraseDups.length ≤ 25 ∧ (tapesAt (twinAt kit) 2).eraseDups.length ≤ 25 := cast (by computes) (Final.Proof.reels (texts.bonded (ownBytes T).1 (ownBytes T).2 alone kit))
  have each kit frame : (tapesAt { (texts.kits.picked kits kit (T.under.room kit)).files.schedules with indexFrame := frame } 2).eraseDups.length ≤ 25 := cast (by computes) ((Final.Proof.taken (texts.kits.picked kits kit (T.under.room kit))).2.1 2 (by decide))
  refine FewAlg.bind (few_hash _) (fun _ _ => FewAlg.bind (a := 34) (Final.Proof.firstUnder_few (reels 0).1 _) (fun _ _ => (Indexed.Proof.few_map _ (Kits.inTurn_few (c := fun _ => 100) fun kit => ?_)).mono (fun _ => id) (by simp; omega)) (by omega)) (by omega)
  exact Counted.step (Tie.first_few (reels kit).2) (fun _ _ => Counted.step (Final.Proof.keying_few ..) (fun _ _ => Counted.step (Final.Proof.firstUnder_few (each kit _) _) (fun _ _ => Counted.done trivial) (by omega)) (by omega)) (by omega)
theorem own_alone : (ownBytes T).1.Alone := fun kit => by
  rw [Bond.Root.alone, decide_eq_true_iff, (Keyed.Tree.Proof.asMaker kit).1]; rfl
theorem zero {kinds} {rooms : Final.Rooms kinds} (read : rooms.Read) (h i) : ((read.onceSealing.evaluate h).at i).batch.head? = some 0 := by
  simp only [Final.Rooms.Read.onceSealing, evaluate_bind, evaluate_pure, evaluate_mapM, Final.Rooms.Seal.at]
  rw [List.getD_eq_getElem _ _ (by simpa using i.is_le), List.getElem_map]; simp only [firstUnder, evaluate_bind, evaluate_pure]; rfl
theorem own_twin (texts : Texts T) (tied : ∀ kit room, (Final.Once.tie (texts.kits.picked T.beside.own kit room)).evaluate blake2b = true) (kit) : (texts.bonded (ownBytes T).1 (ownBytes T).2 own_alone kit).tieOnce.evaluate blake2b = true := by
  let room := T.under.room kit; let setup := (T.sets kit).setup room; let root := T.under.root kit; let b := texts.bonded (ownBytes T).1 (ownBytes T).2 own_alone kit
  have own : (T.beside.own.1 kit).at room = setup.own := Rooms.Proof.own_at _ room
  have files : b.plan.files = setup.toPublicFiles := (show b.plan.files = setup.sealed { (T.beside.own.1 kit).at room with indexFrame := setup.schedules.indexFrame, batch := setup.schedules.describe } from rfl).trans (by rw [own]; rfl)
  have maker := (Keyed.Tree.Proof.asMaker kit).1
  have e : b.schedules = twinAt kit := by
    unfold Bonded.schedules Bonded.half; rw [files]; dsimp only [b, Texts.bonded, ownBytes]; rw [← maker, ← (T.checks kit).1]; rfl
  have t := tied kit room
  simp only [Final.Once.tie, Tie.onceTie, evaluate_bind, evaluate_pure, Bool.and_eq_true] at t
  obtain ⟨_, _, read, -⟩ := texts.stated kit
  obtain ⟨plan, same, u, ⟨v, w⟩, tie⟩ := Final.anyFiles_atTheProgram setup read
  rw [Final.Picked.tie, Final.Picked.part, Final.Picked.modelPart, same, u, v, w] at tie
  have k := Bool.and_eq_true_iff.1 (texts.read kit).2.2; have l := (of_decide_eq_true k.2).1; have one := Bool.and_eq_true_iff.1 k.1
  have a : b.oneTime = (twinAt kit).guard.bound ∧ b.batch = (twinAt kit).describe ∧ b.frame = root.papers.guard.frame := ⟨congrArg (·.guard.bound) e, congrArg (·.describe) e, congrArg (·.guard.frame) e⟩
  show b.tieOnce.evaluate blake2b = true
  simp only [Bonded.tieOnce, Bonded.tie, e, a.1, a.2.1, a.2.2, evaluate_bind, evaluate_pure, evaluate_mapM, Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, Tie.hex_blake]
  exact ⟨⟨by rw [Final.Picked.tie, files]; exact tie, ⟨cast (by computes) l, cast (by computes) (Tie.first_blake one.1), cast (by computes) (Tie.first_blake one.2), cast (by computes) (of_decide_eq_true (Final.Proof.framed (T.under.taken kit))).1, trivial⟩, nofun⟩, cast (by computes) t.2.1⟩
end Proof
open Proof in
/-- Own bytes if they pass their ties, and else bytes from the hash function of the game. -/
theorem sealing [Lifetime] (texts : Texts T) (read : ∀ kit, (T.beside.sets kit).Read) (pinned : texts.kits = ⟨(read · |>.texts), (read · |>.statement), (read · |>.read)⟩) (one : Sets.OneFrame T.beside.sets) (text : Sets.OneText read) (kept : Sets.Kept T.beside.sets)
    (parts : ∀ kit, let J := T.beside; let other := J.keeper (J.guardOf kit); ((J.sets kit).setup 0).part ((read kit).statement 0) = ((J.sets other).setup 0).part ((read other).statement 0))
    (formed : T.beside.FormedOnce) (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (unlisted : ∀ kit room, ((T.beside.sets kit).setup room).Unlisted) (room : T.ring.HasRoom)
    (same : ∀ kit, Tie.firstDigest (texts.texts kit) (twinAt kit) 1 = Tie.firstDigest (texts.texts 0) (twinAt (T := T) 0) 1) :
    ∃ step : {step : Det (Seal T × Plans T) // FewAlg step 21184 Any}, step.1.evaluate blake2b = ownBytes T ∧ ∀ h, Meets texts h (step.1.evaluate h) := by
  have kits : T.last + 1 ≤ 32 := Beside.fewKits rooms
  obtain ⟨_, e, all⟩ := Kits.sealing read one text kept parts formed rooms unlisted
  obtain ⟨tied, sealed⟩ := all blake2b; rw [e, ← pinned] at tied; rw [e] at sealed
  let own := ownBytes T
  let step : Det (Seal T × Plans T) := (texts.test own.1 own.2 own_alone).bind fun tied => bif tied then .done own else (Final.Beside.onceSealing read).bind (hashed texts)
  have runs h : step.evaluate h = if (∀ kit i, (Final.Once.tie (texts.kits.picked own.1.kits kit i)).evaluate h = true) ∧ ∀ kit, (texts.bonded own.1 own.2 own_alone kit).tieOnce.evaluate h = true then own
      else (hashed texts ((Final.Beside.onceSealing read).evaluate h)).evaluate h := by
    rw [through_evaluate_bind, test_eq]
    split <;> rename_i t
    · rw [decide_eq_true t]; rfl
    · rw [decide_eq_false t]; exact through_evaluate_bind ..
  refine ⟨⟨step, FewAlg.bind (test_few _ _ _ _ rooms) (fun b _ => ?_) (by decide : 4416 + 6176 ≤ 21184)⟩, (runs _).trans (if_pos ⟨tied, own_twin texts tied⟩), fun h => ?_⟩
  · cases b; swap; · trivial
    exact FewAlg.bind (a := 6496) ((Indexed.Proof.few_map _ (Kits.inTurn_few fun kit => Kits.sealing_few (read kit))).mono (fun _ => id) (by rw [← Finset.sum_mul]; omega)) (fun _ _ => hashed_few texts _ own_alone kits) (by decide)
  dsimp only; rw [runs]; split
  · exact ⟨⟨own_alone, ‹_›⟩, sealed, fun e kit i => (congrArg (fun b : Final.Seal => Unrelated _ b.batch) (Rooms.Proof.own_at _ i)).mpr (room.roots.apart e kit i)⟩
  have t kit i := Final.Rooms.Once.Proof.sealing_tied (read kit) h i; have z kit i := Proof.zero (read kit) h i
  simp only [← Kits.sealing_eq read one text kept parts h] at t z
  exact hashed_meets texts _ h same (fun kit i => pinned ▸ (t kit i).1) (fun kit i => (t kit i).2 ((formed kit).2 i).1 (Kits.formed_sealed _ ((formed kit).1 i).1)) z
section
open CommitAndProve CommitAndProve.Preprocessing
variable {Key Model Safeguards Request : Type}
/-- Keys, checks, openings and extractor of an argument. -/
def checksOf (A : Argument 256 Key Model Safeguards Request) (E : Extractor A) : Σ Keys Told Shown Made Coins Coins' : Type, OracleAlgorithm 256 (Option Keys) × (Keys → Told → Told → Key × (Shown × Shown) × Request × Made → OracleAlgorithm 256 Bool) ×
    (Keys → Told → (Model → Coins → OracleAlgorithm 256 Bool) × (Safeguards → Coins' → OracleAlgorithm 256 Bool) × (Trace 256 → Option Model × Option Safeguards)) :=
  ⟨A.Keys, A.Commitment, A.CommitProof, A.Proof, A.ModelCoins, A.SafeguardsCoins, A.index, A.acceptsAll, fun keys c => (A.opensModel keys.1.1 c, A.opensSafeguards keys.1.2 c, fun log => (E.model keys.1.1 c log, E.safeguards keys.1.2 c log))⟩
variable (rule : T.Rule) (key : Key → (Σ kit, (T.beside.sets kit).Places) × ℕ)
open Kits.Proof in
def Proof.checksBy (x : (∀ kit room, Names ((T.beside.sets kit).setup room).kernel.Mode) × Keyed.Kits.Root.Twinned (Beside.outers T.beside) × (RootRows T.papers → RootCoins T.base T.papers → Det Commitment) × (Commitment → QueryLog → Option T.Model)) :=
  let R : (kitsBy x.1).Root := { T.rooted with Files := Unit, commit rows := x.2.2.1 rows.1, posted _ := (default, [], []), made _ _ := [] }
  let P : R.Providers T.beside.Made := ⟨providerBy x.1 rule.kits, rule.weights, fun _ _ _ _ => .done [], fun _ _ _ => (.done (((fun _ => 0, fun _ _ => 0), default), ()) : RandomizedOracleAlgorithm (Picked.Proof.Coins × Unit))⟩; let Y := outersBy x.1; let I := indexBy x.1 (Kits.roomOf key)
  let L := (Keyed.Kits.Root.pins (Y := Y) x.2.1 P key I).byKey (Keyed.Kits.Root.onceByKit (Y := Y) x.2.1 P key I) id; let kitOf name := (key name).1.1
  checksOf (L.argument kitOf) (L.extractor kitOf ⟨fun _ root => x.2.2.2 (Keyed.Kits.Outers.Own.modelDigest root), fun _ masters => Beside.someSafeguards T.beside (Keyed.Kits.Outers.Own.masterDigest (K := kitsBy x.1) masters)⟩)
omit rule in
/-- **Under the files' own bytes keys, checks, openings and extractor are those of KL/KeyedRootKeys**, whose verifier is the programs'. -/
theorem atOwnBytes [Lifetime] {seating} (run : T.Run seating) (keys standIn) : let X := own (ownBytes T).1 run keys standIn key; let Y := run.fromKeys keys key standIn; let kitOf name := (key name).1.1
    checksOf (X.linking.argument kitOf) (X.linking.extractor kitOf X.extractor) = checksOf (Y.linking.argument kitOf) (Y.linking.extractor kitOf Y.extractor) := by
  let b := (ownBytes T).1
  have both : @Eq (Keyed.Kits.Root.Twinned (Beside.outers T.beside)) (twins b) T.under.twinOnce := funext fun kit => by
    let room := T.under.room kit; let root := T.under.root kit
    have own : (T.beside.own.1 kit).at room = ((T.sets kit).setup room).own := Rooms.Proof.own_at _ room
    have r : b.at (T.twinOf kit) = ⟨root.papers.guard.frame, root.papers.guard.bound, root.papers.describe⟩ := by dsimp only [b, ownBytes, Seal.at, root]; rw [← (Keyed.Tree.Proof.asMaker kit).1, ← (T.checks kit).1]
    have yes : (root.ahead ((T.sets kit).setup room).schedules ((T.sets kit).setup room).layout false ()).isSome = true := T.under.taken kit
    funext told brought x
    refine (congrArg₂ (twinCheck ((T.sets kit).setup room) root · · told brought x) own r).trans ?_
    unfold Sets.UnderRoot.twinOnce; dsimp only; rw [yes]; computes
  have made : (commit T.base T.papers (makerSeal b) (b.at T.maker) : RootRows T.papers → RootCoins T.base T.papers → _) = commitRoot T.base T.papers := by computes
  have rows : rowsOf b = T.extractor := funext₂ fun c log => by
    rw [Keyed.Tree.extractor, rootExtractor, Option.bind_map]; computes
  exact .trans (by computes) ((congrArg (Proof.checksBy (run.rule 0) key) (Prod.ext Kits.Proof.names_own (Prod.ext both (Prod.ext made rows)) : (_, _, _, _) = (_, _, _, _))).trans (by computes))
end
variable [Lifetime] {copies : ℕ} {order : Order} {papers : Papers}
variable (papers) in
/-- The kits pin one text, and all twins have the same files for the root's one-time program. -/
def OneText (pp : PublicParameters) : Prop := Shared.OneText pp.kits ∧ ∀ kit, (rolesOf 1).map (papers pp kit) = (rolesOf 1).map (papers pp 0)
/-- **Some sealer serves all such trees that pass**, at each hash function, and under BLAKE2b it writes the files' own bytes. -/
theorem someSealer : ∃ sealer : Sealer copies 21184, ∀ pp, Checked copies order papers pp → OneText papers pp → Admitted order papers sealer pp ∧ (digests order papers sealer pp).evaluate blake2b = (fun passes : pp.Passes copies => ownBytes passes.tree, true) := by
  have some {pp} (c : Checked copies order papers pp ∧ OneText papers pp) := let P := c.1.once; let X := pinned c.1
    sealing (T := P.tree) X (fun kit => ⟨X.kits.texts kit, X.kits.statement kit, X.kits.read kit, (c.2.1 kit).1⟩) rfl P.oneFrame (c.2.1 · |>.2.1) P.kept (c.2.1 · |>.2.2) P.formed.2.1 P.rooms c.1.unlisted P.hasRoom fun kit => by
      have told i : (Root.Proof.twinAt (T := P.tree) i).guard = _ ∧ drawnKinds (Root.Proof.twinAt (T := P.tree) i).kinds (Bridge.movesOf (Root.Proof.twinAt (T := P.tree) i).guard) = _ := Prod.mk.inj ((P.same (pp.twinOf i)).trans (by rw [P.one]))
      have u := (told kit).1.trans (told 0).1.symm; have v := (told kit).2.trans (told 0).2.symm
      exact Root.Proof.first_eq (c.2.2 kit) u v
  let sealer : Sealer copies 21184 := fun pp passes => if c : Checked copies order papers pp ∧ OneText papers pp then (some c).choose else ⟨.done (ownBytes _), trivial⟩
  refine ⟨sealer, fun pp c one => ?_⟩
  have e : sealer pp c.once = _ := dif_pos ⟨c, one⟩
  obtain ⟨own, all⟩ := (some ⟨c, one⟩).choose_spec; rw [← e] at own all
  refine ⟨fun h => ?_, ?_⟩ <;> rw [Proof.digests_eq c]
  exacts [⟨c, decide_eq_true (all h).1, (all h).2.1, (all h).2.2, (all h).1.1⟩, Prod.ext (funext fun _ => own) (decide_eq_true (all _).1)]
end KL.Picked.Root
