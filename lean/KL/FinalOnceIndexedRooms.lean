-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceIndexedRooms.lean: rooms under all keys are the compile of one oracle proof with indexes, which is sound round by round. After KL/FinalIndexedRooms and KL/IopOnceOurs. -/
import KL.FinalOnceIndexed
import KL.FinalIndexedRooms
noncomputable section
namespace KL
open Function KL.Klv KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
namespace Guarded
variable {p : ℕ} [Big p] {I : Type} (B : Guarded p) (S : I → Guarded p) (front : I → ℕ) (frame : I → Bytes) (frames : Bool → Bytes)
/-- **The indexes of B's one-time proofs beside several programs**, and their layout. -/
def oncesAll : (B.indexedAll S front).Onces := B.onces 0
def onceLayoutAll : IndexedIop.OnceLayout (Σ i, (S i).Mode) := ⟨(B.onceLayout frames).side, fun m => (S m.1).ownLength⟩
theorem onces_all (U : ServiceTypes) (proof : U.Package → ProofFiles) : let L := B.layoutAll S front frame; let own (m : Σ i, (S i).Mode) := (S m.1).ownLength
    (B.oncesAll S front).outer L (B.onceLayoutAll S frames) U proof =
    { inner := L.sealing U proof, own m sealed := sealed.take (own m), once m := B.onceAtPacked (own m), take m := B.takePacked frames (own m)
      make := B.makeOnce frames, pack _ sealed made := sealed ++ B.stampsOf made false ++ B.stampsOf made true, keys := B.keysOf, direct := B.directOf } := by
  intro L own
  let O := B.onces 0; let D := B.onceLayout frames; have e := B.onces_eq 0 [] frames U proof
  have l g : O.stampLength g = B.stampLength g := by unfold IndexedIop.Onces.stampLength stampLength; simp only [O, onces]; split <;> rfl
  have a n g : O.stampAt n g = B.stampAt n g := by funext z; simp only [IndexedIop.Onces.stampAt, stampAt, l]
  have k (t : Bool → Tag × Bytes) : O.keysAt (B.indexedLayout 0 []) D t = (B.onceKey false (t false), B.onceKey true (t true)) := congrFun (congrArg Outer.keys e) fun g => ⟨(t g).1, (t g).2, default, default⟩
  have t g z : O.takeAt D g z = B.takeOnce frames g z := by
    simp only [IndexedIop.Onces.takeAt, O, onces, takeOnce]; split; swap; · rfl
    unfold System.unsealsOnce; rw [Option.elim_some]; unfold OnceIndex.take
    by_cases long : 64 ≤ z.2.length
    · have e : (z.2.drop 64).length = 32 * (B.stack g).onceSizes.2.2 ↔ z.2.length = 64 + 32 * (B.stack g).onceSizes.2.2 := by rw [List.length_drop]; omega
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
      congr 1; exact propext (and_congr_right' (and_congr_left' e))
    · simp only [_root_.guard, if_neg long]; rfl
  have q x g : O.packed x g = B.stampsOf x g := by simp only [IndexedIop.Onces.packed, O, onces, stampsOf]; split <;> rfl
  unfold IndexedIop.Onces.outer
  congr 1
  · funext m z; exact (k (O.stampAt (own m) · z)).trans (congrArg₂ Prod.mk (congrArg _ (congrFun (a _ _) z)) (congrArg _ (congrFun (a _ _) z)))
  · funext _ z; unfold takePacked; simp only [← l, ← t, ← a]; rfl
  · exact congrArg Outer.make e
  · funext _ _ _; simp only [← q]; rfl
  · exact congrArg Outer.keys e
  · exact congrArg Outer.direct e
variable {B S} (F : B.FormedOnce)
include F
theorem FormedOnce.inlinesAll : (B.oncesAll S front).Inlines ∧ (B.oncesAll S front).Plain (B.layoutAll S front frame) (B.onceLayoutAll S frames) :=
  have k := F.inlines 0 [] frames; ⟨k.1, k.2.1, k.2.2, fun _ _ _ _ k => congrArg (64 + ·) k.1⟩
variable {round total : ℚ≥0} (c : B.Vouched round total) (G : B.Formed) {string online claim right} {sound : (B.indexedAll S front).RoundByRound claim right ⟨{ B.chances with string, online }, up (1 / 2 ^ 140)⟩}
include c G in
theorem FormedOnce.roundsAll (good : ∀ s, sound.Good s → B.Far s) (model : sound.Fixes = fun _ data word w => B.model.Fixes data.1 word w.1) (guard : sound.FixesSafeguard = B.Holds) : Nonempty ((B.oncesAll S front).RoundByRound sound) :=
  have k := F.onceRounds 0 c G (string := ⊤) le_top (claim := fun m w => B.relation w m) (right := fun m w s => B.IsRight m w.1 s.1) fun _ _ _ _ => ⟨id, fun _ _ => id⟩
  ⟨⟨k.Parts, k.index, fun J m s y => by rw [model]; exact k.model J m s (good s y), fun J m s y => by rw [guard]; exact k.safeguard J m s (good s y)⟩⟩
include c in
theorem FormedOnce.regularAll (each : ∀ i, (S i).Formed) (U proof) (mode : B.Mode) {n q} (one : ∀ i, front i = n) (long : ∀ i m, n ≤ ((S i).describe m).length) (R : (B.layoutAll S front frame).Regular U proof sound (up round) (up (total + 1 / 2 ^ 140)) q 1)
    (far : ((∀ guard, B.hasIndex guard) → frames false ≠ frames true) ∧ ∀ guard i, B.hasIndex guard → frames guard ≠ frame i) :
    (B.oncesAll S front).Regular (B.layoutAll S front frame) (B.onceLayoutAll S frames) U proof sound (up round) (up (total + 3 / 2 ^ 140)) (B.calls + 2 * (47 + 2 ^ 45) + 2 ^ 47 + 9) 1 := by
  obtain rfl : front = fun _ => n := funext one
  have has {g} (e : (B.onces 0 g).isSome) : B.hasIndex g := let ⟨_, m⟩ := Option.isSome_iff_exists.1 e; (onces_is 0 m).1
  have yes := sides c.passes; have links := B.cheapLinks U proof mode c.passes
  refine ⟨⟨_, _, R⟩, fun m => ?_, ⟨allPlace n fun g => (B.stack g).bound.length, fun _ => le_rfl, fun m rest => List.mem_singleton.2 (.symm ?_), fun g l tag rest _ => List.mem_singleton.2 (.symm ?_)⟩,
    fun g e => ⟨fun m => far.2 g m.1 (has e), fun e' => ?_⟩, 47 + queriesOf (B.offline · |>.moves), 47 + queriesOf (B.guard.offline · |>.moves), 47 + 2 ^ 45, 47 + queriesOf (B.link · |>.moves) + queriesOf (B.guard.link · |>.moves), 2 ^ 47, ?_, ?_, ?_, fun m answers s o x y t roots root k => ?_⟩
  · have e : (total + 3 / 2 ^ 140 : ℚ≥0) = total + 1 / 2 ^ 140 + (1 / 2 ^ 140 + 1 / 2 ^ 140) := by ring
    rw [e, up_add, up_add (1 / 2 ^ 140), show ∀ x : ℝ≥0∞, 3 * x = x + (x + x) from fun _ => by ring, ← add_assoc]
    exact add_le_add (R.sum m) le_rfl
  · rw [placeOf_batch]
    show HashCore.Game.digAt (firstInput "batch" (_ ++ m.2.1 ++ _ ++ rest)) _ = _
    rw [← List.take_append_drop 32 m.2.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    exact first_digAt _ _ _ _ (by rw [List.length_take_of_le (long ..)]; rfl) (List.length_take_of_le (by rw [m.2.2]; decide))
  · rw [placeOf_once]
    show HashCore.Game.digAt (firstInput _ (_ ++ tag.1 ++ _ ++ rest)) _ = _
    rw [← List.take_append_drop 32 tag.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    exact first_digAt _ _ _ _ rfl (List.length_take_of_le (by rw [tag.2]; decide))
  · have all : ∀ x, B.hasIndex x := fun x => by cases g <;> cases x <;> first | exact has e | exact has e'
    cases g; exacts [far.1 all, (far.1 all).symm]
  · exact F.regularOne 0 frames c false B.model.scheme B.model.schemeLayout ⟨rfl, rfl⟩ R.model ⟨small_salted (B.model.sizes yes.1 true).1, B.model.small_roots yes.1⟩ rfl ⟨B.model.named_cheap given _ _ _ yes.1, links.1⟩ (Nat.le_add_right _ _)
  · exact F.regularOne 0 frames c true B.indexScheme B.guardLayout ⟨rfl, rfl⟩ R.safeguard ⟨small_salted (B.safe.sizes yes.2 true).1, B.safe.small_roots yes.2⟩ rfl (guard_cheap c.passes) (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  · have := B.le_asks
    show 2 * (32 + B.index.pieces.length + _ + _ + Nat.clog 2 1 + Nat.clog 2 1) + _ + _ + _ + _ ≤ B.asks + 2 * B.index.counts.sum + _ + _ + _
    rw [Nat.clog_one_right, Index.length_pieces]; omega
  · let T := S m.1.1; have G := each m.1.1
    have calm answers o x := by have := (G.calm (List.replicate 64 0 ++ answers) o x).2; rw [roundsFrom_eq, List.drop_left' (List.length_replicate ..)] at this; exact this
    obtain ⟨v, q, z, -⟩ := calm answers (Iop.isSecond o) (((T.tagged n).at s).seenBoth (m.1.2, m.2) x.1 y.1)
    exact (congrArg (fun r : Rounds _ _ => Counted.Few (r.run t ((show List (ℕ × TreeShape × Bytes) from roots) ++ [(indexWord, indexShape T.indexSizes.1 T.indexSizes.2.2, root)])) (2 ^ 47) Any) q).mpr (Costs.few' z (List.forall_mem_append.2 ⟨k, List.forall_mem_singleton.2 ⟨Nat.clog_le_of_le_pow G.positive.2.1, nofun⟩⟩))
end Guarded
namespace Final.Rooms
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
/-- **The indexes of the one-time proofs**, their layout in files, and what the compiler of KL/IopOnce makes of them. -/
abbrev onceIop : rooms.indexed.Onces := (rooms.setup 0).kernel.oncesAll _ _
abbrev onceLayout : IndexedIop.OnceLayout rooms.Places := (rooms.setup 0).kernel.onceLayoutAll (fun room => (rooms.setup room).kernel) (rooms.setup 0).onceFrame
def compiledOnce := rooms.onceIop.outer rooms.indexedLayout rooms.onceLayout (rooms.setup 0).kernel.bareKinds id
/-- **For rooms these are the compiler's output**: the verifier under all keys, with system and both bit checks. Protocols, extractors and indexers: keyed_isCompiled. -/
theorem once_isCompiled : rooms.compiledOnce = rooms.outer ∧ (∀ prover : rooms.KeyedProver, rooms.onceSystem prover = (rooms.compiledOnce.system (fun _ _ => none) prover.1 prover.2).underRule endRule) ∧
    rooms.onceBitCheck = (rooms.compiledOnce.bitCheck false).underRule endRule ∧ rooms.onceBitCheckSome = (rooms.compiledOnce.bitCheckSome false).underRule endRule := by
  have e : rooms.compiledOnce = rooms.outer := (Guarded.onces_all ..).trans (by rw [rooms.indexed_eq.2]; rfl)
  refine ⟨e, fun _ => ?_, ?_, ?_⟩ <;> rw [e] <;> rfl
variable {rooms} (formed : rooms.FormedOnce)
include formed
/-- **The oracle proof of the rooms has the properties that the compiler asks**, at the errors for one setup. -/
theorem onceIop_isSound : (rooms.indexed.Inlines ∧ rooms.indexedLayout.OneIndex) ∧ (rooms.onceIop.Inlines ∧ rooms.onceIop.Plain rooms.indexedLayout rooms.onceLayout) ∧ ∃ errors, ∃ sound : rooms.indexed.RoundByRound (fun _ => rooms.ValidOutput)
      (fun places weights safeguard => (rooms.setup places.1).IsVerdict (Weights.at weights places.1) (Safeguard.at safeguard places.1)) errors, ∃ _ : rooms.onceIop.RoundByRound sound, (errors.string = setupError ∧ errors.index = 1 / 2 ^ 140) ∧
    rooms.onceIop.Regular rooms.indexedLayout rooms.onceLayout (rooms.setup 0).kernel.bareKinds id sound (up (1 / 2 ^ 128)) (up (perCheck + 3 / 2 ^ 140)) ((rooms.setup 0).kernel.calls + 2 * (47 + 2 ^ 45) + 2 ^ 47 + 9) 1 := by
  obtain ⟨sound, ⟨good, model, guard⟩, regular⟩ := Proof.indexedRegular formed.1
  have c := (Final.Proof.checked (rooms.setup 0).accepted).1; have F := (formed.2 0).1
  obtain ⟨once⟩ := F.2.1.roundsAll _ c F.1 (sound := sound) (fun s y => Proof.room_eq rooms 0 ▸ (good ▸ y : (Proof.cast rooms).Far s) 0) model guard
  exact ⟨⟨formed.1.inlines, formed.1.oneIndex⟩, F.2.1.inlinesAll .., _, sound, once, ⟨rfl, by simp [up]⟩, F.2.1.regularAll _ _ _ c (formed.1 · |>.1) _ _ (Final.Proof.facts _).2.1.some (formed.1 · |>.2.1)
    (fun i m => by rw [(Final.Proof.at_seats _ m).1, ← (formed.1 i).2.1, List.length_append]; exact Nat.le_add_right ..) regular
    ⟨F.2.2.1, fun g i has => (formed.2 i).2 ▸ (formed.2 i).1.2.2.2 g ((congrArg Option.isSome (Once.Proof.sameOnce rooms formed i 0 g).1).trans has)⟩⟩
end Final.Rooms
end KL
