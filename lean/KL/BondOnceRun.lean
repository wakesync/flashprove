-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BondOnceRun.lean: on a file that klo seal gave, klo answers as the check of a twin under the key of the weights' one-time program. -/
import KL.BondOnce
import KL.OnceAll
namespace KL.File
open FlashProve FlashProve.Compiler VerifiableInference Function Paths
open Quick.Run (L)
variable {W G V O : Type} {h : Hash} {H : ByteArray → ByteArray} {C : ByteArray → ℕ → Drawn} (hH : ∀ x, L (H x) = (Compiler.hash (L x)).evaluate h)
  (hC : ∀ state count i, (C state count).num i = if i < count then number ((Cell.value (L state) (.place i)).evaluate h) else 0)
  {model : Committed ℕ W} {guard : Committed ℕ G} {configuration : Bytes} {slots masks masks' : ℕ} {rounds : List Bytes → Bytes → Bytes → Bytes → Rounds ℕ O} {tests : O → Tests V} {pieces : List Bytes}
local notation "P" => shaped O model (some guard) configuration slots masks masks' rounds tests pieces
include hH hC
theorem once_eq {J cs g later l l' a b f} {fast : Bytes → Bytes → Bytes → Q ℕ (Tests V)} (e : ∀ o d d', (fast o d d').rounds = mapped tests (rounds ((drawString pieces).evaluate h) o d d')) (bare : model.publicFiles = []) (hf : g.batch = L f)
    (ha : ((Check.at h (Once.resolve model l J.1 ((drawString pieces).evaluate h) cs.1 g.weights later.1)).bind fun q => Check.at h (model.check ((drawString pieces).evaluate h) cs.1 q.1 g.names q.2)) = a)
    (hb : ((Check.at h (Once.resolve guard l' J.2 ((drawString pieces).evaluate h) cs.2 g.safeguardWeights later.2)).bind fun q => Check.at h (guard.check ((drawString pieces).evaluate h) cs.2 q.1 g.safeguardNames q.2)) = b) :
    ((Check.at h (Paths.resolve P ⟨l, l'⟩ J cs g later)).bind fun q => Check.at h ((P).checkBatch cs q.1 q.2)).map (Prod.map id tests) = a.bind fun a => b.bind fun b => batch H C configuration a b fast f := by
  subst ha hb
  simp only [Paths.resolve, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_pure]
  cases Check.at h (Once.resolve model l J.1 ((drawString pieces).evaluate h) cs.1 g.weights later.1); rfl
  cases Check.at h (Once.resolve guard l' J.2 ((drawString pieces).evaluate h) cs.2 g.safeguardWeights later.2); simp
  exact batch_eq hH hC e bare hf rfl rfl
end KL.File
namespace KL.Bond
open KL.Klv KL.File KL.Hash KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L)
variable {B : Papers} {M : Meaning} {round total} {K : Ready} {k : Kept} {stamp : Bytes} (h : prepared B true round total = some K) (s : (keptOf B K).sealedOnce stamp [] = some k) (U : ServiceTypes) (proof : U.Package → ProofFiles)
  {Z : Type} {take : Z → Check Unit} {key : Z → Option (Once ℕ)} {z : Z} (taken : Check.at (hashBy true) (take z) = some ())
  (keyed : let S := (B.guarded M).model; key z = if S.once.near.isSome then some (S.onceKey (fun _ => S) (stamp.take 64) (stamp.drop 64)) else none)
noncomputable abbrev linkedOf (B : Papers) (M : Meaning) (U : ServiceTypes) (proof : U.Package → ProofFiles) := let S := B.guarded M; (S.strings.at (T := S.kinds U proof) ()).laidOutWithLinks (Iop.FamilyLayout.at (T := S.kinds U proof) S.strings S.spun ())
include h s taken keyed
theorem found_twin (log c c') (f : Shared) (later : Option ByteArray × Option ByteArray) (y) : let S := B.guarded M
    (Check.at (hashBy true) (batchOnce (linkedOf B M U proof) take (fun z => (key z, none)) (c, c') (f.files c' y, later.1.map L, later.2.map L) z)).map (Prod.map id (meant S () fun b => (S.final b).checks)) =
      (k.heads log c c' f later false).bind fun q => File.batch (blake true) (Hash.drawn true) k.papers.describe q.1 q.2 (online { k.papers with spans := 1, room := #[] } true log k.batch) f.batch := by
  intro S
  simp only [Kept.sealedOnce, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at s
  obtain ⟨-, ⟨u, u'⟩, su, ⟨v, v'⟩, sv, rfl⟩ := s
  have bare : B.guard.part.near = none := by
    cases near : B.guard.part.near; · rfl
    have := congrArg List.length (half_sealed (h := B.guard.slim) near sv).2.1
    rw [List.length_append, sealId_length] at this; simp at this
  let T : Papers := { B with spans := 1, room := #[] }
  let V : Papers := { B.slim with model := u, guard := v }
  obtain ⟨-, -, A, -⟩ := prepared_safe (M := M) h
  obtain ⟨m, g⟩ := heads_eq (T := T) (M := M) (inp := B.terms.inputs B.own) log true h c c' f later
  replace m := half_heads (T := T) (V := V) (h := B.model) (I := {}) (A := K.model false) (link := K.model true) (h' := u) (B := u') (stamp := stamp) log (guard := false) (string := (drawString B.index.pieces).evaluate (hashBy true))
    (S₀ := S.model) (Q := fun _ => S.model) (show Fits T S.model _ _ from (fits (T := T)).2.1) rfl (A false false) (A false true) su ⟨rfl, rfl, rfl⟩ (tag := stamp.take 64) (fun _ => rfl) c f.weights later.1 f.names m ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  replace g := half_heads (T := T) (V := V) (h := B.guard) (I := B.index) (A := K.guard false) (link := K.guard true) (h' := v) (B := v') (stamp := []) log (guard := true) (string := (drawString B.index.pieces).evaluate (hashBy true))
    (S₀ := S.safe) (Q := fun s => (S.at s).safe) (show Fits T (S.at _).safe _ _ from (fits (T := T)).2.2.2 true) rfl (A true false) (A true true) sv ⟨rfl, rfl, rfl⟩ (tag := []) (fun _ => rfl) c' f.guardWeights later.2 f.guardNames g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← show key z = _ from keyed] at m; rw [if_neg (by rw [show S.safe.once.near = none from bare]; decide)] at g
  rw [batchOnce, Check.at_bind, taken, Option.bind_some, Check.at_bind]
  refine (File.once_eq (C := Hash.drawn true) (model := (S.model.scheme.dress S.model.schemeLayout).salted) (guard := (S.indexScheme.dress S.guardLayout).salted) (configuration := B.describe) (slots := B.slots)
      (tests := meant S () fun b => (S.final b).checks) (pieces := B.index.pieces) (rounds := turns S ()) (masks := 16 * volume B.maskShape) (masks' := 16 * volume B.maskShape) (cs := (c, c')) (later := (later.1.map L, later.2.map L)) (g := f.files c' y)
      (J := (key z, none)) (blake_eq true) (coin_eq true) (turns_eq (T := T) (M := M) one_span log true h) rfl rfl m g).trans ?_
  have o : online { V with spans := 1, room := #[] } true log (keptOf B K).batch = online T true log K.batch := by
      obtain ⟨_, _, _, rfl⟩ := half_shape su; obtain ⟨_, _, _, rfl⟩ := half_shape sv
      exact online_cut log B.describe B.data 1 #[]
  rw [← o]; simp only [Kept.heads, told_eq, Bool.false_eq_true, if_false, if_true, Option.bind_assoc, Option.bind_map, comp_def]; rfl
/-- **The program on the sealed file is the check under the key.** -/
theorem sealed_passes (log c c' f later) (x : Client) (evidence : List ByteArray) : let said := k.run log c c' f none (some later) [x] evidence
    (said.1.headD false && (said.2.bind (·.lookup (number (((L x.2.2).drop 1).take 4)))).isSome) = (passes ((gateBitCheck true (bitCheckOnce (linkedOf B M U proof)
      take fun z => (key z, none))).underRule endRule) (c, c') (x.1, x.2.1, ((f.files c' x.2.2, later.1.map L, later.2.map L), z), evidence.map L)).evaluate blake2b := by
  intro said; let S := B.guarded M
  have found := found_twin h s U proof taken keyed log c c' f later
  have same : k.papers.slots = B.slots ∧ k.papers.maskShape = B.maskShape := by
    simp only [Kept.sealedOnce, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at s
    obtain ⟨-, _, -, _, -, rfl⟩ := s; exact ⟨rfl, rfl⟩
  generalize e : Option.bind (k.heads log c c' f later false) _ = q at found
  have run : said = ([(q.bind fun a => File.receipt (blake true) B.slots (16 * volume B.maskShape) a x.1 x.2.1 x.2.2).isSome], q.bind fun a => allShownBits (blake true) B.slots (16 * volume B.maskShape) a evidence) := by
    rw [← e, ← same.1, ← same.2]; simp only [said, Kept.run, Option.all_none, if_true, Option.getD_some, Option.isNone_some, told_eq]; rfl
  have a : (q.bind fun a => File.receipt (blake true) B.slots (16 * volume B.maskShape) a x.1 x.2.1 x.2.2) = Check.at (hashBy true) (batchOnce (linkedOf B M U proof) take (fun z => (key z, none)) (c, c') (f.files c' x.2.2, later.1.map L, later.2.map L) z >>=
      asClient (linkedOf B M U proof).toProtocol false x.1 x.2.1 (L x.2.2)) := by
    rw [← found x.2.2, Check.at_bind, Option.bind_map]; refine congrArg _ (funext fun q => ?_)
    exact (File.asClient_eq (pieces := B.index.pieces) (rounds := turns S ()) (masks' := 16 * volume B.maskShape) (blake_eq true) ..).symm
  have b : (q.bind fun a => allShownBits (blake true) B.slots (16 * volume B.maskShape) a evidence) = Check.at (hashBy true) (batchOnce (linkedOf B M U proof) take (fun z => (key z, none)) (c, c') (f.files c' .empty, later.1.map L, later.2.map L) z >>=
      asBitsRead (linkedOf B M U proof).toProtocol (evidence.map L)) := by
    rw [← found .empty, Check.at_bind, Option.bind_map]; refine congrArg _ (funext fun q => ?_)
    exact (File.asBitsRead_eq (pieces := B.index.pieces) (rounds := turns S ()) (masks := 16 * volume B.maskShape) (blake_eq true) ..).symm
  rw [run, a, b]
  simp only [passes, through_evaluate_bind, BitCheck.underRule, Hash.under, gateBitCheck, if_true, bitCheckOnce, evaluate_bind, evaluate_pure]
  exact congrArg₂ _ (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left rfl))).symm rfl
end KL.Bond
