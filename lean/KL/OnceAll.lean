-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceAll.lean: on a file under all seals, the programs answer as the verifier that takes the packed seals. -/
import KL.OnceTie
import KL.OnceEntry
import KL.PathsOuterSystem
namespace KL.File
open FlashProve FlashProve.Compiler VerifiableInference Function Paths
open Quick.Run (L)
variable {W G V O : Type} {h : Hash} {H : ByteArray → ByteArray} {C : ByteArray → ℕ → Drawn} (hH : ∀ x, L (H x) = (Compiler.hash (L x)).evaluate h)
  (hC : ∀ state count i, (C state count).num i = if i < count then number ((Cell.value (L state) (.place i)).evaluate h) else 0)
  {model : Committed ℕ W} {guard : Committed ℕ G} {configuration : Bytes} {slots masks masks' : ℕ} {rounds : List Bytes → Bytes → Bytes → Bytes → Rounds ℕ O} {tests : O → Tests V} {pieces : List Bytes}
local notation "P" => shaped O model (some guard) configuration slots masks masks' rounds tests pieces
include hH hC
theorem outer_eq (K : Key P) {J cs g later l l' a b f} {fast : Bytes → Bytes → Bytes → Q ℕ (Tests V)} (e : ∀ o d d', (fast o d.1 d'.1).rounds = mapped tests (K.rounds ((drawString pieces).evaluate h) o d d'))
    (bare : model.publicFiles = []) (hf : g.batch = L f)
    (ha : ((Check.at h (Once.resolve model l J.1 ((drawString pieces).evaluate h) cs.1 g.weights later.1)).bind fun q => Check.at h (model.check ((drawString pieces).evaluate h) cs.1 q.1 g.names q.2)) = a)
    (hb : ((Check.at h (Once.resolve guard l' J.2 ((drawString pieces).evaluate h) cs.2 g.safeguardWeights later.2)).bind fun q => Check.at h (guard.check ((drawString pieces).evaluate h) cs.2 q.1 g.safeguardNames q.2)) = b) :
    ((Check.at h (Paths.resolve P ⟨l, l'⟩ J cs g later)).bind fun q => Check.at h (K.batch cs q.1 q.2)).map (Prod.map id tests) =
      a.bind fun a => b.bind fun b => batch H C configuration a { b with roots := b.roots ++ [(K.name, K.shape, K.root)] } fast f := by
  subst ha hb
  simp only [Paths.resolve, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_pure]
  cases Check.at h (Once.resolve model l J.1 ((drawString pieces).evaluate h) cs.1 g.weights later.1); rfl
  cases Check.at h (Once.resolve guard l' J.2 ((drawString pieces).evaluate h) cs.2 g.safeguardWeights later.2); simp
  have fin {α β : Type} (f : α → β) (x : Option (α × Bytes)) : (finished x).map f = finished (x.map (Prod.map f id)) := by cases x <;> simp [finished]
  simp only [Option.bind_some, Key.batch, at_map, batchBy, front, Check.at_bind, Check.at_liftM, Option.bind_assoc, Check.at_pure, Option.map_bind, comp_def, Option.map_map]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  simp only [← batch_at hH hC, hf, Reading.at_whole, fin, e, Rounds.start, Reading.at_bind, Reading.at_liftM, run_mapped, Option.map_bind, Option.bind_map, comp_def, Option.bind_some, Reading.at_pure,
    Paths.opened, evaluate_bind, Committed.fileHashes, bare, List.append_assoc]
  rfl
end KL.File
namespace KL.Klv
open KL.File KL.Hash KL.Act KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L L_toByteArray)
open scoped NNRat
theorem idOf_eq (frame sealed) : (idOf frame sealed).evaluate (hashBy true) = sealId frame sealed := by rw [idOf, evaluate_bind, sealId, File.hashL_eq (blake_eq true), File.hashL_eq (blake_eq true)]
theorem sealId_length (frame sealed) : (sealId frame sealed).length = 32 := by rw [sealId, File.hashL_eq (blake_eq true), evaluate_hash]; exact HashCore.Dig.length_bytes _
/-- What klv tests is the form of the kernel's steps. -/
theorem fit_formed {T : Papers} {S : System p128} {I h A} (e : Fits T S I h) (a : ∀ b, S.aheadTie false b = .ok (pick A b)) (near : h.part.near.isSome) (fit : h.slim.fit (h.cut false A)) :
    S.FormedOnce ∧ Public.front (h.cut false A).1.ops = S.onceDefined := by
  obtain ⟨x, near⟩ := Option.isSome_iff_exists.1 near
  have ops b : (pick (h.cut false A) b).ops = S.onceSteps b := (cut_ops near b).1.trans (Programs.aheadTie_ok (a b)).2.ops
  have ends b : h.slim.ends false b = S.onceEnds b := by
    rw [show h.slim.ends false b = h.ends false b by obtain ⟨_, _, _, _, _, ⟨_, _ | _⟩, _, _ | ⟨_, _ | _⟩⟩ := h <;> cases b <;> rfl, Half.ends, e.2.2.2.2.1]; rfl
  refine ⟨?_, congrArg _ (ops false)⟩
  rw [Programs.FormedOnce, ← ops, ← ops, ← ends, ← ends, ← e.2.2.1]; exact fit
/-- **A seal that klv takes is taken.** -/
theorem stamp_taken {T : Papers} {S : System p128} {h h' A B link} {a : ByteArray} {tag : Tag} (e : Fits T S {} h) (ahead : ∀ b, S.aheadTie false b = .ok (pick A b)) (near : h.part.near.isSome)
    (s : h.slim.sealed (h.cut false A) link (L a) = some (h', B)) (named : tag.1 = (L a).take 64) (yes : Entry.stampPasses T.kinds h.slim (h.cut false A) a) :
    Check.at (hashBy true) (S.unsealsOnce h.indexFrame tag ((L a).drop 64)) = some () := by
  obtain ⟨x, near'⟩ := Option.isSome_iff_exists.1 near
  obtain ⟨fit, own, -⟩ := half_sealed (h := h.slim) near' s
  obtain ⟨formed, front⟩ := fit_formed e ahead near fit
  rw [Entry.stampPasses, show h.slim.part.near = _ from near', Option.isNone_some, Bool.false_or, front] at yes
  obtain ⟨n, len, rows, sizes, long, point, answers⟩ := Seal.checkOnce_ok yes
  rw [Seal.tail_eq] at point answers
  replace near' : S.once.near = some x := e.2.2.1 ▸ near'
  rw [Programs.FormedOnce, near', Public.fitOnce, Option.any_some] at formed; replace formed := of_decide_eq_true formed
  have size : S.onceSizes = (n, len, rows) := by rw [Programs.onceSizes, near']; exact Option.some.inj (formed.1.symm.trans sizes)
  have length : ((L a).drop 64).length = 64 + 32 * rows := by rw [← Seal.tail_eq]; exact (by simp [L] : _ = (a.extract 64 a.size).size).trans long
  replace named := named.trans own
  have id := sealId_length h.indexFrame ((L a).drop 64)
  simp only [System.unsealsOnce, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, size, idOf_eq, named, show h.slim.indexFrame = h.indexFrame from rfl, List.take_left' id, List.drop_left' id,
    show (sampleOf h.indexFrame _).evaluate _ = _ from point, and_self, if_true, true_and]
  rw [if_pos (by omega), Option.bind_some]
  refine if_pos ⟨named ▸ List.drop_left' id, size ▸ length, ?_⟩
  rw [size]; refine answers S.toGround e.2.1 _ (fun i m => ?_) ((update_of_ne (by decide) ..).trans (update_self ..))
  obtain ⟨b, u⟩ := formed.2.2.1 i m; simp only [List.mem_cons, not_or] at u
  rw [update_of_ne u.2.2.2.2.1, update_of_ne u.2.2.2.1, System.seen, if_neg u.1, if_neg u.2.1, if_neg u.2.2.1]; erw [if_pos b]
  rw [← e.2.2.2.2.2.1, ← e.2.2.1]; rfl
variable {T : Papers} {M : Meaning} {round total : ℚ≥0} {R : Ready} {k : Kept} {sealed : Bytes} {tag : Tag} (d : Bytes) (more : Data) (spans : ℕ) (room : Array ℕ) {inp}
  (h : prepared T true round total = some R) (s : (keptOf T R).sealedAll sealed = some k)
include h s
/-- The program cuts the packed seals as the verifier does. -/
theorem stamps_eq : let S := (T.laidAs d more spans room).reading M inp; let K := keptOf T R
    S.ownLength = K.ownLength ∧ (∀ guard, S.stampLength guard = (K.half guard).stampLength) ∧ ∀ guard, let x := S.stampAt S.ownLength guard sealed
      x.2 = (K.stamp guard sealed).drop 64 ∧ ((K.half guard).part.near.isSome → x.1.1 = (K.stamp guard sealed).take 64) := by
  intro S K
  obtain ⟨long, k₁, s₁, -⟩ := all_some s
  obtain ⟨_, _, _, -, -, ⟨-, -, z, -⟩, -⟩ := sealed_some s₁
  have front : K.batch.1.ops = S.steps false := (if_pos (by rw [show _ = _ from z]; rfl)).trans (Pair.ahead_ok ((prepared_safe (M := M) h).2.2.2 false)).1.ops
  have a : S.ownLength = K.ownLength := by rw [Kept.ownLength, front]; rfl
  have b guard : S.stampLength guard = (K.half guard).stampLength := by
    have e : (S.stack guard).once.near = (K.half guard).part.near := by cases guard <;> rfl
    simp only [Guarded.stampLength, Guarded.hasIndex, Programs.onceSizes, Half.stampLength, e]
    cases (K.half guard).part.near <;> rfl
  refine ⟨a, b, fun guard => ?_⟩
  have c : (sealed.drop (S.ownLength + bif guard then S.stampLength false else 0)).take (S.stampLength guard) = K.stamp guard sealed := by rw [a, b, b]; rfl
  refine ⟨congrArg _ c, fun near => (congrArg (List.takeD 64 · 0) c).trans (List.takeD_eq_take _ ?_)⟩
  obtain ⟨x, near⟩ := Option.isSome_iff_exists.1 near
  have l : (K.half guard).stampLength = 128 + 32 * x.1 := by rw [Half.stampLength, near]; rfl
  rw [Kept.stamp, List.length_take, List.length_drop, long]
  cases guard <;> simp only [K, Kept.stampStart, Kept.half, cond] at l ⊢ <;> omega
omit s in
/-- klv's test gives the form. -/
theorem formed_once (yes : (keptOf T R).formedOnce) : ((T.laidAs d more spans room).reading M inp).FormedOnce := by
  obtain ⟨-, -, A, -⟩ := prepared_safe (M := M) h
  obtain ⟨⟨u, -⟩, a, b⟩ := of_decide_eq_true yes
  replace u := of_decide_eq_true u
  refine ⟨fun guard near => ?_, u⟩
  cases guard
  · exact (fit_formed (T := T.laidAs d more spans room) (h := T.model) (A := R.model false) fits.2.1 (A false false) near (a near)).1
  · exact (fit_formed (T := T.laidAs d more spans room) (h := T.guard) (A := R.guard false) (fits (M := M) (inp := inp) |>.2.2.2 true) (A true false) near (b near)).1
omit h in
theorem all_formed : (keptOf T R).formedOnce := by
  obtain ⟨-, k₁, s₁, u, x, a, y, b, -⟩ := all_some s
  obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁
  exact decide_eq_true ⟨u, fun n => let ⟨_, n⟩ := Option.isSome_iff_exists.1 n; (half_sealed n a).1, fun n => let ⟨_, n⟩ := Option.isSome_iff_exists.1 n; (half_sealed n b).1⟩
omit h s in
theorem piece_eq (K : Kept) (guard) (a : ByteArray) : L (Entry.piece K guard a) = K.stamp guard (L a) := by simp [Entry.piece, Kept.stamp, L]
omit s in
/-- **The seals that klv takes are taken.** -/
theorem all_taken {a : ByteArray} (s : (keptOf T R).sealedAll (L a) = some k) (yes : Entry.sealsPass (keptOf T R) a) : let S := (T.laidAs d more spans room).reading M inp
    Check.at (hashBy true) (S.takePacked (bif · then T.guard.indexFrame else T.model.indexFrame) S.ownLength (L a)) = some () := by
  intro S
  obtain ⟨own, long, stamps⟩ := stamps_eq (M := M) (inp := inp) d more spans room h s
  obtain ⟨l, k₁, s₁, ⟨u, -⟩, x, p, y, q, -⟩ := all_some s
  obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁
  obtain ⟨-, -, A, -⟩ := prepared_safe (M := M) h
  simp only [Entry.sealsPass, told_eq, Bool.and_eq_true, Option.isSome_iff_exists, Option.filter_eq_some_iff] at yes
  obtain ⟨⟨⟨_, -, m⟩, _, -, g⟩, -⟩ := yes
  rw [← piece_eq] at p q; simp only [← piece_eq] at stamps
  have one : Check.at (hashBy true) (S.takeOnce (bif · then T.guard.indexFrame else T.model.indexFrame) false (S.stampAt S.ownLength false (L a))) = some () := by
    unfold Guarded.takeOnce; split; swap; · rfl
    rw [(stamps false).1]
    exact stamp_taken (T := T.laidAs d more spans room) (h := T.model) (A := R.model false) fits.2.1 (A false false) ‹_› p ((stamps false).2 ‹_›) m
  have two : Check.at (hashBy true) (S.takeOnce (bif · then T.guard.indexFrame else T.model.indexFrame) true (S.stampAt S.ownLength true (L a))) = some () := by
    unfold Guarded.takeOnce; split; swap; · rfl
    rw [(stamps true).1]
    exact stamp_taken (T := T.laidAs d more spans room) (S := S.safe) (h := T.guard) (A := R.guard false) ⟨rfl, rfl, rfl, rfl, fun l => by cases l <;> rfl, rfl, rfl⟩ (A true false) ‹_› q ((stamps true).2 ‹_›) g
  rw [Guarded.takePacked, Check.at_bind, Check.at_guard, if_pos (by rw [l, own, long, long]; rfl), Option.bind_some, Check.at_bind, one, Option.bind_some, two]
variable (hin : inp = T.terms.packedInputs (F := Z) spans room T.own) (log : Bool) (named : let own := sealed.take (keptOf T R).ownLength; tag.1 = sealId T.indexFrame own ++ (own.drop 32).take 32)
  (few : ∀ i ∉ T.lists.map (·.1), more.lookup i = none) (U : ServiceTypes) (proof : U.Package → ProofFiles) (c c' : Commitment) (f : Shared) (later : Option ByteArray × Option ByteArray) (frames : Bool → Bytes)
include hin named few
theorem found_all {d' b} (first : d = T.describe ++ b ∧ d' = k.papers.describe ++ b) (long : 32 ≤ (sealed.take (keptOf T R).ownLength).length) (x) :
    let S := (T.laidAs d more spans room).reading M inp; let Y := S.outer frames T.describe.length T.indexFrame U proof
    Check.at (hashBy true) (Y.inner.take ((), tag) (Y.own () sealed)) = some () → Check.at (hashBy true) (Y.take () sealed) = some () →
    (Check.at (hashBy true) (Y.batch (c, c') (((), tag), sealed, f.files c' x, later.1.map L, later.2.map L))).map (Prod.map id (meant S () fun b => (S.final b).checks)) =
    ((k.heads log c c' f later false).map k.papers.rooted).bind fun q => File.batch (blake true) (Hash.drawn true) d' q.1 q.2 (online (k.papers.laidAs d' more spans room) true log k.batch) f.batch := by
  intro S Y taken taken'
  rw [Outer.batch, Outer.front, Check.at_bind, Check.at_bind, taken, Option.bind_some, Check.at_bind, taken', Option.bind_some]
  obtain ⟨own, -, stamps⟩ := stamps_eq (M := M) (inp := inp) d more spans room h s
  obtain ⟨-, k₁, s₁, -, ⟨u, u'⟩, su, ⟨v, v'⟩, sv, rfl⟩ := all_some s
  have e : Y.own () sealed = sealed.take (keptOf T R).ownLength := congrArg (List.take · sealed) own
  dsimp only; rw [e]; generalize sealed.take (keptOf T R).ownLength = mine at s₁ named long
  have o := online_sealed (M := M) d more spans room hin log h s₁ named few d' T.describe.length
  obtain ⟨q, _, _, sizes, -, -, -, rfl⟩ := sealed_some s₁
  obtain ⟨-, -, A, B⟩ := prepared_safe (M := M) h
  have size : S.indexSizes = q := by rw [Pair.indexSizes, Pair.defined, show S.steps false = _ from (Pair.ahead_ok (B false)).1.ops.symm]; exact congrArg (Option.getD · _) sizes
  obtain ⟨m, g⟩ := heads_eq (T := T.laidAs d more spans room) (M := M) (inp := inp) log true h c c' f later
  let V : Papers := { T.slim.sealed (sealId T.indexFrame mine ++ (mine.drop 32).take 32) (mine.take 32) q.1 q.2.2 with model := u, guard := v }
  replace m := half_heads (T := T.laidAs d more spans room) (V := V) (h := T.model) (I := {}) (A := R.model false) (link := R.model true) (h' := u) (B := u') (stamp := (keptOf T R).stamp false sealed) log (guard := false)
    (string := (drawString T.index.pieces).evaluate (hashBy true)) (S₀ := S.stack false) (Q := S.stackAt false) (show Fits _ S.model _ _ from fits.2.1) rfl (A false false) (A false true) su ⟨rfl, rfl, rfl⟩ (stamps false).2 c f.weights later.1 f.names m ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  replace g := half_heads (T := T.laidAs d more spans room) (V := V) (h := T.guard) (I := T.index) (A := R.guard false) (link := R.guard true) (h' := v) (B := v') (stamp := (keptOf T R).stamp true sealed) log (guard := true)
    (string := (drawString T.index.pieces).evaluate (hashBy true)) (S₀ := S.stack true) (Q := S.stackAt true) (show Fits _ (S.at _).safe _ _ from fits.2.2.2 true) rfl (A true false) (A true true) sv ⟨rfl, rfl, rfl⟩ (stamps true).2 c' f.guardWeights later.2 f.guardNames g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← (stamps false).1] at m; rw [← (stamps true).1] at g
  have key := File.outer_eq (C := Hash.drawn true) (model := (S.model.scheme.dress S.model.schemeLayout).salted) (guard := (S.indexScheme.dress S.guardLayout).salted) (configuration := (S.tagged T.describe.length).describe ((), tag)) (slots := T.slots)
    (tests := meant S () fun b => (S.final b).checks) (pieces := T.index.pieces) (rounds := turns (S.tagged T.describe.length) ((), tag)) (masks := 16 * volume T.maskShape) (masks' := 16 * volume T.maskShape) (cs := (c, c')) (later := (later.1.map L, later.2.map L)) (g := f.files c' x)
    (J := S.onceAtPacked S.ownLength sealed) (blake_eq true) (coin_eq true) ⟨indexWord, indexShape S.indexSizes.1 S.indexSizes.2.2, mine.take 32, (S.key T.describe.length U proof ((), tag) mine).rounds⟩ (fun _ _ _ => o ..) rfl rfl m g
  refine key.trans ?_
  replace first : (S.tagged T.describe.length).describe ((), tag) = d' := by
    show d.take _ ++ tag.1 ++ d.drop _ = _; rw [first.1, first.2, List.take_left, List.drop_left, named]; rfl
  have root : littleEndian 32 (number (mine.take 32)) = mine.take 32 := by have := le_ofLE_self (mine.take 32); rwa [List.length_take_of_le long] at this
  rw [first, size, ← root]
  obtain ⟨_, _, _, rfl⟩ := half_shape su; obtain ⟨_, _, _, rfl⟩ := half_shape sv
  simp only [Kept.heads, told_eq, Bool.false_eq_true, if_false, if_true, Option.bind_assoc, Option.bind_map, Option.map_bind, comp_def, Option.map_map]
  refine congrArg₂ Option.bind (by simp only [V, root]; rfl) (funext fun a => congrArg₂ Option.bind (by simp only [V, root]; rfl) (funext fun b => ?_))
  rw [root]; exact congrArg₂ (fun r z => File.batch _ _ d' a { b with roots := b.roots ++ r } z _) (congrArg (fun r => [(_, _, r)]) root.symm) rfl
end KL.Klv
