-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EntrySplit.lean: rooms share the large part of their kept files, so the one-time proofs are checked once for all. -/
import KL.Entry
import KL.KlvAlone
namespace KL.Entry
open KL.Klv KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- What the one-time proofs and links need. It refuses every batch. -/
def base (k : Kept) : Kept := let T := k.papers; let no : Ahead := ⟨.reject, [], [], 0, 0⟩
  { k with papers := ⟨T.model, T.guard, 0, 0, 0, 0, [], ⟨[], [], [], [], [], none, .shut⟩, [], ([], none), [], [], k.kinds, [], ⟨{ question := 0 }, 0, 0, 0⟩, 1, (T.lists.take 1).map fun _ => (0, false, #[]), #[], k.index, [], [], 0, 0⟩, batch := (no, no) }
/-- What batches need. The base's digest stands in the place of the IDs. -/
def bare (k : Kept) (mark : Bytes) : Thin := let x : Link ℕ := ⟨[], [], [], []⟩; { k.fused.thin (fun _ => false) (fun _ => false) (x, x) with ids := (mark, []) }
variable (text : Option String) (log : Bool) (c c' : Commitment) (f : Shared) (later : Option ByteArray × Option ByteArray) (build : String) (digest a digest' a' : ByteArray)
def baseNote (mark : Bytes) : String := s!"build {build}, base {hex mark}, {label none}, for hold= alone"
/-- **klv split**: a kept file for hold=, whose note names the digest of its parts, and the room's own part. -/
def split : Option (ByteArray × ByteArray) := let note := noteOf a
  (if fits none build note ∧ L (blake false a) = L digest then readKept a else none).bind fun k => let w := writeKept (base k); let mark := L (blake false w)
    let own := writeThin (bare k mark) ++ note.toUTF8; let b := w ++ (baseNote build mark).toUTF8
    if (readThin own = some (bare k mark) ∧ noteOf own 3 = note) ∧ readKept b = some (base k) ∧ noteOf b = baseNote build mark then some (b, own) else none
/-- **klv join**, of a room's own part and what was held of a base. -/
def join : Option ByteArray := let note := noteOf a 3
  (if fits text build note ∧ L (blake false a) = L digest then readThin a else none).bind fun t => (unheld c c' readThin digest' a').bind fun u =>
    let x := { t with ids := u.ids, heads := u.heads }; let b := writeThin x ++ note.toUTF8
    if noteOf a' 3 = baseNote build t.ids.1 ∧ readThin b = some x ∧ noteOf b 3 = note then some b else none
variable {text log c c' f later build a a'}
theorem base_heads (k : Kept) (plain) : (base k).heads log c c' f later plain = k.heads log c c' f later plain := by
  obtain ⟨a, b⟩ := k.tied_lean (T := (base k).papers) rfl log
  simp only [Kept.heads, if_true, if_false, Bool.false_eq_true]
  rw [← once_of (a _ _ (.head _)), ← once_of (b _ _ (.head _)), ← a _ _ (.tail _ (.head _)), ← b _ _ (.tail _ (.head _))]; rfl
attribute [local irreducible] noteOf blake readKept readThin writeThin writeKept fits baseNote Kept.fused in
/-- **It is the file that hold gives on the room's kept file**, unless two bases have one digest. -/
theorem join_eq {b own b' own' heads held} (room : split build (blake false a) a = some (b, own)) (other : split build (blake false a') a' = some (b', own'))
    (once : holding none log c c' f later build (blake false b') b' = some heads) (joined : join text c c' build (blake false own) own (blake false heads) heads = some held)
    (noCollision : noteOf b = noteOf b' → b = b') : holding text log c c' f later build (blake false a) a = some held := by
  unfold holding opening Klv.opened at once ⊢
  simp only [split, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at room other
  obtain ⟨k, ⟨-, r⟩, ⟨⟨p, n⟩, q, m⟩, e, e'⟩ := room; obtain ⟨k', -, ⟨-, q', -⟩, y, -⟩ := other; rw [e] at q m; rw [e'] at p n; rw [y] at q'
  generalize L (blake false (writeKept (base k))) = mark at p m; clear e e' y
  simp only [hold, q', if_true, Option.filter_eq_some_iff, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_some, Option.some.injEq, decide_eq_true_eq] at once
  obtain ⟨⟨_, ⟨-, rfl⟩, h, s, u, v⟩, w⟩ := once; rw [v] at u
  simp only [join, unheld, p, u, n, if_true, and_true, Option.filter_eq_some_iff, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at joined
  obtain ⟨_, ⟨fit, rfl⟩, _, ⟨rfl, -⟩, ⟨g, i, j⟩, rfl⟩ := joined
  obtain rfl := noCollision (m.trans (g.symm.trans w)); rw [← Option.some.inj (q.symm.trans q'), show (base k).papers.lists.isEmpty = k.papers.lists.isEmpty by simp only [base]; cases k.papers.lists <;> rfl] at s
  replace s : k.heads log c c' f later _ = some h := (base_heads ..).symm.trans s
  simp only [hold, fit, r, s, if_true, Option.map_some, Option.bind_some]
  exact Option.filter_eq_some_iff.2 ⟨if_pos i, decide_eq_true j⟩
theorem refused {V H C x y z a} : File.batch (V := V) H C x y z (fun _ _ _ => .reject) a = none := by
  have k {α β} (u : File.Cur α) {v : α → File.Cur β} (h : ∀ r o, v r o = none) (o) : (u >>= v) o = none := Option.bind_eq_none_iff.2 fun _ _ => h ..
  exact congrArg (Option.bind · _) (k _ (fun _ => k _ fun _ => k _ fun _ _ => rfl) 0)
attribute [local irreducible] noteOf blake readKept readThin writeThin writeKept fits baseNote Kept.fused Kept.heads File.batch in
/-- **The parts alone take no proof.** -/
theorem parts_refuse [SlotsRead] {b own d} (room : split build d a = some (b, own)) (proof layout all evidence) : onOpened log (opening text log c c' f later build (blake false b) b) proof layout all evidence = no all ∧
    held text c c' build (blake false own) own = none ∧ ∀ t, ∀ heads ∈ holding t log c c' f later build (blake false b) b, onHeld log (held text c c' build (blake false heads) heads) proof layout all evidence = no all := by
  simp only [split, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at room
  obtain ⟨k, -, ⟨⟨p, -⟩, q, -⟩, e, e'⟩ := room; rw [e] at q; rw [e'] at p
  have first (t) : onOpened log (opening t log c c' f later build (blake false b) b) proof layout all evidence = no all := by
    unfold opening Klv.opened onOpened; split <;> rename_i m; swap; rfl
    obtain ⟨m, -⟩ := Option.filter_eq_some_iff.1 m; rw [q, if_pos rfl] at m; cases (Option.ite_none_right_eq_some.1 m).2
    have this (S) : online S true log (base k).batch = fun _ _ _ => .reject := by funext o _ _; simp only [online, pick, base, ite_self]; rfl
    simp [this, refused, clients, readingsBy_none, no, Task.spawn]
  refine ⟨first _, ?_, fun t h m => ?_⟩ <;> unfold held <;> split <;> try rfl
  · unfold unheld; rw [if_pos rfl, p]; exact if_neg fun y => by simpa [bare] using congrArg (·.2.length) (of_decide_eq_true y)
  have e := (onThin_eq log c c' _ _ (Option.filter_eq_some_iff.1 m).1 proof layout all evidence).1
  unfold onThin at e; rw [e]; exact first t
end KL.Entry
