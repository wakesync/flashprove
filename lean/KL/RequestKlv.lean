-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestKlv.lean: the verifier of requests. A request has its revealed bits, and the client's part of the proof has their opening. The batch is checked once. -/
import KL.OnceKlv
namespace KL.Klv
open KL.File KL.Hash KL.Act HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- A request that is given by its commitment alone, which lies in a slot of the batch: the bits, and what opens them. -/
structure Veiled where
  (slot bits : ℕ) (opening : ByteArray)
/-- A request with prompt, reply and receipt, its bits, and what opens them. -/
structure Asked where
  (client : Client) (bits : ℕ) (opening : ByteArray)
/-- The receipt names the slot. -/
def Asked.veiled (x : Asked) : Veiled := ⟨number (((L x.client.2.2).drop 1).take 4), x.bits, x.opening⟩
/-- What a batch that passes leaves for its requests. -/
abbrev Found := Option (Papers × Bytes × Tests ℕ)
abbrev Verdicts := List Bool × List Bool
/-- **The opening lies at the slot and shows these bits.** -/
def opens (found : Found) (x : Veiled) : Bool := found.any fun q => shownBits (blake true) q.1.slots (16 * volume q.1.maskShape) q.2 x.opening = some (x.slot, x.bits)
/-- **A request passes**: its score is listed, its receipt passes, and its bits open at the receipt's slot. -/
def takes (found : Found) (x : Asked) : Bool :=
  found.any (fun q => q.1.allows x.client.1 && (receipt (blake true) q.1.slots (16 * volume q.1.maskShape) q.2 x.client.1 x.client.2.1 x.client.2.2).isSome) && opens found x.veiled
def verdicts (found : Found) (asked : List Asked) (veiled : List Veiled) : Verdicts :=
  ((asked.map fun x => Task.spawn fun _ => takes found x).map (·.get), (veiled.map fun x => Task.spawn fun _ => opens found x).map (·.get))
def noToAll (asked : List Asked) (veiled : List Veiled) : Verdicts := (asked.map fun _ => false, veiled.map fun _ => false)
theorem verdicts_eq (found asked veiled) : verdicts found asked veiled = (asked.map (takes found), veiled.map (opens found)) := Prod.ext List.map_map List.map_map
def Papers.seatedBy (T : Papers) : Option ByteArray → Papers | none => { T with spans := 1, room := #[] } | some b => T.under b
/-- The batch's proof, under the root of the index. -/
def batchOn (T : Papers) (heads : Link ℕ × Link ℕ) (rounds : Papers → Bytes → Bytes → Bytes → Q ℕ (Tests ℕ)) (proof : ByteArray) (layout : Option ByteArray) : Found :=
  if T.lists.isEmpty = layout.isNone ∧ layout.all (T.Fits ·) then let S := T.seatedBy layout; let h := T.rooted heads
    (told "batch" <| File.batch (blake true) (Hash.drawn true) S.describe h.1 h.2 (rounds S) proof).map (S, ·) else none
variable (log : Bool)
/-- **The verifier**, on a kept file with its seals and on a held one. -/
def verifyKept (o : Option (Kept × Option (Link ℕ × Link ℕ))) (proof : ByteArray) (layout : Option ByteArray) (asked : List Asked) (veiled : List Veiled) : Verdicts :=
  verdicts ((shutAll o).bind fun q => q.2.bind fun h => batchOn q.1.papers h (online · true log q.1.batch) proof layout) asked veiled
def verifyHeld (o : Option Thin) (proof : ByteArray) (layout : Option ByteArray) (asked : List Asked) (veiled : List Veiled) : Verdicts :=
  verdicts ((shutHeld o).bind fun t => batchOn t.papers t.heads (brisk log · t.batch) proof layout) asked veiled

/-- The same from the two steps, the check of receipts and that of openings, one request a call. -/
def byCalls (allows : List Token → Bool) (run : List Client → List ByteArray → List Bool × Option (List (ℕ × ℕ))) (asked : List Asked) (veiled : List Veiled) : Verdicts :=
  let opens (all) (x : Veiled) : Bool := (run all [x.opening]).2.bind (·.lookup x.slot) = some x.bits
  (asked.map fun x => (allows x.client.1 && (run [x.client] [x.opening]).1.getD 0 false) && opens [x.client] x.veiled, veiled.map (opens []))
theorem report_slots {H masks f} {q : Bytes × Tests ℕ} : shownBits H 0 masks q f = none := by
  simp [shownBits, pathL, paths, whole, bind, StateT.bind, guard, failure, StateT.failure]
theorem verdicts_calls (S : Papers) (found asked veiled) : verdicts (Option.map (S, ·) found) asked veiled =
    byCalls S.allows (fun all evidence => (clients S true found all, @readingsBy S ⟨false⟩ found evidence)) asked veiled := by
  have one x : opens (Option.map (S, ·) found) x = decide ((@readingsBy S ⟨false⟩ found [x.opening]).bind (·.lookup x.slot) = some x.bits) := by
    obtain _ | q := found; · rfl
    simp only [opens, readingsBy, Option.map_some, Option.any_some, cond, Option.bind_some, List.length_singleton, List.mapM_cons, List.mapM_nil, decide_eq_decide]
    split; swap; · rw [show S.slots = 0 by omega, report_slots]; simp
    rcases shownBits _ _ _ q x.opening with _ | ⟨s, v⟩; · simp
    by_cases e : x.slot = s
    · simp [e]
    · simp [List.lookup, beq_false_of_ne e, Ne.symm e]
  rw [verdicts_eq, byCalls]
  refine Prod.ext (List.map_congr_left fun x _ => ?_) (List.map_congr_left fun x _ => one x)
  rw [takes, one]; cases found <;> simp [clients, Task.spawn]
theorem byCalls_yes {allows run asked veiled x} (yes : (x, true) ∈ List.zip asked (byCalls allows run asked veiled).1) : let said := run [x.client] [x.opening]
    allows x.client.1 ∧ said.1.getD 0 false ∧ said.2.bind (·.lookup x.veiled.slot) = some x.bits := by
  rw [byCalls, ← List.map_id asked, List.map_map, List.zip_map'] at yes; obtain ⟨_, -, e⟩ := List.mem_map.1 yes
  obtain ⟨rfl, e⟩ := Prod.mk.inj e; simpa [and_assoc, Asked.veiled] using e
theorem byCalls_no (allows asked veiled) : byCalls allows (fun all _ => (all.map fun _ => false, none)) asked veiled = noToAll asked veiled := by simp [byCalls, noToAll]
theorem verdicts_none (asked veiled) : verdicts none asked veiled = noToAll asked veiled := verdicts_eq ..
theorem allows_seated (T : Papers) (layout) : (T.seatedBy layout).allows = T.allows := by cases layout <;> rfl
/-- **Each request is answered as by calls of its own.** -/
theorem verifyKept_eq (o proof layout) : verifyKept log o proof layout = byCalls (fun x => o.any (·.1.papers.allows x)) (@onSealed ⟨false⟩ log (shutAll o) proof layout) := by
  funext asked veiled; unfold verifyKept onSealed onOpened
  rcases e : shutAll o with _ | ⟨k, h⟩; · exact (verdicts_none ..).trans (byCalls_no ..).symm
  obtain rfl : o = some (k, h) := (Option.filter_eq_some_iff.1 (Option.filter_eq_some_iff.1 e).1).1
  simp only [Option.bind_some, Option.map_some, Option.filter_some, Option.any_some, batchOn, decide_eq_true_eq]
  by_cases a : k.papers.lists.isEmpty = layout.isNone; swap
  · simp only [a, false_and, if_false, Option.bind_fun_none]; exact (verdicts_none ..).trans (byCalls_no ..).symm
  simp only [a, true_and, if_true]
  rw [← allows_seated k.papers layout]
  cases layout <;> refine .trans (congrArg (verdicts · asked veiled) ?_) (verdicts_calls _ _ asked veiled) <;> cases h <;> split <;> rfl
theorem verifyHeld_eq (o proof layout) : verifyHeld log o proof layout = byCalls (fun x => o.any (·.papers.allows x)) (@onSealedHeld ⟨false⟩ log (shutHeld o) proof layout) := by
  funext asked veiled; unfold verifyHeld onSealedHeld onHeld
  rcases e : shutHeld o with _ | t; · exact (verdicts_none ..).trans (byCalls_no ..).symm
  obtain rfl : o = some t := (Option.filter_eq_some_iff.1 e).1
  simp only [Option.bind_some, Option.map_some, Option.filter_some, Option.any_some, batchOn, decide_eq_true_eq]
  by_cases a : t.papers.lists.isEmpty = layout.isNone; swap
  · simp only [a, false_and, if_false]; exact (verdicts_none ..).trans (byCalls_no ..).symm
  simp only [a, true_and, if_true]
  rw [← allows_seated t.papers layout]
  cases layout <;> refine .trans (congrArg (verdicts · asked veiled) ?_) (verdicts_calls _ _ asked veiled) <;> split <;> rfl
end KL.Klv
