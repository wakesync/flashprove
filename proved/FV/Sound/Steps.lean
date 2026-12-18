-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Each step of Op/Step.lean is a step of KL.File.Q.run. -/
import FV.Op.Step
import KL.ActOk
namespace FV.Op.Step
open KL KL.File FlashProve.Compiler
open KL.Hash (blake drawn)
open Quick.Run (L L_toByteArray toByteArray_L L_inj L_length L_append)

variable {α : Type} {proof : Bytes} {t u : FV.Transcript} {roots : List (ℕ × TreeShape × Bytes)} {result : α × ℕ}

/-- From the transcript t on, any program of klv's that has the rounds R accepts with this value, and ends at this position. -/
def Accepts (proof : Bytes) (R : Rounds ℕ α) (t : FV.Transcript) (roots : List (ℕ × TreeShape × Bytes)) (result : α × ℕ) : Prop :=
  ∀ q : Q ℕ α, q.rounds = R →
    q.run (blake true) (drawn true) proof.toByteArray t.state.toByteArray (pending proof t).toByteArray roots t.pos = some result

theorem pending_none (state pos got) : (pending proof ⟨state, pos, pos, got⟩).toByteArray = .empty := by simp [pending, part]
theorem chain_array (state label data) : (chain state label data).toByteArray = File.chain (blake true) state.toByteArray label data.toByteArray :=
  toByteArray_L _
theorem flushed_array : File.flush (blake true) t.state.toByteArray (pending proof t).toByteArray = (flushed proof t).toByteArray := by
  simp only [File.flush, flushed, ← L_length, L_toByteArray, List.length_eq_zero_iff, apply_ite List.toByteArray, chain_array]
theorem bind_of {β γ : Type} {x : File.Cur β} {k : β → File.Cur γ} {o r o'} (e : x o = some (r, o')) : (x >>= k) o = k r o' := by
  simp only [Bind.bind, StateT.bind, e]; rfl
theorem take_part {pos n} (room : pos + n ≤ proof.length) : File.take proof.toByteArray n pos = some ((part proof pos n).toByteArray, pos + n) := by
  rw [File.take, if_pos (by rw [← L_length, L_toByteArray]; omega)]
  exact congrArg (fun x => some (x, _)) (L_inj (by rw [L_cut, L_toByteArray, L_toByteArray, part]))

attribute [local irreducible] blake File.chain chain flushed

theorem Accepts.accept (a : α) : Accepts proof (.accept a) t roots (a, t.pos) := fun q e => by
  cases q <;> cases e; rfl

theorem Accepts.send {n} {next : Bytes → Rounds ℕ α} (step : send proof n t = some u) (h : Accepts proof (next u.got) u roots result) :
    Accepts proof (.message n next) t roots result := fun q e => by
  obtain ⟨⟨order, room⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 step
  cases q <;> cases e
  rw [Q.run, bind_of (take_part room), ← h _ rfl]
  congr 1
  refine L_inj ?_
  simp only [L_append, L_toByteArray, pending, part]
  rw [show t.pos + n - t.first = t.pos - t.first + n by omega, List.take_add, List.drop_drop, Nat.add_sub_cancel' order]

theorem Accepts.commit {id shape} {next : Rounds ℕ α} (step : commit proof t = some u) (h : Accepts proof next u ((id, shape, u.got) :: roots) result) :
    Accepts proof (.oracle id shape next) t roots result := fun q e => by
  obtain ⟨room, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 step
  cases q <;> cases e
  rw [Q.run, bind_of (take_part room), ← h _ rfl, pending_none, chain_array, flushed_array, L_toByteArray]

theorem Accepts.work {bits} {next : Rounds ℕ α} (step : work proof bits t = some u) (h : Accepts proof next u roots result) :
    Accepts proof (.work bits next) t roots result := fun q e => by
  obtain ⟨⟨room, done⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 step
  cases q <;> cases e
  simp only [Q.run]
  rw [bind_of (take_part room), ← h _ rfl, pending_none, chain_array, flushed_array, guard, if_pos, pure_bind]
  rw [worked_iff, KL.Hash.blake_eq, Quick.Run.L_hIn, L_append, L_append, L_toByteArray, L_toByteArray, ← hashL_eq (KL.Hash.blake_eq true),
    Quick.Run.L_room, List.nil_append, ← tagged_eq]
  exact done

/-- The strings of a draw. -/
noncomputable def strings (seed : Bytes) (count : ℕ) : List Bytes := (List.range count).map fun i => (Cell.value seed (.place i)).evaluate (KL.Hash.hashBy true)
theorem number_strings (seed count i) : number ((strings seed count).getD i []) = (drawn true seed.toByteArray count).num i := by
  rw [show (drawn true seed.toByteArray count).num i = _ from KL.Hash.coin_eq .., L_toByteArray]
  split <;> simp [strings, number, *]

theorem Accepts.draw {count} {next : List Bytes → Rounds ℕ α} (step : draw proof t = some u) (h : Accepts proof (next (strings u.got count)) u roots result) :
    Accepts proof (.draw ((List.range count).map .place) next) t roots result := fun q e => by
  cases step
  cases q <;> try cases e
  rename_i count' next'
  obtain ⟨same, rfl⟩ := Rounds.draw.inj e
  obtain rfl : count' = count := by simpa using congrArg List.length same
  simp only [Q.run]
  rw [← h (next' (drawn true (flushed proof t).toByteArray count')), pending_none, chain_array, flushed_array, List.toByteArray_nil]
  exact congrArg (fun c => (next' c).rounds) (Drawn.ext (funext fun i => (number_strings ..).symm))

theorem Accepts.query {f shape root places size} (listed : roots.lookup f = some (shape, root)) (step : query proof shape root places size t = some u) :
    ∃ found, (∀ c ∈ columns places size found, c.length = size) ∧ u.got = (columns places size found).flatten ∧
      ∀ {α : Type} {next : List (List Bytes) → Rounds ℕ α} {result}, Accepts proof (next [found]) u roots result →
        Accepts proof (.query [f] places.dedup false next) t roots result := by
  obtain ⟨⟨found, pos⟩, opened, step⟩ := Option.bind_eq_some_iff.1 step
  obtain ⟨whole, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 step
  refine ⟨_, whole, rfl, fun h q e => ?_⟩
  cases q <;> cases e
  simp only [Q.run, List.mapM_cons, List.mapM_nil, listed, bind_assoc, pure_bind]
  rw [bind_of opened, ← h _ rfl, pending_none, flushed_array]
  simp only [List.map_cons, List.map_nil, List.map_map, Function.comp_def, toByteArray_L, List.map_id']

/-! ## The leaf that a query makes -/

theorem drop_flatten {size : ℕ} : ∀ {l : List Bytes} {q c}, (∀ c ∈ l, c.length = size) → l[q]? = some c → ∃ rest, l.flatten.drop (size * q) = c ++ rest
  | _ :: l, 0, _, _, e => by cases e; exact ⟨l.flatten, rfl⟩
  | d :: l, q + 1, c, h, e => by
    rw [List.forall_mem_cons] at h
    rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' h.1]
    exact drop_flatten h.2 e

theorem columns_leaf {w s n r found} {M : List ℕ → Z} (whole : ∀ c ∈ columns ((List.range (s + 1)).map (placeOf M n)) (w * (r + 1)) found, c.length = w * (r + 1)) :
    columnsLeaf w M (s + 1) n (r + 1) found = readAt w [s, r] (columns ((List.range (s + 1)).map (placeOf M n)) (w * (r + 1)) found).flatten := by
  refine funext fun l => if_ctx_congr .rfl (fun hl => ?_) fun _ => rfl
  rcases hl with _ | ⟨hq, _ | ⟨hj, _ | _⟩⟩
  rename_i q j
  obtain ⟨c, hc, rfl⟩ : ∃ c, (columns ((List.range (s + 1)).map (placeOf M n)) (w * (r + 1)) found)[q]? = some c ∧
      c = (found.getD ((placesOf M (s + 1) n).idxOf (placeOf M n q)) []).take (w * (r + 1)) :=
    ⟨_, by simp [columns, placesOf, List.getElem?_range (Nat.lt_succ_of_le hq)], rfl⟩
  obtain ⟨rest, e⟩ := drop_flatten whole hc
  have long := whole _ (List.mem_of_getElem? hc)
  have room : w * j + w ≤ w * (r + 1) := Nat.mul_le_mul_left w (Nat.succ_le_succ hj)
  rw [readAt, clip, if_pos (by simpa using hj), show w * flat [s, r] [q, j] = w * (r + 1) * q + w * j by simp [flat, volume]; ring, ← List.drop_drop, e,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), List.drop_take, List.take_take,
    min_eq_left (by omega)]
  simp [flat, volume]
end FV.Op.Step
