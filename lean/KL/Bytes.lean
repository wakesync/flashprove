-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bytes.lean. -/
import KL.Kernel
import KL.Algebra
import KL.Codes
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {M : List ℕ → ZMod p}
theorem clip_in {F : Type} [Field F] {shape l : List ℕ} (x : List ℕ → F) (h : In l shape) : clip shape x l = x l := if_pos h
theorem clip_congr {F : Type} [Field F] {shape : List ℕ} {x y : List ℕ → F} (h : ∀ l, In l shape → x l = y l) : clip shape x = clip shape y :=
  funext fun l => by unfold clip; split <;> simp_all
theorem clip_clip {F : Type} [Field F] (shape : List ℕ) (x : List ℕ → F) : clip shape (clip shape x) = clip shape x := clip_congr fun _ => clip_in x
theorem In.two {a b : ℕ} {l : List ℕ} (h : In l [a, b]) : ∃ i ≤ a, ∃ j ≤ b, l = [i, j] := by
  rcases h with _ | ⟨hi, _ | ⟨hj, _ | _⟩⟩; exact ⟨_, hi, _, hj, rfl⟩
theorem In.pair {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) : In [i, j] [a, b] := .cons hi (.cons hj .nil)
theorem In.single {a i : ℕ} (hi : i ≤ a) : In [i] [a] := .cons hi .nil
theorem Claim.check_iff {c : Claim} (hp : c.pending = []) (hk : ∀ k ∈ names c.terms, k.1 < now) : c.check σ ρ ↔ c.Holds σ ρ now := by
  have key (e : Env) : sumT σ (envAt (c.terms.flatMap Term.free).dedup ((c.terms.flatMap Term.free).dedup.map e)) c.terms ρ = sumT σ e c.terms ρ :=
    sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun t ht v hv => envAt_map e (List.mem_dedup.2 (List.mem_flatMap.2 ⟨t, ht, hv⟩))
  rw [Claim.holds_closed fun k h => .inl (hk k h), hp]
  simp only [Claim.check, List.all_eq_true, mem_box, decide_eq_true_eq, cube]
  refine ⟨fun h e he => key e ▸ h _ (In.env he _), fun h l hl => ?_⟩
  obtain ⟨e, he, rfl, -⟩ := In.exists_env (List.nodup_dedup _) hl ok_zero
  exact (key e).trans (h e he)
theorem littleEndian_length (k n : ℕ) : (littleEndian k n).length = k := by simp [littleEndian]
theorem chunks_length {α β : Type} {k : ℕ} {f : α → List β} (h : ∀ a, (f a).length = k) (L : List α) : (L.flatMap f).length = k * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; ring
theorem chunk_at {α β : Type} {k : ℕ} {f : α → List β} (h : ∀ a, (f a).length = k) (more : List β) {a : α} :
    ∀ (L : List α) (i : ℕ), L[i]? = some a → ((L.flatMap f ++ more).drop (k * i)).take k = f a
  | [], _, g => by simp at g
  | b :: L, 0, g => by
    obtain rfl : b = a := by simpa using g
    simp only [List.flatMap_cons, mul_zero, List.drop_zero, List.append_assoc]
    exact List.take_left' (h b)
  | b :: L, i + 1, g => by
    rw [List.flatMap_cons, List.append_assoc, mul_add, mul_one, add_comm, ← List.drop_drop, List.drop_left' (h b)]
    exact chunk_at h more L i (by simpa using g)
theorem writeLeaf_length (shape : List ℕ) (x : List ℕ → ZMod p) : (writeLeaf shape x).length = 16 * volume shape := by
  rw [writeLeaf, chunks_length fun _ => littleEndian_length _ _, box_length]
theorem readLeaf_append (shape : List ℕ) (x : List ℕ → ZMod p) (more : Bytes) : readLeaf shape (writeLeaf shape x ++ more) = clip shape x := by
  refine clip_congr fun l hl => ?_
  have spelled : number (littleEndian 16 (x l).val) = (x l).val % 256 ^ 16 := HashCore.ofLE_le _ _
  have := Big.high (p := p)
  have := ZMod.val_lt (x l)
  rw [writeLeaf, chunk_at (fun _ => littleEndian_length _ _) more _ _ (box_flat hl), spelled, Nat.mod_eq_of_lt (by omega), ZMod.natCast_zmod_val]
theorem readLeaf_writeLeaf (shape : List ℕ) (x : List ℕ → ZMod p) : readLeaf shape (writeLeaf shape x) = clip shape x := by
  simpa using readLeaf_append shape x []
theorem column_length {rows : ℕ} (h : 0 < rows) (f : List ℕ → ZMod p) (i : ℕ) : (column rows f i).length = 16 * rows := by
  rw [column, writeLeaf_length]; simp [volume]; omega
theorem oracleLeaf_columns {n : ℕ} (h : 0 < n) (rows : ℕ) (f : List ℕ → ZMod p) :
    oracleLeaf n rows ((List.range n).map (column rows f)) = clip [n - 1, rows - 1] f := by
  refine clip_congr fun l hl => ?_
  obtain ⟨i, hi, j, hj, rfl⟩ := hl.two
  have : i < n := by omega
  simp [this, column, readLeaf_writeLeaf, clip_in _ (In.single hj)]
theorem placeOf_lt {n : ℕ} (h : 0 < n) (s : ℕ) : placeOf M n s < n := by
  unfold placeOf
  cases g : (List.range n).find? fun i => M [s, i] ≠ 0 with
  | none => exact h
  | some i => exact List.mem_range.1 (List.mem_of_find?_eq_some g)
theorem placeOf_hot {t n s : ℕ} (h : oneHotF M t n) (hs : s < t) : placeOf M n s < n ∧ ∀ i, M [s, i] = if i = placeOf M n s then 1 else 0 := by
  obtain ⟨i, hi, h⟩ := h s hs
  obtain rfl : placeOf M n s = i := by
    unfold placeOf
    cases g : (List.range n).find? fun i => M [s, i] ≠ 0 with
    | none => simpa [h] using List.find?_eq_none.1 g i (List.mem_range.2 hi)
    | some j => simpa [h] using List.find?_some g
  exact ⟨hi, h⟩
theorem placesOf_lt {t n : ℕ} (h : 0 < n) : ∀ i ∈ placesOf M t n, i < n := fun i hi => by
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hi)
  exact placeOf_lt h s
theorem mapM_eq {α β : Type} {f : α → Option β} (d : β) : ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
    l' = l.map (fun a => (f a).getD d) ∧ ∀ a ∈ l, (f a).isSome
  | [], _, h => by simp_all
  | a :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, r, hr, rfl⟩ := h
    have := mapM_eq d hr
    exact ⟨by simp [hb, this.1], by simpa [hb] using this.2⟩
theorem columnsLeaf_map (w s i r : ℕ) (g : ℕ → Bytes) : columnsLeaf w M (s + 1) (i + 1) (r + 1) ((placesOf M (s + 1) (i + 1)).map g) =
    clip [s, r] fun l => readAt w [r] (g (placeOf M (i + 1) (l.headD 0))) l.tail := by
  refine clip_congr fun l hl => ?_
  obtain ⟨a, ha, j, hj, rfl⟩ := hl.two
  have mem : placeOf M (i + 1) a ∈ placesOf M (s + 1) (i + 1) := List.mem_dedup.2 (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le ha)))
  simp [List.getElem?_idxOf mem]
/-- The columns that a query finds in an oracle, against act. -/
theorem columnsLeaf_oracle {w s i r f : ℕ} {oracles : List (ℕ × Oracle)} {word found} (hw : oracles.lookup f = some word)
    (h : answers oracles [f] (placesOf M (s + 1) (i + 1)) = some found) : columnsLeaf w M (s + 1) (i + 1) (r + 1) (found.headD []) =
      clip [s, r] fun l => oracleAt w (i + 1) (r + 1) word (placeOf M (i + 1) (l.headD 0) :: l.tail) := by
  have hw' : @List.lookup _ _ instBEqOfDecidableEq f oracles = some word := by convert hw
  simp only [answers, List.mapM_cons, List.mapM_nil, hw', Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨b, hb, rfl⟩ := h
  rw [List.headD_cons, (mapM_eq [] hb).1, columnsLeaf_map]
  refine clip_congr fun l hl => ?_
  obtain ⟨a, ha, j, hj, rfl⟩ := hl.two
  have := placeOf_lt (M := M) (n := i + 1) i.succ_pos a
  simp only [List.headD_cons, List.tail_cons]
  rw [oracleAt, clip_in _ (In.pair (by omega) (by omega))]
  simp
theorem mem_of_lookup {β : Type} {i : ℕ} {b : β} {l : List (ℕ × β)} (h : l.lookup i = some b) : (i, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp
theorem lookup_of_mem {β : Type} : ∀ {l : List (ℕ × β)}, (l.map (·.1)).Nodup → ∀ {q}, q ∈ l → l.lookup q.1 = some q.2
  | (a, b) :: l, hn, q, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have : (q.1 == a) = false := by simpa using fun e : q.1 = a => hn.1 (List.mem_map.2 ⟨q, h, e⟩)
      rw [List.lookup_cons, this]; exact lookup_of_mem hn.2 h
variable {G : Ground p} {raw : Raw} {made : List (ℕ × ℕ × Made)}
theorem make_old {i : ℕ} (h : i ∉ made.map (·.1)) : make G raw made σ i = σ i := by
  unfold make
  cases g : made.lookup i with
  | none => rfl
  | some q => exact absurd (List.mem_map_of_mem (mem_of_lookup g)) h
theorem make_lookup {i : ℕ} {q} (h : made.lookup i = some q) : make G raw made σ i = q.2.val G.gen (raw q.1) := by rw [make, h]; rfl
theorem make_new (hn : (made.map (·.1)).Nodup) {q} (h : q ∈ made) : make G raw made σ q.1 = q.2.2.val G.gen (raw q.2.1) := make_lookup (lookup_of_mem hn h)
end KL
