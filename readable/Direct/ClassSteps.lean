-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The steps of the commit proof of a class, for soundness and completeness alike. -/
import Prover.ClassProof
import Direct.CommitSteps
import Direct.NeatPlaces
import Direct.Mute
import Direct.Sane
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Products Once Model Menu
attribute [local irreducible] prime
variable [Setting] [M : Outline] {trees : List (ℕ × Readable.Tree)} {sets : List (String × Readable.Values)} {within : List (String × String)}
  {ids : Array Tensor.V} {x : Format.V} {θ : Tabs F} {points : List SetPoints.V} {tops : List Products.V}
local notation "c" => cardCount
omit M in
theorem WordBits.sane {areas} (h : WordBits areas within) : Sane := by
  have mem {name n} (k : InFile name n) : (name, firstOf name, n) ∈ Setting.parameters.words := by
    obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 k.1; simp [e]
  refine ⟨fun name n k => h.run (mem k) (by simp), fun _ name n k i lt => ?_⟩
  have named : ("pages" ++ name).startsWith "pages" := by simp
  have r : rangeOf _ = _ := if_pos (.inr named)
  obtain ⟨bits, -, two⟩ := nil_bitTests.1 (h.nil (mem k) r); have := sub_eq_zero.1 (two named i lt)
  obtain z | z := bits r (2 * i) (by dsimp only; omega) <;> simp only [z] at this ⊢
  exacts [⟨True, by simp, by simpa using this⟩, ⟨False, by simp, by simpa using this⟩]
variable (trees) in
abbrev labelled : List Area := (trees.map (·.2)).flatMap (·.areas.filter (·.tile > 0))
variable (ids x) in
structure Formal : Prop where
  members : ∀ m ∈ x.members, m.2.unit = none ∧ (m.1.reads = [x.advice] →
    ∃ rows line, m.1.kind = .weight x.advice m.1.part rows line ∧ M.cards ∣ volume (m.1.axes.take rows))
  sound : ∀ a ∈ x.rules ++ ids, a.Sound
  order : (x.members.toList.filter (·.1.reads = [x.advice])).map (·.1.part) = List.range x.parts
variable (trees sets within ids x) in
/-- With some advice, all holds just if the rows meet C. -/
def Suffices (C : Values → Prop) (u : Values) : Prop := ∀ θ, (∀ q ∈ trees, θ q.1 = q.2.tensor u) →
  (Neat (trees.map (·.2)) within (sets.lookup ·) u → Obtains ids x θ → C u) ∧ (C u → ∃ θ', (∀ i ≠ x.advice, θ' i = θ i) ∧ Obtains ids x θ')
variable (trees sets within) in
/-- For rows that have the words. -/
structure StatesTiled (stated : V (Array Tensor.V × Format.V)) (worded C : Values → Prop) : Prop where
  (quiet : Mute stated) (fine : ∀ q ∈ trees, q.2.Fine) (neat : ∀ u, worded u → C u → Neat (trees.map (·.2)) within (sets.lookup ·) u)
  makes : ∀ u, worded u → Sane → Makes stated fun y => Formal y.1 y.2 ∧ ∀ u, worded u → Suffices trees sets within y.1 y.2 C u
variable (trees sets x) in
def tiledOf : List Chunk := ((Format.oracles.V x).flatMap fun oracle => (trees.lookup oracle).toList.flatMap fun T =>
  T.areas.flatMap (chunks T oracle sets)).sortBy (·.member.roots ≥ ·.member.roots)
variable (trees sets x) in
def countedOf : List Counted.V := (tiledOf trees sets x).map Chunk.counted.V ++ (Format.reading.V x x.advice).map fun q => Atom.counted.V q.1 q.2
variable (trees sets x) in
/-- What the text requires. -/
def Demanded : Prop := ((∀ q ∈ sets, q.2 ∈ Format.sets.V x) ∧ ∀ q ∈ trees, q.1 ∈ Format.oracles.V x ∧ q.1 < x.advice ∧ q.2.tensors.length < 2 ^ 20) ∧
  (x.advice :: trees.map (·.1)).Nodup ∧ ∀ m ∈ countedOf trees sets x, m.oracle ∈ x.advice :: trees.map (·.1)
local notation "tiled" => tiledOf trees sets x
local notation "entries" => tiledEntries x tiled
local notation "members" => List.map Counted.V.toMember (countedOf trees sets x)
theorem lookup_tree (h : (trees.map (·.1)).Nodup) {i T} : trees.lookup i = some T ↔ (i, T) ∈ trees := by
  induction trees with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.nodup_cons] at h; rw [List.lookup_cons]; split <;> rename_i e
    · cases eq_of_beq e; simpa [Prod.ext_iff, eq_comm] using fun m => absurd (List.mem_map_of_mem (f := (·.1)) m) h.1
    · simp_all [Prod.ext_iff]
theorem Demanded.tabs (h : Demanded trees sets x) {u} (e : ∀ i ≠ x.advice, θ i = tiledTabs trees u i) : θ (x.advice + 1) = u ∧ ∀ q ∈ trees, θ q.1 = q.2.tensor u := by
  have n := List.nodup_cons.1 h.2.1
  refine ⟨(e _ (by omega)).trans ?_, fun q m => (e _ fun k => n.1 (k ▸ List.mem_map_of_mem m)).trans (by rw [tiledTabs, (lookup_tree n.2).2 m]; rfl)⟩
  rw [tiledTabs]; cases k : trees.lookup _; exacts [rfl, absurd (h.1.2 _ ((lookup_tree n.2).1 k)).2.1 (by simp)]
theorem Demanded.mem (h : Demanded trees sets x) {y} : y ∈ tiled ↔ ∃ q ∈ trees, ∃ a ∈ q.2.areas, y ∈ chunks q.2 q.1 sets a := by
  simp only [tiledOf, (List.sortBy_perm ..).mem_iff, List.mem_flatMap, Option.mem_toList, lookup_tree h.2.1.of_cons]
  exact ⟨fun ⟨_, _, _, m, k⟩ => ⟨_, m, k⟩, fun ⟨q, m, k⟩ => ⟨_, (h.1.2 q m).1, _, m, k⟩⟩
theorem forall_members {P : Counted.V → (ℕ → ℕ → ℕ → ℕ × List F) → Prop} : (∀ n m, (countedOf trees sets x)[n]? = some m → P m (entries θ n)) ↔
    (∀ y ∈ tiled, P (Chunk.counted.V y) fun card row i => (y.setAt (y.tile row)).elim (2 ^ 11, []) fun own =>
      ((Format.sets.V x).idxOf own, [y.area.inTile y.tree (θ (x.advice + 1)) card (y.tile row) i])) ∧
    ∀ q ∈ Format.reading.V x x.advice, P (Atom.counted.V q.1 q.2) fun card row i => ((Format.sets.V x).idxOf q.2, [q.1.inRow θ card row i]) := by
  unfold tiledEntries countedOf
  refine ⟨fun h => ⟨fun y m => ?_, fun q m => ?_⟩, fun ⟨a, b⟩ n m e => ?_⟩
  · obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem m; simpa [lt] using h n (Chunk.counted.V tiled[n]) (by simp [List.getElem?_append_left, lt])
  · obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem m; simpa [lt] using h (List.length tiled + n) _ (by simp [List.getElem?_append_right, lt])
  rw [List.getElem?_append, List.length_map] at e; split at e <;> obtain ⟨y, k, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ e)
  · simpa [k] using a _ (List.mem_of_getElem? k)
  · simpa [k, List.getElem?_eq_none (not_lt.1 ‹_›)] using b _ (List.mem_of_getElem? k)
theorem forall_bag {P : ℕ × List F → Prop} {l : List Counted.V} {e card} : (∀ q ∈ bagOf (l.map (·.toMember)) e card, P q) ↔ ∀ n m, l[n]? = some m →
    ∀ row < m.toMember.rows, ∀ i < m.toMember.columns, (e n card row i).2 ≠ [] → P (e n card row i) := by
  refine ⟨fun h n m k row a i b ne => ?_, fun h q m => ?_⟩
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 k
    exact h _ (mem_bagOf.2 ⟨⟨n, by simpa, row, by simpa [lt], i, by simpa [lt], rfl⟩, ne⟩)
  · obtain ⟨⟨n, lt, row, a, i, b, rfl⟩, ne⟩ := mem_bagOf.1 m; rw [List.length_map] at lt
    exact h n _ (List.getElem?_eq_getElem lt) row (by simpa [lt] using a) i (by simpa [lt] using b) ne
theorem rows_iff {w : Atom.V} {o rows line} {P : F → Prop} (k : w.kind = .weight o w.part rows line) (d : M.cards ∣ volume (w.axes.take rows)) :
    (∀ card < M.cards, ∀ row < (Atom.rowsOnCard.V w).1, ∀ i < (Atom.rowsOnCard.V w).2, P (w.inRow θ card row i)) ↔ ∀ n < volume w.axes, P (w.entry θ n) := by
  have size : volume w.axes = M.cards * (Atom.rowsOnCard.V w).1 * (Atom.rowsOnCard.V w).2 := by
    simp only [Atom.rowsOnCard.V]; rw [k]; dsimp only
    rw [Nat.mul_div_cancel' d, volume, volume, volume, ← List.prod_append, ← List.map_append, List.take_append_drop]
  refine size ▸ ⟨fun h n lt => ?_, fun h card hc _ a _ b => h _ (below (below hc a) b)⟩
  have a := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ lt)
  have := h _ (Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ a)) _ (Nat.mod_lt (n / (Atom.rowsOnCard.V w).2)
    (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt a))) _ (Nat.mod_lt n (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)))
  rwa [Atom.V.inRow, Nat.div_add_mod, Nat.div_add_mod] at this
theorem mem_reading {q o} : q ∈ Format.reading.V x o ↔ q ∈ x.members ∧ q.1.reads = [o] := by simp [Format.reading.V]
theorem mem_sets {q} (m : q ∈ x.members) : q.2 ∈ Format.sets.V x := List.mem_eraseDups.2 (List.mem_map_of_mem (Array.mem_toList_iff.2 m))
variable (trees sets within ids x) in
structure Primed : Prop extends Formal ids x where
  (asked : Demanded trees sets x) (fine : ∀ q ∈ trees, q.2.Fine) (bits : WordBits (labelled trees) within) (cards : c = M.cards)
namespace Primed
variable (h : Primed trees sets within ids x)
include h
theorem area {q a} (m : q ∈ trees) (k : a ∈ q.2.areas) : (a.tile > 0 → a.Labelled) ∧ a.tensors.length < prime :=
  ⟨fun p => h.bits.labels a (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, List.mem_filter.2 ⟨k, decide_eq_true p⟩⟩), by
    rw [(h.fine q m).on a k, List.length_map]; exact ((List.length_filter_le ..).trans_lt (h.asked.1.2 q m).2.2).trans (by unfold prime; decide)⟩
theorem tame {q} (m : q ∈ trees) : (Tree.kept.V q.2).Tame := ⟨(h.fine q m).fits, fun a k p => ((h.area m k).1 p).padded (h.area m k).2 p⟩
theorem chunk {y} (m : y ∈ tiled) : y.Fine ∧ y.One ∧ ∀ row < y.member.rows, ∀ own ∈ y.setAt (y.tile row), own ∈ Format.sets.V x := by
  obtain ⟨q, m, a, k, n⟩ := h.asked.mem.1 m; obtain ⟨f, e⟩ := (Chunk.mem_chunks (h.fine q m) k).1 y n
  have one : y.One := e ▸ fun t => marks_one (h.area m k).1 (h.area m k).2 ((List.nodup_flatMap.1 (h.fine q m).fits.2).1 a k)
  refine ⟨f, one, fun row lt own s => ?_⟩
  obtain ⟨i, s, -⟩ := (f.set_iff one (f.lt lt)).1 s; rw [e] at s
  obtain ⟨_, -, s⟩ := List.mem_map.1 (List.mem_of_getElem? s); obtain ⟨_, _, s, -⟩ := List.lookup_eq_some_iff.1 s
  exact h.asked.1.1 (_, own) (by rw [s]; simp; exact .inr (.inl rfl))
theorem set {own} (m : own ∈ Format.sets.V x) : let n := (Format.sets.V x).idxOf own
    n < (Format.sets.V x).length ∧ (Format.sets.V x)[n]! = ⟨own.least, own.most, none⟩ := by
  have := List.idxOf_lt_length_iff.2 m
  obtain ⟨q, k, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 m)
  exact ⟨this, by rw [getElem!_pos (Format.sets.V x) _ this, List.getElem_idxOf, ← (h.members q (Array.mem_toList_iff.1 k)).1]⟩
theorem fits (card) : (bagOf members (entries θ) card).Fits (Format.sets.V x) := by
  have one {own} (m : own ∈ Format.sets.V x) := (h.set m).imp_right fun e => (congrArg (max ·.width 1) e).symm
  refine forall_bag.2 ((forall_members (P := fun m e => ∀ row < m.toMember.rows, ∀ i < m.toMember.columns, let q := e card row i; q.2 ≠ [] →
    q.1 < (Format.sets.V x).length ∧ q.2.length = max (Format.sets.V x)[q.1]!.width 1)).2
    ⟨fun y m row lt i _ => ?_, fun q m _ _ _ _ _ => one (mem_sets (mem_reading.1 m).1)⟩)
  dsimp only; cases e : y.setAt (y.tile row); exacts [(absurd rfl ·), fun _ => one ((h.chunk m).2.2 row lt _ e)]
/-- All entries are listed just if rows and advice are in their ranges. -/
theorem listed : (∀ card < c, bagOf members (entries θ) card ⊆ allListed (Format.sets.V x)) ↔ (∀ q ∈ trees, q.2.Ranged (sets.lookup ·) (θ (x.advice + 1))) ∧
    ∀ m ∈ x.members, m.1.reads = [x.advice] → ∀ n < volume m.1.axes, Among m.2.least m.2.most (m.1.entry θ n) := by
  have one {own} (m : own ∈ Format.sets.V x) (y : F) : ((Format.sets.V x).idxOf own, [y]) ∈ allListed (Format.sets.V x) ↔ Among own.least own.most y := by
    rw [mem_allListed, (h.set m).2, and_iff_right (h.set m).1]
    refine ⟨fun ⟨r, a, e⟩ => ?_, fun ⟨n, a, b, e⟩ => ⟨[n], Values.mem_listed.2 ⟨a, b⟩, by simp [e]⟩⟩
    obtain ⟨n, rfl, k⟩ := List.map_eq_singleton_iff.1 e.symm
    exact ⟨n, (Values.mem_listed.1 a).1, (Values.mem_listed.1 a).2, k.symm⟩
  refine (forall₂_congr fun card _ => forall_bag.trans (forall_members (P := fun m e => ∀ row < m.toMember.rows, ∀ i < m.toMember.columns,
    (e card row i).2 ≠ [] → e card row i ∈ _))).trans ?_
  simp only [forall_and]
  refine and_congr ⟨fun k q m a n s u own v t lt on card hc e he => ?_, fun k card hc y m row lt i hi => ?_⟩ ⟨fun k q m r => ?_, fun k card hc q m row a i b _ => ?_⟩
  · obtain ⟨all, some⟩ := Chunk.mem_chunks (oracle := q.1) (sets := sets) (h.fine q m) n
    obtain ⟨y, p, row, lt', rfl⟩ := some own (List.mem_map.2 ⟨_, List.fst_mem_of_mem_zipIdx u, v⟩) t lt
    have z := h.asked.mem.2 ⟨q, m, a, n, p⟩; obtain ⟨f, o, sub⟩ := h.chunk z; have is := (all y p).2
    have set : y.setAt (y.tile row) = .some own := (f.set_iff o (f.lt lt')).2 ⟨s.2, by
      rw [is, List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 u]; exact congrArg _ v, is ▸ on⟩
    have := k card hc y z row lt' e (by rw [is]; exact he); rw [set] at this
    have := (one (sub _ lt' _ set) _).1 (this nofun); rwa [is] at this ⊢
  · obtain ⟨f, o, sub⟩ := h.chunk m
    cases e : y.setAt (y.tile row); · exact (absurd rfl ·)
    obtain ⟨q, p, a, n, z⟩ := h.asked.mem.1 m; have is := ((Chunk.mem_chunks (h.fine q p) n).1 y z).2
    obtain ⟨j, u, on⟩ := (f.set_iff o (f.lt lt)).1 e; have lt' := f.lt lt
    rw [is, List.getElem?_map] at u; obtain ⟨s, u, v⟩ := Option.map_eq_some_iff.1 u
    refine fun _ => (one (sub _ lt _ e) _).2 ?_
    rw [is] at on lt' hi ⊢; exact k q p a n (s, j) (List.mem_zipIdx_iff_getElem?.2 u) _ v _ lt' on card hc i hi
  · obtain ⟨_, _, a, b⟩ := (h.members q m).2 r
    exact (rows_iff a b).1 fun card hc row u i v => (one (mem_sets m) _).1 (k card (h.cards ▸ hc) q (mem_reading.2 ⟨m, r⟩) row u i v nofun)
  · obtain ⟨m, r⟩ := mem_reading.1 m; obtain ⟨_, _, u, v⟩ := (h.members q m).2 r
    exact (one (mem_sets m) _).2 ((rows_iff u v).2 (k q m r) card (h.cards ▸ hc) row a i b)
end Primed
end Readable.Direct
