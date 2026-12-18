-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexNamed.lean: an index's frame names what it holds: tapes and check matrices. -/
import KL.CardsSays
import KL.PublicOps
namespace KL.Bridge
open Klv _root_.KL.Run
instance : Coded UInt8 := .via (·.toNat) fun _ _ => UInt8.toNat_inj.1
instance : Coded Claim := .via (fun c => (c.pending, c.terms)) fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa using h
instance : Coded Made := .via (β := List ℕ) (fun
  | .points => [0] | .groups a b => [1, a, b] | .spots a b => [2, a, b] | .bits s => 3 :: s | .matrix a s b => 4 :: a :: b :: s | .far a => [5, a] | .lanes a => [6, a] | .ext a => [7, a] | .cells a b c => [8, a, b, c]
  | .prime => [9] | .late a => [10, a] | .third a => [11, a] | .expo a => [12, a] | .wires a b => [13, a, b] | .many a b => [14, a, b] | .bytes a b c => [15, a, b, c.toNat]
  | .lot ⟨a, b, c, d, e, f, g, h, i, j⟩ => [16, a, b, c, d, e, f, g, h, i, j.toNat])
  fun a b h => by cases a <;> cases b <;> simp_all [show ∀ a b : Bool, a.toNat = b.toNat ↔ a = b by decide]; rename_i x y; cases x; cases y; simp_all
instance : Coded MatKind := .via (fun k => ([k.offsets.toNat, k.slots, k.range, k.width, k.tries, k.sides, k.skip], k.dealings, k.places :: k.more))
  fun a b h => by cases a; cases b; simp_all [show ∀ a b : Bool, a.toNat = b.toNat ↔ a = b by decide]
def datumBytes : Option Klv.Datum → ByteArray
  | none => .empty | some (.dense l) => (1 :: code l.toList).toByteArray | some (.pick l) => (2 :: code l.toList).toByteArray | some (.digit a low width) => (3 :: code (low, width)).toByteArray ++ a
theorem datumBytes_inj {a b} (h : datumBytes a = datumBytes b) : a = b := by
  replace h := congrArg (·.data.toList) h
  rcases a with _ | _ | _ | _ <;> rcases b with _ | _ | _ | _ <;> simp [datumBytes] at h ⊢
  exacts [Array.toList_inj.1 (code_inj h), Array.toList_inj.1 (code_inj h), by have := Coded.apart h; simp_all [ByteArray.ext_iff, Array.toList_inj]]
theorem val_congr {p} [Big p] {g g' : ℕ → (ℕ → ℕ) → List ℕ → ZMod p} {x} {q : Made} (h : ∀ kind s b, q = .matrix kind s b → g kind = g' kind) : q.val g x = q.val g' x := by
  cases q <;> try rfl
  simp only [Made.val, h _ _ _ rfl]
theorem gen_congr {p kind} {K K' : Kinds} (a : K.lookup kind = K'.lookup kind) (b : K.lookup (kind % 2 ^ 24) = K'.lookup (kind % 2 ^ 24)) : K.gen p kind = K'.gen p kind := by
  have a : K.find kind = K'.find kind := by rw [Kinds.find, a]; rfl
  have b : K.find (kind % 2 ^ 24) = K'.find (kind % 2 ^ 24) := by rw [Kinds.find, b]; rfl
  funext x; unfold Kinds.gen Kinds.plane; rw [a, b]
variable (T : Papers)
def kindsOf : List (Option MatKind × Option MatKind) := T.index.made.map fun | (_, _, .matrix kind ..) => (T.kinds.lookup kind, T.kinds.lookup (kind % 2 ^ 24)) | _ => (none, none)
instance : Coded Code := .via (fun C => [C.n, C.len, C.e, C.slack, C.skip]) fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by simpa using h
/-- The definitions of the public rows, word and answers. -/
def frontOf : Defined := if indexZ ∈ T.part.book.base ∧ T.index ≠ {} then Public.opening T.moves.1 T.pair.begin.shown else []
def readsOf : List ℕ := ((Public.reads (frontOf T)).filter (T.index.made.lookup · = none)).eraseDups
def dataOf : List ByteArray := (readsOf T).map (datumBytes <| T.data.lookup ·)
def digests (l : List ByteArray) : List (List UInt8) := (l.map fun a => Task.spawn fun _ => Quick.Run.L (Hash.blake false a)).map (·.get)
/-- Labels, made leaves with their kinds, the public rows' definitions and code, and the shapes and digests of the data that they read; all from the batch's texts and tapes. -/
def indexBytes : List UInt8 := let I := T.index
  code ((I.labels, I.made, kindsOf T), (frontOf T, I.words), (readsOf T).map (T.part.data.lookup ·), digests (dataOf T))
/-- Four at a time, since each copies a tape. -/
def byFours (f : ℕ → ByteArray) (l : List ℕ) (done : List (List UInt8)) : List (List UInt8) :=
  if l = [] then done else byFours f (l.drop 4) (done ++ ((l.take 4).map fun i => Task.spawn fun _ => Quick.Run.L (Hash.blake false (f i))).map (·.get))
termination_by l.length
decreasing_by cases l <;> simp_all
theorem byFours_eq (f l done) : byFours f l done = done ++ digests (l.map f) := by
  fun_induction byFours f l done with
  | case1 => simp [digests]
  | case2 l _ _ ih => rw [ih, List.append_assoc, digests, digests, List.map_map (l := l.drop 4), List.map_map (l := l), ← List.map_append, Function.comp_def, ← List.map_append, List.take_append_drop]
def roomyBytes : Option Klv.Datum → ByteArray | some (.digit a low width) => .emptyWithCapacity (a.size + 256) ++ (3 :: code (low, width)).toByteArray ++ a | x => datumBytes x
def leanBytes : List UInt8 := let I := T.index
  code ((I.labels, I.made, kindsOf T), (frontOf T, I.words), (readsOf T).map (T.part.data.lookup ·), byFours (roomyBytes <| T.data.lookup ·) (readsOf T) [])
@[csimp] theorem indexBytes_eq : @indexBytes = @leanBytes := funext fun T => by
  rw [leanBytes, byFours_eq, show roomyBytes = datumBytes from funext fun x => by rcases x with _ | _ | _ | _; exacts [rfl, rfl, rfl, congrArg (· ++ _) ByteArray.empty_append]]; rfl
theorem indexBytes_none {T T' : Papers} (x : T.index = {}) (y : T'.index = {}) : indexBytes T = indexBytes T' := by
  simp only [indexBytes, kindsOf, dataOf, readsOf, frontOf, x, y, ne_eq, not_true, and_false, if_false]; rfl
/-- The digests between «; indexed as» and the next «;». -/
def indexNames (frame : List UInt8) : List (List UInt8) := let x := (frame.splitOn 59).getD 1 []; if " indexed as ".toUTF8.toList <+: x then (x.drop 12).splitOn 32 else []
/-- The same for a one-time program, whose index reads its data alone. -/
def onceFront (h : Half) : Defined := if h.part.near.isSome then Public.opening h.ties.1.moves ([dom, givenAns, givenZ] ++ [indexZ, indexErrors, indexNought] ++ h.part.book.base) else []
def onceReads (h : Half) : List ℕ := (Public.reads (onceFront h)).eraseDups
def onceData (h : Half) : List ByteArray := (onceReads h).map (datumBytes <| h.data.lookup ·)
/-- In the form of a batch's head, but with one kind for no leaf. -/
def onceHead (h : Half) : (List (List UInt8 × ℕ) × List (ℕ × ℕ × Made) × List (Option MatKind × Option MatKind)) × (Defined × List (ℕ × Code)) × List (Option (List ℕ)) :=
  (([([111, 110, 99, 101], 0)], [], [(none, none)]), (onceFront h, h.part.near.toList), (onceReads h).map (h.part.data.lookup ·))
def onceBytes (h : Half) : List UInt8 := let x := onceHead h; code (x.1, x.2.1, x.2.2, digests (onceData h))
def onceLean (h : Half) : List UInt8 := let x := onceHead h; code (x.1, x.2.1, x.2.2, byFours (roomyBytes <| h.data.lookup ·) (onceReads h) [])
@[csimp] theorem onceBytes_eq : @onceBytes = @onceLean := funext fun h => by
  rw [onceLean, byFours_eq, show roomyBytes = datumBytes from funext fun x => by rcases x with _ | _ | _ | _; exacts [rfl, rfl, rfl, congrArg (· ++ _) ByteArray.empty_append]]; rfl
def onceTied (h : Half) : Bool := (if h.part.near.isSome then (indexNames h.indexFrame).eraseDups = [hexDigest (onceBytes h)] else h.indexFrame = []) ∧ (onceReads h).length ≤ 16 ∧
  (h.data.filterMap fun q => match q.2 with | .digit a .. => some a | _ => none).eraseDups.length ≤ 8
/-- **The check.** The index's frame names this index and no other, or there is none and it names none. It reads few files, and its code has the sizes of its rows. -/
def indexTied : Bool := ((indexNames T.indexFrame).eraseDups = if T.index = {} then [] else [hexDigest (indexBytes T)]) ∧ (readsOf T).length ≤ 32 ∧ (∀ q ∈ T.index.labels.head?, 2 ≤ q.1.length) ∧ (∀ x ∈ T.index.words, Public.sizes (frontOf T) = some (x.2.n, x.2.len, x.1)) ∧
  onceTied T.model ∧ onceTied T.guard
theorem tied_once {T} (h : indexTied T) (guard : Bool) : onceTied (if guard then T.guard else T.model) := by cases guard; exacts [(of_decide_eq_true h).2.2.2.2.1, (of_decide_eq_true h).2.2.2.2.2]
theorem tied_names {T} (h : indexTied T) : (indexNames T.indexFrame).eraseDups = if T.index = {} then [] else [hexDigest (indexBytes T)] := (of_decide_eq_true h).1
theorem tied_few {T} (h : indexTied T) : (dataOf T).length ≤ 32 := (List.length_map _).trans_le (of_decide_eq_true h).2.1
theorem tied_label {T} (h : indexTied T) : ∀ q ∈ T.index.labels.head?, 2 ≤ q.1.length := (of_decide_eq_true h).2.2.1
theorem index_bytes {T T' : Papers} (a : indexTied T) (b : indexTied T') (same : T.indexFrame = T'.indexFrame) (apart : hexDigest (indexBytes T) = hexDigest (indexBytes T') → indexBytes T = indexBytes T') : indexBytes T = indexBytes T' := by
  have e := (tied_names a).symm.trans (same ▸ tied_names b)
  split_ifs at e with x y
  exacts [indexBytes_none x y, apart (List.cons.inj e).1]
/-- **7b. Equal bytes give the same definitions and code, and at each string the same leaves under the rows**, short of a collision. -/
theorem front_fixed {T T' : Papers} (e : indexBytes T = indexBytes T') (apart : digests (dataOf T) = digests (dataOf T') → dataOf T = dataOf T') :
    frontOf T = frontOf T' ∧ T.index.words = T'.index.words ∧ T.index.pieces = T'.index.pieces ∧ ∀ {G G' : Ground HashCore.F128.p128}, G.gen = T.kinds.gen _ → G'.gen = T'.kinds.gen _ → ∀ string, ∀ i ∈ Public.reads (frontOf T),
      make G (rawOf T.index.counts string) T.index.made (T.data.leaves T.part) i = make G' (rawOf T'.index.counts string) T'.index.made (T'.data.leaves T'.part) i := by
  replace e := code_inj e
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨labels, made, kinds⟩, ⟨front, words⟩, shapes, data⟩ := e
  have all : readsOf T = readsOf T' := by simp only [readsOf, front, made]
  replace data := apart data
  rw [dataOf, dataOf, ← all, List.map_inj_left] at data; rw [← all, List.map_inj_left] at shapes; rw [kindsOf, kindsOf, ← made, List.map_inj_left] at kinds
  refine ⟨front, words, by simp only [Index.pieces, labels], fun g g' string i m => ?_⟩
  have r (l : T.index.made.lookup i = none) : i ∈ readsOf T := List.mem_eraseDups.2 (List.mem_filter.2 ⟨m, decide_eq_true l⟩)
  unfold make
  rw [← made, show T'.index.counts = T.index.counts by simp only [Index.counts, labels], g, g']
  cases l : T.index.made.lookup i with
  | none => simp only [Option.elim, Data.leaves, Data.rep, shapes i (r l), datumBytes_inj (data i (r l))]
  | some q =>
    obtain ⟨label, q⟩ := q
    have := kinds _ (mem_of_lookup l)
    refine val_congr fun kind s b e => ?_
    subst e
    simp only [Prod.mk.injEq] at this
    exact gen_congr this.1 this.2
theorem once_names {h : Half} (a : onceTied h) (has : h.part.near.isSome) : (indexNames h.indexFrame).eraseDups = [hexDigest (onceBytes h)] ∧ (onceData h).length ≤ 16 :=
  ⟨by have := (of_decide_eq_true a).1; rwa [if_pos has] at this, (List.length_map _).trans_le (of_decide_eq_true a).2.1⟩
theorem once_none {h : Half} (a : onceTied h) (none : ¬h.part.near.isSome) : h.indexFrame = [] := by have := (of_decide_eq_true a).1; rwa [if_neg none] at this
/-- The same for one-time programs. -/
theorem once_fixed {h h' : Half} (e : onceBytes h = onceBytes h') (apart : digests (onceData h) = digests (onceData h') → onceData h = onceData h') :
    onceFront h = onceFront h' ∧ h.part.near = h'.part.near ∧ ∀ i ∈ Public.reads (onceFront h), h.data.leaves h.part i = h'.data.leaves h'.part i := by
  replace e := code_inj e
  simp only [onceHead, Prod.mk.injEq, true_and] at e
  obtain ⟨⟨front, near⟩, shapes, data⟩ := e
  have all : onceReads h = onceReads h' := by simp only [onceReads, front]
  replace data := apart data
  rw [onceData, onceData, ← all, List.map_inj_left] at data; rw [← all, List.map_inj_left] at shapes
  refine ⟨front, by revert near; cases h.part.near <;> cases h'.part.near <;> simp, fun i m => ?_⟩
  have r : i ∈ onceReads h := List.mem_eraseDups.2 m
  simp only [Data.leaves, Data.rep, shapes i r, datumBytes_inj (data i r)]
/-- These are the definitions that run. -/
theorem front_runs {T : Papers} (yes : T.pair.passes) (keyed : indexZ ∈ T.part.book.base ∧ T.index ≠ {}) : Public.front (opsOf T.pair.config (T.pair.online false) T.pair.begin) = frontOf T :=
  let ⟨_, e, _⟩ := (Option.any_eq_true _ _).1 ((of_decide_eq_true yes).2.2.2.2 false).1
  (Public.front_moves e).trans (if_pos keyed).symm
end KL.Bridge
