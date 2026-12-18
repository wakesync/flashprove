-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadWire.lean: requests and revealed bits as the wire has them. -/
import KL.ReadBits
import KL.EvalTop

namespace KL.Eval
open Dsl

/-! **The number of a score.** The _number_ of a score counts sum levels first, then outlier levels, then the end bit. A score with a level that isn't offered has none. -/
def Score.number (s : Score) : Option ℕ :=
  (List.range 42).find? fun c =>
    [0, 4, 8, 16, 32, 64][c % 7]? = s.sum_level ∧
      [0, 1][c / 7 % 3]? = s.outlier_level ∧ (c / 21 = 1 ↔ s.end_bit)

/-! **Bits on the wire.** Each revealed name of a block has a _kind_: the flag, the mark of a piece, or another bit. On the wire, the bits of a block stand in their order, with the flag last and without the mark. -/
def shownNames (text : Constraints) : List String :=
  text.reveal.filter fun name =>
    !(text.items.lookup name).any (·.isNode "Scored")
def marksPiece (text : Constraints) (name : String) : Bool :=
  (text.items.lookup name).any (·.isNode "Piece")
def wireBits (piece : Bool) :
    List Constraints → List (String × Bool) → Option (List Bool)
  | [], bits => if bits = [] then some [piece] else none
  | text :: more, bits =>
    let own := bits.take (shownNames text).length
    if own.map (·.1) = shownNames text ∧
      ∀ y ∈ own, y.1 ≠ "flag" → marksPiece text y.1 → y.2 = piece then
      (wireBits piece more (bits.drop own.length)).map
        ((own.filter (fun y => y.1 ≠ "flag" ∧ !marksPiece text y.1) ++
          own.filter (·.1 = "flag")).map (·.2) ++ ·)
    else none

/-! **Requests on the wire.** The prompt begins with the number of the score, eight digits of the seed in base $2^{32}$ and the temperature. The bits are one number, the first lowest and the mark of a piece highest. What has no such form gets an empty reply. -/
def toWire (spec : Spec) (r : Request) (bits : List (String × Bool)) :
    (List ℕ × List ℕ) × ℕ :=
  match r.score.number, wireBits (r.seed = 2 ^ 256 - 1) spec.blocks bits with
  | some c, some l =>
    if r.seed < 2 ^ 256 then
      ((c :: (List.range 8).map (fun i => r.seed / 2 ^ (32 * i) % 2 ^ 32) ++
        r.temperature :: r.prompt, r.reply), Says.number l)
    else (([], []), 0)
  | _, _ => (([], []), 0)

theorem Score.number_some {s : Score} {c} (h : s.number = some c) : c < 42 ∧ s = ⟨[0, 4, 8, 16, 32, 64][c % 7]?, [0, 1][c / 7 % 3]?, c / 21 % 2 = 1⟩ := by
  have lt := List.mem_range.1 (List.mem_of_find?_eq_some h); obtain ⟨a, b, e⟩ := of_decide_eq_true (List.find?_some h :); obtain ⟨_, _, z⟩ := s; cases a; cases b
  exact ⟨lt, congrArg _ (Bool.eq_iff_iff.2 (by rw [← e]; simp; omega))⟩
theorem Score.number_wire {c} (h : c < 42) : Score.number ⟨[0, 4, 8, 16, 32, 64][c % 7]?, [0, 1][c / 7 % 3]?, c / 21 % 2 = 1⟩ = some c := by revert c; decide +kernel
/-- **The request on the wire is the request.** -/
theorem ofWire_toWire {spec r bits} (some : (toWire spec r bits).1.2 ≠ []) : let x := toWire spec r bits; Request.ofWire (Ends.request x.1.1 x.1.2) = r ∧ r.score.number = .some (Ends.request x.1.1 x.1.2).scoreClass ∧
    ∃ l ∈ wireBits (r.seed = 2 ^ 256 - 1) spec.blocks bits, x.2 = Says.number l := by
  unfold toWire at *; split at some <;> (try split at some) <;> (try exact absurd rfl some)
  rename_i c l a b lt; rw [if_pos lt]; refine ⟨?_, a, l, b, rfl⟩; obtain ⟨p, o, s, t, z⟩ := r; have := (Score.number_some a).2
  simp only [Request.ofWire, Ends.request, List.range_succ, List.range_zero] at *; simp [← this]; omega
theorem number_inj : ∀ {l m : List Bool}, l.length = m.length → Says.number l = Says.number m → l = m
  | [], [], _, _ => rfl
  | a :: l, b :: m, h, e => by
    simp only [Says.number, List.foldr] at e; have : a = b := by cases a <;> cases b <;> simp at e ⊢ <;> omega
    rw [this, number_inj (l := l) (m := m) (by simpa using h) (by subst this; unfold Says.number; omega)]
theorem same_bits {p q : String → Bool} {k} : ∀ {l m : List (String × Bool)}, l.map (·.1) = m.map (·.1) → (l.filter (p ·.1)).map (·.2) = (m.filter (p ·.1)).map (·.2) → (l.filter (q ·.1)).map (·.2) = (m.filter (q ·.1)).map (·.2) →
    (∀ y ∈ l ++ m, ¬p y.1 → ¬q y.1 → y.2 = k) → l = m
  | [], [], _, _, _, _ => rfl
  | (a, x) :: l, (b, y) :: m, n, u, v, z => by
    obtain ⟨rfl, n⟩ : a = b ∧ l.map (·.1) = m.map (·.1) := List.cons.inj n; have := z _ (.head _); have := z (a, y) (by simp)
    replace z : ∀ y ∈ l ++ m, ¬p y.1 → ¬q y.1 → y.2 = k := fun y o => z y (by simp at o ⊢; tauto)
    cases e : p a <;> cases f : q a <;> simp only [List.filter_cons, e, f, List.map_cons, List.cons.injEq, if_true, if_false, Bool.false_eq_true] at * <;> rw [same_bits (l := l) (m := m) (by tauto) (by tauto) (by tauto) z] <;> simp_all
/-- The number fixes the bits. -/
theorem wireBits_inj {k} : ∀ {texts : List Constraints} {a b l m}, wireBits k texts a = some l → wireBits k texts b = some m → l.length = m.length ∧ (l = m → a = b)
  | [], a, b, l, m, u, v => by simp only [wireBits, Option.ite_none_right_eq_some, Option.some.injEq] at u v; simp [u.1, v.1, ← u.2, ← v.2]
  | t :: more, a, b, l, m, u, v => by
    simp only [wireBits, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at u v; obtain ⟨⟨n, z⟩, _, u, rfl⟩ := u; obtain ⟨⟨n', z'⟩, _, v, rfl⟩ := v
    have k := wireBits_inj u v; rw [← List.take_append_drop (shownNames t).length a, ← List.take_append_drop (shownNames t).length b]
    have la := congrArg List.length n; have lb := congrArg List.length n'; rw [List.length_map] at la lb; rw [la] at k u; rw [lb] at k v
    simp only [List.take_append_drop] at *; generalize e : a.take _ = x, f : b.take _ = y at *
    have len (p : String → Bool) : ((x.filter (p ·.1)).map (·.2)).length = ((y.filter (p ·.1)).map (·.2)).length := by
      have := congrArg (fun l => (l.filter p).length) (n.trans n'.symm); simpa [List.filter_map, Function.comp_def] using this
    have l₁ := len fun s => s ≠ "flag" ∧ !marksPiece t s; have l₂ := len (· = "flag")
    refine ⟨by simp only [List.map_append, List.length_append, l₁, l₂, k.1], fun h => ?_⟩
    rw [List.map_append, List.map_append, List.append_assoc, List.append_assoc] at h; obtain ⟨h₁, h⟩ := List.append_inj h l₁; obtain ⟨h₂, h⟩ := List.append_inj h l₂
    rw [← List.take_append_drop (shownNames t).length a, ← List.take_append_drop (shownNames t).length b, e, f, k.2 h,
      same_bits (p := fun s => s ≠ "flag" ∧ !marksPiece t s) (q := (· = "flag")) (n.trans n'.symm) h₁ h₂ fun w o c d => (List.mem_append.1 o).elim (z w) (z' w) (by simpa using d) (by simp at c d; exact c d)]
variable {R : Run} {r : Request}
theorem written_name {σ v} {c : Constraint} (h : Admits σ v c.written) (plain : ∃ n f, v = .node n f) (s) : v.isNode s = decide (c.name = s) := by
  obtain ⟨_, _, rfl⟩ := plain; rw [Admits] at h; obtain ⟨_, e, -⟩ := h; cases c <;> cases e <;> rfl
/-- Items are constructors, as the reader makes them. -/
theorem wireBits_revealed : ∀ {sets : List ConstraintSet} {texts}, List.Forall₂ (·.Instantiates ·) sets texts → (∀ t ∈ texts, ∀ y ∈ t.items, ∃ n f, y.2 = .node n f) →
    wireBits (r.seed = 2 ^ 256 - 1) texts (sets.flatMap (·.revealed R r)) = some (sets.flatMap (·.wire R r) ++ [decide (r.seed = 2 ^ 256 - 1)])
  | _, _, .nil, _ => rfl
  | B :: _, t :: _, .cons h more, plain => by
    have kind (x s) {p : Constraint → Bool} (k : ∀ c, p c = decide (c.name = s)) : (B.items.lookup x).any p = (t.items.lookup x).any (·.isNode s) := by
      have a := h.1; replace plain := plain t (.head _); generalize t.items = l, B.items = m at a plain
      induction l generalizing m with
      | nil => rw [FieldsAdmit, List.map_eq_nil_iff] at a; rw [a]; rfl
      | cons y l ih =>
        rw [FieldsAdmit] at a; obtain ⟨_, _, e, u, v⟩ := a; obtain ⟨⟨_, c⟩, m, rfl, ⟨⟩, rfl⟩ := List.map_eq_cons_iff.1 e
        simp only [List.lookup]; cases x == y.1; swap; exacts [(k c).trans (written_name u (plain y (.head _)) s).symm, ih m v fun _ => (plain _ <| .tail _ ·)]
    have piece x : marksPiece t x = (B.items.lookup x).any (· matches .piece) := (kind x _ fun c => by cases c <;> rfl).symm
    have names : (B.revealed R r).map (·.1) = shownNames t := by
      rw [ConstraintSet.revealed, List.map_map, ← h.2.2.2.1]; exact (List.map_id' _).trans (List.filter_congr fun x _ => congrArg (!·) (kind x _ fun c => by cases c <;> rfl))
    have len : (shownNames t).length = (B.revealed R r).length := by rw [← names, List.length_map]
    simp only [wireBits, List.flatMap_cons, len, List.take_left, List.drop_left, wireBits_revealed more fun _ => (plain _ <| .tail _ ·), piece]
    refine (if_pos ⟨names, fun y o n z => ?a⟩).trans ?b; case b => simp only [Option.map_some, List.append_assoc]; rfl
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 o; dsimp only at n z ⊢; rw [if_neg n, ConstraintSet.bitOfName]; revert z; rcases B.items.lookup x with _ | c; · exact nofun
    cases c <;> simp [ConstraintSet.bit]
variable {spec : Spec} {M : Member} {sets : List ConstraintSet} {bits : List (String × Bool)} (members : List.Forall₂ (·.Instantiates ·) sets spec.blocks) (plain : ∀ t ∈ spec.blocks, ∀ y ∈ t.items, ∃ n f, y.2 = .node n f)
include members plain
/-- A valid request with a score that has a number has a wire form, and its number is that of the blocks. -/
theorem toWire_valid (valid : AllValid spec M sets r bits) (listed : r.score.number.isSome) : (toWire spec r bits).1.2 = r.reply ∧ (toWire spec r bits).2 = wire sets (eval spec M) r := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 listed; obtain ⟨fit, -, rfl, -⟩ := valid
  unfold toWire; rw [e, wireBits_revealed members plain]; dsimp only; rw [if_pos fit.2.2.2.2.2]; exact ⟨rfl, rfl⟩
/-- If the number is that of the blocks, the bits are the revealed ones. -/
theorem revealed_of_wire (some : (toWire spec r bits).1.2 ≠ []) (h : (toWire spec r bits).2 = wire sets R r) : bits = sets.flatMap (·.revealed R r) := by
  obtain ⟨-, -, l, e, z⟩ := ofWire_toWire some; have k := wireBits_inj e (wireBits_revealed (R := R) members plain); exact k.2 (number_inj k.1 (z.symm.trans h))
omit members plain
/-- Requests with a wire form have different ones. -/
theorem toWire_inj {r' bits'} (some : (toWire spec r bits).1.2 ≠ []) (h : toWire spec r bits = toWire spec r' bits') : r = r' ∧ bits = bits' := by
  obtain ⟨a, -, l, e, z⟩ := ofWire_toWire some; obtain ⟨a', -, l', e', z'⟩ := ofWire_toWire (h ▸ some); rw [h] at a z; cases a.symm.trans a'
  have k := wireBits_inj e e'; exact ⟨rfl, k.2 (number_inj k.1 (z.symm.trans z'))⟩
/-- Under a key's test, valid requests have listed scores. -/
theorem listed_of_valid {E X ex tokens g} (h : sits E X ex tokens spec) (known : spec.decoding.known) (valid : AllValid spec M (spec.blocksIn g) r bits) :
    ∃ c ∈ r.score.number, spec.decoding.lists c ∧ r.temperature ≤ spec.decoding.hottest := by
  obtain ⟨-, scores, -, none⟩ := valid; obtain ⟨-, ⟨-, -, -, one⟩, each, -⟩ := of_decide_eq_true h
  cases e : spec.ofKind ["Scored"]
  · rw [(none e).1, (none e).2]; exact ⟨20, by decide, by simp [Decoding.lists, Decoding.levels, Spec.decoding, e, levelAt, sumGrid, outlierGrid], Nat.zero_le _⟩
  rename_i y _; have k : y ∈ spec.ofKind ["Scored"] := e ▸ .head _; replace one := one y k; obtain ⟨k, z⟩ := List.mem_filter.1 k; obtain ⟨t, u, k⟩ := List.mem_flatMap.1 k
  have nm := item_name (of_decide_eq_true ((of_decide_eq_true (each t u)).1 y k)).1 (valuesIn spec.shelf.pitch g)
  have m := List.mem_map_of_mem (f := fun y => (y.1, spec.shelf.item (valuesIn spec.shelf.pitch g) (spec.guards.place spec.vocab y.1) y.2)) k
  replace z : (spec.shelf.item (valuesIn spec.shelf.pitch g) (spec.guards.place spec.vocab y.1) y.2).name = "Scored" := by simpa [nm] using z
  rw [z] at nm; simp only [Shelf.item, nm, String.reduceEq, decide_false, decide_true, if_true, if_false, Bool.false_eq_true] at m
  obtain ⟨⟨a, b, hot⟩, -⟩ := scores _ (List.mem_map_of_mem u) _ _ m; obtain ⟨a, a', ea⟩ := List.mem_map.1 a; obtain ⟨b, b', eb⟩ := List.mem_map.1 b
  obtain ⟨ka, kb⟩ := of_decide_eq_true known; simp only [Decoding.levels, one, Option.elim] at ka kb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (ka a a'); obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (kb b b'); replace hi := List.mem_range.1 hi; replace hj := List.mem_range.1 hj
  have lv (grid : List ℕ) (i) : (if (levelAt grid i).isWord "any" then Option.none else some (levelAt grid i).number) = grid[i]? := by unfold levelAt; cases grid[i]? <;> rfl
  rw [lv] at ea eb; obtain ⟨_, _, _, _, _, _, q⟩ := r; cases ea; cases eb; have := q.toNat_le
  have x : (i + 7 * j + 21 * q.toNat) % 7 = i ∧ (i + 7 * j + 21 * q.toNat) / 7 % 3 = j ∧ decide ((i + 7 * j + 21 * q.toNat) / 21 % 2 = 1) = q := ⟨by omega, by omega, by cases q <;> simp <;> omega⟩
  refine ⟨i + 7 * j + 21 * q.toNat, by have := Score.number_wire (c := i + 7 * j + 21 * q.toNat) (by omega); rwa [x.1, x.2.1, x.2.2] at this, ?_, by simpa [Decoding.hottest, one] using hot⟩
  simp only [Decoding.lists, Decoding.levels, one, x, Option.elim, a', b']; simp; omega
end KL.Eval
