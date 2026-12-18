-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A file of constants is read back from its print, and named by its digest. -/
import Consts.Digest.Hashed
import Consts.Digest.Cuts
import Consts.Texts.Under
open KL KL.Dsl
namespace Consts.Digest
def comma (first : Bool) : List Char := if first then [] else [',']
mutual
def chars : Value → List Char
  | .list items => '[' :: (listed items true ++ [']'])
  | .node _ fields => '{' :: (keyed fields true ++ ['}'])
  | .atom (.text s) => '"' :: (s.toList ++ ['"'])
  | other => (toString other.integer).toList
def listed : List Value → Bool → List Char
  | [], _ => []
  | item :: items, first => comma first ++ (chars item ++ listed items false)
def keyed : List (String × Value) → Bool → List Char
  | [], _ => []
  | (key, value) :: fields, first => comma first ++ ('"' :: (key.toList ++ '"' :: ':' :: (chars value ++ keyed fields false)))
end
mutual
theorem json_eq : ∀ (v : Value) t, (v.json t).toList = t.toList ++ chars v
  | .list items, t => by simp [Value.json, chars, items_eq items]
  | .node _ fields, t => by simp [Value.json, chars, fields_eq fields]
  | .atom a, t => by cases a <;> simp [Value.json, chars]
  | .choice .., t | .times .., t | .byLayer _, t | .once .., t | .size .., t | .upTo .., t | .secret, t | .automaton .., t => by simp [Value.json, chars]
theorem items_eq : ∀ l first t, (jsonItems l first t).toList = t.toList ++ listed l first
  | [], _, _ => by simp [jsonItems, listed]
  | x :: l, first, _ => by cases first <;> simp [jsonItems, listed, items_eq l, json_eq x, comma]
theorem fields_eq : ∀ l first t, (jsonFields l first t).toList = t.toList ++ keyed l first
  | [], _, _ => by simp [jsonFields, keyed]
  | (_, x) :: l, first, _ => by cases first <;> simp [jsonFields, keyed, fields_eq l, json_eq x, comma]
end
/-! ## Reading -/
def letter (c : Char) : Bool := c.isLower || c.isDigit || c ∈ "_(), -".toList
mutual
def tame : Value → ℕ → Bool
  | .list items, d => Nat.ble 1 d && allTame items (Nat.pred d)
  | .atom (.int n), _ => Nat.blt n.natAbs 10000000000000000000000000000000000000000
  | .atom (.text s), _ => s ≠ "" && s.toList.all letter
  | _, _ => false
def allTame : List Value → ℕ → Bool
  | [], _ => true
  | x :: l, d => tame x d && allTame l d
end
def after (stack : List (List Value)) (l : List Char) := l.foldl readByte (stack, none, false, none)
def Closes (l : List Char) : Prop := ∃ c ∈ [',', ']', '}'], ∃ m, l = c :: m
theorem closes {c m} (l) (f) (h : c ∈ [',', ']', '}']) : Closes (listed l false ++ c :: m) ∧ Closes (keyed f false ++ c :: m) :=
  ⟨by cases l; exacts [⟨c, h, m, rfl⟩, ⟨',', .head _, _, rfl⟩], by cases f; exacts [⟨c, h, m, rfl⟩, ⟨',', .head _, _, rfl⟩]⟩
theorem after_comma (s f l) : after s (comma f ++ l) = after s l := by cases f <;> rfl
theorem read_text {x r m} : ∀ (l : List Char) (s : String), '"' ∉ l → (l ++ '"' :: m).foldl readByte (x :: r, none, false, some s) = after ((.atom (.text (s ++ .ofList l)) :: x) :: r) m
  | [], s, _ => by simp [readByte, after]
  | c :: l, s, h => by
    rw [List.cons_append, List.foldl_cons, show readByte (x :: r, none, false, some s) c = (x :: r, none, false, some (s.push c)) from if_neg fun e : c = '"' => h (e ▸ .head _), read_text l _ fun k => h (.tail _ k)]
    congr 5; exact String.toList_inj.1 (by simp)
theorem read_digits {s b} (n) (h : n < 10 ^ 40) : (Nat.toDigits 10 n).foldl readByte (s, none, b, none) = (s, some n, b, none) := by
  have one d k (h : k < 10) : readByte (s, d, b, none) k.digitChar = (s, some ((10 * d.getD 0 + k) % 10 ^ 40), b, none) := by interval_cases k <;> rfl
  induction n using Nat.strong_induction_on with | _ n ih =>
  rw [Nat.toDigits_eq_if (by omega)]; split
  · rw [List.foldl_cons, one _ _ ‹_›]; simpa using Nat.mod_eq_of_lt h
  · rw [List.foldl_append, ih _ (by omega) (by omega), List.foldl_cons, one _ _ (Nat.mod_lt _ (by omega))]; simpa [Nat.div_add_mod] using Nat.mod_eq_of_lt h
theorem no_mark {l : List Char} (h : l.all letter) : '"' ∉ l := fun m => absurd (List.all_eq_true.1 h _ m) (by decide +kernel)
mutual
theorem read_value : ∀ v d x r m, tame v d → r.length + d ≤ 9 → Closes m → after (x :: r) (chars v ++ m) = after ((v :: x) :: r) m
  | .list items, d + 1, x, r, m, h, k, _ => by
    have := read_items items true d [] (x :: r) m h (by simp; omega)
    rw [chars, List.cons_append, List.append_assoc]; show after (List.take 10 ([] :: x :: r)) (_ ++ ']' :: m) = _
    rw [List.take_of_length_le (by simp; omega), this, List.append_nil]; exact congrArg (fun l => after ((.list l :: x) :: r) m) (List.reverse_reverse _)
  | .atom (.text s), _, x, r, m, h, _, _ => by
    have := read_text (x := x) (r := r) (m := m) s.toList "" (no_mark (Bool.and_eq_true_iff.1 h).2)
    rw [String.empty_append, String.ofList_toList] at this; rw [chars, List.cons_append, List.append_assoc]; exact this
  | .atom (.int n), _, x, r, _, h, _, ⟨c, k, m, rfl⟩ => by
    replace h : n.natAbs < 10 ^ 40 := Nat.blt_eq.mp h
    have e (a : ℕ) b : (c :: m).foldl readByte (x :: r, some a, b, none) = after ((.int (if b then -a else a) :: x) :: r) (c :: m) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at k; rcases k with rfl | rfl | rfl <;> rfl
    show after _ (n.repr.toList ++ _) = _; rw [Int.repr_eq_if]; split
    · rw [Nat.toList_repr, after, List.foldl_append, read_digits _ (by omega), e, if_neg nofun, Int.toNat_of_nonneg ‹_›]
    · rw [String.toList_append, Nat.toList_repr, List.append_assoc]; show List.foldl _ (_, none, true, none) (Nat.toDigits 10 _ ++ _) = _
      rw [List.foldl_append, read_digits _ (by omega), e, if_pos rfl, Int.toNat_of_nonneg (by omega), neg_neg]
theorem read_items : ∀ l first d x r m, allTame l d → r.length + d ≤ 9 → after (x :: r) (listed l first ++ ']' :: m) = after ((l.reverse ++ x) :: r) (']' :: m)
  | [], _, _, _, _, _, _, _ => rfl
  | v :: l, _, d, x, r, m, h, k => by
    replace h := Bool.and_eq_true_iff.1 h
    rw [listed, List.append_assoc, after_comma, List.append_assoc, read_value v d x r _ h.1 k (closes l [] (by simp)).1, read_items l _ d _ r m h.2 k, List.reverse_cons, List.append_assoc]; rfl
end
mutual
theorem tame_ok : ∀ v d, tame v d → v.nests d ∧ ∀ s, .atom (.text s) ∈ v.parts → s ≠ "" ∧ s.toList.all letter
  | .list items, d + 1, h => by simpa [Value.nests, Value.parts] using all_ok items d h
  | .atom (.text s), d, h => by cases d <;> simpa [Value.nests, Value.parts, tame] using h
  | .atom (.int n), d, _ => by cases d <;> simp [Value.nests, Value.parts]
theorem all_ok : ∀ l d, allTame l d → (∀ v ∈ l, v.nests d) ∧ ∀ s, .atom (.text s) ∈ Value.partsOfItems l → s ≠ "" ∧ s.toList.all letter
  | [], _, _ => ⟨nofun, nofun⟩
  | v :: l, d, h => have h := Bool.and_eq_true_iff.1 h; have a := tame_ok v d h.1; have b := all_ok l d h.2
    ⟨List.forall_mem_cons.2 ⟨a.1, b.1⟩, fun s m => (List.mem_append.1 m).elim (a.2 s) (b.2 s)⟩
end
def named (key : String) : Bool := '"' ∉ key.toList ∧ spelt (key, .int 0)
theorem read_fields : ∀ (l : List (String × Value)) first x, (∀ f ∈ l, named f.1 ∧ tame f.2 8) → ∃ y, after [x, []] (keyed l first ++ ['}']) = after [[.list (x.reverse ++ y)]] [] ∧ paired y = l
  | [], _, x, _ => ⟨[], by rw [List.append_nil]; rfl, rfl⟩
  | (k, v) :: l, _, x, h => by
    obtain ⟨y, a, b⟩ := read_fields l false (v :: .atom (.text k) :: x) fun f m => h f (.tail _ m)
    have c := h _ (.head _); have := read_text (x := x) (r := [[]]) (m := ':' :: (chars v ++ (keyed l false ++ ['}']))) k.toList "" (of_decide_eq_true c.1).1
    rw [String.empty_append, String.ofList_toList] at this
    refine ⟨.atom (.text k) :: v :: y, ?_, congrArg _ b⟩
    simp only [keyed, List.append_assoc, after_comma, List.cons_append]
    exact this.trans ((read_value v 8 _ _ _ c.2 le_rfl (closes [] l (by simp)).2).trans (by simpa using a))
abbrev file (fields : List (String × Value)) : String := (Value.node "constants" fields).json ""
theorem read_file {l : List (String × Value)} (h : ∀ f ∈ l, named f.1 ∧ tame f.2 8) (rising : (l.map (·.1)).IsChain (· < ·)) : readFile (file l) = .node "constants" l := by
  obtain ⟨y, a, rfl⟩ := read_fields l true [] h; have e := json_eq (.node "constants" (paired y)) ""
  have s : (file (paired y)).startsWith "{" := String.startsWith_string_iff.2 ⟨_, e.symm⟩
  have : (file (paired y)).foldl readByte ([[]], none, false, none) = ([[.list y]], none, false, none) := by rw [String.foldl_eq_foldl_toList, e]; exact a
  simp only [readFile, readData, this, s, if_true, rising, true_and]; rw [if_pos (List.all_eq_true.2 fun f m => ?_)]; · rfl
  have t := tame_ok _ _ (h f m).2
  refine Bool.and_eq_true_iff.2 ⟨t.1, Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 (of_decide_eq_true (h f m).1).2).1, List.all_eq_true.2 fun p k => ?_⟩⟩
  split; swap; · rfl
  rw [String.all_bool_eq]; exact Bool.and_eq_true_iff.2 ⟨decide_eq_true (t.2 _ k).1, (t.2 _ k).2⟩
/-! ## Bytes -/
noncomputable section
def coded (l : List Char) : ℕ := numberOf (l.flatMap String.utf8EncodeChar)
theorem coded_append (l m) : coded (l ++ m) = join (coded l) (coded m) := by rw [coded, List.flatMap_append, ← join_number]; rfl
theorem coded_text (s : String) : coded s.toList = number s := by rw [coded, ← bytes_ofList, String.ofList_toList]; rfl
def front (b a : ℕ) : ℕ := Nat.add (Nat.mul a 256) b
theorem coded_cons (n) (h : n < 128) (l) : coded (.ofNat n :: l) = front n (coded l) := by
  rw [coded, List.flatMap_cons, (low n h).1]; exact congrArg (front · _) (UInt8.toNat_ofNat_of_lt' (by show _ < 256; omega))
def digits (fuel : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun n a => join (coded (Nat.toDigits 10 n)) a)
  (fun _ ih n a => Bool.rec (front (Nat.add n 48) a) (forceN (Nat.div n 10) fun k => ih k (front (Nat.add (Nat.mod n 10) 48) a)) (Nat.ble 10 n)) fuel
theorem digits_eq : ∀ fuel n l, digits fuel n (coded l) = coded (Nat.toDigits 10 n ++ l)
  | 0, _, _ => (coded_append ..).symm
  | fuel + 1, n, l => by
    have one k (h : k < 10) : front (k + 48) (coded l) = coded (k.digitChar :: l) := by rw [← coded_cons _ (by omega)]; interval_cases k <;> rfl
    show Bool.rec (motive := fun _ => ℕ) (front (n + 48) _) (forceN (n / 10) fun k => digits fuel k (front (n % 10 + 48) _)) (Nat.ble 10 n) = _
    rw [Nat.toDigits_eq_if (by omega), forceN_eq, one _ (Nat.mod_lt _ (by omega)), digits_eq fuel]; split
    · rw [show Nat.ble 10 n = false from Bool.eq_false_iff.2 (by rw [Ne, Nat.ble_eq]; omega)]; exact one _ ‹_›
    · rw [Nat.ble_eq_true_of_le (by omega), List.append_assoc]; rfl
def signed (n : ℤ) : ℕ := Int.rec (fun k => digits 40 k 1) (fun k => front 45 (digits 40 k.succ 1)) n
theorem signed_eq (n : ℤ) : signed n = coded (toString n).toList := by
  cases n
  · refine (digits_eq 40 _ []).trans ?_; rw [List.append_nil, ← Nat.toList_repr]; rfl
  · refine (congrArg _ (digits_eq _ _ [])).trans ((coded_cons 45 (by decide) _).symm.trans ?_); rw [List.append_nil, ← Nat.toList_repr]; exact congrArg _ (String.toList_append (s := "-")).symm
def sign (first : Bool) (a : ℕ) : ℕ := cond first a (front 44 a)
theorem coded_comma (f l) : coded (comma f ++ l) = sign f (coded l) := by cases f; exacts [coded_cons 44 (by decide) _, rfl]
mutual
def code : Value → ℕ
  | .list items => front 91 (codes items true)
  | .atom (.int n) => signed n
  | .atom (.text s) => front 34 (join (number s) 290)
  | other => coded (chars other)
def codes : List Value → Bool → ℕ
  | [], _ => 349
  | x :: l, first => sign first (join (code x) (codes l false))
end
mutual
theorem code_eq : ∀ v, code v = coded (chars v)
  | .list items => by rw [code, codes_eq items]; exact (coded_cons 91 (by decide) _).symm
  | .atom a => by
    cases a
    case int => exact signed_eq _
    case text => rw [code, ← coded_text, show 290 = coded ['"'] by decide +kernel, ← coded_append, ← coded_cons 34 (by decide)]; rfl
    all_goals rfl
  | .node .. | .choice .. | .times .. | .byLayer _ | .once .. | .size .. | .upTo .. | .secret | .automaton .. => rfl
theorem codes_eq : ∀ l first, codes l first = coded (listed l first ++ [']'])
  | [], _ => by decide +kernel +revert
  | x :: l, _ => by rw [codes, listed, List.append_assoc, coded_comma, List.append_assoc, coded_append, code_eq x, codes_eq l]
end
def total : List (String × ℕ) → Bool → ℕ
  | [], _ => 381
  | (k, c) :: l, first => sign first (front 34 (join (number k) (front 34 (front 58 (join c (total l false))))))
theorem total_eq : ∀ (l : List (String × Value)) first, total (l.map fun f => (f.1, code f.2)) first = coded (keyed l first ++ ['}'])
  | [], _ => by decide +kernel +revert
  | (k, v) :: l, _ => by
    rw [List.map_cons, total, total_eq l, code_eq, ← coded_text, ← coded_append, ← coded_cons 58 (by decide), ← coded_cons 34 (by decide), ← coded_append, ← coded_cons 34 (by decide), ← coded_comma]
    simp [keyed]
theorem number_file (l) : number (file l) = front 123 (total (l.map fun f => (f.1, code f.2)) true) := by
  rw [← coded_text, json_eq, total_eq]; exact coded_cons 123 (by decide) _
end
/-! ## Entries -/
def formats : { f // worded = f } := ⟨_, by unfold worded; simp only [fun s => replace_eq s (show ")" ≠ "" by decide)]; rfl⟩
def paths : { f : String → String × Value → _ // ∀ d n l, entries d (.node n l) = l.flatMap (f d) } := ⟨_, fun d n l => by unfold entries; simp only [fun s => replace_eq s (show "[]" ≠ "" by decide), formats.2]; rfl⟩
/-- One entry of the file, with the number of its bytes and what is read of it. -/
def Piece (d : String) (f : String × Value) (y : ℕ × List (String × Value)) : Prop := (named f.1 && tame f.2 8 && y.2.all (base ·.1 = d)) = true ∧ code f.2 = y.1 ∧ paths.1 d f = y.2
#lift named paths formats tame base
theorem readOne_of {d l ys N n M i S} (each : List.Forall₂ (Piece d) l ys) (rising : (l.map (·.1)).IsChain (· < ·) ∧ base d = d) (sum : front 123 (total ((l.map (·.1)).zip (ys.map (·.1))) true) = N)
    (m : bared (tagging N) = M ∧ log (tagging N) / 8 = n ∧ (n - 1) / 128 = i) (h : Reached M i S) (last : ending n M i S = d) : readOne (file l) = (d, .node "constants" l) :: ys.flatMap (·.2) ∧ fileDigest (file l) = d := by
  have : ((∀ f ∈ l, named f.1 ∧ tame f.2 8) ∧ ∀ x ∈ ys.flatMap (·.2), decide (base x.1 = d)) ∧ l.map (fun f => (f.1, code f.2)) = (l.map (·.1)).zip (ys.map (·.1)) ∧ l.flatMap (paths.1 d) = ys.flatMap (·.2) := by
    clear * - each; induction each with
    | nil => exact ⟨⟨nofun, nofun⟩, rfl, rfl⟩
    | cons a _ ih =>
      have b := Bool.and_eq_true_iff.1 a.1
      exact ⟨⟨List.forall_mem_cons.2 ⟨Bool.and_eq_true_iff.1 b.1, ih.1.1⟩, List.forall_mem_append.2 ⟨List.all_eq_true.1 b.2, ih.1.2⟩⟩, congrArg₂ _ (congrArg _ a.2.1) ih.2.1, congrArg₂ _ a.2.2 ih.2.2⟩
  have e := digest_of ((number_file l).trans (this.2.1 ▸ sum)) m h last; refine ⟨?_, e⟩
  rw [readOne, e, read_file this.1.1 rising.1, paths.2, this.2.2]
  exact List.filter_eq_self.2 (List.forall_mem_cons.2 ⟨decide_eq_true rising.2, this.1.2⟩)
end Consts.Digest
