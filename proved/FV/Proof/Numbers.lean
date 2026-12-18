-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- numbers.rs reads Low.Encode.digits. -/
import FV.Gen.Funs
import FV.Lower.Digits
import FV.Proof.ByteIo
open Aeneas Aeneas.Std Result Tie fv FV.ByteIo
open FV.Low.Encode (digits highDigits spread)
namespace FV.Numbers

/-- The number whose high digits so far make h, and the bytes behind it. -/
def parse (h : ℕ) : List UInt8 → Option (ℕ × List UInt8)
  | [] => none
  | b :: l => if b.toNat < 192 then some (192 * h + b.toNat, l) else parse (64 * h + (b.toNat - 192)) l

theorem parse_high (n a l) : parse 0 (highDigits n a ++ l) = parse n (a ++ l) := by
  fun_induction highDigits n a with
  | case1 => rfl
  | case2 n a _ ih =>
    rw [ih, List.cons_append, parse, UInt8.toNat_ofNat', if_neg (by omega)]
    exact congrArg (parse · (a ++ l)) (by omega)
@[simp] theorem parse_digits (n l) : parse 0 (digits n ++ l) = some (n, l) := by
  rw [digits, parse_high, List.singleton_append, parse, UInt8.toNat_ofNat', if_pos (by omega)]
  congr 2; omega

/-- The bytes from pos on. -/
def rest (code : Slice U8) (pos : Usize) : List UInt8 := (bytes code.val).drop pos.val
/-- They are the digits of these numbers. -/
def Ahead (code : Slice U8) (pos : Usize) (l : List ℕ) : Prop := rest code pos = l.flatMap digits

variable {code : Slice U8} {pos : Usize} {xs l : List ℕ}

theorem rest_cons {next : Usize} {b} (h : code.val[pos.val]? = some b) (e : next.val = pos.val + 1) : rest code pos = u8 b :: rest code next := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [rest, rest, e, ← bytes_drop, ← bytes_drop, List.drop_eq_getElem_cons lt]; rfl
theorem cast_spec (b : U8) : lift (UScalar.cast .Usize b) ⦃ x => x.val = b.val ⦄ok := (ospec_ok _).2 (by simp)

theorem long_number_spec : numbers.long_number code pos ⦃ x next => parse 0 (rest code pos) = some (x.val, rest code next) ⦄ok := by
  have : numbers.long_number_loop code 0#usize pos ⦃ r => parse 0 (rest code pos) = some (192 * r.1.val + r.2.2.val, rest code r.2.1) ⦄ok := by
    refine loop_inv (fun s => parse 0 (rest code pos) = parse s.1.val (rest code s.2)) rfl ?_
    rintro ⟨high, here⟩ same
    unfold numbers.long_number_loop.body
    ob o_sidx _ _ => byte read
    ob cast_spec _ => b hb
    ob o_add _ _ => next hn
    rw [rest_cons (next := next) read (by scalar_tac), parse, toNat_u8, ← hb] at same
    split
    · oend; rwa [if_pos (by scalar_tac)] at same
    · step*
  unfold numbers.long_number
  ob this => ⟨high, next, b⟩ h
  step*

theorem number_parse : numbers.number code pos ⦃ x next => parse 0 (rest code pos) = some (x.val, rest code next) ⦄ok := by
  unfold numbers.number
  ob o_sidx _ _ => byte read
  ob cast_spec _ => b hb
  split; swap; exact long_number_spec
  ob o_add _ _ => next hn
  oend
  show parse 0 _ = _
  rw [rest_cons (next := next) read (by scalar_tac), parse, toNat_u8, ← hb, if_pos (by scalar_tac)]; simp

theorem number_spec {n} (h : Ahead code pos (n :: l)) : numbers.number code pos ⦃ x next => x.val = n ∧ Ahead code next l ⦄ok :=
  ospec_mono number_parse fun ⟨x, next⟩ (e : parse 0 _ = _) => by
    rw [h, List.flatMap_cons, parse_digits, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨e.1.symm, e.2.symm⟩

theorem fill_spec (h : Ahead code pos (xs ++ l)) {n : Usize} (length : n.val = xs.length) (buffer) :
    numbers.fill buffer n code pos ⦃ next out => (out.val.map (·.val)).take n.val = xs ∧ Ahead code next l ∧ out.val.length = buffer.val.length ⦄ok := by
  refine for_inv (fun i s => (s.1.val.map (·.val)).take i = xs.take i ∧ Ahead code s.2 (xs.drop i ++ l) ∧ s.1.val.length = buffer.val.length) ⟨rfl, h, rfl⟩ ?_
  rintro i ⟨old, here⟩ - most ⟨done, ahead, size⟩
  unfold numbers.fill_loop.body
  for_next lt
  · have lt' : i.val < xs.length := by omega
    rw [List.drop_eq_getElem_cons lt'] at ahead
    ob number_spec ahead => ⟨x, next⟩ ⟨hx, ahead⟩
    ob o_supdate _ _ _ => out ⟨room, e⟩
    oend
    refine ⟨lt, ‹_›, rfl, ?_, ahead, by simpa [e] using size⟩
    dsimp only at done ⊢
    rw [e, List.map_set, List.take_add_one, List.take_add_one, List.take_set_of_le le_rfl, done]
    simp [room, lt', hx]
  · have e : i.val = xs.length := by scalar_tac
    oend
    rw [e] at done ahead
    exact ⟨by simpa [length] using done, by simpa using ahead, size⟩

theorem look_up_spec (h : Ahead code pos (xs ++ l)) {n : Usize} (length : n.val = xs.length) (buffer) {table : Slice Usize} {a : _root_.Array ℕ} (same : table.val.map (·.val) = a.toList) :
    numbers.look_up buffer n code pos table ⦃ next out => (out.val.map (·.val)).take n.val = xs.map (a.getD · 0) ∧ Ahead code next l ⦄ok := by
  refine for_inv (fun i s => (s.1.val.map (·.val)).take i = (xs.map (a.getD · 0)).take i ∧ Ahead code s.2 (xs.drop i ++ l)) ⟨rfl, h⟩ ?_
  rintro i ⟨old, here⟩ - most ⟨done, ahead⟩
  unfold numbers.look_up_loop.body
  for_next lt
  · have lt' : i.val < xs.length := by omega
    rw [List.drop_eq_getElem_cons lt'] at ahead
    ob number_spec ahead => ⟨x, next⟩ ⟨hx, ahead⟩
    ob o_sidx _ _ => y hy
    ob o_supdate _ _ _ => out ⟨room, e⟩
    oend
    refine ⟨lt, ‹_›, rfl, ?_, ahead⟩
    dsimp only at done ⊢
    rw [e, List.map_set, List.take_add_one, List.take_add_one, List.take_set_of_le le_rfl, done]
    simp [room, lt', ← hx, ← Array.getElem?_toList, ← same, hy]
  · have e : i.val = xs.length := by scalar_tac
    oend
    rw [e] at done ahead
    exact ⟨by rw [length, done, List.take_of_length_le (by simp)], by simpa using ahead⟩

theorem push_run_spec (all : alloc.vec.Vec Usize) (first n : Usize) :
    numbers.push_run all first n ⦃ r => r.val.map (·.val) = all.val.map (·.val) ++ .range' first.val n.val ⦄ok := by
  refine for_inv (fun i r => r.val.map (·.val) = all.val.map (·.val) ++ .range' first.val i) (by simp) fun i r _ _ done => ?_
  unfold numbers.push_run_loop.body
  for_next lt
  · ob o_add _ _ => x hx; ob o_push _ _ => out e; oend
    exact ⟨lt, ‹_›, rfl, by simp [e, done, hx, List.range'_concat]⟩
  · oend; rwa [show n.val = i.val by scalar_tac]

theorem spread_spec (bases runs : Slice Usize) : numbers.spread bases runs ⦃ r => r.val.map (·.val) = spread (bases.val.map (·.val)) (runs.val.map (·.val)) ⦄ok := by
  unfold numbers.spread spread
  ob o_div _ _ => n hn
  generalize hf : (fun r : ℕ => List.range' _ _) = f
  refine for_inv (fun i r => r.val.map (·.val) = (List.range i).flatMap f) rfl fun i r _ _ done => ?_
  unfold numbers.spread_loop.body
  for_next lt
  · ob o_mul _ _ => a ha; ob o_sidx _ _ => j hj; ob o_sidx _ _ => b hb; ob o_add _ _ => a1 h1; ob o_sidx _ _ => x hx
    ob o_add _ _ => first hs; ob o_add _ _ => a2 h2; ob o_sidx _ _ => y hy; ob push_run_spec _ _ _ => out e; oend
    refine ⟨lt, ‹_›, rfl, ?_⟩
    rw [List.range_succ, List.flatMap_append, e, done]
    subst hf; simp_all
  · oend; exact done.trans (by congr 2; simp; scalar_tac)

theorem list_spec (h : Ahead code pos (xs.length :: (xs ++ l))) :
    numbers.list code pos ⦃ all next => all.val.map (·.val) = xs ∧ Ahead code next l ⦄ok := by
  unfold numbers.list
  ob number_spec h => ⟨n, first⟩ ⟨length, ahead⟩
  ob oo (alloc.vec.from_elem_spec _ _ _ rfl) => zeros ⟨e, -⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  ob fill_spec ahead length _ => ⟨next, out⟩ ⟨all, ahead, size⟩
  oend
  have : out.val.length = n.val := size.trans ((congrArg List.length e).trans List.length_replicate)
  rw [List.take_of_length_le (by simp [this])] at all
  exact ⟨all, ahead⟩
end FV.Numbers
