-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WordRow.lean: a long leaf made of pieces, one after the other, with all inverses taken at once. -/
import KL.WordOk
import KL.Bytes
namespace KL.Word
open KL.Run HashCore.F128 Finset Function

def under : ℕ := 340282366920938463463374607393113505791
/-- The inverse of the product so far, and the inverses of the list, if none is 0. -/
def backwards : List W → W → W × List W
  | [], p => (power p under, [])
  | a :: l, p => let q := backwards l (p * a); (q.1 * a, q.1 * p :: q.2)
def inverses (l : List W) : List W := if l.all (· ≠ 0) then (backwards l 1).2 else l.map (power · under)
theorem power_under (a : W) : power a under = a⁻¹ := by
  by_cases h : a = 0
  · rw [power_eq, h, inv_zero, zero_pow (by decide)]
  have : _root_.Fact p128.Prime := ⟨p128_prime⟩
  refine eq_inv_of_mul_eq_one_left (words.injective ?_)
  rw [power_eq, ← pow_succ, map_pow, map_one, show under + 1 = p128 - 1 by rw [p128_eq]; rfl]
  exact ZMod.pow_card_sub_one_eq_one ((map_ne_zero words).2 h)
theorem backwards_eq : ∀ (l : List W) (p : W), (∀ a ∈ l, a ≠ 0) → p ≠ 0 → backwards l p = (p⁻¹, l.map (·⁻¹))
  | [], p, _, _ => by rw [backwards, power_under]; rfl
  | a :: l, p, h, g => by
    have ⟨a0, h⟩ := List.forall_mem_cons.1 h
    rw [backwards, backwards_eq l _ h (mul_ne_zero g a0)]; exact Prod.ext (by field_simp) (congrArg (· :: _) (by field_simp))
theorem inverses_eq (l) : inverses l = l.map (power · under) := by
  unfold inverses; split; swap; rfl
  rename_i h; rw [backwards_eq _ _ (by simpa using h) one_ne_zero]; simp only [power_under]

inductive Piece | const (c : ℤ) | whole (id : ℕ) (vs : List Var) | coins (k : Name) (v : Var) | inverse (k : Name) | gap
deriving DecidableEq
def Piece.term : Piece → Term
  | const c => ⟨c, [], []⟩ | whole id vs => ⟨1, vs, [leaf id vs]⟩ | coins k v => ⟨1, [v], [(.vec k, [var v])]⟩ | inverse k => ⟨1, [], [coin k under]⟩ | gap => ⟨0, [], []⟩
def spell (j : Var) : List Piece → ℕ → List Term
  | [], _ => []
  | .gap :: xs, o => spell j xs (o + 1)
  | x :: xs, o => let t := x.term; ⟨t.coef, t.bound, (.tie 0, [var j, ⟨o, (radix t.bound).ms⟩]) :: t.fs⟩ :: spell j xs (o + volume (tops t.bound))
def guess : Term → Piece
  | ⟨_, vs, [_, (.leaf id, _)]⟩ => .whole id vs | ⟨_, [v], [_, (.vec k, _)]⟩ => .coins k v | ⟨_, _, [_, (.pow k _, _)]⟩ => .inverse k | t => .const t.coef
/-- The pieces, if the terms are such and hold an inverse. -/
def asRow (params : List Var) (ts : List Term) : Option (Var × List Piece) := match params, ts with
  | [j], ⟨_, _, (.tie 0, [_, ⟨o, _⟩]) :: _⟩ :: _ :: _ :: _ :: _ => let xs := .replicate (min o 1) .gap ++ ts.map guess; if xs.any (· matches .inverse _) ∧ spell j xs 0 = ts ∧ ∀ x ∈ xs, j ∉ x.term.bound ∧ x.term.bound.Nodup then some (j, xs) else none
  | _, _ => none
theorem asRow_ok {params ts j xs} (h : asRow params ts = some (j, xs)) : params = [j] ∧ spell j xs 0 = ts ∧ ∀ x ∈ xs, j ∉ x.term.bound ∧ x.term.bound.Nodup := by
  unfold asRow at h; split at h; swap; cases h
  obtain ⟨a, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h; exact ⟨rfl, a.2⟩
variable (s : View W)
def Piece.table (x : Piece) : Array W := s.table x.term.bound [{ x.term with bound := [] }]
def entries (x : Piece) : Array W := match x with
  | .whole i vs => match s.rep i with
    | .tab shape d => if shape = tops vs ∧ d.size = volume shape then d else x.table s
    | _ => x.table s
  | .coins k v => let d := (s.coin k).1; if d.size = v.top + 1 then d else x.table s
  | _ => x.table s
def turned : Piece → Option W | .inverse k => some (s.ρ k 0) | _ => none
def row : List Piece → List W → Array W → Array W
  | [], _, acc => acc
  | .inverse _ :: xs, inv, acc => row xs inv.tail (acc.push (inv.headD 0))
  | x :: xs, inv, acc => row xs inv (acc ++ entries s x)
def rowW (j : Var) (xs : List Piece) : Rep W := .tab [j.top] (row s xs (inverses (xs.filterMap (turned s))) (.mkEmpty (j.top + 1)))

theorem entries_eq {x : Piece} (hn : x.term.bound.Nodup) : entries s x = x.table s := by
  have key {c vs fs} (hn : List.Nodup vs) {d : Array W} (h : d.size = volume (tops vs)) (g : ∀ l, In l (tops vs) → d.getD (flat (tops vs) l) 0 = sumT s.σ (envAt vs l) [⟨c, [], fs⟩] s.ρ) : d = s.table vs [⟨c, [], fs⟩] := by
    rw [← Array.toList_inj, s.table_list hn]
    refine List.ext_getElem? fun i => ?_
    by_cases lt : i < volume (tops vs); swap; · simp [box_length, h, Nat.le_of_not_lt lt]
    obtain ⟨a, b⟩ := flat_unflat lt
    rw [← b, List.getElem?_map, box_flat a, Option.map_some, ← g _ a, b]; simp [h, lt]
  unfold entries; split
  · split; swap; rfl
    split; swap; rfl
    rename_i e h; obtain ⟨rfl, h⟩ := h
    refine key hn h fun l hl => ?_
    simp only [Piece.term] at hl hn
    simp [Piece.term, leaf, sumT, Term.val, sumOver, prodF, Head.val, View.σ, e, comp_def, var, Aff.val, (envAt_ok hn hl).2.2, Rep.val, hl]
  · dsimp only; split; swap; rfl
    rename_i h
    refine key hn (by simpa [Piece.term, volume, tops] using h) fun l hl => ?_
    obtain _ | @⟨i, _, _, _, hi, _ | _⟩ := hl
    simp [Piece.term, sumT, Term.val, sumOver, prodF, Head.val, View.ρ, envAt, var, Aff.val, flat, tops, volume, h, Nat.lt_succ_of_le hi]
  · rfl
theorem piece_val {j : Var} {c vs fs o} (hj : j ∉ vs) (hn : vs.Nodup) (hf : varsOf fs ⊆ vs) (e : Env) : Term.val s.σ s.ρ e ⟨c, vs, (.tie 0, [var j, ⟨o, (radix vs).ms⟩]) :: fs⟩ =
    if o ≤ e j then (s.table vs [⟨c, [], fs⟩]).getD (e j - o) 0 else 0 := by
  have r (e : Env) : Aff.val e ⟨o, (radix vs).ms⟩ = o + flat (tops vs) (vs.map e) := by rw [← val_radix]; cases vs <;> simp [Aff.val, radix, KL.num]
  have : sumOver vs (prodF s.σ s.ρ ((.tie 0, [var j, ⟨o, (radix vs).ms⟩]) :: fs)) e = ((box (tops vs)).map fun l => if e j = o + flat (tops vs) l then prodF s.σ s.ρ fs (envAt vs l) else 0).sum := by
    rw [← sumOver_box hn _ e]
    refine sumOver_ext _ _ fun e' he => ?_
    have : prodF s.σ s.ρ fs (envAt vs (vs.map e')) = prodF s.σ s.ρ fs e' := by
      simpa [sumT, Term.val, sumOver] using sumT_congr (σ := s.σ) (ρ := s.ρ) [⟨1, [], fs⟩] (fun _ _ => rfl) (fun _ _ => rfl) fun t ht v hv => envAt_map e' (hf (by simp at ht; subst ht; simpa [Term.free, Term.vars] using hv))
    rw [this]; simp [prodF, Head.val, r, he j hj, show Aff.val e' (var j) = e' j by simp [Aff.val, var]]
  rw [Term.val, this, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, s.table_list hn]
  by_cases lt : o ≤ e j ∧ e j - o < volume (tops vs)
  · obtain ⟨a, b⟩ := flat_unflat lt.2
    rw [if_pos lt.1, ← b, List.getElem?_map, box_flat a, List.sum_map_eq_nsmul_single (unflat (tops vs) (e j - o)) _ fun l ne m => if_neg fun g => ne (by rw [g, Nat.add_sub_cancel_left, unflat_flat (mem_box.1 m)]),
      if_pos (by omega)]
    simp [@List.count_eq_one_of_mem _ instBEqOfDecidableEq _ _ _ (box_nodup _) (mem_box.2 a), sumT, Term.val, sumOver]
  · rw [List.sum_eq_zero (by simp only [List.forall_mem_map]; exact fun l m => if_neg fun g => lt (by have := flat_lt (mem_box.1 m); omega)), mul_zero]
    split; swap; rfl
    rw [List.getElem?_eq_none (by simp [box_length]; omega)]; rfl
theorem row_val {j} (e : Env) : ∀ xs acc, (∀ x ∈ xs, j ∉ (Piece.term x).bound ∧ x.term.bound.Nodup) →
    (row s xs ((xs.filterMap (turned s)).map (power · under)) acc).getD (e j) 0 = acc.getD (e j) 0 + sumT s.σ e (spell j xs acc.size) s.ρ
  | [], _, _ => by simp [sumT, row, spell]
  | x :: xs, acc, h => by
    obtain ⟨g, h⟩ := List.forall_mem_cons.1 h
    have add (d : Array W) : (acc ++ d).getD (e j) 0 = acc.getD (e j) 0 + if acc.size ≤ e j then d.getD (e j - acc.size) 0 else 0 := by
      by_cases l : acc.size ≤ e j <;> simp [Array.getElem?_append, l, Nat.not_lt.2, Nat.not_le.1]
    have := row_val e xs (acc ++ x.table s) h
    rw [Array.size_append, Piece.table, s.table_size] at this
    rw [show sumT s.σ e (spell j (x :: xs) acc.size) s.ρ = Term.val s.σ s.ρ e ⟨x.term.coef, x.term.bound, (.tie 0, [var j, ⟨acc.size, (radix x.term.bound).ms⟩]) :: x.term.fs⟩ + sumT s.σ e (spell j xs (acc.size + volume (tops x.term.bound))) s.ρ by
      cases x; iterate 4 rfl
      simp [spell, Piece.term, Term.val, volume, tops], piece_val s g.1 g.2 (by cases x <;> simp [Piece.term, varsOf, leaf, coin, var, Aff.vars, List.flatMap_map]), ← add_assoc, ← add, ← this,
      ← Piece.table, ← entries_eq s g.2]
    cases x <;> try rfl
    rw [row]; congr 2
    rw [← Array.toList_inj]; simp [entries, Piece.table, Piece.term, turned, coin, s.table_list .nil, tops, box, sumT, Term.val, sumOver, prodF, Head.val, power_eq]
theorem rowW_val {params ts j xs} (h : asRow params ts = some (j, xs)) : (rowW s j xs).val = (defineW s params ts).val := by
  obtain ⟨rfl, rfl, k⟩ := asRow_ok h
  funext l
  rw [defineW_val s (List.nodup_singleton _), rowW, inverses_eq, Rep.val, bodyVal, clip]
  refine if_ctx_congr inB_iff (fun g => ?_) fun _ => rfl
  obtain _ | @⟨i, _, _, _, _, _ | _⟩ := g
  simpa [envAt, flat, volume, cube] using row_val s (envAt [j] [i]) _ (.mkEmpty (j.top + 1)) k
end KL.Word
