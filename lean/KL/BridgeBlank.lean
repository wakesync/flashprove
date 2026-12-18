-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeBlank.lean: one committed word that holds given tensors. -/
import KL.BridgeBackKit
import KL.EvenGuide
import KL.ModelBlank
import KL.FewRows
set_option linter.unusedSectionVars false
namespace KL.Bridge
open Finset Function _root_.KL.Even Spec Ends

def col (shape : List ℕ) : Var := ⟨shape.getD 0 0, far⟩
def row (shape : List ℕ) : Var := ⟨shape.getD 1 0, far + 1⟩
/-- Untrusted: each value at its places. A name with a star repeats another tensor. -/
def spread (m : ℕ) (shape : List ℕ) (laid : List Entry) (word : List Term) (d : ℕ) (blank : Blank) : List Term :=
  let place (c : ℤ) (t : Term) : Term := ⟨c * t.coef, t.free.eraseDups ++ t.bound, t.fs.flatMap fun f => match f with
    | (.leaf _, [a, b]) => [(.tie 0, [var (col shape), a]), (.tie 0, [var (row shape), b])] | f => [f]⟩
  (if d = 0 then [] else word.map (place d)) ++ blank.flatMap fun q => ((lower m ⟨#[], fun _ => 0⟩ q.2.2 []).getD []).flatMap fun v => if v.coef = 0 ∨ q.1.key.endsWith "*" then [] else
    (laid.find? (·.n = q.1)).elim [] fun x => x.body.map fun t => place v.coef ⟨t.coef, t.bound, subAll (subBy (q.2.1.zip (x.groups.map radix))) v.fs ++ t.fs⟩
/-- Untrusted: the guide, which also cuts off what a tie can't reach. -/
def keen : Guide := { guide with act D c t := guide.act D c t <|> t.fs.findSome? fun
  | (.tie 0, [x, y]) => [(x, y), (y, x)].findSome? fun
    | (l, ⟨c, [(1, v)]⟩) => if v ∈ t.bound ∧ c ≤ l.most ∧ l.most < c + v.top then some (.axis v (.cut ⟨l.most - c, topName t⟩ ⟨v.top - 1 - (l.most - c), topName t + 1⟩))
      else if v ∈ t.bound ∧ c < l.c ∧ l.c ≤ c + v.top then some (.axis v (.cut ⟨l.c - c - 1, topName t⟩ ⟨v.top - (l.c - c), topName t + 1⟩)) else none
    | _ => none
  | _ => none }
def blankFaults (m id : ℕ) (shape : List ℕ) (laid : List Entry) (word : List Term) (d : ℕ) (zeros : List (List Aff)) (blank : Blank) (body : List Term) (first : List Entry := []) (rows : Option FewRows := none) : List String :=
  let all := (blank.map (·.1)).toArray; let N : Names := ⟨all, all.idxOf⟩
  let A : Stage := ⟨guide, m, N, [], laid, word, d, {}, {}, [], #[], {}⟩
  let D := (rows.elim (Defs.add {} id ⟨none, [var (col shape), var (row shape)], body⟩) fun _ => {}).addAll ((blank.map (·.1)).filterMap A.laidDef)
  let keeps (lo hi : ℤ) (ts : List Term) : Bool := let q := Eqn.opened (rows.elim keen fun _ => guide) m D ⟨none, [], ts⟩
    (lo ≤ 0 ∧ 0 ≤ hi) ∧ q.terms = [] ∨ rows.any fun r => let o := ((q.opened guide m D).opened guide m D).terms; (∀ i ∈ ids o, i < far) ∧ r.keeps m o lo hi
  let nil := keeps 0 0
  need (shape.length = 2 ∧ id < far ∧ ids body = [] ∧ (∀ t ∈ body, t.free ⊆ [col shape, row shape]) ∧ ((∀ i ∈ ids word, i < far) ∧ (∀ r ∈ rows, r.width ≤ shape.getD 0 0 + 1 ∧ r.last ≤ shape.getD 1 0) ∧ ∀ x ∈ par (fun q => keeps q.2.1 q.2.2 q.1.terms) (neat first), x) ∧ nil (⟨-d, [], []⟩ :: word) ∧ ∀ a ∈ zeros, nil [one (.leaf wts, a)]) (fun _ => "the word") ++
  (par (fun q => need ((q.1.kind = .weight ∨ q.1.kind = .guard) ∧ ((laid.find? (·.n = q.1)).any fun x => x.groups.map (volume <| tops ·) = q.2.1.map (·.top + 1)) ∧
    (lower m N (.leaf q.1 (q.2.1.map (.on [·])) - q.2.2) []).any nil) fun _ => s!"{q.1.layer}:{q.1.key}") blank).flatten

variable {p : ℕ} [Big p]
def laidWord (shape : List ℕ) (body : List Term) (rows : Option FewRows := none) : List ℕ → ZMod p := rows.elim (clip shape fun l => sumT 0 (envAt [col shape, row shape] l) body 0) (·.entry ·)
/-- Some rows hold the plainest tensors. -/
def Lying (p : ℕ) [Big p] (shape : List ℕ) (laid : List Entry) (word : List Term) (d : ℕ) (zeros : List (List Aff)) (blank : Blank) (first : List Entry) : Prop := ∃ w : List ℕ → ZMod p, (clip shape w = w ∧ Tidy (neat first) w) ∧
    (∃ W, Lies blank W ∧ W.weights = tensors .weight laid w ∧ W.guard = tensors .guard laid w) ∧ ∀ e, Ok e → sumT (fun _ => w) e word 0 = d ∧ ∀ a ∈ zeros, w (a.map (Aff.val e)) = 0
theorem blank_ok {id shape laid word d zeros blank body first rows} (pr : (p : ℤ) = prime) (c : blankFaults p id shape laid word d zeros blank body first rows = []) : let w : List ℕ → ZMod p := laidWord shape body rows; (clip shape w = w ∧ Tidy (neat first) w) ∧
    (∃ W, Lies blank W ∧ W.weights = tensors .weight laid w ∧ W.guard = tensors .guard laid w) ∧ ∀ e, Ok e → sumT (fun _ => w) e word 0 = d ∧ ∀ a ∈ zeros, w (a.map (Aff.val e)) = 0 := by
  simp only [blankFaults, List.append_eq_nil_iff, par_eq, List.flatten_eq_nil_iff, List.forall_mem_map, need_nil, decide_eq_true_eq, Option.any_eq_true] at c
  generalize Names.mk _ _ = N at c
  obtain ⟨⟨len, low, none, free, ⟨lw, box, tidy⟩, cw, cz⟩, c⟩ := c
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 len
  intro w
  set A : Stage := ⟨guide, p, N, [], laid, word, d, {}, {}, [], #[], {}⟩
  set U := values A [] (fun _ => 0) fun _ => w
  have hD := (show Defs.Hold (plus N U fun _ => w) 0 (rows.elim (Defs.add {} id ⟨.none, [var (col [a, b]), var (row [a, b])], body⟩) fun _ => {}) by
    cases rows; swap; · exact Defs.hold_empty
    refine Defs.hold_empty.add fun e he => ?_
    rw [plus_low low]
    refine (if_pos (show In [_, _] [a, b] from .cons ((val_var _ _).trans_le (he.1 (col [a, b]))) (.cons ((val_var _ _).trans_le (he.1 (row [a, b]))) .nil))).trans ?_
    exact sumT_congr _ (by simp [none]) (fun _ _ => rfl) fun t m v hv => by simpa using envAt_map e (free t m hv)).addAll (laid_all (A := A) (fun _ _ => rfl) (blank.map (·.1)))
  generalize Defs.addAll _ (List.filterMap A.laidDef _) = D at *
  have keeps {lo hi ts} (h : let q := Eqn.opened (rows.elim keen fun _ => guide) p D ⟨.none, [], ts⟩; let o := ((q.opened guide p D).opened guide p D).terms; (lo ≤ 0 ∧ 0 ≤ hi) ∧ q.terms = [] ∨ ∃ r, rows = some r ∧ (∀ i ∈ ids o, i < far) ∧ r.keeps p o lo hi) (e) (he : Ok e) :
      ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ sumT (plus N U fun _ => w) e ts 0 = n := (Eqn.opened_iff (G := rows.elim keen fun _ => guide) (P := fun _ x => ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ x = n) (q := ⟨.none, [], ts⟩) hD).1 (by
    obtain ⟨h, z⟩ | ⟨r, rfl, u, h⟩ := h; · exact fun _ _ => ⟨0, h.1, h.2, by simp [z]⟩
    refine (Eqn.opened_iff (G := guide) hD).1 ((Eqn.opened_iff (G := guide) hD).1 fun e he => ?_)
    rw [sumT_congr (σ' := fun _ => w) _ (fun j m => plus_low (u j m)) (fun _ _ => rfl) fun _ _ _ _ => rfl]; exact FewRows.keeps_ok h he.1) e ⟨he, nofun⟩
  have nil {ts} (h) (e) (he : Ok e) : sumT (plus N U fun _ => w) e ts 0 = 0 := let ⟨_, x, y, z⟩ := keeps (lo := 0) (hi := 0) h e he; z.trans (by rw [y.antisymm x, Int.cast_zero])
  refine ⟨⟨funext fun l => ?_, fun q m e he => by simpa only [neat_val m, plus_low (show wts < far by decide)] using keeps (tidy q m) e he⟩, ⟨least U, ⟨fun n l => ?_, fun q m => ⟨fun e he => ?_, fun l hl => ?_⟩⟩, rfl, rfl⟩, fun e he => ⟨?_, fun x m => ?_⟩⟩
  · rcases rows with _ | r; · unfold w laidWord clip; dsimp only [Option.elim]; split_ifs <;> rfl
    refine ite_eq_left_iff.2 fun g => Int.cast_zero.symm.trans (congrArg Int.cast (show r.entry l = 0 from if_neg fun k => g ?_).symm)
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 k.1; have := box r rfl; simp at *; omega
  · have := ZMod.valMinAbs_mem_Ioc (U n l); rw [pr] at this
    unfold least; obtain ⟨a, b⟩ := this; norm_num [Spec.prime] at *; cases abs_cases (U n l).valMinAbs <;> omega
  · obtain ⟨ts, x, y⟩ := (c q m).2.2
    have := nil y e he
    rw [lower_val _ e x, sumT_nil, add_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, pr] at this
    simpa [vals, comp_def] using this
  · obtain ⟨k, ⟨x, y, z⟩, -⟩ := c q m
    have : ¬ List.Forall₂ (fun g i => i < volume (tops g)) x.groups l := fun h => hl (by
      generalize x.groups = gs, q.2.1 = vs at h z ⊢; clear * - h z
      induction h generalizing vs with
      | nil => cases vs <;> simp_all [tops]
      | cons h _ ih => cases vs with
        | nil => cases z
        | cons v vs => exact .cons (by have := (List.cons.inj z).1; simp at this; omega) (ih _ (List.cons.inj z).2))
    rcases k with k | k <;> simp [least, U, values, k, read, A, y, this]
  · have := nil cw e he
    rw [sumT_cons, sumT_congr (σ' := fun _ => w) _ (fun j m => plus_low (lw j m)) (fun _ _ => rfl) fun _ _ _ _ => rfl] at this
    symm; simpa [neg_add_eq_zero] using this
  · simpa [Head.val, plus_low (show wts < far by decide)] using nil (cz x m) e he
end KL.Bridge
