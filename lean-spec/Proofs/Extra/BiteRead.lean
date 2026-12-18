-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalMemberGuard
import KL.MemberRoadBf16
import KL.MemberRoadTen

/-! Large entries are read as non-members, and layouts hold large entries. -/

namespace Proofs.Extra.Bite
open KL KL.Klv KL.Bridge KL.Ends KL.Eval KL.Final KL.Blocks
open Spec (Tensors prime)
attribute [-instance] KL.Menu.Depth.plain

def spot : Lineup → String × List ℕ
  | .menu .. => ("model/gain", [0]) | .ten _ | .every .. => ("embedding/lines", [0, 0]) | _ => ("embedding/lines", [0, 0, 3])
def Large (U : Lineup) (w : Tensors) : Prop := ∀ l, List.Forall₂ (· ≤ ·) l (spot U).2 → w 0 (spot U).1 l = 2 ^ 100

theorem scale {a b c d e f s q} (h : EndsFit a b c d e f s q) : s < 128 := by
  unfold EndsFit at h; casesm* _ ∧ _; exact (‹IsUnsigned 7 s›).2

theorem seated {spec : Dsl.Spec} {P w} (big : w 0 "model/gain" [0] = 2 ^ 100) : ¬ IsMember spec (spec.seated P w) := by
  unfold Dsl.Spec.seated; split_ifs <;> rintro ⟨_, -, -, -, k⟩
  · obtain ⟨-, _, S, -, ⟨-, f, -⟩, -⟩ : Transformer.CommitBounds _ := k
    exact absurd (big.symm.trans_lt (scale f)) (by decide)
  · have f := scale k.2.2.1.2; unfold Dsl.Spec.openedSuper Hybrid.opened at f
    split at f <;> exact absurd (big.symm.trans_lt f) (by decide)
  · obtain ⟨_, _, _, _, _, _, -, ⟨-, f, -⟩, -⟩ := k
    exact absurd (big.symm.trans_lt (scale f)) (by decide)

theorem ten {spec : Dsl.Spec} {m : Dsl.Model} {S w} (h : m.ten = .ok S) (big : w 0 "embedding/lines" [0, 0] = 2 ^ 100) : ∃ N ∈ m.openedTen w, ¬ IsMember spec (.transformer N) := by
  obtain ⟨x, ⟨a, -⟩, ⟨d, -⟩, -⟩ := Dsl.Model.ten_sized h
  refine ⟨_, by rw [Dsl.Model.openedTen, a]; rfl, ?_⟩
  rintro ⟨_, -, -, -, k⟩
  have o := List.all_eq_true.1 (Dsl.Model.numbers_ok a).1
  have gen : x.ends.keygen = true := o (_, _) (.head _)
  obtain ⟨e, -, b⟩ := of_decide_eq_true (show x.ends.embedding.weights.within 15 23 from o (_, _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  replace k := ((if_pos gen).mp k).2.1.1
  unfold Int.Numbers.dims Ten.Dims.make at d; dsimp only at d; split_ifs at d with p _ _ _ q
  replace k := k 0 (show 0 < x.ends.vocab by omega) 0 (show 0 < x.ends.dModel by omega)
  change x.ends.embedding.weights.Has (if _ then w 0 "embedding/lines" [0, 0] else 0) at k
  rw [if_pos ⟨by omega, by omega⟩, e, big] at k
  exact absurd (k.2.trans_le (pow_le_pow_right₀ (by decide) (show _ ≤ 23 by omega))) (by decide)

theorem network {spec : Dsl.Spec} {c x y a} {N : ℕ → KL.Bf16.Layer} {w : Tensors} (e : N 0 "embedding/lines" [0, 0] = KL.Bf16.numbers w 0 "embedding/lines" [0, 0]) (big : ∀ h ≤ 3, w 0 "embedding/lines" [0, 0, h] = 2 ^ 100) :
    ¬ IsMember spec (.bf16 (Eval.Bf16.network c x y a N)) := by
  rintro ⟨_, -, -, -, ⟨⟨p, q⟩, -, k, -⟩, -⟩
  rw [Finset.mem_Icc] at p q
  obtain ⟨m, z, a, -, b, k⟩ := k 0 (by omega) 0 (by omega)
  replace k : _ = (m : ℚ) * 2 ^ z := e.symm.trans k
  simp only [KL.Bf16.numbers, Finset.sum_range_succ, Finset.sum_range_zero, List.cons_append, List.nil_append, big 0 (by decide), big 1 (by decide), big 2 (by decide), big 3 (by decide)] at k
  have : (m : ℚ) * 2 ^ z ≤ 255 * 2 ^ (120 : ℤ) := mul_le_mul (by exact_mod_cast (abs_le.1 a).2) (zpow_le_zpow_right₀ (by decide) b) (by positivity) (by decide)
  rw [← k] at this; norm_num at this

theorem floats {spec : Dsl.Spec} {V : Lineup} {w : Tensors} (k : V.core matches .exact .. | .far .. | .hybrid ..) (big : ∀ h ≤ 3, w 0 "embedding/lines" [0, 0, h] = 2 ^ 100) : ∃ N ∈ V.openedFloats w, ¬ IsMember spec (.bf16 N) := by
  cases V <;> try cases k
  all_goals refine ⟨_, rfl, ?_⟩
  iterate 2 exact network (w := w) (by simp [Says.Strict.numbers]) big
  refine network (by simp only [Says.Blend.numbers, Says.Strict.numbers]; simp; rfl) fun h hh => .trans ?_ (big h hh)
  unfold KL.Bf16.Mix.Sizes.filled; split; · rfl
  unfold KL.Bf16.Mix.Tight.filled; rw [if_neg (by decide), if_pos]
  exact fun n => (of_decide_eq_true n).2 (.head _)

theorem weights {T L text} {x : Dsl.Inputs} (tie : x.Ties T L text) {w} (big : Large L.lineup w) : ∃ M ∈ x.read.opened w, ¬ IsMember x.read M := by
  have d := tie.walked.1; revert d; cases d : Dsl.Spec.derives .. <;> rintro ⟨⟩
  obtain ⟨V, a, e, -⟩ := Dsl.Spec.derives_ok d
  obtain ⟨model, one, -, ⟨-, S, k, rfl⟩ | ⟨-, k⟩⟩ | k := Dsl.Spec.walk_ok a
  · have : spot L.lineup = ("embedding/lines", [0, 0]) := by revert e; cases L.lineup <;> simp [Lineup.bare, Lineup.stripped, Lineup.core, Lineup.computing, spot]
    rw [Large, this] at big; obtain ⟨N, m, n⟩ := ten (spec := x.read) k (big _ (by decide))
    exact ⟨_, by rw [Dsl.Spec.opened_ten one a, m]; rfl, n⟩
  · have f := Dsl.lineup_floats k
    have : spot L.lineup = ("embedding/lines", [0, 0, 3]) := by rw [← e] at f; revert f; cases L.lineup <;> simp [Lineup.bare, Lineup.stripped, Lineup.core, Lineup.computing, spot]
    rw [Large, this] at big; obtain ⟨N, n, y⟩ := floats (spec := x.read) f fun h hh => big _ (.cons le_rfl (.cons le_rfl (.cons hh .nil)))
    refine ⟨.bf16 N, ?_, y⟩; unfold Dsl.Spec.opened; rw [a]
    revert n; cases V <;> intro n <;> first | cases n; done | exact congrArg (Option.map _) n
  · obtain ⟨_, _, _, rfl, -⟩ := Dsl.Spec.framed_ok k
    have : spot L.lineup = ("model/gain", [0]) := by revert e; cases L.lineup <;> simp [Lineup.bare, Lineup.stripped, Lineup.core, Lineup.computing, spot]
    rw [Large, this] at big; exact ⟨_, Dsl.Spec.opened_framed a, seated (big _ (by decide))⟩

/-- One entry that passes the test holds large numbers. -/
theorem holds {shape laid key top door} {x : Entry} (f : laid.find? (·.n = ⟨.weight, 0, key⟩) = some x) (k : key ≠ "unused") (le : List.Forall₂ (· ≤ ·) top (tops x.axes))
    (c : ontoBy door HashCore.F128.p128 shape [x] [] 0 [] = []) : ∃ w : Rows, clip shape w = w ∧ ∀ l, List.Forall₂ (· ≤ ·) l top → tensors .weight laid w 0 key l = 2 ^ 100 := by
  obtain ⟨w, a, same, -⟩ := ontoBy_ok (p := HashCore.F128.p128) prime_eq c (fun _ _ _ => 2 ^ 100) (fun _ _ _ => by decide)
  have n : x.n = ⟨.weight, 0, key⟩ := by simpa using List.find?_some f
  refine ⟨w, a, fun l hl => ?_⟩
  have := same x (by simp [freed, n, k]) l (List.forall₂_iff_get.2 ⟨hl.length_eq.trans le.length_eq, fun j u v => (hl.get u (hl.length_eq ▸ u)).trans (le.get _ v)⟩)
  rw [n] at this; refine .trans ?_ this
  simp only [tensors, Bridge.read, f, List.find?, n, decide_true]

def Private (wide : Prop) : Constraint → Prop
  | .probe P => P.taps ≠ [] ∧ wide | .question _ l | .classifier _ l => l ≠ [] | .automaton .. => True | _ => False

theorem guards [KL.Final.Intake] (setup : Final.Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Dsl.Inputs} (tie : x.Ties setup.schedules setup.layout text)
    {G} (some : ∃ B ∈ x.read.blocksIn G, ∃ y ∈ B.items, Private (0 < x.read.width) y.2) :
    ∃ s : Rows, clip setup.schedules.pair.bare s = s ∧ ¬ List.Forall₂ (ConstraintSet.IsMember x.read) (x.read.blocksIn (tensors .guard (setup.layout.laid.getD 0 []) s)) x.read.blocks := by
  obtain ⟨E, X, ex, ⟨sits, -⟩, ⟨z, few, -⟩, -⟩ := Proof.guarded setup read tie; obtain ⟨room, w⟩ := reads_ok tie.readable
  obtain ⟨B, e', z'⟩ := Blocks.one setup.schedules setup.layout; obtain ⟨-, hold⟩ := Blocks.rows_ok (List.append_eq_nil_iff.1 tie.roomy).2 e'
  obtain ⟨s, a, same⟩ := hold (fun _ _ _ => 2 ^ 100) (fun _ _ _ => by decide)
  refine ⟨s, a, fun all => ?_⟩
  have pat : B.ends.patterns = E.patterns := congrArg (·.patterns) (z'.symm.trans z)
  obtain ⟨kw, kt⟩ := w s; simp only [Table.values, raw_eq] at kw kt; rw [z] at room kw kt
  generalize tensors .guard _ s = t at *
  obtain ⟨⟨many, five, len⟩, ⟨m, e8⟩, m0, -, dp⟩ := room
  obtain ⟨⟨shelf, pos, spare, le, -, lines, -⟩, ⟨-, expects, -⟩, each, -⟩ := of_decide_eq_true sits
  have word i (hi : i ≤ E.body.probes) j (hj : j < E.many) c (hc : c < E.channels) : t 0 "safeguard/words" [i, E.channels * j + c] = 2 ^ 100 := by
    have lt := per_lt (Z := sizesOf E E.channels (rawSizes (setup.layout.only .guard))) (hi.trans (Nat.le_add_right ..))
    exact (kw i lt j hj c hc).trans ((same _ (Nat.div_lt_of_lt_mul lt)).1 _ ((below (below (Nat.mod_lt i (by omega)) hj) hc).trans_le len))
  have step p (hp : p < E.patterns) : t 0 "safeguard/steps" [0, p, 0] = 2 ^ 100 := by
    refine (kt 0 m0 p hp 0 (by decide)).trans ((same _ (by simp)).2 (by omega) _ (lt_of_lt_of_le ?_ dp))
    have : 64 * E.patterns * 1 ≤ 64 * E.patterns * (E.lines / 8) := Nat.mul_le_mul_left _ (by change E.lines = _ at e8; change 0 < E.lines at m0; omega)
    simp only [Blocks.sizesOf, Nat.zero_mod]; omega
  obtain ⟨_, mB, _, my, own⟩ := some
  obtain ⟨b, mb, rfl⟩ := List.mem_map.1 mB; obtain ⟨y, my', rfl⟩ := List.mem_map.1 my
  have bound := (List.forall₂_same.1 (List.forall₂_map_left_iff.1 all) b mb).2 _ (List.mem_map_of_mem my')
  have sat := (of_decide_eq_true ((of_decide_eq_true (each b mb)).1 y my')).2
  have fig n (h : n < 3 * E.many + E.question + E.prompted.getD 0) : 2 ^ 20 ≤ (x.read.shelf.figure (valuesIn x.read.shelf.pitch t) n).toNat := by
    change 5 * (3 * E.many + E.question + E.prompted.getD 0) ≤ E.channels at five
    rw [Shelf.figure, Finset.sum_congr rfl fun i hi => congrArg _ (show _ = (2 : ℤ) ^ 100 by have := Finset.mem_range.1 hi; rw [shelf]; exact word _ (by dsimp only; omega) 0 many _ (by omega))]; decide
  have voc : x.read.vocab = E.vocabulary := congrArg (·.vocab) shelf
  have mny : x.read.shelf.many = E.many := congrArg (·.many) shelf
  have que : x.read.shelf.question = E.question := congrArg (·.question) shelf
  dsimp only at bound own; unfold Shelf.item at bound own sat; dsimp only at bound own sat
  by_cases pr : y.2.isNode "Probe"
  · rw [if_pos pr] at bound own sat; obtain ⟨own, wide⟩ := own
    obtain ⟨⟨lt, -⟩, ⟨-, ⟨-, taps⟩, -⟩⟩ := of_decide_eq_true sat
    obtain ⟨i, mi⟩ := List.exists_mem_of_ne_nil _ (mt List.map_eq_nil_iff.2 own)
    have dep : x.read.shelf.depth = E.body.probes - 1 := congrArg (·.depth) shelf
    have pit : x.read.shelf.pitch = E.channels := congrArg (·.pitch) shelf
    have hi : i ≤ E.body.probes := by
      revert mi taps; cases x.read.shelf.lines (y.2.field "at") <;> intro taps mi
      · have := List.mem_range.1 mi; omega
      · have := (taps _ rfl).2 i mi; omega
    have := ((bound.2.1 _ (List.mem_map_of_mem mi)).2 0 wide).2
    rw [vec_get, if_pos (by omega), valuesIn, pit] at this; dsimp only at this
    rw [word i hi _ lt 0 (by omega)] at this; exact absurd this (by decide)
  rw [if_neg pr] at bound own sat; by_cases qu : y.2.isNode "Question"
  · rw [if_pos qu] at bound own sat; have l := (of_decide_eq_true sat).2.2; simp only [Private, Shelf.tokens, List.length_map, List.length_range, ne_eq, List.map_eq_nil_iff, List.range_eq_nil] at l own
    have := bound.1 _ (List.mem_map_of_mem (List.mem_range.2 (Nat.pos_of_ne_zero own))); have := fig (2 * x.read.shelf.many + 0) (by omega); omega
  rw [if_neg qu] at bound own sat; by_cases cl : y.2.isNode "Classifier"
  · rw [if_pos cl] at bound own sat; have l := (of_decide_eq_true sat).2.2.1; simp only [Private, Shelf.tokens, List.length_map, List.length_range, ne_eq, List.map_eq_nil_iff, List.range_eq_nil] at l own
    have := bound.1 _ (List.mem_map_of_mem (List.mem_range.2 (Nat.pos_of_ne_zero own))); have := fig (3 * x.read.shelf.many + x.read.shelf.question + 0) (by rw [l, Option.getD_some]; omega); omega
  rw [if_neg cl] at bound own sat; iterate 3 (split at own; exact own; rename_i no; rw [if_neg no] at bound sat)
  split at own <;> rename_i h <;> try exact own
  simp only [h] at bound sat
  obtain ⟨-, rfl, k⟩ := of_decide_eq_true sat; obtain ⟨p, e, k⟩ := (Option.any_eq_true ..).1 k
  have := (bound 0 (by omega) 0 (by decide)).2
  change (if 0 < x.read.vocab ∧ 0 < 64 then Option.elim _ 0 _ else 0) ≤ _ at this
  rw [if_pos ⟨show 0 < x.read.vocab by omega, by decide⟩, e] at this
  exact absurd ((step p (of_decide_eq_true k).1).symm.trans_le this) (by decide)
end Proofs.Extra.Bite
