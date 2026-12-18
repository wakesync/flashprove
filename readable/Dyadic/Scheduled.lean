-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The schedule in the form that a batch takes. -/
import Dyadic.Schedule
import Dyadic.Renders
import Dyadic.Layer
import Dyadic.Lodged
import Dyadic.SharingTold
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec List Readable.Bfloat Bfloat KL.Bf16
open Ends.Model (cell)
attribute [local instance] books reached
variable [Setting] [M : Bfloat] [S : Suits] {x : Both} {L : Starts} {D : Data} {b : Branch}
instance : Spanned := ⟨Slotted.broad, S.longest⟩
theorem stated_iff [Mannered] (g : Grounded whole D x.W) : Stated (Layered ·) x ↔ (whole.exact.Hold x.W ∧ AllStated whole x) ∧ Stepped ends x ∧
    (∀ i < M.frame.layers, Layered i x) ∧ ∀ j < ends.turns, Judged j x := by
  rw [g.exact_iff (Fit.facts (E := ends)).1.2]
  simp only [Stated, Opened, Part, Answered, AllStated, coreRules, hold_all, forall_mem_append, forall_mem_cons, forall_mem_map, mem_range, exactly_iff,
    Whole.lookups, Nat.forall_lt_succ_right]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨a, b, c⟩, d, e⟩, f⟩, p⟩, n⟩, ⟨h, i, j, k, l⟩, m, o, q⟩, r⟩ => ⟨⟨⟨⟨n, fun i u => (parts_iff).2 ⟨(p i u).1.1, (p i u).2.1⟩⟩, ⟨k, i, f, j, nofun⟩,
      (r · · |>.1.1), l, (p · · |>.1.2), h⟩, ⟨⟨c, m, a, b, o, nofun⟩, (r · · |>.2.2.1)⟩, q, d, (r · · |>.2.2.2)⟩, e, (p · · |>.2), r⟩,
    fun ⟨⟨⟨⟨n, p⟩, ⟨k, i, f, j, _⟩, _, l, s, h⟩, ⟨⟨c, m, a, b, o, _⟩, _⟩, q, d, _⟩, e, t, r⟩ =>
      ⟨⟨⟨⟨⟨⟨⟨a, b, c⟩, d, e⟩, f⟩, fun i u => ⟨⟨(parts_iff.1 (p i u)).1, s i u⟩, t i u⟩⟩, n⟩, ⟨h, i, j, k, l⟩, m, o, q⟩, r⟩⟩
theorem stated_of [Mannered] (g : Grounded whole D x.W) (d : Dated ends.data x.W) (k : ∀ q ∈ ends.data, q.1.kind = .data)
    (small : ∀ n l, n.kind ≠ .long → 2 * |x.W n l| < Spec.prime)
    (some : 0 < ends.patterns) (a : AllStated whole x) (e : whole.exact.Hold x.W) (m : whole.more.Hold x.W) : Stated (Layered ·) x := by
  obtain ⟨⟨-, p⟩, -, t, -⟩ := (g.exact_iff (Fit.facts (E := ends)).1.2).1 e
  have core := a.1; simp only [coreRules, hold_all, forall_mem_append, forall_mem_cons, forall_mem_map, mem_range] at core
  obtain ⟨⟨hot, -, -, found, -⟩, turn⟩ := core; erw [Ends.Model.patternRules, if_neg some.ne'] at found
  refine (stated_iff g).2 ⟨⟨e, a⟩, fun ε o => ?_, fun i u => .of (p i u) (firm_layer m u hidden_zero), fun j u =>
    ⟨⟨t j u, fun _ => firm_margins m u _ ((t j u).of_all (.tail _ (.head _)))⟩, fun ε o => ?_, turn j u, a.2.2.2 j u⟩⟩ <;> rw [Dy.val_whole, Int.cast_eq_zero]
  · exact steps_exact small o (Fit.cuts (E := ends)).1 d k hot ((found.of_all (.tail _ (.tail _ (.head _))) ε o).zero _ (.head _))
  · exact noise_exact small ((turn j u ε o).bits _ (.tail _ (.head _))) ((turn j u ε o).zero _ (.tail _ (.tail _ (.head _))))
omit [Setting] in
theorem Dated.sub {E W} (h : Dated D W) (s : E ⊆ D) : Dated E W := h.imp fun _ => .imp_left (·.mono s)
def keysOf (l : List Nm) : List (Spec.Kind × String) := l.map fun n => (n.kind, n.key)
variable (admits : batch.admits L) (sub : whole.late.data ++ batch.layout L ⊆ b.data)
  (prompted : ∀ n ∈ ends.prompted, Behind.data ends (floating ends n) ⊆ b.data)
omit [Setting] in
include sub in
theorem ends_sub : ends.data ++ batch.layout L ⊆ b.data := fun _ m => sub ((mem_append.1 m).elim (by exact mem_append_left _ <| mem_append_right _ ·) (mem_append_right _))
include admits sub prompted
theorem trunk {f} (h : Layers L f) : Trunk (Prior whole b.data ·.W) Free (rank M.frame.layers) L layerNames (Layered ·) (fun _ _ => True) f where
  ahead x a := ⟨⟨rowed admits (Dated.sub a.1 (ends_sub sub)), fun n m => Dated.sub a.1 (prompted n m)⟩, ⟨a.2⟩, a.4⟩
  ends := ⟨(map_map (l := markKeys) ▸ ranked (i := 0) (markKeys.map (.cell, ·)) 0 :), ranked [(.long, "embedded")] 1,
    (ranked (i := 0) (keysOf (wordNames (normWords ⟨0, 0, 0, false⟩ 0 "last/norm"))) 5 :),
    (ranked_answers (keysOf answerNames.tail) (by simp only [answerNames, cons_append, tail_cons]; decide +kernel) :), fun j => (ranked (i := j)
      (keysOf (["score", "noise", "noise#stored", "ceiling", "margins"].map (cell ·) ++ let s := site 0 marginEntry "margins" "margin" []; s.roles.map s.name)) 7 :)⟩
  layers i := ⟨ranked_norm i, ranked [(.cell, "safeguard/sums")] 3, ranked_layer i⟩
  booked := trunk_books
  layer i lt n before := Declares.mono (h i n before (weighed_books lt)) fun _ _ q => ⟨q.1, q.2.1,
    (q.2.2.mono (fun x a => ⟨⟨⟨fun q m => a.1.2 q (long_sub m)⟩, a.1.1.imp fun V v => ⟨v.1.mono fun _ m => sub (mem_append_left _ (mem_append_left _ m)),
      ⟨v.1.mono (append_subset.1 sub).2, admits⟩, fun n c => v.2 n (by simp [c]) (by simp [c])⟩, a.1.3 i lt⟩, a.2⟩) .rfl (fun _ _ => .rfl) fun _ => id).imp_right
      fun k x a => ⟨k x a, trivial⟩⟩
/-- **For any seating**, by what its outputs say. -/
theorem gives_schedule {Q U G T filed r₀ r n m s} {Rest : Known} (data : Coherent b.data) (P : Seated ends Q L) (c : Classed ends) (A : Placing L U)
    (rules : ∀ [Mannered] x, b.rules.Hold x.W ↔ AllStated whole x ∧ Rest x) (out : ∀ [Mannered] x os, Dated b.data x.W → Sent Q os x →
      (∀ o ∈ os, G o) ∧ ((∀ o ∈ os, T o x.θ x.own) ↔ Rest x)) (f : Filed filed r₀ r n) (shaped : Shaped r) (e : r.tables = [] ∧ r.rules = #[])
    (le : n ≤ m) (cached : Cached s) (start : s.exact = #[] ∧ s.all = [] ∧ s.copies = [] ∧ s.named ⊆ r.weights) :
    Gives (schedule.V Q (plainLayer.V U) s r) m fun y => Ran whole b G T s r n y.1.1.2 y.1.2 y.2 :=
  have := guarded_books; have := ended_books
  (After.schedule P c ((Declares.plainLayer A).mono fun _ _ => .imp_right (trunk admits sub prompted)) s r m cached shaped).mono
    fun _ _ _ ⟨l, ⟨p, a, k⟩, ⟨⟨_, few⟩, _, ⟨names, t, nodup, free⟩, logged, sent⟩, left⟩ => have p := p.earlier le; ⟨⟨l, p, a, _, _, ⟨books_free, ⟨_, _, p, left.2.2.1, left.2.2.2.1⟩,
      ⟨e.1, e.2, shaped, f.low⟩, ⟨names, t, nodup, (free · · |>.1)⟩, fun _ _ e a => a.congr e⟩, logged, ⟨_, prior_blank data, f.blank⟩,
      fun x a => (out x _ a.1.1 (sent x a).1).1, fun x g => ⟨g.prior, fun small u => stated_of g (Dated.sub g.1 (append_subset.1 (ends_sub sub)).1)
        (fun q m => data.1 q (ends_sub sub (mem_append_left _ m))) small few ((rules x).1 u).1, fun a u => have u := ((stated_iff g).1 u).1
        ⟨u.1, by rw [rules, (out x _ g.1 (sent x a).1).2, and_iff_right u.2]⟩⟩⟩, k, left, start⟩
end Readable.Direct.Dy
