-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The schedule of a batch with all kinds. After Dyadic/Scheduled. -/
import Dyadic.Scheduled
import Mixed.Books
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy.Mixed
open KL KL.Spec List Readable.Bfloat Bfloat KL.Bf16
open Ends.Model (cell)
attribute [local instance] used reached
variable [Setting] [M : Readable.Mixed] [S : Blends] {x : Both} {D : Data} {b : Branch}
theorem stated_exact [Mannered] (g : Grounded whole M.sizes D x.W) (h : Stated (Layered ·) x) : mix.exact.Hold x.W ∧ AllStated whole x := by
  rw [g.exact_iff (Fit.facts (E := ends)).1.2]
  simp only [Stated, Opened, Part, Answered, AllStated, coreRules, hold_all, forall_mem_append, forall_mem_cons, forall_mem_map, mem_range, exactly_iff,
    Whole.lookups, Nat.forall_lt_succ_right] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b, c⟩, d, e⟩, f⟩, p⟩, n⟩, ⟨h, i, j, k, l⟩, m, o, q⟩, r⟩ := h
  exact ⟨⟨⟨n, fun i u => (p i u).2.parts (p i u).1.1⟩, ⟨k, i, f, j, nofun⟩, (r · · |>.1.1), l, (p · · |>.1.2), h⟩,
    ⟨⟨c, m, a, b, o, nofun⟩, (r · · |>.2.2.1)⟩, q, d, (r · · |>.2.2.2)⟩
theorem stated_of [Mannered] (g : Grounded whole M.sizes D x.W) (d : Dated ends.data x.W) (k : ∀ q ∈ ends.data, q.1.kind = .data)
    (small : ∀ n l, n.kind ≠ .long → 2 * |x.W n l| < Spec.prime)
    (some : 0 < ends.patterns) (a : AllStated whole x) (e : mix.exact.Hold x.W) (m : mix.more.Hold x.W) : Stated (Layered ·) x := by
  obtain ⟨⟨n, p⟩, ⟨chosen, looked⟩, t, clear, probes⟩ := (g.exact_iff (Fit.facts (E := ends)).1.2).1 e
  obtain ⟨core, verdict, copied, lead⟩ := a
  simp only [coreRules, hold_all, forall_mem_append, forall_mem_cons, forall_mem_map, mem_range] at core
  simp only [exactly_iff, Whole.lookups, forall_mem_cons] at looked
  obtain ⟨⟨hot, next, marks, found, report, -⟩, turn⟩ := core; have found' := found; erw [Ends.Model.patternRules, if_neg some.ne'] at found
  have layer i (u : i < M.frame.layers) := Layered.of (p i u)
    (((m.of_all (.head _)).of_all (.head _)).of_all (.tail _ (mem_map.2 ⟨i, mem_range.2 u, rfl⟩)))
  have firm j (u : j < ends.turns) : Firmly x.W false (whole.margins j) :=
    have m := m.of_all (.tail _ (.tail _ (mem_map_of_mem (mem_range.2 u)))); firmly (m.of_all (.tail _ (.head _))) (m.of_all (.head _)) (by listed) ⟨le_rfl, (Nat.zero_add _).le⟩
  refine ⟨⟨⟨⟨⟨⟨⟨marks, found', hot⟩, copied, fun ε o => ?_⟩, looked.2.1⟩, fun i u => ⟨⟨(layer i u).1, probes i (Nat.lt_succ_of_lt u)⟩, (layer i u).2⟩⟩, n⟩,
    ⟨probes _ (Nat.lt_succ_self _), looked.1, looked.2.2.1, chosen, clear⟩, next, report, verdict⟩, fun j u =>
    ⟨⟨t j u, fun _ => firm j u _ ((t j u).of_all (.tail _ (.head _)))⟩, fun ε o => ?_, turn j u, lead j u⟩⟩ <;> rw [Dy.val_whole, Int.cast_eq_zero]
  · exact steps_exact small o (Fit.cuts (E := ends)).1 d k hot ((found.of_all (.tail _ (.tail _ (.head _))) ε o).zero _ (.head _))
  · exact noise_exact small ((turn j u ε o).bits _ (.tail _ (.head _))) ((turn j u ε o).zero _ (.tail _ (.tail _ (.head _))))
abbrev alone' : Spec.Starts := fun _ _ _ => false
omit [Setting] in
theorem admits : batch.admits alone' := fun _ _ j a c => (if_pos (a.trans_le (S.longest.ge.trans c))).trans_le zero_le
omit [Setting] in
theorem data_eq : mix.late.data = bodyData batch ++ (scan.data batch ++ (several.data ++ [])) ++ ends.data := rfl
variable (data : Coherent b.data) (sub : mix.late.data ⊆ b.data) (all : M.unshown = [] ∧ M.terms.prompted = none)
omit [Setting] in
include sub in
theorem ends_sub : ends.data ++ batch.layout alone' ⊆ b.data := by
  rw [show batch.layout alone' = [] by simp [Batch.layout, S.flat], append_nil]; exact fun _ m => sub (mem_append_right _ m)
include data sub all
omit all in
theorem ahead {i W} (lt : i < M.frame.layers) (a : Prior whole M.sizes b.data W) : Ahead i alone' W := by
  obtain ⟨⟨V, v, same⟩, long, c⟩ := a
  have valued {E} (s : E ⊆ mix.late.data) : Based E W := ⟨fun q m l k => by
    have := data.1 q (sub (s m)); rw [same q.1 (by simp [this]) (by simp [this])]; exact v.2 q (sub (s m)) l k⟩
  refine ⟨⟨⟨V, v.mono fun _ m => sub (mem_append_left _ (mem_append_left _ m)), ⟨v.mono fun _ m => ends_sub sub (mem_append_right _ m),
    admits⟩, fun n c => same n (by simp [c]) (by simp [c])⟩, fun e o => ((c e o).2 i lt).1.1, fun e o => ((c e o).2 i lt).1.2⟩,
    valued fun _ m => ?_, ⟨fun q m => long q ?_⟩, valued fun _ m => ?_, fun e o => ((c e o).2 i lt).2⟩
  · rw [data_eq]; exact mem_append_left _ (mem_append_right _ (mem_append_left _ m))
  · rw [long_eq]; exact mem_append_left _ m
  · rw [data_eq]; exact mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))
theorem trunk {f} (h : Layers alone' f) : Trunk (Prior whole M.sizes b.data ·.W) Free (rank M.frame.layers) alone' layerNames (Layered ·) Housing f where
  ahead x a := ⟨⟨rowed admits (Dated.sub a.1 (ends_sub sub)), by simp [Prompted, show ends.prompted = none from all.2]⟩, ⟨fun q m => a.2 q (by
    rw [long_eq]; exact (mem_append.1 m).elim (mem_append_left _ <| mem_append_left _ ·) (mem_append_right _))⟩, (a.3 · · |>.1)⟩
  ends := ⟨(map_map (l := markKeys) ▸ ranked (i := 0) (markKeys.map (.cell, ·)) 0 :), ranked [(.long, "embedded")] 1,
    (ranked (i := 0) (keysOf (wordNames (normWords ⟨0, 0, 0, false⟩ 0 "last/norm"))) 5 :),
    (ranked_answers (keysOf answerNames.tail) (by simp only [answerNames, cons_append, tail_cons]; decide +kernel) :), fun j => (ranked (i := j)
      (keysOf (["score", "noise", "noise#stored", "ceiling", "margins"].map (cell ·) ++
        let s := site 0 marginEntry "margins" "margin" []; s.roles.map s.name)) 7 :)⟩
  layers i := ⟨(ranked (i := i) (tagsOf (wordNames (normWords ⟨0, 0, 0, false⟩ 0 "norm1"))) 2 :), ranked [(.cell, "safeguard/sums")] 3, ranked_layer i⟩
  booked := ⟨float_end (.head _), float_end (q := (_, _)) (by simp [Bfloat.endGroups]), float_end (q := (_, _)) (by simp [Bfloat.endGroups]),
    fun _ h => ⟨weighed_used h ("numbers1", _) (mem_append_left _ (by simp [Bfloat.layerGroups, wordGroups])), weighed_used h _ (.head _)⟩⟩
  layer i lt n before := Declares.mono (h i n before (weighed_used lt)) fun _ _ q => ⟨q.1, q.2.1,
    q.2.2.mono (fun x a => ⟨ahead data sub lt a.1, a.2⟩) .rfl (fun _ _ => .rfl) fun _ => id⟩
omit data sub all
local instance : Dy.Fit whole.ends := inferInstanceAs (Dy.Fit ends)
theorem gives_schedule {U filed r₀ r n m s} (data : Coherent mix.late.data) (all : M.unshown = [] ∧ M.terms.prompted = none)
    (P : Seated ends alone.V alone') (A : Placing alone' U) (f : Filed filed r₀ r n) (shaped : Shaped r) (e : r.tables = [] ∧ r.rules = #[])
    (le : n ≤ m) (cached : Cached s) (start : s.exact = #[] ∧ s.all = [] ∧ s.copies = [] ∧ s.named ⊆ r.weights) :
    Gives (schedule.V alone.V (layer.V U) s r) m fun y =>
      Ran mix.late.toBranch (·.Good [Model.card]) (·.True [Model.card]) s r n y.1.1.2 y.1.2 y.2 := by
  have := guarded_used; have := ended_used; have c : Classed ends := by simp [Classed, all.2]
  have out [Mannered] (x : Both) os (s : Sent alone.V os x) : (∀ o ∈ os, o.Good [Model.card]) ∧
      ((∀ o ∈ os, o.True [Model.card] x.θ x.own) ↔ ClientsHeard ends x ∧ ends.unveilRule.Hold x.W) := by
    obtain ⟨number, scored, s, rfl, i⟩ := s
    have each := s.iff (T := (·.True [Model.card] x.θ x.own)) fun _ lt _ h => ⟨h.good lt, h.true_iff lt S.flat⟩
    have := reveal_alone S.flat all ((plain_eq (E := ends) all.2).2.2 ▸ i)
    simp only [forall_mem_cons, each.2, this.2]; exact ⟨⟨this.1, each.1⟩, and_comm⟩
  exact (After.schedule P c ((declares_layer A).mono fun _ _ => .imp_right (trunk data (fun _ => id) all)) s r m cached shaped).mono
    fun _ _ _ ⟨l, ⟨p, a, k⟩, ⟨⟨_, few⟩, _, ⟨names, t, nodup, free⟩, logged, sent⟩, left⟩ => have p := p.earlier le
    ⟨⟨l, p, a, _, _, ⟨used_free, ⟨_, _, p, left.2.2.1, left.2.2.2.1⟩, ⟨e.1, e.2, shaped, f.low⟩, ⟨names, t, nodup, (free · · |>.1)⟩,
      fun _ _ e a => a.congr e⟩, logged, ⟨_, prior_blank data, f.blank⟩, fun x a => ⟨(out x _ (sent x a).1).1, (sent x a).2⟩,
      fun x g => have rules := plain_iff (U := whole) (x := x) ⟨rfl, S.slots⟩ all.2
      ⟨g.prior, fun small u => stated_of g (Dated.sub g.1 (subset_append_right ..)) (fun q m => data.1 q (mem_append_right _ m)) small few
        (rules.1 u).1, fun a u => have u := stated_exact g u
        ⟨u.1, rules.trans ((and_iff_right u.2).trans (out x _ (sent x a).1).2.symm)⟩⟩⟩, k, left, start⟩
end Readable.Direct.Dy.Mixed
