-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The promises of a batch that serves a list of readers. -/
import Prover.Promise
import KL.FreeSigns
noncomputable section
namespace Readable.Key
open KL KL.Klv KL.Bridge Direct Roll
local notation "F" => ZMod prime
local notation "Values" => List ℕ → ZMod prime
variable {K : Key} {N : Labels} {L : Setup} {J : Roll.Job} {M : Meaning}
theorem unused {A} (t : K.Tidy) : ∀ i ∈ [14, 2 ^ 24 + 15, 2 ^ 24 + 14], i ∉ (K.thin N A).pair.begin.ids := fun i m n => by
  have u := t.batch.1.base.2 i; have v := t.owns i; rw [batch_ids.2.1] at n; revert m n u v
  cases K.batch.index <;> simp only [Option.elim, IsListed, Numbered, List.mem_append, List.mem_cons, List.not_mem_nil] <;> grind (splits := 40)
theorem promise_kept {H maskOf} (t : K.Tidy) (placed : J.Placed (K.slim N).unfed L) (lists : J.Lists K N) (blind : Blind (K.slim N) M) :
    (K.promise N L J M maskOf).Kept K N H (K.asides N L J M) ∧
    ∀ i ∈ K.batch.drawn.map (·.1), i ∉ (K.asides N L J M).batch.rule.ids := by
  have free := unused (N := N) (A := K.asides N L J M) t
  refine ⟨⟨⟨⟨(by decide : [14, 2 ^ 24 + 15, 2 ^ 24 + 14].Nodup), fun q m => (by decide : ∀ i ∈ [14, 2 ^ 24 + 15, 2 ^ 24 + 14], i < 2 ^ 44) _ (List.mem_map_of_mem (f := (·.1)) m)⟩,
      fun q m => free _ (List.mem_map_of_mem (f := (·.1)) m)⟩,
    fun g l => ⟨⟨anyProps_names, rfl, fun _ m => (anyProps_ids.1 m :)⟩, fun G σ ρ now => ((Roll.Job.once_rule blind g).2 G σ ρ now).1, fun σ σ' h k => ?_,
      List.forall_mem_singleton.2 (.inl ⟨.head _, .inl rfl⟩)⟩,
    ⟨⟨⟨anyProps_names, rfl, fun _ => anyProps_ids.1⟩, fun _ _ _ _ => placed.vow_iff.1, placed.neatly, List.forall_mem_cons.2 ⟨.inr (.inl (.head _)),
        List.forall_mem_cons.2 ⟨.inl ⟨.head _, .inl rfl⟩, List.forall_mem_cons.2 ⟨.inl ⟨.tail _ (.tail _ (.head _)), .inr (.head _)⟩, fun q m => .inr (.inr (.inl (lists.sub q m)))⟩⟩⟩⟩,
      ⟨anyProps_names, rfl, fun _ => anyProps_ids.1⟩, fun _ _ _ _ => Roll.Job.mine_iff.1, fun _ _ i k => k.congr (i _ (.head _)) fun q m => i q (.tail _ m),
        List.forall_mem_cons.2 ⟨.inr (.inl (.head _)), List.forall_mem_map.2 fun x m => .inr (.inr (.inr ⟨rfl, .tail _ (List.mem_map_of_mem (List.mem_map_of_mem m)),
          ((t.own.2 x m).1.trans_lt' (by decide)).ne'⟩))⟩⟩, fun _ => .head _, .head _, .inr (.head _)⟩, List.forall_mem_map.2 fun q m k => ?_⟩
  · have := clip_congr (h _ (.head _))
    cases g <;> cases l <;> first | exact (blind.1 _).1 (this ▸ (blind.1 _).2 k) | exact (blind.2 _).1 (this ▸ (blind.2 _).2 k)
  · have n := (t.numbers.1 q m).1; have := anyProps_ids.1 k
    simp only [List.map_append, List.map_cons, Roll.Job.shared, List.mem_append, List.mem_cons] at this
    rcases this with (e | u) | e | e | u
    any_goals exact absurd (e ▸ n) (by decide)
    · have := t.owns _ (by erw [List.map_map] at u; exact u); unfold Numbered at n; omega
    · obtain ⟨y, u, e⟩ := List.mem_map.1 u; obtain ⟨x, v, e'⟩ := List.mem_map.1 (lists.sub y u)
      exact lists.apart x v (e'.trans e ▸ List.mem_map_of_mem m)
/-- A witness's array that nothing names is free. -/
theorem _root_.Readable.Direct.Provers.signs_mem {S first link batch} (x : Provers S first link batch) {q} (m : q ∈ batch.wit)
    (free : q.1 ∉ wts :: guardWts :: S.batch.book.base ++ S.config.own ++ (x.scrolls.plans S).names S) : q.1 ∈ x.scrolls.signs S :=
  List.mem_eraseDups.2 (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨false, .head _, List.mem_flatMap.2 ⟨_, .head _, List.mem_filterMap.2
    ⟨.act (.own (witnessId q.1) (.witness q.1)), List.mem_map_of_mem (List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2
      ⟨(witnessId q.1, How.witness q.1), List.mem_append_right _ (List.mem_map_of_mem m), rfl⟩))), rfl⟩⟩⟩, by simpa using free⟩)
theorem unread (t : K.Tidy) (lists : J.Lists K N) : let U := (K.slim N).unfed; ∀ i ∈ [2 ^ 24 + 15, 2 ^ 24 + 14], ∀ l : Roll.Shapes,
    l ⊆ (roll, rollShape (holders U) U.part.own) :: U.part.own ++ J.shared U → i ∉ l.map (·.1) := fun i m l sub k => by
  have free := unused (N := N) (A := ⟨fun _ => {}, {}, [], [], []⟩) t i (.tail _ m)
  simp only [batch_ids.2.1, List.mem_append, not_or] at free
  have := List.map_subset (·.1) sub k
  have low : i ∉ [roll, wts, guardWts] := by clear * - m; revert i; decide
  simp only [List.map_append, List.map_cons, Roll.Job.shared, List.mem_append, List.mem_cons] at this
  rcases this with (u | u) | u | u | u; · simp [u] at low
  · exact free.2 (by erw [List.map_map] at u; exact u)
  iterate 2 simp [u] at low
  · obtain ⟨y, u, e⟩ := List.mem_map.1 u; exact free.1.2.2 (List.mem_append_right _ (e ▸ lists.sub y u))
/-- No rule or promise names the array i, and it isn't public. -/
def Unnamed (T : Papers) (X : Scrolls) (i : ℕ) : Prop := (T.index.carried = [] ∧ X.fills = []) ∧
  ∀ q ∈ [(T.model.part, X.model.1.promised), (T.guard.part, X.guard.1.promised), (T.part, X.batch.1.promised)], i ∉ q.1.data.map (·.1) ∧
    ∀ R ∈ [q.1.rules.getD 0 {}, q.2.getD 0 {}], R.debts = [] ∧ i ∉ R.ids
theorem promise_unnamed {H maskOf first link batch} (t : K.Tidy) (lists : J.Lists K N) : let A := K.asides N L J M; let T := K.papers N H A
    ∀ y : Provers T.pair first link batch, (K.promise N L J M maskOf).Has K N A y → ∀ i ∈ [2 ^ 24 + 15, 2 ^ 24 + 14], Unnamed T y.scrolls i := by
  intro A T y has i m
  have off := unread t lists i m
  have once g : i ∉ (K.side g).commit.shapes.map (·.1) ∧ ∀ R ∈ [(A.once g).rule, {}], R.debts = [] ∧ i ∉ R.ids := ⟨fun k => by
      have := (List.forall_mem_map.2 (t.each g false).1.listed.2 i (by erw [List.map_map] at k; exact k)).1; simp at m; omega,
    List.forall_mem_cons.2 ⟨⟨rfl, fun k => by cases List.mem_singleton.1 (anyProps_ids.1 k); exact absurd m (by decide : 5 ∉ _)⟩, List.forall_mem_singleton.2 ⟨rfl, nofun⟩⟩⟩
  refine ⟨⟨rfl, rfl⟩, List.forall_mem_cons.2 ⟨once false, List.forall_mem_cons.2 ⟨once true, List.forall_mem_singleton.2 ⟨fun k => ?_,
    List.forall_mem_cons.2 ⟨⟨rfl, (off _ (List.Subset.refl _) <| anyProps_ids.1 ·)⟩, List.forall_mem_singleton.2 ?_⟩⟩⟩⟩⟩
  · obtain ⟨base, ids, -⟩ := batch_ids (K := K) (N := N) (A := A)
    exact unused (N := N) (A := A) t i (.tail _ m) (ids ▸ List.mem_append_left _ (List.mem_append_right _ (by rw [← base]; exact k)))
  · show (y.vow.add y.mine).debts = [] ∧ i ∉ (y.vow.add y.mine).ids; rw [has.2.1, has.2.2.1]
    exact ⟨rfl, fun k => (Props.ids_add.1 k).elim (off _ (by simp) <| anyProps_ids.1 ·) (off _ (by simp) <| anyProps_ids.1 ·)⟩
/-- **The signs' array is free.** -/
theorem promise_signed {H maskOf first link} (t : K.Tidy) (lists : J.Lists K N) : let U := (K.slim N).unfed; let S := (K.papers N H (K.asides N L J M)).pair
    ∀ y : Provers S first link (K.batch.listing H.batch (K.promise N L J M maskOf).wit), (y.scrolls.core S).promised = [(J.vow U L).add (Roll.Job.mine U)] →
      ∀ X ∈ [y.scrolls, Klp.Rooms.wide y.scrolls], X.signed S := by
  intro U S y e X m
  obtain ⟨base, ids, -, own⟩ := batch_ids (K := K) (N := N) (A := K.asides N L J M)
  have free := unused (N := N) (A := K.asides N L J M) t _ (.tail _ (.head _))
  simp only [ids, List.mem_append, not_or] at free
  have off := unread t lists _ (.head _)
  have key : 2 ^ 24 + 15 ∈ y.scrolls.signs S := y.signs_mem (q := (_, _)) (.tail _ (.head _)) fun k => by
    simp only [List.cons_append, List.mem_cons, List.mem_append] at k
    rcases k with k | k | (k | k) | k
    iterate 2 exact absurd k (by decide)
    · erw [base] at k; exact (List.mem_append.1 k).elim free.1.2.1 free.1.2.2
    · erw [own] at k; exact (List.mem_cons.1 k).elim (by decide) free.2
    · have : (y.scrolls.plans S).promised = [((J.vow U L).add (Roll.Job.mine U)).add {}] := by rw [Scrolls.plans, PairPlans.filled, e]; rfl
      rw [PairPlans.names, this] at k
      obtain ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩, k⟩ := List.mem_flatMap.1 k
      · exact off _ (List.Subset.refl _) (anyProps_ids.1 k)
      exact (Props.ids_add.1 ((Props.ids_add.1 k).resolve_right nofun)).elim (off _ (by simp [U]) <| anyProps_ids.1 ·) (off _ (by simp [U]) <| anyProps_ids.1 ·)
  refine Door.or_iff.2 (.inl ⟨Door.opened_lets.2 trivial, fun _ => List.ne_nil_of_mem (a := 2 ^ 24 + 15) ?_⟩)
  rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact key
end Readable.Key
