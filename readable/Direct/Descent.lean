-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The descent, for every script. -/
import Direct.DescentBatch
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open List
variable [Setting] [Walk] {I I' : Order} {lucky lucky' : Prop} {d d' : Descent.V} {w : W} {r : Rider} {T : Target}
  {rules : List Tensor.V} {wholes : List (Atom.V × ℕ)} {key : ℕ} {ms : List Move.V} {line : List ℕ}
  {ways : List TermV → V (List TermV)} [keeps : Fact (KeepsValue ways)]
/-- The state between two lines, with the moves that wait for their sum-check. -/
def Amid (I : Order) (r : Rider) (ms : List Move.V) (d : Descent.V) (w : W) : Prop :=
  (∀ m ∈ ms, m.Good) ∧ StandsOn I d w fun θ => r θ + (ms.map fun m => m.summand.total m.operands θ).sum
theorem goes_taken {places} {f : List TermV → FV Unit} (h : ∀ ts, (∀ t ∈ ts, t.Good) → Adds I (f ts) (owed · ts)) :
    Adds I (takeTerms.V places >>= f) 0 := fun _ _ _ s => (goes_takeTerms (s.congr fun _ => add_zero _)).then fun ts _ _ q =>
  (h ts q.1 _ _ _ q.2.2.1).mono fun _ _ _ u => ⟨q.2.1.trans u.1, u.2⟩
theorem goes_follow (Φ : Floor I lucky) (Φ' : Floor I' lucky') (good : ∀ a ∈ rules, a.Sound) (good' : ∀ a ∈ wholes, a.1.Good)
    (ring : line.head! = 0 → ∀ ys y, Tested wholes ys y → Rings I I' ys y)
    (join : line.head! = 1 → line.getD 1 0 < rules.length ∧ ∀ R : Rider, (∀ θ, rules[line.getD 1 0]!.Zero θ → R θ = 0) →
      (lucky → T.rule = rules[line.getD 1 0]! → T.key = [key, line.getD 1 0] → R T.θ ≠ 0) → Joins I I' R)
    (same : line.head! ≠ 0 → line.head! ≠ 1 → I' = I) (takes : Taking I' d) (track : lucky → T.rule.Sound ∧ Tracks T d) (s : Amid I r ms d w) :
    Goes (followLine.V ways rules wholes key ms line) d w fun ms d' w' => d.Near d' ∧ (lucky → Tracks T d') ∧ Amid I' r ms d' w' := by
  have like {d' w'} (q : d.Like d' ∧ StandsOn I' d' w' _) : Goes (pure ms) d' w' fun ms d' w' => d.Near d' ∧ (lucky → Tracks T d') ∧ Amid I' r ms d' w' :=
    .pure ⟨q.1.near, fun l => (track l).2.like q.1, s.1, q.2⟩
  unfold followLine.V; dsimp only
  refine .ite (fun e => (goes_batchInWholes Φ Φ' good' (ring e) takes s.2).then fun _ _ _ => like) fun e₀ => .ite (fun e => ?_) fun e₁ => ?_
  · exact (goes_batchIn Φ Φ' (good _ (by simp [(join e).1, -getD_eq_getElem?_getD])) track (join e).2 takes s.2).then fun _ _ _ q => .pure ⟨q.1, q.2.1, s.1, q.2.2⟩
  obtain rfl := same e₀ e₁
  have adds {m} (h : Adds I' m 0) := (h d w _ (s.2.congr fun _ => (add_zero _).symm)).then (f := fun _ => pure ms) fun _ _ _ => like
  refine .ite (fun _ => ?_) fun _ => .ite (fun _ => adds ?_) fun _ => .ite (fun _ => ?_) fun _ => .ite (fun _ => ?_) fun _ =>
    .ite (fun _ => by goes; exact .bind .fail) fun _ => .ite (fun _ => ?_) fun _ => .ite (fun _ => ?_) fun _ =>
    .ite (fun _ => ?_) fun _ => .ite (fun _ => ?_) fun _ => .bind .fail
  · exact bind_assoc (m := FV) .. ▸ adds (goes_taken fun _ h => adds_addAlike Φ h)
  · exact (Adds.forM (fun _ => 0) fun _ _ => goes_taken fun ts h =>
      (Adds.forM _ fun t m => adds_handOn Φ (h t m)).congr fun _ => owed_eq.symm).congr (by simp)
  · refine (goes_takeTerms s.2).then fun ts d₁ w ⟨g, k, u, _⟩ => (Goes.mapM_each (fun d' w => d' = d₁ ∧ I' _ w _) _ ⟨rfl, u.2.2⟩ fun t m _ _ ⟨e, i⟩ =>
      (goes_planMove Φ (g t m) i).mono fun _ _ _ q => ⟨q.2.2, q.1.trans e, q.2.1⟩).then ?_
    rintro new _ w ⟨all, rfl, i⟩
    refine .pure ⟨k.near, fun l => (track l).2.like k, forall_mem_append.2 ⟨s.1, fun m c => let ⟨_, _, q⟩ := forall₂_right_mem all c; q.1⟩,
      StandsOn.congr ⟨u.1, u.2.1, i⟩ fun θ => ?_⟩
    rw [map_append, sum_append, add_assoc, owed_eq]; congr 3
    rw [← forall₂_eq_eq_eq, forall₂_map_left_iff, forall₂_map_right_iff]; exact all.imp fun _ _ q => (q.2 θ).symm
  · obtain ⟨keys, x, next⟩ := Tracks.step track; goes
    exact (goes_moveAll Φ keys x s.1 s.2).mono fun _ _ _ ⟨D, a, b, c⟩ => .pure ⟨a.choose_spec.1, next D _ a b, nofun, c.congr (by simp)⟩
  · refine .bind (.get ?_)
    have := adds (goes_taken (places := line.tail) fun ts h _ _ _ u => .bind (Φ.make (s.2.1.ways.mpr keeps_pure ts h) u fun us _ k u =>
      .bind (Φ.make (keeps.out us k.1) u fun _ _ l u => adds_addTerms Φ l.1 _ _ _ (u.congr fun θ => congrArg _ ((l.2 θ).trans (k.2 θ)).symm))))
    simpa only [bind_assoc] using this
  · exact .bind (.lift (Walk.mono (Φ.endToss s.2.2.2) fun _ _ q => like ⟨.refl, s.2.1, s.2.2.1, q⟩))
  · exact like ⟨.refl, s.2⟩
  · exact bind_assoc (m := FV) .. ▸ adds (goes_taken fun _ h => adds_addAlike Φ h)
/-- Why the state passes from I to I': a constraint fails, or the ring's test leads there. -/
structure Turn (I I' : Order) (lucky : Prop) (rules : List Tensor.V) (wholes : List (Atom.V × ℕ)) (n : ℕ) (θ : Tabs F) : Prop where
  (Φ : Floor I lucky) (Φ' : Floor I' False) (good : ∀ a ∈ rules, a.Sound) (good' : ∀ a ∈ wholes, a.1.Good)
  ring : ∀ ys y, Tested wholes ys y → Rings I I ys y ∧ Rings I' I' ys y ∧ (¬lucky → Rings I I' ys y)
  join : ∀ a ∈ rules, ∀ R : Rider, (∀ θ, a.Zero θ → R θ = 0) → Joins I I R ∧ Joins I' I' R ∧ (lucky → R θ ≠ 0 → Joins I I' R)
  fails : lucky → n < rules.length ∧ ¬rules[n]!.Zero θ
  why : lucky ∨ wholes ≠ [] ∨ I = I'
variable {n θ} (h : Turn I I' lucky rules wholes n θ)
include h
theorem Turn.start (e : d.vectors = #[]) (l : lucky) : Tracks ⟨rules[n]!, [key, n], θ⟩ d := by
  obtain ⟨η, i, ne⟩ : ∃ η, InRange η ∧ rules[n]!.val θ η ≠ 0 := by simpa [Tensor.V.Zero] using (h.fails l).2
  exact ⟨_, by simp [e], .start i ne⟩
theorem Turn.sound (l : lucky) : rules[n]!.Sound := h.good _ (by simp [(h.fails l).1])
theorem Turn.follow {script} (e : d.vectors = #[]) (takes : Taking I' d) (s : StandsOn I d w r) :
    Goes (follow.V ways script rules wholes) d w fun _ d' w' => d.Near d' ∧ StandsOn I' d' w' r := by
  unfold follow.V; goes; rename_i k
  obtain ⟨-, perm, count⟩ := of_decide_eq_true k
  have each i : i < rules.length ↔ ∃ l ∈ script, l.head! = 1 ∧ l.getD 1 0 = i := by
    rw [← mem_range, ← (isPerm_iff.1 perm).mem_iff]; simp only [mem_map, mem_filter, decide_eq_true_eq, and_assoc]
  refine h.Φ.make makes_fresh s fun key w _ s => ?_
  let T : Target := ⟨rules[n]!, [key, n], θ⟩; let turn (l : List ℕ) := lucky ∧ l.head! = 1 ∧ l.getD 1 0 = n ∨ ¬lucky ∧ l.head! = 0
  refine (Goes.foldlM (fun done ms d' w' => d.Near d' ∧ (Amid I' r ms d' w' ∨ Amid I r ms d' w' ∧ (lucky → Tracks T d') ∧ ∀ l ∈ done, ¬turn l))
    ⟨.refl, .inr ⟨⟨by simp, s.congr (by simp)⟩, h.start e, by simp⟩⟩ fun done l rest ms d₁ w e ⟨near, s⟩ => ?_).then ?_
  · have lt (c : l.head! = 1) := (each _).2 ⟨l, by simp [e], c, rfl⟩
    have join (c : l.head! = 1) := h.join rules[l.getD 1 0]! (by simp [lt c, -getD_eq_getElem?_getD])
    rcases s with s | ⟨s, track, none⟩
    · exact (goes_follow (T := T) h.Φ' h.Φ' h.good h.good' (fun _ _ _ k => (h.ring _ _ k).2.1) (fun c => ⟨lt c, fun R k _ => (join c R k).2.1⟩)
        (fun _ _ => rfl) s.2.2.1 nofun s).mono fun _ _ _ q => ⟨near.trans q.1, .inl q.2.2⟩
    replace track (k : lucky) : T.rule.Sound ∧ Tracks T d₁ := ⟨h.sound k, track k⟩
    by_cases t : turn l
    · refine (goes_follow h.Φ h.Φ' h.good h.good' (fun c _ _ k => (h.ring _ _ k).2.2 (t.resolve_left fun q => by have := q.2.1; omega).1)
        (fun c => ⟨lt c, fun R k ne => ?_⟩) (fun a b => (t.elim (b ·.2.1) (a ·.2)).elim) (takes.near near) track s).mono
        fun _ _ _ q => ⟨near.trans q.1, .inl q.2.2⟩
      obtain ⟨a, -, b⟩ := t.resolve_right fun q => by have := q.2; omega
      exact (join c R k).2.2 a (ne a (by rw [b]) (by rw [b]))
    · exact (goes_follow h.Φ h.Φ h.good h.good' (fun _ _ _ k => (h.ring _ _ k).1) (fun c => ⟨lt c, fun R k _ => (join c R k).1⟩)
        (fun _ _ => rfl) s.2.2.1 track s).mono fun _ _ _ q => ⟨near.trans q.1, .inr ⟨q.2.2, q.2.1, forall_mem_append.2 ⟨none, by simpa⟩⟩⟩
  rintro ms d' w ⟨near, s⟩; refine .require fun e => ⟨near, ?_⟩; obtain rfl := isEmpty_iff.1 e
  obtain s | ⟨s, -, none⟩ := s; · exact s.2.congr (by simp)
  by_cases l : lucky
  · obtain ⟨x, m, k⟩ := (each n).1 (h.fails l).1; exact (none x m (.inl ⟨l, k⟩)).elim
  obtain ne | rfl := h.why.resolve_left l; swap; · exact s.2.congr (by simp)
  obtain ⟨x, m, k⟩ := countP_pos_iff.1 (by have := length_pos_iff.2 ne; omega : 0 < script.countP (·.head! = 0))
  exact (none x m (.inr ⟨l, of_decide_eq_true k⟩)).elim
/-- **The descent.** -/
theorem Turn.descend (takes : Taking I' d) (s : StandsOn I d w r) :
    Goes (descend.V rules wholes #[] ways) d w fun _ d' w' => d.Near d' ∧ StandsOn I' d' w' r ∧ d'.shared = [] := by
  have s : StandsOn I { d with vectors := #[] } w r := ⟨{ s.1 with vectors := by simp }, { s.2.1 with }, s.2.2⟩
  have near : d.Near { d with vectors := #[] } := ⟨_, _, _, _, rfl⟩
  unfold descend.V followChosen.V
  refine .bind (.modifyGet (.bind (.bind (h.Φ.make makes_choice s fun _ _ _ s => .bind (h.Φ.make makes_choicesOf s fun _ _ _ s =>
    (h.follow rfl (takes.near near) s).mono fun _ d' _ q => .modifyGet ⟨(near.trans q.1).like ⟨_, _, _, _, rfl⟩, ⟨?_, { q.2.2.1 with }, h.Φ'.forget q.2.2.2⟩, rfl⟩)))))
  exact { q.2.1 with shared := by simp }
omit h
/-- The state stays in order. -/
theorem goes_descend (Φ : Floor I False) (good : ∀ a ∈ rules, a.Sound) (good' : ∀ a ∈ wholes, a.1.Good)
    (ring : ∀ ys y, Tested wholes ys y → Rings I I ys y) (join : ∀ a ∈ rules, ∀ R : Rider, (∀ θ, a.Zero θ → R θ = 0) → Joins I I R)
    (s : StandsOn I d w r) : Goes (descend.V rules wholes #[] ways) d w fun _ d' w' => d.Near d' ∧ StandsOn I d' w' r ∧ d'.shared = [] :=
  Turn.descend (n := 0) (θ := 0) ⟨Φ, Φ, good, good', fun _ _ k => ⟨ring _ _ k, ring _ _ k, fun _ => ring _ _ k⟩,
    fun a m R k => ⟨join a m R k, join a m R k, nofun⟩, nofun, .inr (.inr rfl)⟩ s.2.1 s
theorem goes_descend_nil (Φ : Floor I False) (s : StandsOn I d w r) : Goes (descend.V [] [] #[] ways) d w fun _ d' w' => d.Near d' ∧ StandsOn I d' w' r ∧ d'.shared = [] :=
  goes_descend Φ nofun nofun (fun _ _ k => (k.ne rfl).elim) nofun s
/-- A constraint that fails, or a whole tensor that is too large, leads from I to I'. -/
theorem goes_descend_fails (Φ : Floor I True) (Φ₀ : Floor I False) (Φ' : Floor I' False) (good : ∀ a ∈ rules, a.Sound) (good' : ∀ a ∈ wholes, a.1.Good) {θ}
    (ring : ∀ ys y, Tested wholes ys y → Rings I I ys y ∧ Rings I' I' ys y) (join : ∀ R, Joins I I R ∧ Joins I' I' R ∧ (R θ ≠ 0 → Joins I I' R))
    (fails : (∃ a ∈ rules, ¬a.Zero θ) ∨ wholes ≠ [] ∧ ∀ ys y, Tested wholes ys y → Rings I I' ys y) (takes : Taking I' d) (s : StandsOn I d w r) :
    Goes (descend.V rules wholes #[] ways) d w fun _ d' w' => d.Near d' ∧ StandsOn I' d' w' r ∧ d'.shared = [] := by
  obtain ⟨_, m, ne⟩ | ⟨ne, big⟩ := fails
  · obtain ⟨n, lt, rfl⟩ := getElem_of_mem m
    exact Turn.descend (n := n) ⟨Φ, Φ', good, good', fun _ _ k => ⟨(ring _ _ k).1, (ring _ _ k).2, (· trivial |>.elim)⟩,
      fun _ _ R _ => ⟨(join R).1, (join R).2.1, fun _ => (join R).2.2⟩, fun _ => ⟨lt, by simpa [lt]⟩, .inl trivial⟩ takes s
  · exact Turn.descend (n := 0) (θ := θ) ⟨Φ₀, Φ', good, good', fun _ _ k => ⟨(ring _ _ k).1, (ring _ _ k).2, fun _ => big _ _ k⟩,
      fun _ _ R _ => ⟨(join R).1, (join R).2.1, nofun⟩, nofun, .inr (.inl ne)⟩ takes s
end Readable.Direct
