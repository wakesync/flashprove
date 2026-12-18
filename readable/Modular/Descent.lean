-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The descent, for every script. -/
import Modular.DescentBatch
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open List
variable [Setting] [Walk] {I : Order} {J J' : List F → Order} {lucky lucky' : Prop} {d d' : Descent.V} {w : W} {first : Rider} {T : Target}
  {rules : List Tensor.V} {wholes : List (Atom.V × ℕ)} {key : ℕ} {ms : List Move.V} {line R : List ℕ}
/-- The state between two lines, with the moves that wait for their sum-check. -/
def Amid (R : List ℕ) (J : List F → Order) (first : Rider) (ms : List Move.V) (d : Descent.V) (w : W) : Prop :=
  (∀ m ∈ ms, m.Good) ∧ Lately R J first d w fun θ => (ms.map fun m => m.summand.total m.operands θ).sum
theorem goes_taken {places} {f : List TermV → FV Unit} (h : ∀ ts, (∀ t ∈ ts, t.Good) → Adds I (f ts) (owed · ts)) :
    Adds I (takeTerms.V places >>= f) 0 := fun _ _ _ s => (goes_takeTerms (s.congr fun _ => add_zero _)).then fun ts _ _ q =>
  (h ts q.1 _ _ _ q.2.2.1).mono fun _ _ _ u => ⟨q.2.1.trans u.1, u.2⟩
theorem goes_follow (A : Aging R J lucky) (A' : Aging R J' lucky') (good : ∀ a ∈ rules, a.Sound)
    (join : line.head! = 1 → line.getD 1 0 < rules.length ∧ ∀ G, ∀ R : Rider, (∀ θ, rules[line.getD 1 0]!.Zero θ → R θ = 0) →
      (lucky → T.rule = rules[line.getD 1 0]! → T.key = [key, line.getD 1 0] → R T.θ ≠ 0) → Joins (J G) (J' G) R)
    (same : line.head! ≠ 1 → J' = J) (track : lucky → T.rule.Sound ∧ Tracks T d) (s : Amid R J first ms d w) :
    Goes (followLine.V pure rules wholes key ms line) d w fun ms d' w' => (lucky → Tracks T d') ∧ Amid R J' first ms d' w' := by
  obtain ⟨ok, G, old, s⟩ := s; have Φ := A.floor G
  have like {d' w'} (q : d.Like d' ∧ StandsOn (J' G) d' w' _) : Goes (pure ms) d' w' fun ms d' w' => (lucky → Tracks T d') ∧ Amid R J' first ms d' w' :=
    .pure ⟨fun l => (track l).2.like q.1, ok, old.lately q.1.near q.2⟩
  unfold followLine.V; dsimp only
  refine .ite (fun e => .bind .fail) fun e₀ => .ite (fun e => ?_) fun e₁ => ?_
  · exact (goes_batchIn Φ (A'.floor G) (good _ (by simp [(join e).1, -getD_eq_getElem?_getD])) track ((join e).2 G) s).then
      fun _ _ _ q => .pure ⟨q.2.1, ok, old.lately q.1 q.2.2⟩
  obtain rfl := same e₁
  have adds {m} (h : Adds (J' G) m 0) := (h d w _ (s.congr fun _ => (add_zero _).symm)).then (f := fun _ => pure ms) fun _ _ _ => like
  refine .ite (fun _ => ?_) fun _ => .ite (fun _ => adds ?_) fun _ => .ite (fun _ => ?_) fun _ => .ite (fun _ => ?_) fun _ =>
    .ite (fun _ => ?_) fun _ => .ite (fun _ => ?_) fun _ => .ite (fun _ => .bind .fail) fun _ =>
    .ite (fun _ => ?_) fun _ => .ite (fun _ => ?_) fun _ => .bind .fail
  · exact bind_assoc (m := FV) .. ▸ adds (goes_taken fun _ h => adds_addAlike Φ h)
  · exact (Adds.forM (fun _ => 0) fun _ _ => goes_taken fun ts h =>
      (Adds.forM _ fun t m => adds_handOn Φ (h t m)).congr fun _ => owed_eq.symm).congr (by simp)
  · refine (goes_takeTerms s).then fun ts d₁ w ⟨g, k, u, _⟩ => (Goes.mapM_each (fun d' w => d' = d₁ ∧ J' G _ w _) _ ⟨rfl, u.2.2⟩ fun t m _ _ ⟨e, i⟩ =>
      (goes_planMove Φ (g t m) i).mono fun _ _ _ q => ⟨q.2.2, q.1.trans e, q.2.1⟩).then ?_
    rintro new _ w ⟨all, rfl, i⟩
    refine .pure ⟨fun l => (track l).2.like k, forall_mem_append.2 ⟨ok, fun m c => let ⟨_, _, q⟩ := forall₂_right_mem all c; q.1⟩,
      old.lately k.near (StandsOn.congr ⟨u.1, u.2.1, i⟩ fun θ => ?_)⟩
    rw [map_append, sum_append, add_assoc, owed_eq]; congr 3
    rw [← forall₂_eq_eq_eq, forall₂_map_left_iff, forall₂_map_right_iff]; exact all.imp fun _ _ q => (q.2 θ).symm
  · obtain ⟨keys, x, next⟩ := Tracks.step track; goesM; rename_i k
    rw [old.reads] at k
    exact (goes_moveAll A keys x ok (of_decide_eq_true (of_decide_eq_true k).2) old s).mono fun _ _ _ ⟨D, a, b, c⟩ => .pure ⟨next D _ a b, nofun, c⟩
  · refine .bind (.lift (Walk.mono (A.ages s.2.2) ?_))
    rintro _ w ⟨⟨l, rfl, rfl⟩, i⟩
    refine (goes_takeTerms ⟨s.1, trivial, i⟩).then ?_
    rintro (_ | ⟨t, _ | _⟩) _ w ⟨g, ⟨_, _, _, _, rfl⟩, u, ⟨⟩⟩
    simp only [forIn_cons, forIn_nil]; goesM
    refine ⟨fun k => (track k).2, ok, _, ⟨old.1, forall_mem_append.2 ⟨old.2, by simpa using g⟩, old.3⟩, { u.1 with }, trivial, same_rider u.2.2 fun θ => ?_⟩
    simp [Descent.V.aged, Descent.V.owed]; ring
  · refine .bind (.get ?_)
    simpa only [bind_assoc] using adds (goes_taken (f := fun ts => StateT.lift (fromP (d.ways ts)) >>= fun us => StateT.lift (fromP (pure us)) >>= addTerms.V)
      fun ts h _ _ _ u => .bind (Φ.make (s.1.ways ts h) u fun out _ k v => adds_addTerms Φ k.1 _ _ _ (v.congr fun θ => by simp only [k.2])))
  · exact like ⟨.refl, s⟩
  · exact bind_assoc (m := FV) .. ▸ adds (goes_taken fun _ h => adds_addAlike Φ h)
/-- Why the state passes from J to J': a constraint fails. -/
structure Turn (R : List ℕ) (J J' : List F → Order) (lucky : Prop) (rules : List Tensor.V) (n : ℕ) (θ : Tabs F) : Prop where
  (Φ : Aging R J lucky) (Φ' : Aging R J' False) (good : ∀ a ∈ rules, a.Sound)
  join : ∀ G, ∀ a ∈ rules, ∀ R : Rider, (∀ θ, a.Zero θ → R θ = 0) →
    Joins (J G) (J G) R ∧ Joins (J' G) (J' G) R ∧ (lucky → R θ ≠ 0 → Joins (J G) (J' G) R)
  fails : lucky → n < rules.length ∧ ¬rules[n]!.Zero θ
  why : lucky ∨ J = J'
variable {n θ} (h : Turn R J J' lucky rules n θ)
include h
theorem Turn.start (e : d.vectors = #[]) (l : lucky) : Tracks ⟨rules[n]!, [key, n], θ⟩ d := by
  obtain ⟨η, i, ne⟩ : ∃ η, InRange η ∧ rules[n]!.val θ η ≠ 0 := by simpa [Tensor.V.Zero] using (h.fails l).2
  exact ⟨_, by simp [e], .start i ne⟩
theorem Turn.sound (l : lucky) : rules[n]!.Sound := h.good _ (by simp [(h.fails l).1])
theorem Turn.follow {script} (start : lucky → Tracks ⟨rules[n]!, [2 ^ 40 + Setting.number, n], θ⟩ d) (s : Lately R J first d w) :
    Goes (follow.V pure script rules wholes) d w fun _ d' w' => Lately R J' first d' w' := by
  unfold follow.V; goesM; rename_i k
  obtain ⟨-, perm, -⟩ := of_decide_eq_true k
  have each i : i < rules.length ↔ ∃ l ∈ script, l.head! = 1 ∧ l.getD 1 0 = i := by
    rw [← mem_range, ← (isPerm_iff.1 perm).mem_iff]; simp only [mem_map, mem_filter, decide_eq_true_eq, and_assoc]
  let T : Target := ⟨rules[n]!, [2 ^ 40 + Setting.number, n], θ⟩; let turn (l : List ℕ) := lucky ∧ l.head! = 1 ∧ l.getD 1 0 = n
  refine (Goes.foldlM (fun done ms d' w' => Amid R J' first ms d' w' ∨ Amid R J first ms d' w' ∧ (lucky → Tracks T d') ∧ ∀ l ∈ done, ¬turn l)
    (.inr ⟨⟨by simp, s⟩, start, by simp⟩) fun done l rest ms d₁ w e s => ?_).mono ?_
  · have lt (c : l.head! = 1) := (each _).2 ⟨l, by simp [e], c, rfl⟩
    have join (c : l.head! = 1) (G) := h.join G rules[l.getD 1 0]! (by simp [lt c, -getD_eq_getElem?_getD])
    rcases s with s | ⟨s, track, none⟩
    · exact (goes_follow (T := T) h.Φ' h.Φ' h.good (fun c => ⟨lt c, fun G R k _ => (join c G R k).2.1⟩) (fun _ => rfl) nofun s).mono
        fun _ _ _ q => .inl q.2
    replace track (k : lucky) : T.rule.Sound ∧ Tracks T d₁ := ⟨h.sound k, track k⟩
    by_cases t : turn l
    · exact (goes_follow h.Φ h.Φ' h.good (fun c => ⟨lt c, fun G R k ne => (join c G R k).2.2 t.1 (ne t.1 (by rw [t.2.2]) (by rw [t.2.2]))⟩)
        (· t.2.1 |>.elim) track s).mono fun _ _ _ q => .inl q.2
    · exact (goes_follow h.Φ h.Φ h.good (fun c => ⟨lt c, fun G R k _ => (join c G R k).1⟩) (fun _ => rfl) track s).mono
        fun _ _ _ q => .inr ⟨q.2, q.1, forall_mem_append.2 ⟨none, by simpa⟩⟩
  intro ms d' w s; refine .require fun e => ?_; obtain rfl := isEmpty_iff.1 e
  obtain s | ⟨s, -, none⟩ := s; · exact s.2
  obtain l | rfl := h.why; swap; · exact s.2
  obtain ⟨x, m, k⟩ := (each n).1 (h.fails l).1; exact (none x m ⟨l, k⟩).elim
/-- **The descent.** -/
theorem Turn.descend (start : lucky → Tracks ⟨rules[n]!, [2 ^ 40 + Setting.number, n], θ⟩ d) (s : Lately R J first d w) :
    Goes (followChosen.V rules [] pure) d w fun _ d' w' => Lately R J' first d' w' := let ⟨G, old, s⟩ := s
  .bind ((h.Φ.floor G).make makes_choice s fun _ _ _ s => .bind ((h.Φ.floor G).make makes_choicesOf s fun _ _ _ s => h.follow start ⟨G, old, s⟩))
end Readable.Direct.Mod
