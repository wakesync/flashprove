-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Soundness doesn't need the definitions that rest on the words. -/
import Direct.Blind
import Direct.Enforces
noncomputable section
namespace Readable.Direct
open KL List Function Std FlashProve FlashProve.Compiler
theorem used_congr {x : Step} {σ σ' ρ v} (h : ∀ i ∈ x.uses, σ i = σ' i) : x.value σ ρ v = x.value σ' ρ v := by
  unfold Step.value; split; any_goals with_reducible rfl
  · rw [h _ (.head _), h _ (.tail _ (.head _))]
  · exact congrArg _ (funext fun _ => sumT_congr _ h (fun _ _ => rfl) fun _ _ _ _ => rfl)
  · exact Ghost.congr _ h
theorem Enforced.stays {G K K'} {d : HashSet ℕ} (imp : ∀ σ σ' ρ, (∀ i ∉ d, σ i = σ' i) → K σ ρ → K' σ' ρ) : ∀ {l ts now D σ ρ D₁ σ₁}, Enforced G K l ts now D σ ρ →
    (∀ x ∈ l, x.stays d → ∀ i ∈ x.uses ++ x.writes, i ∉ d) → (∀ t ∈ ts, ∀ i ∈ t.made.toList.map (·.1), i ∉ d) →
    ((l.flatMap (·.writes)).filter (· ∈ d)).Nodup → (∀ i ∈ l.flatMap (·.writes), i ∈ d → i ∉ D) → (∀ i ∈ D, i ∉ d → i ∈ D₁ ∧ σ₁ i = σ i) →
    Enforced G K' (l.filter (·.stays d)) ts now D₁ σ₁ ρ := by
  intro l; induction l <;> intro ts now D σ ρ D₁ σ₁ h k made apart new e
  all_goals have mix {σ'} (b : D₁.EqOn σ' σ₁) : D.EqOn (fun i => if i ∈ d then σ i else σ' i) σ := fun i m =>
    ite_eq_left_iff.2 fun n => (b (e i m n).1).trans (e i m n).2
  · exact fun σ' b => imp _ _ _ (fun _ n => if_neg n) (h _ (mix b))
  rename_i x l ih
  rw [flatMap_cons] at apart new; rw [filter_append] at apart
  replace ih {ts now D σ ρ D₁ σ₁} h made := @ih ts now D σ ρ D₁ σ₁ h (fun y m => k y (.tail _ m)) made apart.of_append_right
  rw [filter_cons]; split <;> rename_i s; swap
  · obtain ⟨u, -⟩ | ⟨id, _, _, rfl⟩ := @stays_or x; · exact absurd (u d) s
    replace s : id ∈ d := by simpa [Step.stays] using s
    obtain ⟨_, g⟩ := h D le_rfl σ (Set.eqOn_refl ..) (new id (.head _) s)
    refine ih g made (fun i m u v => v.elim (fun v => (nodup_append.1 apart).2.2 id (by simpa [Step.writes]) i (by simpa [u] using m) v.symm) (new i (.tail _ m) u)) fun i m u => ?_
    have ne : i ≠ id := (u <| · ▸ s)
    rw [update_of_ne ne]; exact e i (m.resolve_left ne) u
  have k := forall_mem_append.1 (k x (.head _) s)
  have go {D' σ' id} (a : D' ⊇ D₁) (c : id ∉ D') (u : id ∈ x.writes) : id ∉ D ∧ ∀ v, Enforced G K l ts now (insert id D) (update (fun i => if i ∈ d then σ i else σ' i) id v) ρ →
      Enforced G K' (l.filter (·.stays d)) ts now (insert id D') (update σ' id v) ρ := ⟨fun m => c (a (e _ m (k.2 _ u)).1), fun v g =>
    ih g made (fun i m w y => y.elim (k.2 _ u <| · ▸ w) (new i (mem_append_right _ m) w)) fun i m w => ⟨m.imp_right fun m => a (e i m w).1, by simp [update_apply, w]⟩⟩
  cases x
  case draw =>
    cases ts; · trivial
    obtain ⟨p, q⟩ := forall_mem_cons.1 made
    exact fun D' a σ' b c n => (Pr_mono fun raw => mt fun g => ih g q (fun i m w y => y.elim (new i m w) (p i · w)) fun i m w =>
      ⟨m.imp_left fun m => a (e i m w).1, by simp [make, w]⟩).trans (h D le_rfl _ (mix b) c fun i m u => n i m (a (e i u (p i m)).1))
  case send | commit => exact fun D' a σ' b c y => (go a c (.head _)).2 _ (h D le_rfl _ (mix b) (go (σ' := σ') a c (.head _)).1 y)
  all_goals exact fun D' a σ' b c => (h D le_rfl _ (mix b) (go (σ' := σ') a c (.head _)).1).imp fun _ g =>
    (go a c (.head _)).2 _ (used_congr (σ' := σ') (fun i m => if_neg (k.1 i m)) ▸ g)
/-- The same setting, in which the words w are shown. -/
@[reducible] def Setting.withWords (S : Setting) (share : ℕ) (w : Values) : Setting :=
  { S with parameters := { S.parameters with share }, start := update S.start wordsNumber w, shown := insert wordsNumber S.shown
           plain i m := m.elim (· ▸ by decide) (S.plain i), worded _ := .inl rfl, dom := ⟨.inr S.dom.1, S.dom.2⟩ }
variable {B : Start} {P : Program}
theorem front_off (t : P.Tidy B) : ∀ x ∈ { P with steps := [] }.whole, ∀ i ∈ x.uses ++ x.writes, i ∉ resting P.steps := by
  intro x m i u v; have r := t.rests v
  simp only [Program.whole, Program.definitions, Program.base, append_nil] at m r
  rcases e : P.index with _ | q <;> rw [e] at m r; · cases m
  obtain ⟨-, -, ⟨_, _, _, last⟩, few, sub, -, -, walk⟩ := t.index q e
  have w (m : i ∈ q.2.flatMap (·.writes)) : i ∈ q.2.dropLast.flatMap (·.writes) ∨ i = indexRows := by
    rw [← dropLast_append_getLast? _ last] at m; simpa [Step.writes.eq_5, -mem_flatMap] using m
  have := @map_subset _ _ _ _ (·.1) sub i
  rcases mem_append.1 m with m | m
  · obtain ⟨a, b, e⟩ := append_of_mem m; rw [e, walk_append] at walk; have := (walk.2.1.uses <| show i ∈ _ from ·)
    simp only [Option.elim, madeBy, wordsNumber, Numbered] at *; generalize q.2.dropLast = y at *; rw [e] at w; grind
  · simp only [mem_cons, not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp [Program.word, Program.answers, Step.uses, Step.writes, ids, Public.encoding, one, leaf, Head.ids] at u <;> unfold wordsNumber Numbered at r <;> grind
/-- **Soundness for all values of the words is soundness without them.** -/
theorem enforces_blinded [S : Setting] {share w result goal roots} (h : @Program.Enforces P (S.withWords share w) result goal) (t : P.Tidy B) (b : P.Blind roots)
    (old : ∀ i, i ∈ S.shown ∨ (∃ q ∈ S.words, q.1 = i) → ¬Numbered i ∧ i ≠ wordsNumber) (checks : ∀ c ∈ P.checks, ids c.terms ⊆ roots) (out : ∀ i ∈ result, i ∉ resting P.steps) :
    P.blinded.Enforces result goal := fun D σ ρ start => by
  let d := resting P.steps
  have own i (m : Brought i) : i ∉ d := fun v => by
    obtain ⟨n, -, rfl⟩ := m; have := (t.rests v).2; revert this; unfold ownNumber wordsNumber Numbered mask; split <;> omega
  have up {i v} (a : (i ∈ D ∧ ¬Brought i) ∧ σ i = v) (no : i ∉ d) : (i ∈ insert wordsNumber {i ∈ D | i ∉ d} ∧ ¬Brought i) ∧ update σ wordsNumber w i = v :=
    ⟨⟨.inr ⟨a.1.1, no⟩, a.1.2⟩, (update_of_ne (fun e : i = _ => no (e ▸ Program.words_rest)) ..).trans a.2⟩
  have := h (insert wordsNumber {i ∈ D | i ∉ d}) (update σ wordsNumber w) ρ (@Public.mk (S.withWords share w) _ _ _ (fun i m => .inr ⟨start.own i m, own i m⟩) (fun i m => ?_)
    (fun q m => up (start.data q m) fun v => (t.rests v).1 (by simp only [Program.base, mem_append]; exact .inl (.inl (.inr (mem_map_of_mem m.val)))))
    fun q m => up (start.drawn q m) fun v => (t.rests v).1 (by simp only [Program.base, mem_append]; exact .inl (.inl (.inl (mem_map_of_mem m.val))))); swap
  · by_cases e : i = wordsNumber; · subst e; exact ⟨⟨.inl rfl, (own _ · Program.words_rest)⟩, (update_self ..).trans (update_self _ w S.start).symm⟩
    replace m := m.imp_left (·.resolve_left e)
    refine (up (start.start i m) fun v => ?_).imp_right (·.trans (update_of_ne e ..).symm)
    have := (t.rests v).2.resolve_left e
    exact (or_assoc.2 m).elim (old i · |>.1 this) fun m => by unfold Numbered at this; grind
  have split (l) : { P with steps := l }.whole = { P with steps := [] }.whole ++ l := by simp [Program.whole]
  have off := front_off t
  have far : ∀ i ∈ { P with steps := [] }.whole.flatMap Step.writes, i ∉ d := forall_mem_flatMap.2 fun x m i u => off x m i (mem_append_right _ u)
  rw [show P.whole = _ from split _] at this
  rw [show P.blinded.whole = _ from split (filter _ _), ← filter_eq_self (l := Program.whole _) (p := (Step.stays d ·)).2 fun x m => ?_, ← filter_append]; swap
  · obtain ⟨u, -⟩ | ⟨_, _, _, rfl⟩ := @stays_or x; exacts [u d, decide_eq_true (off _ m _ (mem_append_right _ (.head _)))]
  refine this.stays (fun σ σ' ρ e k => ?_) (forall_mem_append.2 ⟨fun x m _ => off x m, fun x m s => (if_pos s).mp (b.steps x m)⟩) (fun x m i u v => (t.rests v).1 (mem_append_right _ ?_)) ?_
    (fun i m u v => v.elim (fun v => ?_) (·.2 u)) fun i m u => have ne : i ≠ wordsNumber := (u <| · ▸ Program.words_rest); ⟨(m.resolve_left ne).1, (update_of_ne ne ..).symm⟩
  · have pass {σ σ' : Leaves F} (e : ∀ i ∉ d, σ i = σ' i) : Passing P.script σ ρ ≤ Passing P.script σ' ρ := fun _ ⟨τ, x, y, z⟩ =>
      ⟨fun i => if i ∈ d then σ' i else τ i, fun i n => by dsimp only; split; exacts [rfl, (x i n).trans (e i ‹_›)], fun c m => by
        rw [← y c m]; simp only [Claim.check, sumT_congr (σ := fun i => if i ∈ d then σ' i else τ i) (σ' := τ) (ρ := ρ) (ρ' := ρ) c.terms (fun i u => if_neg (b.roots i (checks c m.val u))) (fun _ _ => rfl) fun _ _ _ _ => rfl],
        z.trans (funext fun n => (if_neg fun v => by have := (t.rests v).2; revert this; unfold ownNumber wordsNumber Numbered mask; split <;> omega).symm)⟩
    have back := pass fun i n => (e i n).symm
    exact fun ⟨_, m⟩ => (k ⟨_, back _ m⟩).imp fun _ => .imp (map_congr_left (fun i m => e i (out i m)) ▸ ·) back.trans
  · obtain ⟨q, y, rfl⟩ := mem_map.1 u; exact mem_map.2 ⟨_, mem_flatMap.2 ⟨x, take_length ▸ m, mem_map_of_mem y⟩, rfl⟩
  · rw [flatMap_append, filter_append, filter_eq_nil_iff.2 (by simpa only [decide_eq_true_eq] using far)]
    exact (flatMap_append ▸ t.new.1.of_append_left.of_append_right).of_append_right.filter _
  · have := t.new.2 i (by simp only [Program.written, flatMap_append, mem_append] at m ⊢; exact .inl (.inr (.inr (m.resolve_left (far i · u)))))
    unfold wordsNumber Numbered at *; omega
end Readable.Direct
