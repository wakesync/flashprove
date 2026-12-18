-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HidesPub.lean: what the public moves make true of the leaves. -/
import KL.HidesOne
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

variable {p : ℕ} [Big p] {cfg : Config} {G : Ground p} {tosses : Tosses} {z₀ z z' : State} {m : Move} {done : List Move}
  {σ σ' : Leaves (ZMod p)} {ρ ρ' : Coins (ZMod p)}
theorem tossed_snoc (done : List Move) (m : Move) : tossed G tosses (done ++ [m]) = (tossed G tosses done).step G tosses m := by simp [tossed]
theorem tossed_lively (done : List Move) : Lively (tossed G tosses done).now (tossed G tosses done).coins := by
  induction done using List.reverseRecOn with
  | nil => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | append_singleton done m ih =>
    rw [tossed_snoc]
    cases m <;> try exact ih
    intro k hk
    simp only [Tossed.step, drawAt] at hk ⊢
    split
    exacts [coinOf_ne _, ih k (by omega)]
theorem movesOf_snoc (done : List Move) (m : Move) : movesOf σ (done ++ [m]) = movesOf σ done ++ m.seen σ := by simp [movesOf]
theorem tossed_count {P : Iop.Move ℕ → Bool} (h1 : ∀ n, P (.toss n)) (h2 : ∀ b, ¬P (.message b)) (h3 : ∀ a b, ¬P (.oracle a b)) (h4 : ∀ a b c, ¬P (.answer a b c))
    (done : List Move) : (movesOf σ done).countP P = (tossed G tosses done).now := by
  induction done using List.reverseRecOn with
  | nil => rfl
  | append_singleton done m ih =>
    rw [tossed_snoc, movesOf_snoc, List.countP_append, ih]
    cases m <;> simp [Move.seen, Tossed.step, h1, h2, h3, h4]
theorem Tossed.ext (a : Tossed p) (m : Move) : Ext a.now a.coins (a.step G tosses m).coins := by
  cases m <;> try exact .refl _ _
  exact fun k hk => if_neg hk.ne
theorem drawn_snoc (done : List Move) (m : Move) : drawn (done ++ [m]) = drawn done ++ drawn [m] := by simp [drawn]
theorem drawn_news (m : Move) : drawn [m] ⊆ m.news := by cases m <;> simp [drawn, Move.news]

variable (G tosses) in
/-- The leaves after a move; the flag says that it takes a leaf that was made. -/
def after (now : ℕ) (ρ : Coins (ZMod p)) (keep : Bool) (σ : Leaves (ZMod p)) : Move → Leaves (ZMod p)
  | .draw _ counts made _ => make G (rawAt tosses now counts) made σ
  | .send .. | .commit .. => σ
  | .query id f M s i r => act G σ ρ (.query id f M s i r)
  | m => if keep then σ else act G σ ρ m
theorem act_old {i} (h : i ∉ m.news) : act G σ ρ m i = σ i := by
  cases m <;> simp only [act] <;> simp only [Move.news, List.mem_singleton] at h
  case ghost f =>
    cases g : ghostLeaf f
    · rfl
    · exact update_of_ne (by simpa [g] using h) _ _
  all_goals exact update_of_ne h _ _
theorem after_old {now y i} (h : i ∉ m.news) : after G tosses now ρ y σ m i = σ i := by
  have := act_old (G := G) (σ := σ) (ρ := ρ) h
  cases m <;> simp only [after] <;> first | exact make_old h | exact this | (split; exacts [rfl, this])
theorem Steps.shown_old (h : Steps cfg z m z') : ∀ i ∈ z.ids, i ∈ z'.shown → i ∈ z.shown := fun i a b => by
  cases h <;> try exact b
  case draw new _ _ => exact (List.mem_append.1 b).resolve_left fun c => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 c; exact (new q hq).1 a
  case define new _ _ _ => dsimp only at b; split at b; exacts [(List.mem_cons.1 b).resolve_left (ne_of_mem_of_not_mem a new), b]
  case ghost new _ => dsimp only at b; split at b; exacts [(List.mem_cons.1 b).resolve_left (ne_of_mem_of_not_mem a new), b]
  all_goals exact (List.mem_cons.1 b).resolve_left (ne_of_mem_of_not_mem a ‹_›)
/-- A leaf that is sent keeps its shape, and one that is taken otherwise isn't shown. -/
def Takes (z' : State) (keep : Bool) (σ : Leaves (ZMod p)) (m : Move) : Prop := ∀ q ∈ m.takes, (∀ s ∈ q.2, clip s (σ q.1) = σ q.1) ∧ (q.2 = none → keep → q.1 ∉ z'.shown)
theorem Steps.news (h : Steps cfg z m z') : z'.ids = m.news ++ z.ids ∧ m.news.Nodup ∧ ∀ i ∈ m.news, i ∉ z.ids := by
  cases h
  case draw apart new _ _ => exact ⟨by simp [State.ids, Move.news], apart, List.forall_mem_map.2 fun q hq => (new q hq).1⟩
  all_goals simp_all [State.ids, Move.news]
theorem Steps.keeps (h : Steps cfg z m z') {now y} : ∀ i ∈ z.ids, after G tosses now ρ y σ m i = σ i := fun i hi => after_old fun a => h.news.2.2 i a hi
theorem mem_ids_of {q : ℕ × List ℕ} (h : q ∈ z.fixed) : q.1 ∈ z.ids := List.mem_map_of_mem h

theorem Did.mono {dr dr'} (h : Did z σ ρ dr m) (hs : z.shown ⊆ z.ids) (h1 : z.shown ⊆ z'.shown) (h2 : z.fixed ⊆ z'.fixed) (h3 : z.now ≤ z'.now)
    (h4 : ∀ i ∈ z.ids, σ' i = σ i) (h5 : Ext z.now ρ ρ') (h6 : dr ⊆ dr') (h7 : ∀ i ∈ z.ids, i ∈ z'.shown → i ∈ z.shown) : Did z' σ' ρ' dr' m := by
  have up : z.ids ⊆ z'.ids := List.map_subset _ h2
  cases m <;> try trivial
  case send => exact h1 h
  case ghost =>
    refine fun id g e => let ⟨a, b, d⟩ := h id g e; ⟨up a, fun _ x => up (b x), fun s => ?_⟩
    rw [h4 _ a, d (h7 _ a s)]; exact Ghost.congr _ fun i hi => (h4 i (b hi)).symm
  case query =>
    obtain ⟨a, b, c, d, e⟩ := h
    refine ⟨h1 a, h1 b, h6 c, h2 d, ?_⟩
    rw [h4 _ (hs a), h4 _ (hs b), h4 _ (mem_ids_of d), e]
  case define =>
    obtain ⟨a, b, c, d⟩ := h
    refine ⟨up a, fun _ x => up (b x), ⟨fun k hk => (c.1 k hk).imp_left (·.trans_le h3), c.2⟩, fun s => ?_⟩
    rw [h4 _ a, d (h7 _ a s)]
    exact bodyVal_congr c (fun i hi => (h4 i (b hi)).symm) h5
theorem Did.seen {dr} (h : Did z σ ρ dr m) (same : ∀ i ∈ z.shown, σ' i = σ i) : m.seen σ' = m.seen σ := by
  cases m <;> try rfl
  case send => simp only [Move.seen, same _ h]
  case query => simp only [Move.seen, same _ h.1, same _ h.2.1]

theorem Pub.congr (h : Pub cfg G tosses z₀ z done σ) (same : ∀ i ∈ z.ids, σ' i = σ i) : Pub cfg G tosses z₀ z done σ' :=
  { h with
    draws := fun i hi => ⟨(h.draws i hi).1, (same i (h.draws i hi).1).trans (h.draws i hi).2⟩
    did := fun m hm => (h.did m hm).mono h.shown (fun _ a => a) (fun _ a => a) le_rfl same (.refl _ _) (fun _ a => a) fun _ _ a => a
    clipped := fun q hq => by rw [same _ (mem_ids_of hq)]; exact h.clipped q hq }
theorem Pub.moves (h : Pub cfg G tosses z₀ z done σ) (same : ∀ i ∈ z.shown, σ' i = σ i) : movesOf σ' done = movesOf σ done :=
  List.flatMap_congr fun m hm => (h.did m hm).seen same
theorem Pub.step (h : Pub cfg G tosses z₀ z done σ) (hs : step cfg z m = some z') {y} (fit : Takes z' y σ m) :
    Pub cfg G tosses z₀ z' (done ++ [m]) (after G tosses z.now (tossed G tosses done).coins y σ m) := by
  have s := step_cases hs
  have keep := s.keeps (G := G) (tosses := tosses) (ρ := (tossed G tosses done).coins) (σ := σ) (now := z.now) (y := y)
  obtain ⟨n1, n2, n3⟩ := s.news
  have old := h.congr keep
  refine ⟨?_, ?_, ?_, ?_, ⟨List.Subset.trans h.first.1 s.shown, List.Subset.trans h.first.2 s.fixed_sub⟩, ?_, ?_, ?_, ?_⟩
  · have := h.run
    simp only [KL.run] at this
    simp [KL.run, List.foldlM_append, this, hs]
  · rw [tossed_snoc]
    cases s <;> simp only [Tossed.step, h.now]
  · rw [n1]; exact n2.append h.apart n3
  · rw [n1]
    have := h.shown
    cases s <;> try exact this
    case define => dsimp only; split; exacts [List.cons_subset_cons _ this, List.subset_cons_of_subset _ this]
    case draw => exact List.append_subset.2 ⟨List.subset_append_left _ _, List.subset_append_of_subset_right _ this⟩
    case ghost hq _ _ => simp only [Move.news, hq]; split; exacts [List.cons_subset_cons _ this, List.subset_cons_of_subset _ this]
    case commit => exact List.subset_append_of_subset_right _ this
    all_goals exact List.cons_subset_cons _ this
  · intro M t n hM
    rw [drawn_snoc, List.mem_append]
    cases s <;> try exact .inl (h.hot _ _ _ hM)
    case draw =>
      refine (List.mem_append.1 hM).symm.imp (h.hot _ _ _) fun a => ?_
      refine forall_drawFacts (P := fun f => f = .oneHot M t n → _) ?_ (fun _ _ _ _ _ e => by cases e) _ a rfl
      rintro ⟨i, l, q⟩ hq _ a rfl
      obtain rfl : M = i := by cases q <;> simp [Made.facts] at a <;> exact a.1
      simpa [drawn] using ⟨l, q, hq⟩
    case ghost hq _ _ =>
      refine .inl ((List.mem_cons.1 hM).elim (fun e => ?_) (h.hot _ _ _))
      subst e; cases hq
  · intro i hi
    rw [drawn_snoc, List.mem_append] at hi
    refine ⟨by rw [n1, List.mem_append]; exact hi.symm.imp (drawn_news m ·) fun a => (h.draws i a).1, ?_⟩
    rw [tossed_snoc]
    cases s <;> try exact (old.draws i (by simpa [drawn] using hi)).2
    case draw counts made _ _ _ apart _ _ _ =>
      simp only [after, Tossed.step, h.now]
      by_cases a : i ∈ made.map (·.1)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 a
        rw [make_new apart hq, make_new apart hq]
      · rw [make_old a, make_old a]
        exact (h.draws i (hi.resolve_right fun b => a (drawn_news _ b))).2
  · rw [tossed_snoc, drawn_snoc]
    refine List.forall_mem_append.2 ⟨fun u hu => (h.did u hu).mono h.shown s.shown s.fixed_sub s.now keep (h.now ▸ Tossed.ext _ _) (List.subset_append_left _ _) s.shown_old,
      List.forall_mem_singleton.2 ?_⟩
    cases s <;> try trivial
    case send => exact List.mem_cons_self
    case ghost hq new clean =>
      rintro id g rfl; cases hq
      refine ⟨List.mem_cons_self, fun i hi => List.mem_cons_of_mem _ (clean i hi).1, fun seen => ?_⟩
      obtain rfl : y = false := by_contra fun a => (fit _ rfl).2 rfl (by simpa using a) seen
      exact (update_self ..).trans (Ghost.congr _ fun i hi => (keep i (clean i hi).1).symm)
    case query shape hM hot _ =>
      have hf := mem_of_lookup shape
      refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ hM, List.mem_append_left _ (h.hot _ _ _ hot), List.mem_cons_of_mem _ hf, ?_⟩
      rw [keep _ (h.shown hM), keep _ (mem_ids_of hf)]
      exact update_self ..
    case define clean closed _ =>
      refine ⟨List.mem_cons_self, fun i hi => List.mem_cons_of_mem _ (clean i hi).1, closed, fun seen => ?_⟩
      obtain rfl : y = false := by_contra fun a => (fit _ rfl).2 rfl (by simpa using a) seen
      exact (update_self ..).trans (bodyVal_congr closed (fun i hi => (keep i (clean i hi).1).symm) (.refl _ _))
  · have still q (a : q ∈ z.fixed) (b : q.1 ∈ z'.shown) := old.clipped q a (s.shown_old _ (mem_ids_of a) b)
    cases s <;> try exact still
    case draw apart _ _ _ =>
      refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun q hq _ => .inr ?_, still⟩
      simp only [after, make_new apart hq]
      exact clip_clip _ _
    all_goals refine List.forall_mem_cons.2 ⟨fun seen => .inr ?_, still⟩
    case ghost hq new clean =>
      obtain rfl : y = false := by_contra fun a => (fit (_, none) (by simp [Move.takes, hq])).2 rfl (by simpa using a) seen
      simp only [after, act, hq, Option.elim, update_self, Bool.false_eq_true, if_false]; exact (ghost_says (ρ := 0) hq fun a => new (clean _ a).1).2
    case send | commit => exact (fit _ rfl).1 _ rfl
    case define =>
      obtain rfl : y = false := by_contra fun a => (fit _ rfl).2 rfl (by simpa using a) seen
      simp only [after, act, update_self, Bool.false_eq_true, if_false]; exact clip_clip _ _
    simp only [after, act, update_self]; exact clip_clip _ _
end KL
