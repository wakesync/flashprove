-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Inv.lean. -/
import KL.Steps
import KL.Argued
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
open RulesKit
variable {p : ℕ} [Big p] {G : Ground p} {cfg : Config} {z z' : State} {m : Move} {data σ σ' τ mine : Leaves (ZMod p)} {ρ ρ' : Coins (ZMod p)} {now now' : ℕ}

variable (G now σ ρ σ' ρ') in
/-- What a move does to leaves and coins, at any coins and any message. -/
def Next : Move → Prop
  | .draw _ _ made _ => ∃ raw, σ' = make G raw made σ ∧ ρ' = drawAt ρ now (coinsOf p raw)
  | .send id shape => ∃ x, σ' = update σ id (clip shape x) ∧ ρ' = ρ
  | .commit id n rows => ∃ x, σ' = update σ id (clip [n - 1, rows - 1] x) ∧ ρ' = ρ
  | .ghost f => Picks G σ ρ f σ' ∧ ρ' = ρ
  | m => σ' = act G σ ρ m ∧ ρ' = ρ

theorem Ext.drawAt (x) : Ext now ρ (drawAt ρ now x) := fun _ hk => if_neg hk.ne
theorem update_old {id : ℕ} (new : id ∉ z.ids) (x) : ∀ i ∈ z.ids, update σ id x i = σ i := fun _ hi => update_of_ne (ne_of_mem_of_not_mem hi new) _ _
theorem make_fixed {made : List (ℕ × ℕ × Made)} (new : ∀ q ∈ made, q.1 ∉ z.ids) (raw) : ∀ i ∈ z.ids, make G raw made σ i = σ i := fun i hi => make_old fun h => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h; exact new q hq hi
/-- What is fixed stays, and so do past coins. -/
theorem Next.old (n : Next G σ σ' ρ ρ' z.now m) (h : Steps cfg z m z') : (∀ i ∈ z.ids, σ' i = σ i) ∧ Ext z.now ρ ρ' := by
  cases h
  case draw new _ _ => obtain ⟨raw, rfl, rfl⟩ := n; exact ⟨make_fixed (fun q hq => (new q hq).1) _, .drawAt _⟩
  case send | commit => obtain ⟨raw, rfl, rfl⟩ := n; exact ⟨update_old ‹_› _, .refl _ _⟩
  case ghost hq new _ =>
    obtain ⟨rfl | ⟨_, _, _, rfl, rfl⟩, rfl⟩ := n
    · simp only [act, hq]; exact ⟨update_old new _, .refl _ _⟩
    · cases hq; exact ⟨update_old new _, .refl _ _⟩
  all_goals obtain ⟨rfl, rfl⟩ := n; refine ⟨?_, .refl _ _⟩
  case query | define => exact update_old ‹_› _
  all_goals exact fun _ _ => rfl

theorem Props.Holds.later {P : Props} (h : P.Holds G σ ρ now) (hσ : ∀ i ∈ P.ids, σ' i = σ i) (hρ : Ext now ρ ρ') (hn : now ≤ now') : P.Holds G σ' ρ' now' :=
  (P.congr hσ).2 ⟨fun c hc e he r hr => h.1 c hc e he r fun k hk => (hr k (hk.trans_le hn)).trans (hρ k hk), h.2⟩
theorem withOwn_clean {is} (h : z.clean cfg is) (mine) : ∀ i ∈ is, withOwn cfg σ mine i = σ i := fun i hi => if_neg (h i hi).2
theorem withOwn_congr {i} (h : σ' i = σ i) (mine) : withOwn cfg σ' mine i = withOwn cfg σ mine i := by simp [withOwn, h]
theorem reduces_sound {beside c why} (h : reduces now beside c why) (hb : ∀ b ∈ beside, b.Holds σ ρ now) : c.Holds σ ρ now := by
  induction why generalizing c with
  | nil => obtain ⟨ks, ts⟩ := c; obtain rfl : ts = [] := by simpa [reduces] using h
           exact holds_nil ks
  | cons x why ih =>
    cases hx : x.apply now beside [] c with
    | none => simp [reduces, hx] at h
    | some c' => exact Step.sound hx hb (by simp) (ih (by simpa [reduces, hx] using h))
theorem ghost_says {f : Fact} {q} (hq : ghostLeaf f = some q) (new : q.1 ∉ q.2.2) :
    f.Says G (update σ q.1 (ghostVal G σ f)) ρ ∧ clip q.2.1 (ghostVal G σ f) = ghostVal G σ f := by
  cases f <;> simp only [ghostLeaf, Option.some.injEq, reduceCtorEq] at hq <;> subst hq
  case shaped => simp only [Fact.Says, update_self, ghostVal, and_self]; exact funext fun _ => ite_self _
  case is id g =>
    obtain ⟨a, e⟩ := g.clipped (σ := σ)
    exact ⟨(update_self ..).trans (g.congr fun i hi => (update_of_ne (ne_of_mem_of_not_mem hi new) _ _).symm), by simp only [ghostVal, e, clip_clip]⟩
  all_goals refine ⟨?_, clip_clip _ _⟩; simp only [Fact.Says, update_self, ghostVal]
  case forced => rw [Props.world_congr (σ := update σ _ _) (σ' := σ) _ fun i hi => update_of_ne (ne_of_mem_of_not_mem hi new) _ _]
  · exact Table.ref_congr _ fun i _ h => (update_of_ne (List.ne_of_not_mem_cons h) _ _).symm
  · simp only [List.mem_cons, not_or, List.not_mem_nil] at new
    generalize hx : Near.val σ _ = x
    rw [Near.val, update_of_ne (Ne.symm new.1), update_of_ne (Ne.symm new.2.1), update_of_ne (Ne.symm new.2.2.1), ← hx, Near.val]
  · simp only [Word.ids, List.mem_cons, not_or, List.not_mem_nil] at new
    simp only [update_of_ne (Ne.symm new.1), update_of_ne (Ne.symm new.2.1), update_of_ne (Ne.symm new.2.2.1)]
  · rw [update_of_ne (Ne.symm (List.ne_of_not_mem_cons new))]
theorem query_holds {id f M : ℕ} {s i r : Var} (hf : f ≠ id) (hM : M ≠ id) (hot : oneHotF (σ M) (s.top + 1) (i.top + 1)) (apart : [s, i, r].Nodup) :
    (picked id (leaf M [s, i]) f s i [r]).Holds (act G σ ρ (.query id f M s i r)) ρ now := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at apart
  refine (holds_picked (by simpa using apart.2.1.1)).2 fun e he r' _ => ?_
  have := placeOf_hot hot (Nat.lt_succ_of_le (he s))
  simp only [act, update_self, update_of_ne hf, leaf, Head.val, update_of_ne hM]
  rw [sum_hot this.1 fun j => by simpa [var, Aff.val, apart.1.1] using this.2 j]
  exact clip_in _ (In.env he [s, r])

variable (G cfg data z σ ρ) in
/-- The half of the invariant that holds at all coins and messages. -/
structure Sure : Prop extends Tidy cfg z where
  based : cfg.book.Based G σ data
  holds : z.known.Holds G σ ρ z.now
  facts_say : ∀ f ∈ z.sure, f.Says G σ ρ
  clipped : ∀ q ∈ z.fixed, q.1 ∉ cfg.book.base → q.1 ∉ cfg.own → clip q.2 (σ q.1) = σ q.1
  units : cfg.p = p ∧ ∀ k i, k.1 < z.now → ρ k i ≠ 0 ∧ ρ k i ≠ 1

theorem Tidy.still (t : Tidy cfg z) {f : Fact} (hf : f ∈ z.sure ++ z.lucky) (h : f.Says G σ ρ) (hσ : ∀ i ∈ z.ids, i ∉ cfg.own → σ' i = σ i) (hρ : Ext z.now ρ ρ') :
    f.Says G σ' ρ' := (f.congr (fun i hi => hσ i ((t.facts f hf).1 i hi).1 ((t.facts f hf).1 i hi).2) fun k hk => hρ k ((t.facts f hf).2 k hk)).2 h
/-- It reads only fixed leaves that are no client's own, and past coins. -/
theorem Sure.congr (t : Sure G cfg z data σ ρ) (hσ : ∀ i ∈ z.ids, i ∉ cfg.own → σ' i = σ i) (hρ : Ext z.now ρ ρ') : Sure G cfg z data σ' ρ' :=
  have c {is} (h : z.clean cfg is) i hi := hσ i (h i hi).1 (h i hi).2
  ⟨t.toTidy, ⟨(c t.base _ (by simp)).trans t.based.1, fun i hi => (c t.base i (by simp [hi])).trans (t.based.2 i hi)⟩, t.holds.later (c t.known) hρ le_rfl,
    fun f hf => t.toTidy.still (List.mem_append_left _ hf) (t.facts_say f hf) hσ hρ, fun q hq a b => hσ q.1 (List.mem_map_of_mem hq) b ▸ t.clipped q hq a b,
    t.units.1, fun k i hk => hρ k hk ▸ t.units.2 k i hk⟩
theorem Sure.withOwn (t : Sure G cfg z data σ ρ) (mine) : Sure G cfg z data (withOwn cfg σ mine) ρ := t.congr (fun _ _ h => if_neg h) (.refl _ _)

/-- Past coins are neither 0 nor 1, so a product of them has an inverse. -/
theorem inverse_holds (units : cfg.p = p ∧ ∀ k i, k.1 < now → ρ k i ≠ 0 ∧ ρ k i ≠ 1) {id x fs}
    (defs : ∀ c ∈ [equal (leaf x []) [⟨1, [], fs⟩], equal (leaf id []) [one (.power x, [num (cfg.p - 2)])]], c.Holds σ ρ now)
    (past : ∀ f ∈ fs, ∃ k ∈ f.1.names, k.1 < now) : Claim.Holds σ ρ now ⟨[], [⟨1, [], leaf id [] :: fs⟩, ⟨-1, [], []⟩]⟩ := fun e he r hr => by
  have a := holds_equal.1 (defs _ (.head _)) e he r hr
  have b := holds_equal.1 (defs _ (.tail _ (.head _))) e he r hr
  have ne : prodF σ r fs e ≠ 0 := List.prod_ne_zero fun h => by
    obtain ⟨⟨hd, as⟩, hf, h⟩ := List.mem_map.1 h
    obtain ⟨k, hk, old⟩ := past _ hf
    have := fun i => hr k old ▸ units.2 k i old
    cases hd <;> simp only [Head.names, List.mem_singleton, List.not_mem_nil] at hk <;> subst hk <;> simp only [Head.val] at h
    · exact (this _).1 h
    · exact (this _).1 (eq_zero_of_pow_eq_zero h)
    · split at h; exacts [(this _).1 h, (this _).2 (sub_eq_zero.1 h).symm]
  simp [leaf] at a b ⊢
  have := Big.low (p := p)
  rw [b, a, ← pow_succ, units.1, show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one ne, add_neg_cancel]
theorem Sure.steps (t : Sure G cfg z data σ ρ) (one : cfg.book.OneSetting G data) (h : Steps cfg z m z') (n : Next G σ σ' ρ ρ' z.now m) :
    Sure G cfg z' data σ' ρ' := by
  have u := t.congr (fun i hi _ => (n.old h).1 i hi) (n.old h).2
  have add {c} (hc : c.Holds σ' ρ' z.now) : (z.known.add ⟨[c], []⟩).Holds G σ' ρ' z.now := Props.holds_add.2 ⟨u.holds, by simpa using hc, by simp⟩
  have ne {i id} (a : i ∈ z.ids ∧ i ∉ cfg.own) (b : id ∉ z.ids) : i ≠ id := ne_of_mem_of_not_mem a.1 b
  refine ⟨t.toTidy.steps h, u.based, ?_, ?_, ?_, u.units.1, ?_⟩
  · cases h <;> try exact u.holds
    case draw apart new _ _ =>
      obtain ⟨raw, rfl, rfl⟩ := n
      refine Props.holds_add.2 ⟨u.holds.later (fun _ _ => rfl) (.refl _ _) z.now.le_succ, List.forall_mem_nil _, List.forall_mem_flatMap.2 fun q hq d hd => ?_⟩
      have := make_new (G := G) (raw := raw) (σ := σ) apart hq
      revert hd this; cases q.2.2 <;> simp only [Made.debts, List.mem_singleton, List.not_mem_nil, false_imp_iff]
      case prime => exact fun hd h => prime_debts h d hd
      all_goals rintro rfl h; rw [Debt.Holds, h]
      exacts [bits_within G.gen _ _, lanes_within G.gen _ _, late_within G.gen _ _, expo_within G.gen _ _]
    case query new hf _ hM hot apart =>
      obtain ⟨rfl, rfl⟩ := n; exact add (query_holds (ne (t.oracles _ hf) new) (ne (t.shown _ hM) new) (t.facts_say _ hot) apart)
    case define new clean closed _ => obtain ⟨rfl, rfl⟩ := n; exact add (bodyVal_holds closed .nil fun a => new (clean _ a).1)
    case learn hr paid _ =>
      exact Props.holds_add.2 ⟨Rule.sound hr one u.based (fun f a => ⟨u.facts_say f a, (t.facts f (List.mem_append_left _ a)).2⟩) (u.holds.sub paid), u.holds⟩
    case prove hc _ => exact add (reduces_sound hc u.holds.1)
    case invert defs past => exact add (inverse_holds u.units (fun c a => u.holds.1 c (defs a)) past)
    case forget => exact u.holds.sub (Props.without_sub _ _)
  · cases h <;> try exact u.facts_say
    case draw apart new _ _ =>
      obtain ⟨raw, rfl, rfl⟩ := n
      refine List.forall_mem_append.2 ⟨forall_drawFacts (fun q hq d hd => ?_) fun q hq r hr e => ⟨_, make_new apart hq, e ▸ make_new apart hr⟩, u.facts_say⟩
      have := make_new (G := G) (raw := raw) (σ := σ) apart hq
      have fit := (new q hq).2
      revert d; revert this fit; cases q.2.2 <;> intro h fit <;> simp only [Made.facts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Fact.Says, h]
      exacts [⟨groups_oneHot _ fit _, groups_grouped _ fit _⟩, spots_oneHot _ fit _, matrix_narrow _ _ _ _ _, fun _ a => Bin.ext_unit _ a _, cells_oneHot _ fit _, fun _ a => third_unit _ a _, ⟨wires_oneHot _ fit _, wires_wired _ fit _⟩, bytes_oneHot _ fit _, lot_oneHot _ fit _]
    case ghost hq new clean =>
      refine List.forall_mem_cons.2 ⟨?_, u.facts_say⟩
      obtain ⟨rfl | ⟨_, _, _, rfl, rfl⟩, rfl⟩ := n
      · simp only [act, hq]; exact (ghost_says hq fun a => new (clean _ a).1).1
      · simp only [Fact.Says, update_self, clip_clip]
  · cases h <;> try exact u.clipped
    case draw apart new _ _ =>
      obtain ⟨raw, rfl, rfl⟩ := n
      refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun q hq _ _ => ?_, u.clipped⟩
      rw [make_new apart hq]; exact clip_clip _ _
    all_goals refine List.forall_mem_cons.2 ⟨fun ha hb => ?_, u.clipped⟩
    case send | commit => obtain ⟨raw, rfl, rfl⟩ := n; simp only [update_self, clip_clip]
    case ghost hq new clean =>
      obtain ⟨rfl | ⟨_, _, _, rfl, rfl⟩, rfl⟩ := n
      · simp only [act, hq, Option.elim, update_self]; exact (ghost_says (ρ := 0) hq fun a => new (clean _ a).1).2
      · cases hq; simp only [update_self, clip_clip]
    all_goals obtain ⟨rfl, rfl⟩ := n
    all_goals simp only [act, update_self]; exact clip_clip _ _
  · cases h <;> try exact u.units.2
    obtain ⟨raw, rfl, rfl⟩ := n
    intro k i hk
    by_cases e : k.1 = z.now
    · simpa only [drawAt, coinsOf, e, if_true] using coinOf_ne _
    · exact u.units.2 k i (by dsimp only at hk; omega)

/-! ## The verifier's leaves τ are σ on what is shown -/

def Sees (shown : List ℕ) (σ τ : Leaves (ZMod p)) : Prop := ∀ i ∈ shown, τ i = σ i
variable {shown : List ℕ}
theorem Sees.both (h : Sees shown σ τ) (id x) : Sees (id :: shown) (update σ id x) (update τ id x) := fun i hi => by
  by_cases e : i = id
  · simp [e]
  · simp [update_of_ne e, h i ((List.mem_cons.1 hi).resolve_left e)]
theorem Sees.make (h : Sees shown σ τ) (raw made) : Sees (made.map (·.1) ++ shown) (make G raw made σ) (make G raw made τ) := fun i hi => by
  by_cases e : i ∈ made.map (·.1)
  · unfold KL.make
    cases a : made.lookup i with
    | some => rfl
    | none => obtain ⟨q, hq, rfl⟩ := List.mem_map.1 e; simpa using List.lookup_eq_none_iff.1 a q hq
  · rw [make_old e, make_old e, h i ((List.mem_append.1 hi).resolve_left e)]
theorem Sees.old (h : Sees z.shown σ τ) (t : Tidy cfg z) (hσ : ∀ i ∈ z.ids, σ' i = σ i) : Sees z.shown σ' τ := fun i hi => (h i hi).trans (hσ i (t.shown i hi).1).symm
theorem Sees.define {id params body} (h : Sees z.shown σ τ) (t : Tidy cfg z) (s : Steps cfg z (.define id params body) z') :
    Sees z'.shown (act G σ ρ (.define id params body)) (if ids body ⊆ z.shown then update τ id (bodyVal τ ρ params [] body) else τ) := by
  cases s with | define new _ closed =>
  dsimp only [act]; split
  · rename_i a; rw [bodyVal_congr closed (fun i hi => h i (a hi)) (.refl _ ρ)]; exact h.both _ _
  · exact h.old t (update_old new _)
theorem Sees.ghost {f} (h : Sees z.shown σ τ) (t : Tidy cfg z) (s : Steps cfg z (.ghost f) z') :
    Sees z'.shown (act G σ ρ (.ghost f)) ((f.told (· ⊆ z.shown)).elim τ fun q => update τ q.1 (q.2.val τ)) := by
  cases s with | ghost hq new =>
  simp only [act, hq]
  cases e : f.told (· ⊆ z.shown) with
  | none => exact h.old t (update_old new _)
  | some q =>
    obtain ⟨rfl, -, -, a⟩ := Fact.told_is e
    cases hq; simp only [Option.elim, q.2.congr fun i hi => h i (of_decide_eq_true a hi)]; exact h.both _ _
/-- At a final state the checks are the last side's claims. -/
theorem Sees.check (h : Sees z.shown σ τ) (fin : z.final cfg) {c} (hc : c ∈ z.checks) : c.check (withOwn cfg τ mine) ρ ↔ c.Holds (withOwn cfg σ mine) ρ z.now := by
  obtain ⟨a, b, d⟩ := fin.2.2 c hc
  rw [Claim.check_iff a b]
  refine c.holds_congr fun i hi => (List.mem_append.1 (d hi)).elim (fun e => withOwn_congr (h i e) _) fun e => by simp [withOwn, e]
theorem Sees.check_shared (h : Sees z.shown σ τ) (fin : z.final cfg) {c} (hc : c ∈ z.checks) (hs : c.shared cfg) : c.check τ ρ ↔ c.Holds (withOwn cfg σ mine) ρ z.now := by
  obtain ⟨a, b, -⟩ := fin.2.2 c hc
  rw [← h.check fin hc, Claim.check_iff a b, Claim.check_iff a b]
  exact c.holds_congr fun i hi => (if_neg (of_decide_eq_true hs i hi)).symm
end KL
