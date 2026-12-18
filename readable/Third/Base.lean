-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Terms read in G, and in the exponents of T. -/
import Direct.Transcript
import Protocol.Chain.Third
import KL.ThirdWatch
import KL.ThirdKit
noncomputable section
namespace Readable.Direct
open KL Chain RulesKit
variable [Setting] {R : Type} [CommRing R] {plain : ℕ} {view : Leaves F → Leaves R} {ω : World} {name : String}
def Viewable (seen : Seen → Prop) (j : ℕ) : Prop := j % 8 ≠ 3 ∧ (j % 8 ∉ [5, 6] → seen (.leaf (j / 8)))
def viewed (plain : ℕ) (view : Leaves F → Leaves R) : Reading R where
  T τ := view τ ∘ viewOf plain
  C τ _ := coinsAt (view τ)
  H seen f := (∀ i ∈ f.1.ids, ¬(2 ^ 40 ≤ i ∧ i % 8 = 7) ∧ Viewable seen (viewOf plain i)) ∧ ∀ k ∈ f.1.names, Viewable seen k.2
  mono h := .imp (fun g i m => (g i m).imp_right (.imp_right (h _ nofun ∘ ·))) fun g k m => (g k m).imp_right (h _ nofun ∘ ·)
  tie := ⟨nofun, nofun⟩
abbrev overG := viewed 2 viewG
abbrev overL := viewed 0 viewL
/-- The words of an array of elements. -/
def pairsOf (shape : List ℕ) (a : List ℕ → Gf) : LeafV := ⟨⟨shape, storeG (tops shape ++ [1]) a⟩, none⟩
omit [Setting] in
theorem pair_pairs (shape a) : pairOf (pairsOf shape a).entry = clip (tops shape) a := funext fun l => by
  by_cases h : In l (tops shape); · rw [clip_in _ h]; exact RulesKit.pair_store h a
  have k j : storeG (p := prime) (tops shape ++ [1]) a (l ++ [j]) = 0 := if_neg fun g => h <| by
    have := List.forall₂_take_append _ _ _ g; rwa [List.take_left' (by simpa using g.length_eq)] at this
  rw [clip, if_neg h]; simp only [pairOf, pairsOf, k]; rfl
theorem den_sumIn {field a b} (out : R → Gf) (kind : field = 2 ∧ plain = 2 ∨ field = 3 ∧ plain = 0)
    (val : ∀ vs ts τ, (sumIn field vs ts).val τ =
      storeG (KL.tops vs ++ [1]) fun l => out (bodyVal (view τ) (coinsAt (view τ)) vs [] (ts.map (·.reid (viewOf plain))) l))
    (h : ∀ ω', ω ≤ ω' → ∀ is l, den ω' is l → Reads (viewed plain view) ω' (a is) (b l)) :
    den ω (Leaf.mk (shape := a.shape) <$> remember field name a fun id vs ts => .ghost id (sumIn field vs ts))
      (pure (pairsOf a.shape (out ∘ b))) := by
  intro ω le s st _ s' k last result m run go
  obtain ⟨p, apart, q, r⟩ := body_reads m.level fun _ l => h _ (le.trans l)
  have same : unmasked classed a.body.2 = a.body.2 := unmasked_same fun i e => let ⟨t, u, f, v, w⟩ := mem_ids.1 e; (((q t u).1 f v).1 i w).1
  have val x (u : ω.has x) : (sumIn field a.body.1 a.body.2).val x.τ = (pairsOf a.shape (out ∘ b)).entry := by
    rw [val, p, show bodyVal (view x.τ) (coinsAt (view x.τ)) _ [] (a.body.2.map _) = _ from
      (congrArg _ (funext fun _ => sumT_reid (σ := view x.τ) (viewOf plain) _)).trans (r x u)]
    refine clip_congr fun l c => ?_
    beta_reduce; rw [clip, if_pos (by simpa [List.dropLast_eq_take, c.length_eq] using List.forall₂_take_append _ _ _ c)]; rfl
  have all j (d : j ∈ ids (a.body.2.map (·.reid (viewOf plain))) ++ (names (a.body.2.map (·.reid (viewOf plain)))).map (·.2)) :
      Viewable ω.seen j := by
    simp only [List.mem_append, mem_ids, mem_names, List.mem_map, Term.reid] at d
    obtain ⟨_, ⟨t, u, rfl⟩, _, y, w⟩ | ⟨c, ⟨_, ⟨t, u, rfl⟩, _, y, w⟩, rfl⟩ := d <;> obtain ⟨f, v, rfl⟩ := List.mem_map.1 y <;>
      have := (q t u).1 f v <;> revert w this <;> dsimp only [viewed] <;> cases f.1 <;> simp +contextual [Head.ids, Head.names, Head.reid]
  ran [id] at run; obtain ⟨rfl, rfl⟩ := run
  obtain ⟨id, e, u⟩ | u := remembered (a := a) (field := field) (name := name) (step := fun id vs ts => .ghost id (sumIn field vs ts))
    m.plain.2.2.2.2 (by omega) <;> rw [u] at go <;> simp only [same] at *
  · have := m.late _ _ _ _ (by omega) e
    exact go _ le_rfl _ _ ⟨rfl, ⟨this.1, this.2.1, nofun⟩, fun z t => (this.2.2 z t).trans (val z t)⟩ m
  have n := (m.quiet (.ghost s.script.computed (sumIn field a.body.1 a.body.2)) (names := s.names.push (s.script.computed, name))
    (by obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := kind <;> rfl)).shows (id := s.script.computed) (v := (pairsOf a.shape (out ∘ b)).entry) (sealed := false) (by simp)
  refine .ghost (fun _ i e => ?_) ?_ (fun _ => val) (Plays.of (go _ (ω.le_and ..) _ _ (den_shown (computed_itself _))
    { n with defined vs ts id e := ?_, binary vs ts id e := ?_, late q vs ts id l e := ?_ }))
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := kind <;> obtain ⟨j, d, rfl⟩ := List.mem_map.1 e <;>
      exact (all j (List.mem_filter.1 d).1).2 (of_decide_eq_true (List.mem_filter.1 d).2)
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := kind; · simp [Fact.told, Ghost.plain, sumIn, apart]
    rw [Fact.told, if_pos ⟨decide_eq_true ⟨apart, fun j d => (all j d).1⟩, rfl, rfl⟩]; exacts [rfl, nofun]
  all_goals rw [Std.HashMap.getElem?_insert] at e; split at e
  pick_goal 5; · cases e; cases beq_iff_eq.1 ‹_›; exact ⟨computed_itself s.script, .inr (.head _), fun z t => t.2.trans (val z t.1).symm⟩
  exacts [by simp at *; omega, n.defined _ _ _ e, by simp at *; omega, n.binary _ _ _ e, n.late _ _ _ _ l e]
variable {x : Leaf} {y : LeafV} {is : List Ix} {ns : List ℕ} {i : Ix} {n : ℕ}
/-- The array j is view k of x. -/
theorem view_may {j k} (h : den ω x y) (e : viewOf plain j = 8 * x.id + k) (lt : k < 3 ∧ ¬(2 ^ 40 ≤ j ∧ j % 8 = 7)) {f : KL.Factor}
    (u : f.1.ids = [j]) (v : f.1.names = []) : (viewed plain view).H ω.seen f :=
  ⟨u ▸ List.forall_mem_singleton.2 ⟨lt.2, by omega, fun _ => (show viewOf plain j / 8 = x.id by omega) ▸ h.2.1.2.1⟩, v ▸ nofun⟩
theorem view_plain (h : den ω x y) : viewOf plain x.id = 8 * x.id + plain ∧ ¬(2 ^ 40 ≤ x.id ∧ x.id % 8 = 7) := by
  have := h.2.1.1.range; exact ⟨if_pos (by omega), by omega⟩
omit [Setting] in
theorem view_reading {k} (h : k = 1 ∨ k = 4) : viewOf plain (x.reading k).id = 8 * x.id + k % 4 ∧ k % 4 < 3 ∧
    ¬(2 ^ 40 ≤ (x.reading k).id ∧ (x.reading k).id % 8 = 7) := by
  have : (x.reading k).id = 2 ^ 40 + 8 * x.id + k := rfl
  generalize (x.reading k).id = j at *; unfold viewOf; split_ifs <;> omega
theorem reads_two (two : ∀ τ, view τ 5 [] = view 0 5 []) (h : den ω i n) : Reads (viewed plain view) ω (twoPower i) (view 0 5 [] ^ n) :=
  .factor (by simp [viewed, Head.ids, Head.names, viewOf, Viewable]) (.cons h .nil) fun z m => by simp [viewed, viewOf, two]

/-! ## Exponents -/
/-- Two words as one number. -/
def halvesOf (y : Values) (l : List ℕ) : ZMod ell := (y (l ++ [0])).valMinAbs + 2 ^ 64 * (y (l ++ [1])).valMinAbs
theorem log_leaf (h : den ω x y) (g : den ω is ns) : Reads overL ω (x is) (y ns).valMinAbs :=
  .factor (view_may h (view_plain h).1 ⟨by decide, (view_plain (plain := 0) h).2⟩ rfl rfl) g fun z m => by simp [viewed, view_plain h, viewL_int, h.2.2 z m]
theorem log_halves (h : den ω x y) (g : den ω is ns) : Reads overL ω (x.halves is) (halvesOf y ns) :=
  have e := view_reading (x := x) (plain := 0) (.inl rfl)
  .factor (view_may h e.1 e.2 rfl rfl) g fun z m => by simp [viewed, e.1, viewL_halves, h.2.2 z m, halvesOf]
theorem log_index (h : den ω i n) : Reads overL ω (indexAt i) n :=
  have e : viewOf 0 (domain.reading 3).id = 7 := by decide +kernel
  .factor ⟨List.forall_mem_singleton.2 ⟨by decide +kernel, e ▸ ⟨by decide, fun _ => ω.first (.leaf 0) Setting.dom.1⟩⟩, nofun⟩ (.cons h .nil)
    fun _ _ => by simp [viewed, e, viewL]
theorem log_two (h : den ω i n) : Reads overL ω (twoPower i) (2 ^ n) := by simpa [viewL] using reads_two (view := viewL) (by simp [viewL]) h
theorem den_exp {a b} (h : ∀ ω', ω ≤ ω' → ∀ is l, den ω' is l → Reads overL ω' (a is) (b l)) :
    den ω (exp name a) (pure (pairsOf a.shape (Gf.exp ∘ b))) := den_sumIn (view := viewL) Gf.exp (.inr ⟨rfl, rfl⟩) (fun _ _ _ => by rw [sumIn, Ghost.val, Ghost.shape]) h
namespace Thd
abbrev F [Setting] : Type := Gf
end Thd
end Readable.Direct
