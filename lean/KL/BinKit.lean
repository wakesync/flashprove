-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinKit.lean: what claims over E, ghosts and lucks read. -/
import KL.BinField
set_option linter.unusedSectionVars false
namespace KL
open Finset Function Bin
section
variable {F : Type} [CommRing F] {τ τ' : Leaves F} {now now' : ℕ} {c : Claim}
/-- A claim reads the coins that it names and that are past. -/
theorem Claim.holds_coins {ρ ρ' : Coins F} (h : ∀ k ∈ names c.terms, k.1 < now → k.1 < now' ∧ ρ' k = ρ k) (H : c.Holds τ ρ now) : c.Holds τ ρ' now' := fun e he r hr => by
  refine Eq.trans ?_ (H e he (fun k => if k.1 < now then ρ k else r k) fun k hk => if_pos hk)
  refine cube_sumT_congr _ _ (fun _ _ => rfl) (fun k hk _ => ?_) fun _ _ _ _ => rfl
  split_ifs with a
  · rw [hr k (h k hk a).1, (h k hk a).2]
  · rfl
theorem Claim.On.later (H : c.On τ now) (h : ∀ k ∈ names c.terms, k.1 < now → k.1 < now') : c.On τ now' := Claim.holds_coins (fun k a b => ⟨h k a b, rfl⟩) H
theorem Claim.on_congr (h : ∀ i ∈ ids c.terms ++ ((names c.terms).filter (·.1 < now)).map (·.2), τ i = τ' i) : c.On τ now ↔ c.On τ' now := by
  have coins k (a : k ∈ names c.terms) (b : k.1 < now) : coinsAt τ k = coinsAt τ' k := by
    unfold coinsAt; rw [h k.2 (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true b⟩)))]
  unfold Claim.On
  rw [c.holds_congr fun i hi => h i (List.mem_append_left _ hi)]
  exact ⟨Claim.holds_coins fun k a b => ⟨b, (coins k a b).symm⟩, Claim.holds_coins fun k a b => ⟨b, coins k a b⟩⟩
end
variable {p : ℕ} [Big p] {σ σ' : Leaves (ZMod p)}
theorem least_one : (1 : ZMod p).valMinAbs = 1 := by
  have := Big.low (p := p); simpa using ZMod.valMinAbs_natCast_of_le_half (n := p) (a := 1) (by omega)
theorem view_congr {i : ℕ} (h : σ (i / 8) = σ' (i / 8)) : view σ i = view σ' i := by unfold view; rw [h]
omit [Big p] in
theorem under_cases {is : List ℕ} {i} (hi : i ∈ is) : i / 8 ∈ under is ∨ i % 8 = 5 ∨ i % 8 = 6 :=
  or_iff_not_imp_right.2 fun x => List.mem_map_of_mem (List.mem_filter.2 ⟨hi, by simpa using x⟩)
omit [Big p] in
theorem under_sub {is : List ℕ} : under is ⊆ is.map (· / 8) := List.map_subset _ (List.filter_subset_self _)
omit [Big p] in
theorem mem_under {ts : List Term} {js : List ℕ} {i} (h : i ∈ under (ids ts ++ js)) : (∃ u ∈ ts, ∃ f ∈ u.fs, i ∈ under f.1.ids) ∨ i ∈ under js := by
  simp only [under, List.mem_map, List.mem_filter, List.mem_append, mem_ids] at h ⊢
  rcases h with ⟨j, ⟨⟨u, a, f, b, c⟩ | c, x⟩, e⟩
  exacts [.inl ⟨u, a, f, b, j, ⟨c, x⟩, e⟩, .inr ⟨j, ⟨c, x⟩, e⟩]
theorem under_congr {is : List ℕ} (h : ∀ i ∈ under is, σ i = σ' i) : ∀ i ∈ is, view σ i = view σ' i := fun i hi => by
  rcases under_cases hi with x | x | x
  exacts [view_congr (h _ x), funext fun l => by simp only [view, x], funext fun l => by simp only [view, x]]
theorem view_at (id : ℕ) {v : ℕ} (hv : v < 8) : (8 * id + v) / 8 = id ∧ (8 * id + v) % 8 = v := by omega
theorem view_int (id l) : view σ (8 * id) l = (σ id l).valMinAbs := by simp [view]
theorem view_word (id l) : view σ (8 * id + 1) l = word (σ id l).val := by simp only [view, view_at id (show 1 < 8 by decide)]
theorem view_ext (id l) : view σ (8 * id + 2) l = ext (σ id) l := by simp only [view, view_at id (show 2 < 8 by decide)]
theorem view_column (id l) : view σ (8 * id + 3) l = ∑ k ∈ range 128, (σ id (k :: l)).valMinAbs * (y ^ (k / 64) * x ^ (k % 64)) := by simp only [view, view_at id (show 3 < 8 by decide)]
theorem view_basis (id c l) : view σ (8 * id + 4) (c :: l) = basis c (ext (σ id) l) := by simp only [view, view_at id (show 4 < 8 by decide)]; rfl
theorem view_x (l) : view σ 5 l = x := rfl
theorem view_y (l) : view σ 6 l = y := rfl
theorem Over.congr (o : Over) (h : ∀ i ∈ o.ids, σ i = σ' i) : o.Holds σ ↔ o.Holds σ' :=
  imp_congr (forall₂_congr fun b hb => by rw [h _ (List.mem_append_right _ (List.mem_map_of_mem hb))]) (Claim.on_congr (under_congr fun i hi => h i (List.mem_append_left _ hi)))
theorem Over.holds_reid (o : Over) (r : ℕ → ℕ) (h : names o.c.terms = []) : (o.reid r).Holds σ ↔ o.Holds (σ ∘ r) := by
  refine imp_congr List.forall_mem_map ?_
  have : view σ ∘ (fun i => 8 * r (i / 8) + i % 8) = view (σ ∘ r) := funext fun i => by
    have := view_at (r (i / 8)) (Nat.mod_lt i (show 0 < 8 by decide))
    unfold view; simp only [comp_apply, this]
  simp only [Claim.On, reid, Claim.holds_reid, this]
  exact ⟨Claim.holds_coins (by simp [h]), Claim.holds_coins (by simp [h])⟩
theorem ints_congr {F : Type} [CommRing F] (half : F) {is : List ℕ} (h : ∀ i ∈ under is, σ i = σ' i) : ∀ i ∈ is, ints σ half i = ints σ' half i := fun _ hi => by
  unfold ints
  rcases under_cases hi with x | x | x
  exacts [by rw [h _ x], by rw [x]; rfl, by rw [x]; rfl]
theorem Claim.late_congr {c : Claim} {q : Option ℕ} {now} (hq : ∀ i ∈ q.toList, σ i = σ' i) (h : ∀ i ∈ c.reads now, σ i = σ' i) : c.Late σ q now ↔ c.Late σ' q now := by
  cases q
  · exact Claim.on_congr (ints_congr _ h)
  · simp only [Late, Option.elim]
    rw [hq _ (.head _)]; exact Claim.on_congr (ints_congr _ h)
theorem Over.late_congr (o : Over) {q : Option ℕ} (h : ∀ i ∈ q.toList ++ o.ids, σ i = σ' i) : o.Late σ q ↔ o.Late σ' q := by
  simp only [ids, List.forall_mem_append] at h
  exact imp_congr (forall₂_congr fun b hb => by rw [h.2.2 _ (List.mem_map_of_mem hb)]) (Claim.late_congr h.1 h.2.1)
theorem Over.late_reid (o : Over) (q : Option ℕ) (r : ℕ → ℕ) (h : names o.c.terms = []) : (o.reid r).Late σ (q.map r) ↔ o.Late (σ ∘ r) q := by
  refine imp_congr List.forall_mem_map ?_
  have {F : Type} [CommRing F] (half : F) : (o.reid r).c.On (ints σ half) o.now ↔ o.c.On (ints (σ ∘ r) half) o.now := by
    have : ints σ half ∘ (fun i => 8 * r (i / 8) + i % 8) = ints (σ ∘ r) half := funext fun i => by
      have := view_at (r (i / 8)) (Nat.mod_lt i (show 0 < 8 by decide))
      unfold ints; simp only [comp_apply, this]
    simp only [Claim.On, reid, Claim.holds_reid, this]
    exact ⟨Claim.holds_coins (by simp [h]), Claim.holds_coins (by simp [h])⟩
  cases q
  exacts [this _, this _]
theorem Over.ids_reid (o : Over) {r : ℕ → ℕ} {i} (hr : r i = i) (hi : i ∈ o.ids) : i ∈ (o.reid r).ids := by
  simp only [ids, Claim.reads, under, reid, Claim.reid, List.mem_append, List.mem_map, mem_ids, List.mem_filter, mem_names] at hi ⊢
  rcases hi with ⟨j, ⟨⟨t, ht, f, hf, hj⟩ | ⟨k, ⟨⟨t, ht, f, hf, hk⟩, lt⟩, rfl⟩, x⟩, rfl⟩ | ⟨b, hb, rfl⟩
  · refine .inl ⟨j, ⟨.inl ⟨_, ⟨t, ht, rfl⟩, _, List.mem_map_of_mem hf, ?_⟩, x⟩, rfl⟩
    revert hj; cases f.1 <;> simp [Head.ids, Head.reid] <;> rintro rfl <;> omega
  · refine .inl ⟨_, ⟨.inr ⟨k, ⟨⟨_, ⟨t, ht, rfl⟩, _, List.mem_map_of_mem hf, ?_⟩, lt⟩, rfl⟩, x⟩, rfl⟩
    revert hk; cases f.1 <;> exact id
  · exact .inr ⟨_, ⟨b, hb, rfl⟩, hr⟩
theorem Root.words_congr {O : Root} {ks} (h : σ O.f = σ' O.f) (hk : ∀ i ∈ ks.map (· / 8), σ i = σ' i) : O.words σ ks = O.words σ' ks := by
  replace hk i a := hk i (under_sub a)
  unfold words; rw [h, List.map_congr_left fun k a => by rw [under_congr hk k a]]
theorem Root.has_congr {O : Root} {ks} (h : ∀ i ∈ O.ids, σ i = σ' i) (hk : ∀ i ∈ ks.map (· / 8), σ i = σ' i) : O.Has σ ks = O.Has σ' ks := by
  unfold Has spots said; rw [words_congr (h _ (by simp [ids])) hk, h O.ans (by simp [ids]), h O.z (by simp [ids]), List.map_congr_left fun k a => by rw [under_congr (fun i a => hk i (under_sub a)) k a]]
theorem Root.ready_congr {O : Root} {ks} (h : σ O.f = σ' O.f) (hz : σ O.z = σ' O.z) (hk : ∀ i ∈ ks.map (· / 8), σ i = σ' i) : O.Ready σ ks = O.Ready σ' ks := by
  unfold Ready spots; rw [words_congr h hk, hz]
theorem coins_congr {ks : List ℕ} (hk : ∀ i ∈ ks.map (· / 8), σ i = σ' i) : ks.map (view σ · [0]) = ks.map (view σ' · [0]) := List.map_congr_left fun k a => by rw [under_congr (fun i a => hk i (under_sub a)) k a]
theorem Extent.congr (r : Extent) (h : ∀ i ∈ under (ids r.terms), σ i = σ' i) (e) : r.Met σ e ↔ r.Met σ' e := by
  unfold Met; rw [sumT_congr _ (ints_congr _ h) (fun _ _ => rfl) fun _ _ _ _ => rfl]
theorem Extent.met_reid (x : Extent) (r : ℕ → ℕ) (e) : Extent.Met σ { x with terms := x.terms.map (Term.reid fun i => 8 * r (i / 8) + i % 8) } e ↔ x.Met (σ ∘ r) e := by
  have : ints σ (2⁻¹ : ℚ) ∘ (fun i => 8 * r (i / 8) + i % 8) = ints (σ ∘ r) 2⁻¹ := funext fun i => by
    have := view_at (r (i / 8)) (Nat.mod_lt i (show 0 < 8 by decide))
    unfold ints; simp only [comp_apply, this]
  simp only [Met, sumT_reid, this]
theorem listed_congr {outer : List ℕ} (h : ∀ i ∈ outer, σ i = σ' i) : listed σ outer = listed σ' outer := funext fun i => by
  unfold listed; cases e : outer[i]?; exacts [rfl, h _ (List.mem_of_getElem? e)]
theorem listed_reid (outer : List ℕ) (r : ℕ → ℕ) : listed σ (outer.map r) = listed (σ ∘ r) outer := funext fun i => by unfold listed; rw [List.getElem?_map]; cases outer[i]? <;> rfl
theorem rowBag_congr {parts : Parts} (h : ∀ q ∈ parts, σ q.1 = σ' q.1) (w pre) : rowBag σ w pre parts = rowBag σ' w pre parts := List.flatMap_congr fun q hq => by rw [h q hq]
theorem viewG_congr {is : List ℕ} (h : ∀ i ∈ under is, σ i = σ' i) : ∀ i ∈ is, viewG σ i = viewG σ' i := fun _ hi => by
  unfold viewG; rcases under_cases hi with x | x | x
  exacts [by rw [h _ x], by simp only [x], by simp only [x]]
theorem viewL_congr {is : List ℕ} (h : ∀ i ∈ under is, σ i = σ' i) : ∀ i ∈ is, viewL σ i = viewL σ' i := fun _ hi => by
  unfold viewL; rcases under_cases hi with x | x | x
  exacts [by rw [h _ x], by simp only [x], by simp only [x]]
theorem Claim.third_congr {c : Claim} {log now} (h : ∀ i ∈ c.reads now, σ i = σ' i) : c.Third σ log now ↔ c.Third σ' log now := by
  cases log; exacts [Claim.on_congr (viewG_congr h), Claim.on_congr (viewL_congr h)]
theorem Over.third_congr (o : Over) {log} (h : ∀ i ∈ o.ids, σ i = σ' i) : o.Third σ log ↔ o.Third σ' log :=
  imp_congr (forall₂_congr fun b hb => by rw [h _ (List.mem_append_right _ (List.mem_map_of_mem hb))]) (Claim.third_congr fun i hi => h i (List.mem_append_left _ hi))
theorem Over.third_reid (o : Over) (log) (r : ℕ → ℕ) (h : names o.c.terms = []) : (o.reid r).Third σ log ↔ o.Third (σ ∘ r) log := by
  refine imp_congr List.forall_mem_map ?_
  have key {F : Type} [CommRing F] {τ τ' : Leaves F} (e : τ ∘ (fun i => 8 * r (i / 8) + i % 8) = τ') : (o.reid r).c.On τ o.now ↔ o.c.On τ' o.now := by
    simp only [Claim.On, reid, Claim.holds_reid, e]
    exact ⟨Claim.holds_coins (by simp [h]), Claim.holds_coins (by simp [h])⟩
  cases log <;> refine key (funext fun i => ?_) <;> have := view_at (r (i / 8)) (Nat.mod_lt i (show 0 < 8 by decide))
  · unfold viewG; simp only [comp_apply, this]
  · unfold viewL; simp only [comp_apply, this]
theorem bodyVal_under {F : Type} [CommRing F] {τ τ' : Leaves F} {params body} (h : ∀ i ∈ ids body ++ (names body).map (·.2), τ i = τ' i) : bodyVal τ (coinsAt τ) params [] body = bodyVal τ' (coinsAt τ') params [] body :=
  congrArg (clip _) (funext fun _ => sumT_congr _ (fun i a => h i (List.mem_append_left _ a)) (fun k a => by unfold coinsAt; rw [h k.2 (List.mem_append_right _ (List.mem_map_of_mem a))]) fun _ _ _ _ => rfl)
theorem Claim.reads_next {c : Claim} {now} (h : ∀ i ∈ c.reads now, σ i = σ' i) (h' : ∀ i ∈ (((names c.terms).filter (·.1 = now)).map (·.2)).dedup.map (· / 8), σ i = σ' i) : ∀ i ∈ c.reads (now + 1), σ i = σ' i :=
  List.forall_mem_map.2 fun i hi => by
    obtain ⟨hi, x⟩ := List.mem_filter.1 hi
    rcases List.mem_append.1 hi with a | a
    · exact h _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_append_left _ a, x⟩))
    · obtain ⟨k, a', rfl⟩ := List.mem_map.1 a
      obtain ⟨a, b⟩ := List.mem_filter.1 a'
      by_cases e : k.1 = now
      · exact h' _ (List.mem_map_of_mem (List.mem_dedup.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true e⟩))))
      · exact h _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true (by have := of_decide_eq_true b; omega)⟩)), x⟩))
theorem Claim.ring_congr {c : Claim} {ring} (h : ∀ i ∈ (if ring = none then ids c.terms else under (ids c.terms)), σ i = σ' i) : c.Ring σ ring ↔ c.Ring σ' ring := by
  cases ring
  · exact c.holds_congr h
  · exact Claim.third_congr (by simpa [reads] using h)
theorem Ghost.congr (g : Ghost) (h : ∀ i ∈ g.ids, σ i = σ' i) : g.val σ = g.val σ' := by
  cases g <;> simp only [val]
  case chart _ outer => rw [listed_congr (outer := outer) h]
  case quotient => rw [h _ (.head _), sumT_congr _ (ints_congr _ fun i a => h i (.tail _ a)) (fun _ _ => rfl) fun _ _ _ _ => rfl]
  case carries => rw [h _ (.head _)]
  case inverse => simp only [residues, ints, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (show 0 < 8 by decide), h _ (.tail _ (.head _))]; rw [h _ (.head _)]
  case below => rw [h _ (.head _), h _ (.tail _ (.head _))]
  case such self _ _ =>
    refine congrArg (clip _ <| Classical.epsilon ·) (funext fun x => propext (forall₂_congr fun c a => c.holds_congr fun i b => ?_))
    by_cases e : i = self
    exacts [by simp [e], by rw [update_of_ne e, update_of_ne e, h i (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, a, b⟩, decide_eq_true e⟩)]]
  case sumG => rw [bodyVal_under (viewG_congr h)]
  case exp => rw [bodyVal_under (viewL_congr h)]
  case hot => rw [h _ (.head _)]
  case folded O => rw [show O.Has σ = O.Has σ' by unfold Folded.Has; rw [h O.f (by simp [ids]), h O.ans (by simp [ids]), h O.z (by simp [ids])]]
  case tally => simp only [h _ (.head _), rowBag_congr fun q a => h q.1 (.tail _ (List.mem_map_of_mem a))]
  · have h := under_congr h
    refine congrArg (store _) (congrArg (clip _) (funext fun xs => ?_))
    exact sumT_congr _ (fun i a => h i (List.mem_append_left _ a)) (fun k a => by unfold coinsAt; rw [h k.2 (List.mem_append_right _ (List.mem_map_of_mem a))]) fun _ _ _ _ => rfl
  · rw [Root.has_congr h (List.forall_mem_nil _)]
  · rw [h _ (List.mem_singleton_self _)]
  · rw [h _ (.head _)]
    generalize oddPart _ = n
    have h (half : ZMod n) := ints_congr half fun i a => h i (.tail _ a)
    refine congrArg (fun b : List ℕ → ZMod n => clip _ fun l => ((b l).val : ZMod p)) (congrArg (clip _) (funext fun xs => ?_))
    exact sumT_congr _ (fun i a => h _ i (List.mem_append_left _ a)) (fun k a => by unfold coinsAt residues; rw [h _ k.2 (List.mem_append_right _ (List.mem_map_of_mem a))]) fun _ _ _ _ => rfl
  · congr; funext l; congr 4; refine congrFun (congrArg (clip _) (funext fun xs => ?_)) _
    exact sumT_congr _ (fun i a => ints_congr _ h i (List.mem_append_left _ a)) (fun k a => by unfold coinsAt; rw [ints_congr _ h k.2 (List.mem_append_right _ (List.mem_map_of_mem a))]) fun _ _ _ _ => rfl
theorem Ghost.clipped (g : Ghost) : ∃ a, g.val σ = clip g.shape a := by cases g <;> exact ⟨_, rfl⟩
theorem Luck.congr (l : Luck) (h : ∀ i ∈ l.old ++ l.new, σ i = σ' i) : l.Says σ ↔ l.Says σ' := by
  rw [List.forall_mem_append] at h
  cases l <;> simp only [old, new, List.forall_mem_cons, List.forall_mem_append] at h <;> simp only [Says]
  case settle now c =>
    refine imp_congr (Claim.on_congr fun i hi => ?_) (Claim.on_congr (under_congr h.1))
    rcases List.mem_append.1 hi with a | a
    · exact under_congr h.1 i (List.mem_append_left _ a)
    · obtain ⟨k, a', rfl⟩ := List.mem_map.1 a
      obtain ⟨a, b⟩ := List.mem_filter.1 a'
      by_cases e : k.1 = now
      · exact under_congr (fun i a => h.2 i (under_sub a)) _ (List.mem_dedup.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true e⟩)))
      · exact under_congr h.1 _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true (by have := of_decide_eq_true b; omega)⟩)))
  case outside => rw [Root.words_congr h.1.1 (List.forall_mem_nil _), h.2.1]
  case fold O ks k =>
    rw [Root.has_congr h.1.1 h.1.2, Root.has_congr (ks := ks ++ [k]) h.1.1 (by simpa [under, or_imp, forall_and] using ⟨by simpa [under] using h.1.2, h.2.1⟩), view_congr h.2.1]
  case ready => unfold Root.spots; rw [Root.ready_congr h.1.1 h.2.1 (List.forall_mem_nil _), Root.words_congr h.1.1 (List.forall_mem_nil _), h.2.1]
  case halve O ks _ js _ _ =>
    obtain ⟨⟨⟨e, o⟩, k⟩, j⟩ := h
    have f := o O.f (by simp [Root.ids]); have z := o O.z (by simp [Root.ids])
    unfold Root.Unfolds Root.spots Root.pair
    rw [Root.ready_congr f z k, Root.ready_congr (ks := ks ++ js) f z (List.map_append ▸ List.forall_mem_append.2 ⟨k, j⟩), Root.words_congr f k, z, o O.ans (by simp [Root.ids]), coins_congr k, coins_congr j]
    by_cases none : O.code.skip = 0
    · simp only [none, if_true]
    · rw [if_neg none] at e; rw [e]
  case cells O ks g _ _ _ => rw [Root.words_congr h.1.1 fun i a => h.1.2 i (List.mem_cons_of_mem _ a), h.2.1, view_congr (h.1.2 _ (List.mem_cons_self ..))]
  case point => rw [h.1.1, h.2.1]
  case along => rw [h.1.1, h.2.1]
  case lots => simp only [Lots.Says, h.1.1, h.1.2.1, h.2.1]
  case sieve c =>
    refine imp_congr (forall₂_congr fun e _ => ?_) (forall₂_congr fun s m => by rw [h.1 _ (List.mem_map_of_mem m)])
    rw [sumT_congr _ (fun i a => if b : i ∈ c.old then h.1 i b else h.2 i (List.mem_dedup.2 (List.mem_filter.2 ⟨a, decide_eq_true b⟩))) (fun _ _ => rfl) fun _ _ _ _ => rfl]
  case third => exact imp_congr (Claim.third_congr (Claim.reads_next h.1 h.2)) (Claim.third_congr h.1)
  case round C B t c x lam =>
    have this i : viewL σ (8 * t + 1) i = viewL σ' (8 * t + 1) i := by simp only [viewL, view_at t (show 1 < 8 by decide), h.2.1]
    have e : bodyVal (viewL σ) 0 [c, x] [] lam = bodyVal (viewL σ') 0 [c, x] [] lam := congrArg (clip _) (funext fun _ => sumT_congr _ (viewL_congr h.1.2.2) (fun _ _ => rfl) fun _ _ _ _ => rfl)
    simp only [h.1.1, h.1.2.1, this, e]
  case net M P rows tr b i all =>
    have old x (m : x ∈ all) := List.forall_mem_flatMap.1 h.1 x m
    refine imp_congr (forall₂_congr fun x m => Claim.ring_congr fun j hj => ?_) (forall₂_congr fun x m => Claim.ring_congr (old x m))
    have := old x m
    revert hj this; unfold Netted.sums; split <;> simp only [under, mem_ids, List.mem_map, List.mem_filter, Term.inside]
    · rintro ⟨_, ⟨u, hu, rfl⟩, f, hf, hj⟩ this
      simp only [List.cons_append, List.nil_append, List.mem_cons, leaf] at hf
      rcases hf with rfl | rfl | hf
      exacts [by simp [Head.ids] at hj; exact hj ▸ h.2.1, by simp [Head.ids] at hj; exact hj ▸ h.2.2.1, this j ⟨u, hu, f, hf, hj⟩]
    · rintro ⟨k, ⟨⟨_, ⟨u, hu, rfl⟩, f, hf, hj⟩, x⟩, rfl⟩ this
      simp only [List.cons_append, List.nil_append, List.mem_cons, leaf] at hf
      rcases hf with rfl | rfl | hf
      exacts [by simp [Head.ids] at hj; simpa [hj] using h.2.1, by simp [Head.ids] at hj; simpa [hj] using h.2.2.1, this _ ⟨k, ⟨⟨u, hu, f, hf, hj⟩, x⟩, rfl⟩]
  case foldOutside => rw [h.1.1, h.2.1]
  case foldCells all =>
    have old s (m : s ∈ all) := List.forall_mem_cons.1 (List.forall_mem_flatMap.1 h.1 s m)
    have tree s (m : s ∈ all) (k : ℕ) u (a : u ∈ s.trees[k]?) : σ u.1 = σ' u.1 := (old s m).2 _ (List.mem_map_of_mem (List.mem_of_getElem? a))
    have row s (m : s ∈ all) : s.row σ = s.row σ' := by unfold Shelf.row; rw [(old s m).1]
    refine imp_congr (forall₂_congr fun s m => forall_congr' fun k => forall₂_congr fun u a => ?_) (forall₂_congr fun s m => forall_congr' fun k => forall₂_congr fun u a => ?_)
    · rw [tree s m k u a, row s m, h.2 _ (List.mem_dedup.2 (List.mem_map_of_mem m))]
    · rw [tree s m k u a, row s m]
  case late q now c =>
    have hq : ∀ i ∈ (some q).toList, σ i = σ' i := List.forall_mem_singleton.2 h.1.1
    refine imp_congr (by rw [h.1.1]) (imp_congr (Claim.late_congr hq (List.forall_mem_map.2 fun i hi => ?_)) (Claim.late_congr hq h.1.2))
    obtain ⟨hi, x⟩ := List.mem_filter.1 hi
    rcases List.mem_append.1 hi with a | a
    · exact h.1.2 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_append_left _ a, x⟩))
    · obtain ⟨k, a', rfl⟩ := List.mem_map.1 a
      obtain ⟨a, b⟩ := List.mem_filter.1 a'
      by_cases e : k.1 = now
      · exact h.2 _ (List.mem_map_of_mem (List.mem_dedup.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true e⟩))))
      · exact h.1.2 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true (by have := of_decide_eq_true b; omega)⟩)), x⟩))
  case prime q given defs all _ =>
    have old c (m : c ∈ defs.map Let.claim ++ all) i (a : i ∈ c.reads 0) := h.1.2 i (List.mem_flatMap.2 ⟨c, m, a⟩)
    refine and_congr (by rw [h.2.1]) (imp_congr (forall₂_congr fun b a => by rw [h.1.1 _ (List.mem_map_of_mem a)]) (imp_congr (forall₂_congr fun d m => ?_)
      (imp_congr (forall₂_congr fun c m => ?_) (forall₂_congr fun c m => ?_))))
    exacts [Claim.late_congr nofun (old _ (List.mem_append_left _ (List.mem_map_of_mem m))), Claim.late_congr (List.forall_mem_singleton.2 h.2.1) (old _ (List.mem_append_right _ m)),
      Claim.late_congr nofun (old _ (List.mem_append_right _ m))]
theorem sided_zero {F : Type} [Field F] (len) (X w : ℕ → F) : sided 0 len X w false = ∑ c ∈ range len, w c * X c := by simp [sided]
theorem Root.has_one {O : Root} (h : O.more = 0) (whole : O.code.skip = 0) {ks w} : O.Has σ ks w ↔
    member w (O.words σ ks) (fold (ks.map (view σ · [0])) fun r => ext (σ O.ans) [r]) (ext (σ O.z) [0]) (2 ^ (O.bits - ks.length)) O.code := by
  obtain ⟨_, _, _, _, _, _, _⟩ := O; cases h; dsimp only at whole
  exact and_congr_left' (Fin.forall_fin_one.trans (by simp only [said, spots, Fin.val_zero, mul_zero, zero_add, whole, sided_zero]; rfl))
theorem ext_store {shape l : List ℕ} (h : In l shape) (a : List ℕ → E) : ext (p := p) (store (shape ++ [extTop]) a) l = a l := by
  refine Eq.trans (sum_congr rfl fun j hj => ?_) (words (a l))
  have := Big.low (p := p); have := co_lt (a l) j
  rw [store, clip, if_pos (List.rel_append h (.cons (Nat.le_of_lt_succ (mem_range.1 hj)) .nil)), List.dropLast_concat, List.getLastD_concat, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
end KL
