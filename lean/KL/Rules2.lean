-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Rules2.lean. -/
import KL.RulesKit
import KL.FoldOne
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function

/-! ## The rules on check sums -/
section
variable {F : Type} [Field F] {n m e : ℕ} {rows : List ℕ} {x x' r r' y y' K : List ℕ → F}
theorem _root_.KL.sumsF.congr (h : sumsF x K y n m rows) (hx : ∀ i < n, ∀ l, In l rows → x' (i :: l) = x (i :: l))
    (hy : ∀ i < m, ∀ l, In l rows → y' (i :: l) = y (i :: l)) : sumsF x' K y' n m rows := fun t ht l hl => by
  rw [hy t ht l hl, h t ht l hl]
  exact sum_congr rfl fun i hi => by rw [hx i (mem_range.1 hi) l hl]
theorem _root_.KL.closeF.congr (h : closeF x r n rows e) (hx : ∀ i < n, ∀ l, In l rows → x' (i :: l) = x (i :: l))
    (hr : ∀ i < n, ∀ l, In l rows → r' (i :: l) = r (i :: l)) : closeF x' r' n rows e :=
  h.imp fun _ h => ⟨h.1, fun i hi hB l hl => by rw [hx i hi l hl, hr i hi l hl, h.2 i hi hB l hl]⟩
theorem clip_cons (x : List ℕ → F) : ∀ i < n + 1, ∀ l, In l rows → clip ((n + 1 - 1) :: rows) x (i :: l) = x (i :: l) :=
  fun _ hi _ hl => clip_inside (.cons (Nat.le_of_lt_succ hi) hl) x
end
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {book : Book} {facts : List Fact}

theorem nearIs_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {X r y K q o rows e} : Sound G σ ρ now ((Rule.nearIs X r y K q o rows e).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    props
    intro near
    have := hf _ h1
    simp only [Fact.Says, Near.val, nearAt, dif_pos near] at this
    rw [holds_sums h2, this]
    split_ifs with h
    · exact ⟨h.congr (clip_cons _) fun _ _ _ _ => rfl, ∅, by simp, fun i hi _ => clip_cons _ i hi⟩
    · exact ⟨near.choose_spec.1.congr (clip_cons _) fun _ _ _ _ => rfl, near.choose_spec.2.congr (clip_cons _) fun _ _ _ _ => rfl⟩
theorem nearExact_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {X r y K q o rows e} : Sound G σ ρ now ((Rule.nearExact X r y K q o rows e).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    props
    rw [holds_sums h2, holds_same]
    intro h e he
    have := hf _ h1
    simp only [Fact.Says, Near.val, nearAt, if_pos h] at this
    rw [this]
    exact clip_cons _ _ (he.lt q) _ (In.env he rows)
theorem witness_sound {u r y K q o rows e} : Sound G σ ρ now ((Rule.witness u r y K q o rows e).apply book facts) :=
  sound_when fun h => by
    props
    exact fun h1 h2 => ⟨_, (holds_sums h).1 h1, h2⟩
theorem closeImage_sound {c a b off q rows ts} : Sound G σ ρ now ((Rule.closeImage c a b off q rows ts).apply book facts) :=
  sound_when fun ⟨h1, h2, h3⟩ => by
    props
    intro ha hb ⟨B, hB, same⟩
    refine ⟨B.image (· - off), card_image_le.trans hB, fun i hi out l hl => all_env1 h1
      (P := fun i l => i ∉ B.image (· - off) → σ a (i :: l) = σ b (i :: l)) (fun e he out => ?_) i hi l hl out⟩
    refine (holds_leaf ha he).trans (Eq.trans ?_ (holds_leaf hb he).symm)
    simp only [sumT, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => congrArg _ (sumOver_congr _ he fun e' he' h => ?_))
    have := he q
    simp only [Term.times, prodF_cons, List.map_cons, Head.val_leaf, val_shift, h q (h3 t ht).1]
    rw [same _ (by omega) (fun h => out (mem_image.2 ⟨_, h, by simp⟩)) _ (inShape_val (h3 t ht).2 he')]
theorem unique_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {a b r y K q o rows e d} : Sound G σ ρ now ((Rule.unique a b r y K q o rows e d).apply book facts) :=
  sound_when fun ⟨h1, h2, h3⟩ => by
    props
    rw [holds_sums h3, holds_sums h3, holds_same]
    intro ha hb ⟨A, hA, ha'⟩ ⟨B, hB, hb'⟩ x hx
    have hl := In.env hx rows
    refine sub_eq_zero.1 (hf _ h1 (fun i => σ a (i :: rows.map x) - σ b (i :: rows.map x)) (A ∪ B) ((card_union_le _ _).trans (by omega))
      (fun t ht => ?_) (fun i hi out => ?_) _ (hx.lt q))
    · simp only [sub_mul, sum_sub_distrib, ← ha t ht _ hl, ← hb t ht _ hl, sub_self]
    · rw [mem_union, not_or] at out
      simp only [ha' i hi out.1 _ hl, hb' i hi out.2 _ hl, sub_self]
theorem byGroups_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {c parts g rows} : Sound G σ ρ now ((Rule.byGroups c parts g rows).apply book facts) :=
  sound_when fun ⟨h1, h2, h3⟩ => by
    props
    refine fun h => hf _ h1 fun j q hq => ?_
    simp only [List.getElem?_map, Option.mem_def, Option.map_eq_some_iff, List.getElem?_eq_some_iff] at hq
    obtain ⟨_, ⟨hj, rfl⟩, rfl⟩ := hq
    have := holds_agree (h3 _ (List.getElem_mem hj)) (h _ (List.mem_mapIdx.2 ⟨j, hj, rfl⟩))
    simpa only [h2, ← List.map_take, List.map_map, comp_def] using this
theorem bySpots_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {all} : Sound G σ ρ now ((Rule.bySpots all).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    have := hf _ h1
    simp only [Fact.Says, List.forall_mem_map] at this
    simp only [Props.Holds, List.forall_mem_map]
    refine fun h => ⟨by simp, this fun q hq => ?_⟩
    obtain ⟨h3, h4, h5⟩ := h2 q hq
    exact h3 ▸ h4 ▸ holds_agree h5 (h.1 q hq)
theorem hot_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {M d q q'} : Sound G σ ρ now ((Rule.hot M d q q').apply book facts) :=
  sound_when fun ⟨h1, _, h3⟩ _ => by
    props
    refine ⟨⟨fun e he r _ => ?_, fun e he r _ => ?_⟩, fun l hl => ?_⟩
    · obtain ⟨i, -, h⟩ := hf _ h1 _ (he.lt d)
      by_cases h4 : e q = i
      · by_cases h5 : i = e q' <;> simp [h, h4, h5, eq_comm]
      · simp [h, h4]
    · obtain ⟨i, hi, h⟩ := hf _ h1 _ (he.lt d)
      simp [val_bound, h3, h, hi]
    · obtain _ | ⟨hs, _ | ⟨-, ⟨⟩⟩⟩ := hl
      obtain ⟨i, -, h⟩ := hf _ h1 _ (Nat.lt_succ_of_le hs)
      rw [h]
      split_ifs
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

/-! ## The rules on words -/
open CodesKit
section
variable {F : Type} [Field F] {pt : ℕ → F} {w w' f f' ans ans' z : List ℕ → F} {lo lo' cnt : ℕ} {C : Code}
theorem _root_.KL.memberF.congr (h : memberF pt w f ans z lo cnt C) (hw : ∀ c < C.len, ∀ s < cnt, w' [c, s] = w [c, s])
    (hf : ∀ i < C.n, ∀ s < cnt, f' [i, lo' + s] = f [i, lo + s]) (ha : ∀ j < 2, ∀ s < cnt, ans' [j, lo' + s] = ans [j, lo + s]) :
    memberF pt w' f' ans' z lo' cnt C :=
  ⟨fun s hs j hj => by rw [ha j hj s hs, h.1 s hs j hj, pastF_congr fun c hc _ => hw c hc s hs],
    h.2.imp fun _ h => ⟨h.1, fun i hi out s hs => by rw [hf i hi s hs, h.2 i hi out s hs, evalF_congr fun c hc => hw c hc s hs]⟩⟩
theorem _root_.KL.memberF.row (h : memberF pt w f ans z lo cnt C) {s : ℕ} (hs : s < cnt) : rowF pt (fun c => w [c, s]) f ans z (lo + s) C :=
  row_iff.2 ⟨h.1 s hs, h.2.imp fun _ h => ⟨h.1, fun i hi out => h.2 i hi out s hs⟩⟩
end
theorem holds_dom (hd : σ dom = domLeaf G) {O : Word} {f w col pos pt s} (h : O.vars col pos pt [s]) (H : (evaluated f dom w pos s col).Holds σ ρ now) :
    ∀ a < O.code.n, ∀ b < s.top + 1, σ f [a, b] = evalF (fun c => σ w [c, b]) O.code.len (G.pt a) := fun a ha b hb => by
  obtain ⟨h1, h2, -, h4, h5⟩ := h
  have := (exact_iff.1 h5).2.2
  rw [holds_evaluated (h4.sublist (by simp)) H a (h2 ▸ ha) b hb, h1, hd, domLeaf, clip_inside (.cons (by omega) .nil)]; rfl
theorem holds_ans {O : Word} {f z w col pos pt s} (h : O.vars col pos pt [s]) (k : O.skips col [pt, s]) (H : (answered O.code.skip f z w pt s col).Holds σ ρ now) :
    ∀ a < 2, ∀ b < s.top + 1, σ f [a, b] = pastF (fun c => σ w [c, b]) O.code.skip O.code.len (σ z [a]) := fun a ha b hb => by
  obtain ⟨h1, -, h3, h4, -⟩ := h
  rw [holds_answered (List.nodup_cons.2 ⟨k.2, h4.sublist (by simp)⟩) k.1 H a (by omega) b hb, h1]
theorem past_lt {O : Word} {col others} {e : Var → ℕ} (he : Ok e) (h : col.top + 1 = O.code.len) (k : O.skips col others) : O.code.skip + e (col.past O.code.skip) < O.code.len := by
  have : _ ≤ col.top - O.code.skip := he (col.past O.code.skip)
  have := k.1; omega
theorem memberBy_sound (hd : σ dom = domLeaf G) {w y O col pos pt s} : Sound G σ ρ now ((Rule.memberBy w y O col pos pt s).apply book facts) :=
  sound_when fun ⟨h1, h2, h3⟩ => by
    props
    intro hy ha ⟨B, hB, same⟩
    refine ⟨σ w, ⟨fun r hr j hj => ?_, B, hB, fun i hi out r hr => ?_⟩, fun _ _ _ _ _ => rfl⟩
    · rw [zero_add, holds_ans h1 h3 ha j hj r (by omega)]
    · rw [zero_add, ← holds_dom hd h1 hy i hi r (by omega), same i hi out [r] (.cons (by omega) .nil)]
theorem value_eq (hf : ∀ f ∈ facts, f.Says G σ ρ) {O : Word} {W r w} (h : O.code.exact) (h1 : .outside O.f O.z O.rows O.code ∈ facts) (h2 : .isValue W O ∈ facts)
    (hr : r < O.rows) (hw : rowF G.pt w (σ O.f) (σ O.ans) (σ O.z) r O.code) : O.code.alike w fun c => σ W [c, r] := by
  rw [show σ W = _ from hf _ h2]
  exact hf _ h1 r hr _ _ _ hw (value_row h hr hw)
theorem unmix_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {w f' ans' g W B lo₀ O lo col pos pt s j k} :
    Sound G σ ρ now ((Rule.unmix w f' ans' g W B lo₀ O lo col pos pt s j k).apply book facts) :=
  sound_when fun ⟨⟨v1, v2, v3, v4, v5⟩, h1, h2, h3, h4, h5, h6, h7⟩ => by
    props
    intro m1 m2 m3 ⟨u, hu, hw⟩
    have nd {x : Var} (h : [x, s, j].Sublist [col, pos, pt, s, j]) : [j, x, s].Nodup :=
      (List.perm_append_comm (l₁ := [x, s]) (l₂ := [j])).nodup_iff.1 (v4.sublist h)
    have m1 := holds_mixed (nd (by simp)) m1
    have m2 := holds_mixed (nd (by simp)) m2
    have m3 := holds_mixed (nd (by simp)) m3
    rw [h1] at m1 m2 m3
    obtain ⟨w₀, w₁, a, b, c⟩ := hf _ h5 u (hu.congr (fun _ _ _ _ => rfl)
      (fun i hi s hs => by simp [mixF, m1 i (by omega) s hs]) fun i hi s hs => by simp [mixF, m2 i (by omega) s hs])
    refine ⟨⟨w₀, h2 ▸ h3 ▸ a, h3 ▸ fun y hy x hx le => ?_⟩, fun x hx => ⟨_, b x hx⟩⟩
    have e : σ w [x, y] = u [x, y] := hw y hy x hx le
    have v (z) (hz : z ∈ range (j.top + 1)) : w₁ [x, z] = σ W [x, lo + z] := value_eq hf v5 h6 h7 (by have := mem_range.1 hz; omega) (b z (mem_range.1 hz)) x hx le
    show σ g [x, y] = w₀ [x, y]
    rw [m3 x (by omega) y hy, zero_add, e, c x hx y hy, sum_congr rfl fun z hz => by rw [← v z hz]]
    simp [mixF]
theorem holds_lapped {a done pick pick' i s j} (h : i ≠ s) (hj : j ≠ i.name) (pos : ∀ d ∈ done, 0 < d.lap.cnt) (e : ∀ d ∈ done, pick' (d.on σ ρ) = σ (pick d))
    (H : (lapped a done pick i s j).Holds σ ρ now) : ∀ x < i.top + 1, σ a [x, 0] = addedF (done.map (·.on σ ρ)) pick' x := fun x hx => by
  refine all_env2 (P := fun x y => σ a [x, y] = addedF (done.map (·.on σ ρ)) pick' x) h (fun u hu => (holds_leaf H hu).trans ?_) x hx 0 (by omega)
  rw [sumT, addedF, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun d hd => ?_)
  have : i ≠ ⟨d.lap.cnt - 1, j⟩ := fun g => hj (by rw [g])
  simp [val_bound, this, e d hd, Nat.sub_add_cancel (pos d hd)]; rfl
theorem unlap_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) (hd : σ dom = domLeaf G) {w y g r B done todo col pos pt s j} :
    Sound G σ ρ now ((Rule.unlap w y g r B done todo col pos pt s j).apply book facts) :=
  sound_when fun ⟨v, h1, h2, ⟨h3, past, early⟩, h4⟩ => by
    simp only [Props.Holds, List.forall_mem_map, List.forall_mem_append]
    props
    intro m1 m2 m3 hy ha more ⟨A, hA, near⟩
    have ⟨v1, v2, v3, v4, v5⟩ := v
    have two : [pt, s].Nodup := v4.sublist (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at v4 h2
    have pos d a := (h4 d a).2.2.1
    have le : B.code.skip ≤ B.code.len := by have := past.1; omega
    obtain ⟨a, b⟩ := (hf _ h3).1 (σ w [·, 0]) ⟨fun
      | (i, false) => by
        refine .trans ?_ (Single.sided_past B.code.skip B.code.len ..).symm
        dsimp only
        rw [← holds_lapped (pick' := (·.said false)) v4.2.2.1.1 h2.2.2.1 pos (fun _ _ => rfl) m2 i i.2, holds_answered (List.nodup_cons.2 ⟨past.2, two⟩) past.1 ha i i.2 0 (by omega), v1]
      | (i, true) => by
        refine .trans ?_ (Single.sided_ahead le ..).symm
        dsimp only
        by_cases none : B.code.skip = 0
        · simp only [none, sum_range_zero, addedF, List.map_map]
          exact List.sum_eq_zero (List.forall_mem_map.2 fun d x => by simp [Lapped.said, Lain.on, (h4 d x).2.1, none])
        rw [if_neg none] at more
        rw [← holds_lapped (pick' := (·.said true)) v4.2.2.1.1 h2.2.2.1 pos (fun d x => if_neg ((h4 d x).2.1 ▸ none)) (more _ (.head _)) i i.2,
          holds_evaluated (List.nodup_cons.2 ⟨early, two⟩) (more _ (.tail _ (.head _))) i i.2 0 (by omega), Nat.sub_add_cancel (Nat.pos_of_ne_zero none)]; rfl,
      A, by rwa [List.map_map], fun i hi out => by
      rw [← holds_lapped v4.2.1.2.1 h2.2.1 pos (fun _ _ => rfl) m1 i (v2 ▸ hi), ← near i hi out [0] (.cons le_rfl .nil), holds_dom hd v hy i hi 0 (by omega)]; rfl⟩
    rw [List.forall_mem_map] at a b
    refine ⟨holds_equal.2 fun e he _ _ => ?_, fun d x => (h4 d x).1 ▸ (h4 d x).2.1 ▸ a d x⟩
    have := he s
    have inside := past_lt he v1 past
    have := (b (fun d x t ht u hu => ?_) _ inside (Nat.le_add_right ..)).trans (holds_lapped v4.1.2.2.1 h2.1 pos (pick' := (·.value)) (fun _ _ => rfl) m3 _ (v1 ▸ inside)).symm
    · simpa [show e s = 0 by omega] using this
    obtain ⟨a1, a2, -, a3, a4, a5⟩ := h4 d x
    exact a2 ▸ value_eq hf (a2 ▸ v5) a4 a5 ((Nat.add_lt_add_left ht _).trans_le a3) (a1 ▸ a2 ▸ hu)
theorem zeroMember_sound {g B lo col pos pt s} : Sound G σ ρ now ((Rule.zeroMember g B lo col pos pt s).apply book facts) :=
  sound_when fun ⟨⟨v1, v2, _, v4, v5⟩, h1, h2⟩ => by
    props
    rw [holds_zero, holds_zero]
    intro h ⟨u, ⟨_, A, hA, hg⟩, hu⟩ e he
    have h : ∀ i < pos.top + 1, ∀ r < s.top + 1, σ B.f [i, lo + r] = 0 := all_env2 (by simp_all) fun e he => by simpa using h e he
    have := exact_unique G.distinct v5 (w := fun c => u [c, e s]) (w' := 0) A hA (fun i hi out => by
      rw [← hg i hi out _ (by have := he s; omega), h i (by omega) _ (he.lt s)]; simp [evalF]) _ (past_lt he v1 h2)
    simpa using (hu _ (by have := he s; omega) _ (past_lt he v1 h2) (Nat.le_add_right ..)).trans this
theorem valueMember_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {g W O lo col pos pt s} :
    Sound G σ ρ now ((Rule.valueMember g W O lo col pos pt s).apply book facts) :=
  sound_when fun ⟨⟨v1, _, _, _, v5⟩, h1, h2, h3, h4, h5⟩ => by
    props
    refine fun ⟨u, h, hu⟩ => ⟨holds_equal.2 fun e he r _ => ?_, fun j hj => ⟨_, h.row hj⟩⟩
    have := he s
    simpa using (hu _ (by omega) _ (past_lt he v1 h5) (Nat.le_add_right ..)).trans (value_eq hf v5 h3 h4 (by omega) (h.row (s := e s) (by omega)) _ (past_lt he v1 h5) (Nat.le_add_right ..))
theorem valueExact_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) (hd : σ dom = domLeaf G) {h W O col pos pt r} :
    Sound G σ ρ now ((Rule.valueExact h W O col pos pt r).apply book facts) :=
  sound_when fun ⟨v, h1, h2, h3⟩ => by
    props
    intro a b
    have a := holds_dom hd v a
    have row (x) (hx : x < r.top + 1) : rowF G.pt (fun c => σ h [c, x]) (σ O.f) (σ O.ans) (σ O.z) x O.code :=
      row_iff.2 ⟨fun j hj => holds_ans v h3 b j hj x hx, ∅, by simp, fun i hi _ => a i hi x hx⟩
    refine ⟨holds_same.2 fun e he => ?_, fun j hj => ⟨_, by rw [zero_add]; exact row j (h1 ▸ hj)⟩⟩
    obtain ⟨-, B, hB, hW⟩ := row_iff.1 (value_row v.2.2.2.2 (h1 ▸ he.lt r) (row _ (he.lt r)))
    rw [show σ W = _ from hf _ h2]
    exact exact_unique G.distinct v.2.2.2.2 B hB (fun i hi out => (hW i hi out).symm.trans (a i hi _ (he.lt r))) _ (v.1 ▸ he.lt col)
theorem goodJoin_sound {O lo c₁ c₂} : Sound G σ ρ now ((Rule.goodJoin O lo c₁ c₂).apply book facts) :=
  sound_some <| by
    props
    intro a b j hj
    by_cases h : j < c₁
    · exact a j h
    · simpa only [show lo + c₁ + (j - c₁) = lo + j by omega] using b (j - c₁) (by omega)
theorem formatBy_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {O} : Sound G σ ρ now ((Rule.formatBy O).apply book facts) :=
  sound_when fun h => by
    props
    exact hf _ h
end KL.RulesKit
