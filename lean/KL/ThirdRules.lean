-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdRules.lean: the rules of Third are sound. -/
import KL.ThirdLogs
import KL.ThirdHot
import KL.ThirdSwitch
import KL.FoldOpen
set_option linter.unusedSectionVars false
namespace KL
open Finset Function Chain RulesKit
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {facts : List Fact}
theorem third_debts (log : Bool) (cs : List Claim) (os : List Over) (given : Bounds) : Props.third log ⟨cs, os.map .over ++ given.debts⟩ = ⟨cs, os.map (.third log) ++ given.debts⟩ := by
  simp [Props.third, Bounds.debts, comp_def]
theorem third_shared (log : Bool) (r : Cross) : Sound G σ ρ now ((Third.shared r).apply facts log) := by
  obtain ⟨F, _, τ, int, iff⟩ := third_ring σ log
  have read (cs) (os : List Over) (given : Bounds) : (Props.third log ⟨cs, os.map .over ++ given.debts⟩).Holds G σ ρ now ↔
      (∀ c ∈ cs, c.Holds σ ρ now) ∧ (∀ o ∈ os, o.given.Hold σ → o.c.On τ o.now) ∧ given.Hold σ := by
    simp only [third_debts, Props.Holds, List.forall_mem_append, hold_debts, List.forall_mem_map]
    simp only [Debt.Holds, Over.Third, iff]
  have give (os : List Over) (h : ∀ o ∈ os, o.given.Hold σ → o.c.On τ o.now) : (Props.third log ⟨[], os.map .over⟩).Holds G σ ρ now := by
    simpa [Bounds.debts] using (read [] os []).2 ⟨nofun, h, nofun⟩
  have take (os : List Over) (h : (Props.third log ⟨[], os.map .over⟩).Holds G σ ρ now) := ((read [] os []).1 (by simpa [Bounds.debts] using h)).2.1
  intro needs gives h1 hn
  obtain ⟨kind, h2⟩ := Option.ite_none_right_eq_some.1 h1
  obtain ⟨⟨n, g⟩, h, ⟨⟩⟩ := Option.map_eq_some_iff.1 h2
  clear h1 h2
  cases r <;> try cases kind
  case steps back o beside xs =>
    obtain ⟨c, hc, h'⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨h1, h2⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h'
    let o' := if c.terms = [] then [] else [{ o with c }]
    obtain ⟨a, b⟩ := List.forall_mem_append.1 (take ((if back then [o] else o') ++ beside) (by simpa [o', apply_ite (List.map Debt.over)] using hn))
    have key (g : o.given.Hold σ) := steps_hold (τ := τ) (ρ := coinsAt _) (List.forall_mem_map.2 fun u hu =>
      (b u hu (fun q hq => g q ((h1 u hu).2 hq))).later fun _ _ e => e.trans_le (h1 u hu).1) hc
    suffices _ by simpa [o', apply_ite (List.map Debt.over)] using give (if back then o' else [o]) this
    cases back
    · refine List.forall_mem_singleton.2 fun g => (key g).1 ?_
      by_cases e : c.terms = []
      · obtain ⟨ks, ts⟩ := c; cases e; exact holds_nil ks
      · exact a { o with c } (by simp [o', e]) g
    · intro d hd
      obtain rfl : d = { o with c } := by simp [o'] at hd; exact hd.2
      exact fun g => (key g).2 (h2 rfl) (a o (by simp) g)
  case merge back o b k =>
    obtain ⟨c, hc, h'⟩ := Option.map_eq_some_iff.1 h
    have := merge_sound (σ := τ) (ρ := coinsAt τ) hc
    cases back <;> cases h'
    · have a := take [_] hn _ (.head _)
      exact give [_, _] (List.forall_mem_cons.2 ⟨fun g => (this.1 (a g)).1, List.forall_mem_singleton.2 fun g => (this.1 (a g)).2⟩)
    · have a := take [_, _] hn
      exact give [_] (List.forall_mem_singleton.2 fun g => this.2 ⟨a _ (.head _) g, a _ (.tail _ (.head _)) g⟩)
  case assume o given n =>
    obtain ⟨h', ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨-, a, b⟩ := (read [] [_] _).1 hn
    refine give [_] (List.forall_mem_singleton.2 fun g => (a _ (.head _) (fun u hu => ?_)).later h')
    by_cases e : u ∈ o.given
    exacts [g u e, b u (List.mem_filter.2 ⟨hu, decide_eq_true e⟩)]
  case coinIs k v =>
    cases h
    exact give [_] (List.forall_mem_singleton.2 fun _ => holds_equal.2 fun e _ r hr => by simp [hr k (Nat.lt_succ_self _), coinsAt, leaf])
  case lift ts given more =>
    obtain ⟨h', ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨a, -, b⟩ := (read _ [] _).1 hn
    refine give [_] (List.forall_mem_singleton.2 fun g e he r _ => ?_)
    rw [cube_nil, sumT_reid, show τ ∘ (8 * ·) = _ from funext₂ int]
    exact lift_core h' (List.forall_mem_append.2 ⟨g, b⟩) (a _ (.head _)) r he
theorem pair_bits (a b : ℕ) : Gf.ofWords a b = ∑ h ∈ range 2, ∑ i ∈ range 64, Gf.T ^ (64 * h + i) * (if (if h = 0 then a else b).testBit i then 1 else 0) - Gf.T ^ 127 * if b.testBit 63 then 1 else 0 := by
  rw [Gf.ofWords, Gf.ofNat_bits, show 127 = 64 + 63 from rfl, sum_range_add, sum_range_succ _ 1, sum_range_one, sum_range_succ (fun i => Gf.T ^ (64 * 1 + i) * _) 63, add_sub_assoc, if_neg one_ne_zero, add_sub_cancel_right]
  congr 1 <;> refine sum_congr rfl fun i hi => ?_ <;> have := mem_range.1 hi <;> rw [add_comm (a % _), Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  · rw [if_pos this, Nat.testBit_mod_two_pow]; simp [this]
  · rw [if_neg (show ¬ 64 + i < 64 by omega), Nat.add_sub_cancel_left, Nat.testBit_mod_two_pow]; simp [this]
theorem gives_third {log c n} (h : c.Third σ log n) : Props.Holds G σ ρ now ⟨[], [.third log ⟨[], n, c⟩]⟩ := ⟨nofun, List.forall_mem_singleton.2 fun _ => h⟩
theorem netted_props {all : List Netted} {f : Netted → Claim} (h : ∀ x ∈ all, (f x).pending = [] ∧ names (f x).terms = []) :
    (all.foldr (fun x : Netted => (x.props (f x)).add) ({} : Props)).Holds G σ ρ now ↔ ∀ x ∈ all, (f x).Ring σ x.1 := by
  induction all with
  | nil => simp [Props.Holds]
  | cons x all ih =>
    rw [List.forall_mem_cons, ← ih fun y m => h y (.tail _ m), List.foldr_cons]
    simp only [Props.Holds, Props.add, List.forall_mem_append, and_and_and_comm (a := ∀ c ∈ (x.props (f x)).claims, _)]
    refine and_congr_left' ?_
    have := (h x (.head _)).2
    unfold Netted.props Claim.Ring; cases x.1
    · simpa using ⟨Claim.holds_coins (by simp [this]), Claim.holds_coins (by simp [this])⟩
    · simp [Debt.Holds, Over.Third, Bounds.Hold]
theorem Third.sound (hf : ∀ f ∈ facts, f.Says G σ ρ) (log : Bool) (r : Third) : Sound G σ ρ now (r.apply facts log) := by
  have := Big.low (p := p)
  cases r
  case shared r => exact third_shared log r
  case inK => exact inK_sound hf
  case unfolded => exact unfolded_sound hf
  case unlog => exact unlog_sound
  case relog => exact relog_sound
  case level => exact logLevel_sound
  case pick => exact logPick_sound
  case switch => exact switched_sound
  case hotOnce => exact hotOnce_sound hf
  case hotIs => exact hotIs_sound hf
  case hotSum => exact hotSum_sound hf
  case hotAlike => exact hotAlike_sound hf
  case isHot => exact isHot_sound hf
  case withinHot => exact withinHot_sound hf
  case withinCases => exact withinCases_sound
  case caseAt => exact caseAt_sound
  case caseIn => exact caseIn_sound
  case apart => exact gApart_sound
  case powersAlike => exact powersAlike_sound
  case topBit => exact topBit_sound hf
  case alikeWords => exact alikeWords_sound
  case settled o => exact sound_when fun h hn => ⟨nofun, List.forall_mem_singleton.2 fun g => hf _ h (hn.2 _ (.head _) g)⟩
  case two => exact sound_some fun _ => gives_third fun e _ r _ => by simpa using CharTwo.two_eq_zero
  case invert id u ks n =>
    rw [Third.apply]
    generalize hN : 2 ^ 127 - 2 = N
    refine sound_when fun h hn => gives_third fun e he r hr => ?_
    have a := holds_equal.1 (inG_holds.1 (hn.2 _ (.head _))) e he r hr
    have b := holds_equal.1 (inG_holds.1 (hn.2 _ (.tail _ (.head _)))) e he r hr
    have ne : prodF (viewG σ) r (ones (ks.map (·.1))) e ≠ 0 := by
      rw [prodF_ones, List.map_map]
      refine List.prod_ne_zero fun g => ?_
      obtain ⟨k, hk, g⟩ := List.mem_map.1 g
      obtain ⟨h1, h2, h3, h4⟩ := h k hk
      refine (hf _ h4 0 h3).1 ?_
      rw [← viewG_pair, ← h2, Nat.div_add_mod, ← g, comp_apply, hr _ h1]; rfl
    simp [leaf, -List.map_map] at a b ⊢
    rw [b, a, ← pow_succ, show N + 1 = ell by unfold ell; omega, Gf.pow_ell ne, add_neg_cancel]
  case sumIs id params body n =>
    refine sound_when fun ⟨h1, h2⟩ _ => gives_third (holds_equal.2 fun e he r hr => ?_)
    rw [val_leaf, viewG_pair, show σ id = _ from hf _ h1, Ghost.val, Ghost.shape, pair_store (In.env he _), bodyVal_congr h2 (fun _ _ => rfl) hr, bodyVal_env h2.2 he]; rfl
  case expIs id params body n =>
    refine sound_when fun ⟨h1, h2⟩ _ => ⟨nofun, List.forall_mem_cons.2 ⟨inL_holds.2 (holds_equal.2 fun e he r hr => ?_), List.forall_mem_singleton.2 (alive_all.2 fun e he => ?_)⟩⟩
    · rw [val_leaf, viewL_log, show σ id = _ from hf _ h1, Ghost.val, Ghost.shape, pair_store (In.env he _), Gf.log_exp, bodyVal_congr h2 (fun _ _ => rfl) hr, bodyVal_env h2.2 he]; rfl
    · rw [map_val_var, show σ id = _ from hf _ h1, Ghost.val, Ghost.shape, pair_store (In.env he _)]; exact Gf.exp_ne _
  case pairBits a as h i =>
    refine sound_when fun ⟨h1, h2, ne, free⟩ _ => gives_third (holds_equal.2 fun e he r _ => ?_)
    have same (u v) : as.map (Aff.val (update (update e h u) i v)) = as.map (Aff.val e) := List.map_congr_left fun x m => by rw [x.val_update (free x m).2, x.val_update (free x m).1]
    rw [Head.val_leaf, viewG_pair, pairOf, pair_bits]
    simp [Term.val, sumOver, h1, h2, viewG_bit, viewG_T, same, ne, sum_range_succ (n := 1), sub_eq_add_neg, -mul_ite]
  case wordBit b a shape as i =>
    refine sound_when fun ⟨h1, h2, h3⟩ _ => gives_third (holds_equal.2 fun e he r _ => ?_)
    simp only [Head.val_leaf, List.map_cons, viewG_bit, viewG_int, sumT_cons, sumT_nil, val_one, Int.cast_one, one_mul, add_zero]
    rw [show σ b = _ from hf _ h1, Ghost.val, binaryF, clip_inside (.cons ((i.val_le he).trans h3) (inShape_val h2 he))]
    simp only [List.tail_cons, List.headD_cons]; split_ifs <;> simp [least_one]
  case alike a b as bs i =>
    refine sound_some fun h => ?_
    have key e (he : Ok e) : σ a (as.map (Aff.val e)) = σ b (bs.map (Aff.val e)) := by simpa using holds_equal.1 (h.1 _ (.head _)) e he ρ (.refl _ _)
    obtain ⟨F, _, τ, int, iff⟩ := third_ring σ log
    refine ⟨nofun, List.forall_mem_cons.2 ⟨fun _ => (iff _ _).2 (holds_equal.2 fun e he r _ => by simp [int, key e he]), ?_⟩⟩
    cases log
    exacts [List.forall_mem_singleton.2 (inG_holds.2 (holds_equal.2 fun e he r _ => by simp [viewG_bit, key e he])), List.forall_mem_singleton.2 (sure_holds.2 (holds_equal.2 fun e he r _ => by simp [view_word, key e he]))]
  case alikePairs a b as bs h =>
    refine sound_when fun ⟨top, free⟩ hn => ⟨nofun, List.forall_mem_map.2 fun v hv _ => ?_⟩
    have key e (he : Ok e) j (hj : j ≤ 1) : σ a (as.map (Aff.val e) ++ [j]) = σ b (bs.map (Aff.val e) ++ [j]) := by
      simpa [List.map_congr_left (f := Aff.val _) fun x m => Aff.val_update x (free x (List.mem_append_left _ m)) j, List.map_congr_left (f := Aff.val _) fun x m => Aff.val_update x (free x (List.mem_append_right _ m)) j]
        using holds_equal.1 (hn.1 _ (.head _)) _ (he.update (v := h) (i := j) (top ▸ hj)) ρ (.refl _ _)
    cases log <;> simp only [if_true, Bool.false_eq_true, if_false, List.mem_cons, List.not_mem_nil, or_false] at hv
    · subst hv; exact holds_equal.2 fun e he r _ => by simp [viewG_pair, pairOf, key e he]
    · rcases hv with rfl | rfl <;> exact holds_equal.2 fun e he r _ => by simp [viewL_halves, viewL_log, pairOf, key e he]
  case alikeExt a b as bs h =>
    refine sound_when fun ⟨top, free⟩ hn => gives_sure (holds_equal.2 fun e he r _ => ?_)
    have key j (hj : j ≤ extTop) : σ a (as.map (Aff.val e) ++ [j]) = σ b (bs.map (Aff.val e) ++ [j]) := by
      simpa [List.map_congr_left (f := Aff.val _) fun x m => Aff.val_update x (free x (List.mem_append_left _ m)) j, List.map_congr_left (f := Aff.val _) fun x m => Aff.val_update x (free x (List.mem_append_right _ m)) j]
        using holds_equal.1 (hn.1 _ (.head _)) _ (he.update (v := h) (i := j) (top ▸ hj)) ρ (.refl _ _)
    simpa [view_ext, Bin.ext] using sum_congr rfl fun j hj => by rw [key j (mem_range_succ_iff.1 hj)]
  case halves a as => exact sound_some fun _ => gives_third (holds_equal.2 fun e he r _ => by simp [viewL_halves, viewL_int, -mul_eq_mul_right_iff]; norm_num)
  case index a =>
    refine sound_some fun _ => ⟨nofun, List.forall_mem_cons.2 ⟨inL_holds.2 (holds_equal.2 fun e he r _ => ?_), List.forall_mem_singleton.2 (inL_holds.2 (holds_equal.2 fun e he r _ => by simp [viewL_two]))⟩⟩
    obtain ⟨c, ms⟩ := a
    simp only [Head.val_leaf, List.map_cons, List.map_nil, viewL_index, sumT_cons, Term.val_flat, prodF_nil, Aff.val, Nat.cast_add, Int.cast_natCast, mul_one, add_right_inj]
    induction ms <;> simp_all [viewL_index]
  case down o =>
    refine sound_when fun ⟨h1, h2, h3⟩ hn => ⟨nofun, List.forall_mem_singleton.2 fun g => (on_plain h1 h2).2 fun e he => ?_⟩
    have two : ((ell / 2 + 1 : ℕ) : ZMod ell) * 2 = 1 := half_two (by decide)
    have := (dyadic_terms (σ := σ) (e := e) two o.c.terms).at two (s := 0) (m := 0) (by simpa using (on_plain h1 h2).1 (hn.2 _ (.head _) g) e he)
    rw [sumT_congr (σ' := ints σ _) (ρ' := 0) (e' := e) _ (fun i m => funext fun l => ?_) (fun _ _ => rfl) fun _ _ _ _ => rfl]
    · simpa using this
    · rcases h3 i m with x | x <;> simp only [viewL, ints, x]
  case small ts bounds =>
    refine sound_when fun h ⟨_, hn⟩ => ⟨List.forall_mem_singleton.2 fun e he r _ => ?_, nofun⟩
    obtain ⟨zero, held⟩ := List.forall_mem_cons.1 hn
    obtain ⟨n, lo, hi, modp, any⟩ := small_int h (hold_debts.1 held) he
    rw [cube_nil, modp]
    cases log
    · have := on_zero.1 (zero nofun) e he 0
      rw [sumT_reid, show viewG σ ∘ (8 * ·) = _ from funext₂ viewG_int, any] at this
      simp only [Bool.false_eq_true, if_false] at lo hi
      interval_cases n <;> simp at this ⊢
    · have := on_zero.1 (zero nofun) e he 0
      rw [sumT_reid, show viewL σ ∘ (8 * ·) = _ from funext₂ viewL_int, any] at this
      simp only [if_true] at lo hi
      rw [Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n ell).1 this) (abs_lt.2 (by unfold ell; omega)), Int.cast_zero]
  case byRound C B t F c x lam =>
    refine sound_when fun ⟨h1, h2, plain, ne⟩ hn => ?_
    have := hf _ h1 (by
      have := on_zero.1 (inG_holds.1 (hn.2 _ (.head _))) _ ok_zero 0
      rw [sumT_cons, val_one] at this
      simp only [sumT_cons, sumT_nil, val_leaf, Term.val, sumOver, prodF_cons, prodF_nil, viewG_pair, List.map_cons, List.map_nil, update_self, update_of_ne ne, Int.cast_one, one_mul, mul_one, add_zero] at this
      refine Eq.trans (congrArg _ (sum_congr rfl fun j hj => sum_congr rfl fun i hi => congrArg _ ?_)) this
      have inside : In [j, i] (tops [c, x]) := .cons (mem_range_succ_iff.1 hj) (.cons (mem_range_succ_iff.1 hi) .nil)
      rw [show σ F = _ from hf _ h2, Ghost.val, Ghost.shape, pair_store inside, bodyVal, bodyVal, clip_inside inside, clip_inside inside, cube_nil, cube_nil, sumT_cons, sumT_cons,
        sumT_congr (ρ := coinsAt _) (ρ' := 0) _ (fun _ _ => rfl) (by simp [plain]) fun _ _ _ _ => rfl]
      simp [viewL_index, envAt, ne, add_assoc, add_comm 1])
    exact ⟨nofun, List.forall_mem_cons.2 ⟨inG_holds.2 (holds_zero.2 fun e he => by simpa [viewG_pair] using this.1), List.forall_mem_singleton.2 (inG_holds.2 (holds_zero.2 fun e he => by simpa [viewG_pair] using this.2 _ (he c) _ (he x)))⟩⟩
  case byNet M P rows tr b i all =>
    refine sound_when fun ⟨h1, plain⟩ hn => (netted_props fun x m => ⟨rfl, plain x m⟩).2 (hf _ h1 ((netted_props fun x m => ⟨rfl, ?_⟩).1 hn))
    simpa [Netted.sums, names, List.flatMap_map, Term.inside, Head.names, leaf] using plain x m
  case wires M R r j j' b =>
    refine sound_when fun ⟨h1, lt, top⟩ _ => ⟨List.forall_mem_singleton.2 fun e he c _ => ?_, nofun⟩
    have := hf _ h1 (e r) ((he r).trans_lt lt) (e b) (e j) (he.lt j) (e j') (top ▸ he.lt j')
    simp [top, mul_comm (j.top + 1), show j.top + 2 - 1 = j.top + 1 from rfl] at this ⊢
    rw [this]; split_ifs <;> simp
end KL
