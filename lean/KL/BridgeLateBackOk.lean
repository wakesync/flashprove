-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeLateBackOk.lean: leaves made from a world with long numbers keep the file's rules. -/
import KL.BridgeLateBack
import KL.BridgeLateOk
import KL.BridgeBackOk
import KL.SpecLateTotal
set_option linter.unusedSectionVars false
namespace KL.Bridge
open Finset Function _root_.KL.Even Spec Ends RulesKit
variable {p : ℕ} [Big p] {σ : Leaves (ZMod p)} {τ : Leaves (ZMod 0)} {Gr : Ground p} {G : Guide} {n : ℕ → ℕ}

theorem statedX_true {N V X} (h : ∀ e, Ok e → Exacts.At X (least V) e) : True' (plus N V τ) 0 (statedX N X) := by
  have (q : Ex × ℤ) (k : ∀ e, Ok e → |q.1.val (least V) e| ≤ q.2) : Eqn.Holds (plus N V τ) 0 (Within (-q.2) q.2) ⟨none, [], (lower 0 N q.1 []).getD []⟩ := fun e he => by
    have := abs_le.1 (k e he.1)
    cases c : lower 0 N q.1 []
    exacts [⟨0, by omega, by omega, rfl⟩, ⟨_, this.1, this.2, by simpa using lower_val _ e c⟩]
  simp only [statedX, par_eq, True', List.forall_mem_map, List.forall_mem_append]
  refine ⟨⟨fun a m => this (_, _) fun e he => ?_, fun q m => this (_, _) fun e he => ?_⟩, fun q m => this (_, _) fun e he => ?_⟩
  · simpa [Dy.val] using (h e he).zero a m
  · simpa [spelled, sub_eq_zero, List.range_succ, sum_range_succ, vals, Ix.val, add_assoc] using (h e he).limbs q m
  · have := (h e he).sized q m
    rw [Dy.val, abs_div, abs_of_pos (show (0 : ℚ) < 2 ^ q.1.point by positivity), div_le_iff₀ (by positivity)] at this; exact_mod_cast this
theorem climb_hold (hτ : ∀ j < far, τ j = wholes n σ j) {hyps : Array Said} (h : True' τ 0 hyps.toList) {D : Defs} (hD : D.Hold τ 0) (l) : (climb G n hyps D l).Hold τ 0 := hD.addAll fun q m => by
  simp only [par_eq, List.mem_flatten, List.mem_map] at m
  obtain ⟨_, ⟨r, -, rfl⟩, m⟩ := m
  split_ifs at m with c; swap; · cases m
  cases List.mem_singleton.1 m
  obtain ⟨_, -, c⟩ := List.any_eq_true.1 c
  simp only [Option.any_eq_true, decide_eq_true_eq] at c
  obtain ⟨x, a, b, c⟩ := c
  refine diff_holds ((Eqn.opened_iff (Defs.hold_empty.addAll fun y k => ?_)).1 ((Eqn.even_iff hD).1 fun e he => alike_nil c ((Eqn.even_iff hD).2 (taken_nil h a) e (under_at b he))))
  rw [Option.mem_toList] at k
  cases z : r.leaf <;> simp only [z, Sum.elim_inl, Sum.elim_inr, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at k
  · obtain ⟨u, k, d⟩ := k
    intro e he; unfold Eqn.asDef at d; split at d <;> cases d
    simpa [Nil, *, Head.val, add_eq_zero_iff_eq_neg] using taken_nil h k e he
  · obtain ⟨lt, ⟨⟩⟩ := k; exact limbsOf_holds hτ lt _
theorem unit_iff {D : Defs} (hD : D.Hold τ 0) {h u} (c : unit G D h = some u) : u.1.Holds τ 0 (Within u.2.1 u.2.2) ↔ h.1.Holds τ 0 (Within h.2.1 h.2.2) := by
  rw [← Eqn.opened_iff (G := G) (q := h.1) hD]
  unfold unit at c; dsimp only at c; split at c; swap; · cases c
  rename_i k vs fs y
  obtain ⟨pos, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 c
  refine forall₂_congr fun e _ => ?_
  simp only [y, sumT_cons, sumT_nil, add_zero, Term.val, Int.cast_one, one_mul]
  obtain ⟨x, z⟩ := ZMod.intCast_surjective (sumOver vs (prodF τ 0 fs) e)
  have (lo hi l) (x : ℤ) : Within (p := 0) lo hi l (Int.cast x) ↔ lo ≤ x ∧ x ≤ hi := ⟨fun ⟨_, a, b, c⟩ => (show x = _ from c) ▸ ⟨a, b⟩, fun a => ⟨x, a.1, a.2, rfl⟩⟩
  rw [← z, ← Int.cast_mul, this, this, neg_le, Int.le_ediv_iff_mul_le pos, Int.le_ediv_iff_mul_le pos, neg_mul, neg_le_neg_iff, mul_comm]
theorem rows_ok {A : Stage} (hA : A.m = p) {U S} (hS : Scene.Good (plus A.N U σ) 0 S) {sets : List Among} {find a s V top y} (c : rowsAt A S sets.toArray find a s = some y) (k : covers A.pub ((V, top), y))
    (pub : Even.Pub σ A.pub) (h : ∀ q ∈ sets, q.Holds (least U).weights) : (Debt.rowsAmong a s V top 4).Holds Gr σ := by
  simp only [rowsAt, hA, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, List.getElem?_toArray, List.forall_mem_append] at c
  obtain ⟨q, m, j, hj, ⟨⟨lt, cond⟩, h1, h2, h3, h4⟩, ⟨⟩⟩ := c
  obtain ⟨f, hf, all⟩ := (Option.any_eq_true ..).1 k
  have key (P) := Eqn.opened_iff (G := A.G) (P := P) (q := ⟨none, (s.mapIdx fun i n => (⟨n, i⟩ : Var)).map loneVar ++ [var limb], [one (.leaf a, (s.mapIdx fun i n => (⟨n, i⟩ : Var)).map loneVar ++ [var limb])]⟩) hS.defs
  generalize Eqn.opened _ _ _ _ = g at *
  have val := (key fun l x => σ a l = x).2 fun e _ => by simp [plus_low lt]
  have := (key fun l _ => ∃ v ≤ top, limbRow 4 (σ a) l.dropLast = limbRow 4 (σ V) [v]).1 fun e he => ?_
  · intro l hl
    obtain ⟨e, he, rfl, -⟩ := In.exists_env (vs := s.mapIdx fun i n => ⟨n, i⟩) (List.Nodup.of_map Var.name (by
      rw [show List.map Var.name _ = List.range s.length from List.ext_getElem (by simp) (by simp)]; exact List.nodup_range)) (by rwa [tops_box]) ok_zero
    have u : Aff.val e ∘ loneVar = e := funext fun v => by have := he v; by_cases z : v.top = 0 <;> simp [loneVar, z]; omega
    simpa [u] using this e ⟨he, nofun⟩
  obtain ⟨w, a, b, row⟩ := h q (List.mem_of_getElem? m) _ (subBy_ok h4 he.1)
  have := of_decide_eq_true (List.all_eq_true.1 all w (List.mem_range.2 a)) b
  simp only [Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map, List.mem_range] at this
  obtain ⟨v, hv, same⟩ := this
  refine ⟨v, Nat.le_of_lt_succ hv, ?_⟩
  simp only [limbRow, OfNat.ofNat_ne_zero, if_false]
  refine List.map_congr_left fun k hk => ?_
  have := val (update e limb k) ⟨he.1.update (Nat.le_of_lt_succ (List.mem_range.1 hk)), by simp [cond]⟩
  rw [h1, h2, List.map_append, List.map_congr_left fun a m => a.val_update (h3.2 a m) k] at this
  simp only [sumT_cons, tidy_val, val_one, Head.val, plus_id hj, List.map_append, List.map_congr_left fun a m => Aff.val_update (e := e) a (h3.1 a m) k, vals_eq] at this
  rw [pub _ _ hf, ← List.map_dropLast]
  simpa [List.map_inj_left.1 same k hk, ← row k (List.mem_range.1 hk), World.weights, least, -List.map_dropLast] using this

theorem alikeLeaves_to (hτ : ∀ j < far, τ j = wholes n σ j) {ρ : Leaves (ZMod p)} (hρ : ∀ j < far, ρ j = σ j) {l} (h : True' ρ 0 l) : True' τ 0 (alikeLeaves l) := fun y m e he => by
  obtain ⟨k, m⟩ := List.mem_filter.1 m
  split at m; swap; · cases m
  rename_i a as b bs
  obtain ⟨la, lb⟩ := of_decide_eq_true m
  have := h _ k e he
  rw [within_zero] at this ⊢
  simp [Nil, add_neg_eq_zero, hρ _ (la.trans (by sized)), hρ _ (lb.trans (by sized))] at this
  simp [Nil, hτ _ (la.trans (by sized)), hτ _ (lb.trans (by sized)), wholes, la, lb, this]
theorem lateBack_ok {A : Stage} (hA : A.Fine p) {long H} (hl : longBased long) {own base owns R X sets owed h} (c : lateBack A (A.whole long H) H.limbs own base owns R X sets owed h = []) (keys : ∀ j ∈ A.pub.keys, j < far)
    (cw : wts ∉ owns) (cg : guardWts ∉ owns) (V : World) (β : Leaves (ZMod p)) : ∃ ω : Leaves (ZMod p), (∀ j ∈ wts :: guardWts :: base, ω j = β j) ∧ ∀ σ : Leaves (ZMod p), (∀ j ∉ owns, σ j = ω j) → let W := least (filling A own V σ)
      Even.Pub σ A.pub → R.Hold W → (∀ e, Ok e → X.At (least (longs (A.whole long H) (fun k l => Int.cast (V k l)) W)) e) → (∀ q ∈ sets, q.Holds W.weights) →
      (∀ e, Ok e → sumT (fun _ => σ wts) e A.word 0 = A.d) → (∀ e, Ok e → ∀ args ∈ blanks owed, σ wts (args.map (Aff.val e)) = 0) → Gr.Format (σ wts) → owed.Holds Gr σ 0 0 := by
  simp only [lateBack, List.append_eq_nil_iff, need_nil, par_eq, List.flatten_eq_nil_iff, List.forall_mem_map, decide_eq_true_eq, List.all_eq_true, List.mem_eraseDups] at c
  obtain ⟨⟨⟨⟨c1, order⟩, c2⟩, r1, r2⟩, c3⟩ := c
  obtain ⟨ω₀, fix, back⟩ := back_good (Gr := Gr) hA c1 keys cw cg V β
  let T (W) (ω : Leaves (ZMod p)) := plus A.N (longs (A.whole long H) (fun k l => Int.cast (V k l)) W) (wholes H.limbs ω)
  let val (f : Forge) (ω : Leaves (ZMod p)) : List ℕ → ZMod p := match f with
    | .copy _ b _ => if b < lim then ω b else 0
    | f => fun l => digitOf ((f.make H.limbs).val (T 0 ω) l.dropLast).valMinAbs 64 (H.limbs f.id) true (l.getLastD 0)
  have alike (f : Forge) {ω ω' : Leaves (ZMod p)} (k : ∀ j ∈ ids (f.reads H.limbs).body, ω' j = ω j) : val f ω' = val f ω := by
    replace k j (m : j ∈ ids (f.make H.limbs).body) (lt : j < far) := k (if j < lim then j else j - lim) (by simp only [Forge.reads, ids, List.flatMap_map]; exact List.mem_flatMap.2 ⟨j, List.mem_filter.2 ⟨m, by simpa⟩, by simp [one, Head.ids]⟩)
    have := Make.val_congr (x := f.make H.limbs) (τ := T 0 ω') (σ := T 0 ω) fun j m => by
      unfold T plus; split_ifs with lt; swap; · rfl
      have := k j m lt; unfold wholes; split_ifs at this ⊢ <;> rw [this]
    cases f <;> simp only [val, this]
    rename_i b _; split_ifs with lt; swap; · rfl
    simpa using k (lim + b) (by simp [Forge.make, ids, one, leaf, Head.ids]) (by sized)
  obtain ⟨ω, keep, made⟩ := exists_made _ val (fun f _ _ => alike f) _ _ ω₀ order
  simp only [Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_append] at keep
  refine ⟨ω, fun j m => (keep j (.inl (.inr (List.mem_append_left _ m)))).trans (fix j m), fun σ same pub hold exact among word blank format => ?_⟩
  obtain ⟨plain, good⟩ := back σ (fun j a b => (same j a).trans (keep j (.inl (.inr b)))) pub hold word blank format
  have out : ∀ (l : List Make) seen, ordered l seen → ∀ x ∈ l, ¬ seen.contains x.id := fun l => by
    induction l with
    | nil => nofun
    | cons x l ih =>
      intro seen o; simp only [ordered, Bool.and_eq_true, Bool.not_eq_true', Std.HashSet.contains_insertMany_list, Bool.or_eq_false_iff] at o
      exact List.forall_mem_cons.2 ⟨by simp [o.1.1], fun y m k => ih _ o.2 y m (by simp [k])⟩
  generalize hW : least (filling A own V σ) = W at exact
  have low : ∀ j < far, T W σ j = wholes H.limbs σ j := fun _ => plus_low
  have stated : True' (T W σ) 0 _ := statedX_true exact
  have alk : True' (T W σ) 0 (alikeLeaves (h.makes.flatMap Make.said)) := alikeLeaves_to low (fun _ lt => plus_low lt) (List.forall_mem_append.1 (good ({} : Route)).hyps).1
  have hyps : True' (T W σ) 0 (statedX A.N X ++ h.forges.flatMap (fun f => (f.make H.limbs).said) ++ alikeLeaves (h.makes.flatMap Make.said)) := List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨stated, List.forall_mem_flatMap.2 fun f m => by
    obtain ⟨a, b⟩ := List.append_eq_nil_iff.1 (c2 f m)
    obtain ⟨lt, free, mine, names⟩ := of_decide_eq_true (need_nil.1 a)
    have is : σ f.id = val f σ := by
      rw [same _ fun k => out _ _ order _ (List.mem_map_of_mem m) (by simp [Forge.reads, k]), alike f fun j k => same j (mine j k)]; exact made f m
    suffices ∀ e, Ok e → (f.make H.limbs).head.1.val (T W σ) 0 ((f.make H.limbs).head.2.map (Aff.val e)) = sumT (T W σ) e (f.make H.limbs).body 0 by
      simp only [Make.said, List.forall_mem_cons, within_zero]; exact ⟨fun e he => by simp [Nil, this e he.1], fun e he => by simp [Nil, this e he.1], nofun⟩
    have digits (k : (f.make H.limbs).id = lim + f.id) (is : σ f.id = fun l => ↑(digitOf ((f.make H.limbs).val (T 0 σ) l.dropLast).valMinAbs 64 (H.limbs f.id) true (l.getLastD 0))) (e) (he : Ok e)
        (fit : Within (-digitBase 64 (H.limbs f.id) true) (2 ^ (64 * H.limbs f.id) - digitBase 64 (H.limbs f.id) true - 1) [] (sumT (T W σ) e (f.make H.limbs).body 0)) :
        (f.make H.limbs).head.1.val (T W σ) 0 ((f.make H.limbs).head.2.map (Aff.val e)) = sumT (T W σ) e (f.make H.limbs).body 0 := by
      obtain ⟨x, lo, hi, z⟩ := fit
      rw [Make.val_congr (σ := T W σ) fun j m => by
        unfold T plus; split_ifs with lt; rfl
        cases y : A.N.all[j - far]?; rfl
        simp only [Option.elim, longs, if_pos ((names j m).resolve_left lt _ y)]] at is
      have small x j : ((digitOf x 64 (H.limbs f.id) true j : ℤ) : ZMod p).valMinAbs = digitOf x 64 (H.limbs f.id) true j := Bridge.least_cast (by
        have := digit_within x 64 (H.limbs f.id) true j; have : digitOff 64 true = 2 ^ 63 := rfl; have := Big.low (p := p); cases abs_cases (digitOf x 64 (H.limbs f.id) true j) <;> omega)
      simp only [Make.head, Head.val, k, low _ (show lim + f.id < far by sized), wholes, if_neg (show ¬ lim + f.id < lim by omega), Nat.add_sub_cancel_left, KL.limbed, is, List.dropLast_concat, List.getLastD_concat,
        Make.val_at free he, z, least_int, small, digits_sum lo (Int.lt_of_le_sub_one hi)]
    intro e he
    cases f with
    | long d =>
      simp only [need_nil, decide_eq_true_eq, Option.any_eq_true] at b
      obtain ⟨⟨q, cl, le⟩, span⟩ := b
      obtain ⟨x, lo, hi, z⟩ := spanned_int (σ := σ) (ρ := 0) (List.forall_mem_nil _) (List.forall_mem_nil _) span he
      refine digits rfl is e he ⟨x, lo, Int.le_sub_one_of_lt hi, ZMod.valMinAbs_inj.1 (Int.cast_injective (α := ℚ) ((toQ_eq _).symm.trans (.trans ?_ (toQ_eq _))))⟩
      obtain ⟨k, g⟩ := Nat.exists_eq_add_of_le le
      rw [g, pow_add, ← mul_assoc, clear_val low cl] at z
      simp only [Forge.make, cl, Option.elim]; rw [sumT_inside _ _ (by simp [Term.vars]), map_intCast, ← z]; simp [g, mul_comm, map_ofNat, -ZMod.castHom_apply]
    | named x => exact digits rfl is e he (Scene.ranged_ok (scene_good (laid := []) (named := []) stated Defs.hold_empty nofun nofun _) b e ⟨he, nofun⟩)
    | copy a' b' vs =>
      obtain ⟨lt', eq⟩ := of_decide_eq_true (need_nil.1 b)
      simp only [Forge.id, val, if_pos lt'] at is lt eq
      simp [Forge.make, Make.head, leaf, low _ (show lim + a' < far by sized), low _ (show lim + b' < far by sized), wholes, is, eq, comp_def]⟩, alk⟩
  subst hW
  have S₀ := wholeScene_good (A := A.whole long H) (v := { h.long with cells := [] }) (good { h.view.route with levels := h.view.route.levels.take 1, pool := [] }) rfl (absurd rfl) (whole_ok hA hl filling_reads pub _).1 hyps
  generalize Stage.wholeScene _ _ _ _ = S at *
  have S₁ := scene_good (G := A.G) (laid := []) (named := []) S₀.hyps (forall_foldl h.rungs S₀.defs fun _ l _ k => climb_hold (G := A.G) low S₀.hyps k l) nofun nofun { pool := h.pool, say := h.long.route.say }
  generalize scene _ _ _ _ _ _ _ = S' at c3 S₁
  refine ⟨plain.1, fun d m => ?_⟩
  replace c3 := c3 d m
  split at c3
  · rename_i ts
    cases cl : clear H.limbs ts <;> rw [cl] at c3; · cases c3
    obtain ⟨nm, c3⟩ := List.append_eq_nil_iff.1 c3
    refine (holds_exactly (of_decide_eq_true (need_nil.1 nm))).2 fun e he => ?_
    have := clear_val (e := e) low cl
    split_ifs at c3 with k
    · have z := S₁.hyps _ (Array.mem_toList_iff.2 (Array.mem_of_getElem? k)) e ⟨he, nofun⟩
      rw [within_zero] at z; simpa using this.trans (congrArg toQ z)
    · simpa using this.trans (congrArg toQ (Scene.zero_ok S₁ c3 e ⟨he, nofun⟩))
  · rename_i x
    cases cl : (clear H.limbs x.terms).bind _ <;> rw [cl] at c3; · cases c3
    obtain ⟨q, cl, u⟩ := Option.bind_eq_some_iff.1 cl
    intro e he
    obtain ⟨y, lo, hi, z⟩ := (unit_iff S₁.defs u).1 (Scene.ranged_ok (by exact ⟨fun y k => by
      simp only [List.filterMap_map, List.mem_filterMap, comp, id] at k
      obtain ⟨z, a, b⟩ := k; exact (unit_iff S₁.defs b).2 (stated z (List.mem_of_mem_filter a)), S₁.first, S₁.defs, S₁.pool⟩) c3) e ⟨he, nofun⟩
    have := (clear_val (e := e) low cl).trans ((congrArg toQ z).trans (map_intCast ..))
    have pos : (0 : ℚ) < 2 ^ q.1 := by positivity
    refine ⟨le_of_mul_le_mul_right (by rw [this]; exact_mod_cast lo) pos, ?_⟩
    cases k : x.shut <;> simp only [k] at hi
    · exact .inl (lt_of_mul_lt_mul_right (by rw [this]; exact_mod_cast Int.lt_of_le_sub_one hi) pos.le)
    · exact (le_of_mul_le_mul_right (by rw [this]; exact_mod_cast hi.trans (by simp)) pos).lt_or_eq.imp_right (⟨rfl, ·⟩)
  · obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 (r1 _ (List.mem_filterMap.2 ⟨_, m, rfl⟩))
    obtain ⟨y, b, rfl⟩ := Option.map_eq_some_iff.1 a
    exact rows_ok hA.m (good _) b (r2 _ (List.mem_filterMap.2 ⟨_, List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, m, rfl⟩), a⟩)) pub among
  · exact plain.2 _ (List.mem_filter.2 ⟨m, need_nil.1 c3⟩)

/-- What a branch with long numbers owes for completeness in all modes. -/
structure FulfilsLate (b : Late) (H : Branch.Honest) (more : Both) (M : Modes p) (E : M.Mode → Data) (places : M.Mode → Texts → Prop) (said : M.Mode → Tensors → Tensors → Texts → ℕ → ℕ) (Z : Terms) (slots verdicts : ℕ) : Prop where
  once : ∀ w, H.Valid w → Fills (·.kind = .cell) fun W => Spec.Based b.onceData W → W.weights = w → b.once.Hold W
  batch : ∀ m w g texts, H.Valid w → H.Shaped g → texts.length ≤ slots → places m texts → Spec.Fill (fun n => n.kind = .cell ∨ n.kind = .long ∧ n ∉ b.longData.map (·.1)) fun L => ∀ W, Beside b.longData W L →
    Spec.Based (b.data ++ E m) W → W.weights = w → W.guard = g → ∀ own,
    ((∃ i, ∃ text ∈ texts[i]?, b.claim w text.1 text.2 ∧ own = M.own m (request text.1 text.2) i) ∨ ∃ i < slots, own = unveilOwn i (said m w g texts i)) → Owns Z W own → b.Kept H more W L
  verdict : ∀ m w g texts i, said m w g texts i < verdicts
/-- **The way back**, for branches with long numbers. -/
theorem totalLate {X : Files} {h : X.modulus = p} {o g : Leaves (ZMod p)} {M : Modes p} {E places Z} {bs : List (Late × Branch.Honest × Both)} {h₁ h₂ h₃ K b₁ b₂ P bare}
    (c : faults G (X.lawful ordinary) Z ((bs.map (·.1)).map plainly) h₁ h₂ h₃ = []) (c₁ : lateFaults G X Z (bs.map (·.1)) h₁ h₂ K = [])
    {k₁ k₂ K'} (c' : lateTotalFaults G X P Z (bs.map fun q => (q.1, q.2.1.promised, q.2.2)) k₁ k₂ K' b₁ b₂ bare = [])
    (ho : Even.Pub o X.onceData) (hb : ∀ L, Even.Pub (M.data L) X.batchData ∧ Gives (M.data L) X.free (E L)) (hg : Even.Pub g X.guardData)
    (held : ∀ L r i, ∃ j ≤ i, ∀ key ∈ ["number", "reveal", "verdict"], M.own L r i key = r.own Z j key) (none : ∀ L, places L [])
    (forced : ∀ q ∈ bs, (∀ L, ∀ t ∈ q.1.tabs, t.One (q.1.data ++ E L) q.1.Format) ∧ (∀ w, q.1.Format w → ∀ s ∈ q.1.sets, s.Holds w) ∧ ∀ L, q.1.Lawful (E L))
    {said : ℕ → _} (tot : ∀ d, ∀ q ∈ bs[d]?, FulfilsLate q.1 q.2.1 q.2.2 M E places (said d) Z X.slots X.verdicts) {Fm Sh : (List ℕ → ZMod p) → Prop}
    (narrow : ∀ w, Fm w → Format X.layout ((bs.map (·.1)).map plainly) w ∧ Valid X.layout (bs.map (·.2.1)) X.toPrograms P.toPlans w) (shaped : ∀ s, Sh s → Shaped X.layout (bs.map (·.2.1)) s)
    (safe : ¬bare → ∀ s, Sh s → ∃ ω : Leaves (ZMod p), ∀ σ : Leaves (ZMod p), σ wts = s → (∀ j ∈ X.guard.once.book.base, j ≠ wts → σ j = g j) → (∀ j ∉ wts :: X.guard.once.book.base, σ j = ω j) →
      (P.guard.owed X.guard false 0).Holds { Gr with Format := Sh } σ 0 0) :
    let S : Guarded p := { systemAt X h Gr o g M Z ((bs.map (·.1)).map plainly) with Format := Fm, Shaped := Sh }
    S.Settled ∧ ∀ _ : S.Secrets, ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ X.slots ∧ places mode (System.texts requests)) ∧
      ∀ mode x, X.layout.branch x.1.1 < bs.length ∧ W.verdict mode x = said (X.layout.branch x.1.1) mode (X.layout.at .weight x.1.1 x.1.1) (X.layout.at .guard x.1.1 x.2.1) := by
  obtain ⟨hl, laws⟩ := laws_late (Gr := { Gr with Format := Fm }) h c (List.append_eq_nil_iff.1 c₁).2 (narrow · · |>.1)
  have c₀ := c
  simp only [faults, lateTotalFaults, h, show (X.lawful ordinary).modulus = p from h, List.append_eq_nil_iff, tag_nil, need_nil, decide_eq_true_eq, List.forall_mem_cons, List.flatten_eq_nil_iff] at c₀ c'
  obtain ⟨⟨⟨⟨pr, len, hw, -, -, ⟨cw, cg, -⟩, -, -, fr⟩, c1⟩, c2⟩, -⟩ := c₀
  have e₁ : (bs.map (·.1)).map plainly = (bs.map fun q => (plainly q.1, q.2.1)).map (·.1) := by simp
  have e₂ : bs.map (·.2.1) = (bs.map fun q => (plainly q.1, q.2.1)).map (·.2) := by simp
  have first {d : ℕ} {q} (k : bs[d]? = some q) := plain (show (bs.map (·.1))[d]? = some q.1 by rw [List.getElem?_map, k]; rfl)
  have back {d : ℕ} {q} (k : bs[d]? = some q) := List.append_eq_nil_iff.1 (tag_nil.1 (c'.2 _ (List.mem_of_getElem? (i := d) (by rw [List.getElem?_mapIdx, List.getElem?_map, k]; rfl))))
  rw [← List.length_map fun q => (plainly q.1, q.2.1)]
  refine e₁ ▸ totalIf (e₁ ▸ c) (by simpa using c'.1) ho hb hg held none (List.forall_mem_map.2 (forced · · |>.1)) (fun d lt => (tot d _ (List.getElem?_eq_getElem (by simpa using lt))).verdict) (e₁ ▸ e₂ ▸ narrow) (e₂ ▸ shaped) safe
    (fun L => laws _ _ (List.forall_mem_map.2 fun q m => (forced q m).2.2 L) (hb L)) (fun β w hw' F q m valid => ?_) fun L β w s texts F q m valid shape few ok => ?_
  all_goals rw [List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at m; obtain ⟨q, m, rfl⟩ := m
  · obtain ⟨⟨k1, p1⟩, f1⟩ := part_fine c1 ho pr len hw
    obtain ⟨V, small, fill⟩ := (tot _ q m).once _ valid
    obtain ⟨ω, fix, k⟩ := lateBack_ok (Gr := { Gr with Format := Fm }) (H := {}) (again k1 (f1 (first m))) rfl (tag_nil.1 (List.append_eq_nil_iff.1 (back m).1).1) k1 List.not_mem_nil List.not_mem_nil V β
    obtain rfl := (fix _ (.head _)).trans hw'
    obtain ⟨_, y, z⟩ := (narrow _ F).1.1
    cases Option.mem_unique y (first m)
    exact ⟨ω, fix, fun data => k _ (fun _ _ => rfl) (p1 _ data) (fill _ (filled_eq pr fun n l _ => small n l) ((again k1 (f1 (first m))).basedPlain filling_reads) rfl) (fun _ _ => ⟨nofun, nofun, nofun⟩)
      ((forced q (List.mem_of_getElem? m)).2.1 _ z) (fun e he => ((narrow _ F).2.2 e he).1) (fun e he => ((narrow _ F).2.2 e he).2 false) F⟩
  · obtain ⟨⟨k2, p2⟩, f2⟩ := part_fine c2 (hb L).1 pr len hw
    obtain ⟨V, small, fill⟩ := (tot _ q m).batch L _ _ texts valid shape few ok
    have f := again (N' := k₂.names (X.layout.branch w)) (H' := k₂) (defs' := k₂.data (X.layout.branch w)) k2 (f2 (first m)); have hl := hl _ (List.mem_map_of_mem (List.mem_of_getElem? m))
    obtain ⟨ω, fix, k⟩ := lateBack_ok (Gr := { Gr with Format := Fm }) (H := { K'.wholes (X.layout.branch w) with blocks := [] }) f hl (back m).2 k2 cw cg V β
    refine ⟨ω, fix, fun σ own same a b data asks held => ?_⟩
    subst a b
    obtain ⟨u, v⟩ := held (filling _ (fun key => X.ownIds.getD (Z.keys.idxOf key) mask) V σ) fun _ => rfl
    obtain ⟨-, beside, free⟩ := whole_ok (i := 0) (H := { K'.wholes (X.layout.branch (σ wts)) with blocks := [] }) f hl filling_reads (p2 _ data) fun k l => Int.cast (V k l)
    obtain ⟨y, z, x⟩ := fill _ (fun n a => a.elim (fun a => (beside.same n (by simp [a])).trans (filled_eq pr small n a)) fun a => funext fun l => congrArg (·.valMinAbs) (congrFun (free n a.1 a.2) l)) _ beside
      (f.basedOn filling_reads ((hb L).2.congr fun q m => data _ (fr q m).2).1) rfl rfl own asks u
    have x := Both.Hold.all (l := [q.1.exact, q.2.2]) (by simpa using x)
    exact k σ same (p2 _ data) (hold_append (hold_append (hold_append y z) fun e he => short_at (need_nil.1 (List.append_eq_nil_iff.1 (back m).1).2) (fun n a => (beside.same n a).symm) (x e he).plain) v)
      (fun e he => (x e he).exact) nofun (fun e he => ((narrow _ F).2.2 e he).1) (fun e he => ((narrow _ F).2.2 e he).2 true) F
end KL.Bridge
