-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeLateOk.lean: the check on long numbers is sound. -/
import KL.BridgeLate
import KL.BridgeBackKit
set_option linter.unusedSectionVars false
namespace KL.Bridge
open Finset Function _root_.KL.Even Spec Ends RulesKit
theorem finer_holds {q : Among} {w} (h : q.Holds w) : (finer q).Holds w := by
  unfold finer; split; swap; · exact h
  exact fun e he => (h e he).imp fun _ => .imp_right (.imp_left fun a => by simp only [Among.has, decide_eq_true_eq, *] at a ⊢; omega)
instance : IsDomain (ZMod 0) := inferInstanceAs (IsDomain ℤ)
variable {p : ℕ} [Big p] {σ : Leaves (ZMod p)} {τ : Leaves (ZMod 0)} {Gr : Ground p} {e : Env} {n : ℕ → ℕ} {i : ℕ}

def wholes (n : ℕ → ℕ) (σ : Leaves (ZMod p)) : Leaves (ZMod 0) := fun j l => Int.cast (if j < lim then (σ j l).valMinAbs else KL.limbed (σ (j - lim)) l (n (j - lim)))
abbrev toQ : ZMod 0 →+* ℚ := ZMod.castHom (dvd_refl 0) ℚ
theorem least_int (x : ℤ) : (Int.cast x : ZMod 0).valMinAbs = x := rfl
scoped macro "sized" : tactic => `(tactic| (have : lim = 2 ^ 33 := rfl; have : far = 2 ^ 40 := rfl; omega))
theorem toQ_eq (x : ZMod 0) : toQ x = x.valMinAbs := by rw [← map_intCast toQ, ZMod.coe_valMinAbs]
theorem clear_val (hτ : ∀ j < far, τ j = wholes n σ j) {ts q} (h : clear n ts = some q) : sumT (ints σ (2⁻¹ : ℚ)) e ts 0 * 2 ^ q.1 = toQ (sumT τ e q.2 0) := by
  have one {f q} (h : clearF n f = some q) (e) : f.1.val (ints σ (2⁻¹ : ℚ)) 0 (f.2.map (Aff.val e)) = 2 ^ q.1 * toQ (prodF τ 0 q.2 e) := by
    unfold clearF at h; split at h
    · rename_i j args
      dsimp only at h; split_ifs at h with a b c <;> cases h
      · simp [ints, b, hτ _ (show j / 8 < far by sized), wholes, not_le.1 a]
      · rw [c, long_val]; simp [hτ _ (show lim + j / 8 < far by sized), wholes, mul_comm]
    · split_ifs at h with a b <;> cases h <;> simp [ints, *, Aff.val]
    · cases h; simp [Head.val, apply_ite toQ]
    · cases h
  have term {t q} (h : clearT n t = some q) : t.val (ints σ (2⁻¹ : ℚ)) 0 e = 2 ^ q.1 * toQ (q.2.val τ 0 e) := by
    obtain ⟨l, a, rfl⟩ := Option.map_eq_some_iff.1 h
    have (e : Env) : prodF (ints σ (2⁻¹ : ℚ)) 0 t.fs e = 2 ^ (l.map (·.1)).sum * toQ (prodF τ 0 (l.flatMap (·.2)) e) := by
      have := mapM_rel a; clear a h; generalize t.fs = fs at this
      induction this with
      | nil => simp
      | cons c _ ih => simp only [prodF_cons, one c, ih, List.map_cons, List.sum_cons, List.flatMap_cons, prodF_append, map_mul, zpow_add₀ (two_ne_zero' ℚ)]; ring
    have lift (f : Env → ZMod 0) (vs e) : toQ (sumOver vs f e) = sumOver vs (toQ <| f ·) e := by induction vs generalizing e <;> simp only [sumOver, map_sum, *]
    simp only [Term.val, funext this, sumOver_mul, map_mul, map_intCast, lift]; ring
  obtain ⟨l, a, rfl⟩ := Option.map_eq_some_iff.1 h
  have le : ∀ q ∈ l, (-q.1).toNat ≤ most (l.map (-·.1 |>.toNat)) := fun q m => le_foldr_max (List.mem_map_of_mem m)
  dsimp only; generalize most _ = s at le
  have := mapM_rel a; clear a h
  induction this with
  | nil => simp
  | @cons _ q _ _ c _ ih =>
    have : (2 : ℚ) ^ (q.1 + s).toNat = 2 ^ q.1 * 2 ^ s := by rw [← zpow_natCast, Int.toNat_of_nonneg (by have := le q (.head _); omega), zpow_add₀ two_ne_zero, zpow_natCast]
    rw [List.map_cons, sumT_cons, sumT_cons, add_mul, ih fun q m => le q (.tail _ m), term c]
    simp only [Term.val, map_add, map_mul, map_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, map_pow, map_ofNat, this]; ring
theorem cleared_true (hτ : ∀ j < far, τ j = wholes n σ j) {cond l} (h : ∀ x ∈ l, ∀ e, At i cond e → x.Met σ e) : True' τ i (cleared n cond l) := fun y m e he => by
  simp only [cleared, par_eq, List.mem_filterMap, List.mem_map, id] at m
  obtain ⟨_, ⟨x, m, rfl⟩, k⟩ := m
  obtain ⟨q, k', rfl⟩ := Option.map_eq_some_iff.1 k
  obtain ⟨a, b⟩ := h x m e he
  have := (clear_val (e := e) hτ k').trans (toQ_eq _)
  refine ⟨_, ?_, ?_, (ZMod.coe_valMinAbs _).symm⟩ <;> rw [← Int.cast_le (R := ℚ), ← this] <;> push_cast <;> gcongr
  exact b.elim le_of_lt (·.2.le)
theorem extents_met {R : Props} (h : R.Holds Gr σ 0 0) : ∀ x ∈ extents R.debts, ∀ e, At i none e → x.Met σ e := fun x m e he => by
  obtain ⟨d, m, k⟩ := List.mem_filterMap.1 m
  have := h.2 d m
  split at k <;> cases k
  exacts [by simp [Extent.Met, of_exactly this he.1], this e he.1]

/-! ## The second world -/
variable {A : Stage} {long : Data} {H : Wholes} {U : Nm → List ℕ → ZMod p}
def longs (A : Stage) (f : Nm → List ℕ → ZMod 0) (W : World) (k : Nm) : List ℕ → ZMod 0 :=
  if k.kind = .long then if A.data.lookup k = none then f k else fun l => Int.cast (datum A.data k l) else fun l => Int.cast (W k l)
theorem pub_insert {P : Public} (h : Even.Pub τ P) {j f} (k : τ j = fun l => Int.cast (f l)) : Even.Pub τ (P.insert j f) := fun x g hx => by
  rw [Std.HashMap.getElem?_insert] at hx
  split_ifs at hx with b
  exacts [by cases hx; exact eq_of_beq b ▸ k, h x g hx]
theorem least_mod (pr : (p : ℤ) = prime) (x : ℤ) : (x : ZMod p).valMinAbs = x.bmod p := by
  have a := Int.le_bmod (x := x) (Big.low (p := p)).pos; have b := Int.bmod_lt (x := x) (Big.low (p := p)).pos
  rw [← least_cast (p := p) (n := x.bmod p) (by norm_num [Spec.prime] at pr; cases abs_cases (x.bmod p) <;> omega), (ZMod.intCast_eq_intCast_iff' ..).2 Int.bmod_emod]
theorem wholePub_ok (pr : (p : ℤ) = prime) (hτ : ∀ j < far, τ j = wholes n σ j) {P} (pub : Even.Pub σ P) : Even.Pub τ (wholePub p P n) := forall_foldl _ (fun _ _ => by simp) fun P q m c => by
  obtain ⟨m, lt⟩ := List.mem_filter.1 m
  have := pub _ _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.1 m); replace lt := of_decide_eq_true lt
  refine pub_insert (pub_insert c ?_) ?_ <;> rw [hτ _ (by sized)] <;> funext l <;> simp [wholes, KL.limbed, least_mod pr, this, lt]
theorem whole_ok (hA : A.Fine p) (hl : longBased long) (hU : A.Reads σ U) (pub : Even.Pub σ A.pub) (f) : let V := longs (A.whole long H) f (least U)
    (A.whole long H).defs.Hold (plus A.N V (wholes H.limbs σ)) i ∧ Beside long (least U) (least V) ∧ ∀ k, k.kind = .long → k ∉ long.map (·.1) → V k = f k := by
  intro V
  have kind := hA.based
  simp only [Stage.based, parAll_eq, List.flatten_eq_nil_iff, List.forall_mem_map, need_nil, decide_eq_true_eq, longBased, List.all_eq_true] at kind hl
  have look (k : Nm) : (A.whole long H).data.lookup k = ((A.data.lookup k).map fun q => (q.1, fun l => (q.2 l).bmod A.m)).or (long.lookup k) := by
    refine List.lookup_append.trans (congrArg (Option.or · _) ?_)
    induction A.data with
    | nil => rfl
    | cons q l ih => rw [List.map_cons, List.lookup_cons, List.lookup_cons, ih]; split <;> rfl
  have some {D : Data} {q} (m : q ∈ D) : D.lookup q.1 ≠ none := fun k => by simpa using List.lookup_eq_none_iff.1 k q m
  have lon q (m : q ∈ long) : (A.whole long H).data.lookup q.1 = long.lookup q.1 := by
    rw [look, List.lookup_eq_none_iff.2 fun x k => bne_iff_ne.2 fun c => by have := (kind x k).1.1; rw [← c, (hl q m).1] at this; cases this]; rfl
  have val q (m : q ∈ long) : V q.1 = fun l => Int.cast (datum (A.whole long H).data q.1 l) := (if_pos (hl q m).1).trans (if_neg (lon q m ▸ some m))
  refine ⟨(Defs.hold_empty.addAll (publicDefs_all (forall_foldl _ (by rw [hA.m]; exact wholePub_ok hA.prime (fun _ => plus_low) pub) fun P q m c => ?_) _)).addAll fun q m e _ => ?_, ⟨fun k c => funext fun l => ?_, fun q m l c => ?_⟩, fun k a b => (if_pos a).trans (if_pos ?_)⟩
  · show Even.Pub _ (Option.getD (Option.map _ (A.N.id q.1)) _)
    cases a : A.N.id q.1; · exact c
    refine pub_insert c ((plus_id a).trans ((List.mem_append.1 m).elim (fun m => ?_) (val q)))
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨y, b⟩ := Option.ne_none_iff_exists'.1 (some m')
    refine (if_neg (by simp [kind x m'])).trans (funext fun l => congrArg _ ?_)
    show _ = datum (A.whole long H).data x.1 l
    simp only [least, hU _ (kind x m').1.1, (kind x m').1.2, datum, look, b, Option.elim, least_mod hA.prime, hA.m]; rfl
  · split_ifs at m with lt; swap; · cases m
    simp only [List.mem_filterMap, freeDef, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at m
    obtain ⟨x, m, j, a, ⟨b, c, d⟩, rfl⟩ := m
    simp [plus_id a, V, longs, b, least, hU _ b, c, leaf, plus_low d, wholes, lt x m]
  · simp only [least, V, longs, if_neg c, least_int]
  · rw [least, val q m, least_int, datum, lon q m]; exact of_decide_eq_true (allIn_at (hl q m).2 c)
  · exact List.lookup_eq_none_iff.2 (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x m => bne_iff_ne.2 fun c => by simp [c, kind x m] at a, fun x m => bne_iff_ne.2 fun c => b (c ▸ List.mem_map_of_mem m)⟩)
theorem wholeScene_good {S : Scene} {hyps} {v : View} (hS : S.Good (plus A.N U σ) i) {V f} (hV : V = longs A f (least U)) (hf : v.cells ≠ [] → f = read v.cells (wholes n σ)) (hD : A.defs.Hold (plus A.N V (wholes n σ)) i)
    (h : True' (plus A.N V (wholes n σ)) i hyps) : (A.wholeScene S hyps v).Good (plus A.N V (wholes n σ)) i := by
  refine scene_good (laid := []) h hD nofun (List.forall_mem_flatMap.2 fun k _ q m => ?_) _
  split_ifs at m with a b
  · exact entryDef_holds (Option.mem_toList.1 m) (by rw [hV, longs, if_pos a, if_pos b, hf fun c => by simp [c, entryDef] at m]) fun j c => plus_low (of_decide_eq_true c)
  · cases m
  simp only [List.mem_flatMap, Option.mem_toList, List.mem_map, List.mem_filter] at m
  obtain ⟨j, b, d, ⟨m, c⟩, rfl⟩ := m
  intro e he
  have := hS.defs j d m e he
  split at c; swap; · cases c
  rename_i x _ y; replace c := of_decide_eq_true c
  simp only [y, plus_id b, sumT_cons, Term.val_flat, prodF_cons, Head.val, plus_low (show x < far by sized), hV, longs, if_neg a, least, wholes, if_pos c] at this ⊢
  simp [this]
theorem limbsOf_holds (hτ : ∀ j < far, τ j = wholes n σ j) {w} (lt : w < lim) (vs) : (limbsOf (n w) w vs).Holds τ i (τ (lim + w) · = ·) := fun e _ => by
  simp only [limbsOf, hτ _ (show lim + w < far by sized), wholes, if_neg (show ¬ lim + w < lim by omega), KL.limbed, Nat.add_sub_cancel_left]
  induction n w with
  | zero => simp
  | succ k ih => rw [sum_range_succ, Int.cast_add, ih]; simp [List.range_succ, hτ _ (show w < far by sized), wholes, lt, mul_comm]
theorem exacts_ok (hA : A.Firm 0) {V S} (hS : Scene.Good (plus A.N V (wholes n σ)) i S) (hD : A.defs.Hold (plus A.N V (wholes n σ)) i) {cond ps X C} (h : A.exacts n S cond ps X C = [])
    (he : At i cond e) : X.At (least V) fun v => (subBy ps v).val e := by
  have opened {a f} (h : A.opened S cond ps a f = []) {P : ZMod 0 → Prop} (k : ∀ g, f g = [] → g.Holds (plus A.N V (wholes n σ)) i fun _ => P) : P (Int.cast (a.val (least V) fun v => (subBy ps v).val e)) := by
    unfold Stage.opened at h
    cases c : (lower 0 A.N a []).bind fun ts => Eqn.sub (subBy ps) ⟨none, [], ts⟩ <;> rw [c] at h; · cases h
    obtain ⟨ts, c, d⟩ := Option.bind_eq_some_iff.1 c
    have := (Eqn.opened_iff hS.defs).1 (k _ h) e he
    rwa [(Eqn.sub_at (i := i) d e).2.2, lower_val a _ c, sumT_nil, add_zero] at this
  simp only [Stage.exacts, List.append_eq_nil_iff, par_eq, List.flatten_eq_nil_iff, List.forall_mem_map] at h
  refine ⟨fun a m => ?_, fun q m => ?_, fun q m => ?_⟩
  · rw [Dy.val, Int.zero_dvd.1 (hA.zeros hS hD h.1.1 he _ (List.mem_map_of_mem m))]; simp
  · have := opened (h.1.2 q m) (P := fun x => |x.valMinAbs| ≤ q.2 * 2 ^ q.1.point) fun g c e he => by
      split at c; swap; · cases c
      rename_i k vs fs y
      simp only [List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c
      obtain ⟨x, a, b, d⟩ := Scene.ranged_ok hS c.2 e he
      simp only [y, sumT_cons, sumT_nil, add_zero, Term.val, Int.cast_one, one_mul] at d ⊢
      rw [d, ← Int.cast_mul, least_int, abs_mul, abs_of_pos c.1, mul_comm]
      exact (Int.le_ediv_iff_mul_le c.1).1 (abs_le.2 ⟨a, b⟩)
    rw [Dy.val, abs_div, abs_of_pos (show (0 : ℚ) < 2 ^ q.1.point by positivity), div_le_iff₀ (by positivity)]; exact_mod_cast this
  · have := opened (h.2 q m) (P := (· = 0)) fun g c => (Eqn.opened_iff (Defs.hold_empty.addAll fun x m e _ => ?_)).1 (nil_of_terms (of_decide_eq_true (need_nil.1 c)))
    · have : Ex.val _ _ _ = (0 : ℤ) := this
      simpa [sub_eq_zero, List.range_succ, sum_range_succ, vals, Ix.val, add_assoc] using this
    obtain ⟨t, -, k⟩ := List.mem_filterMap.1 m
    split at k; swap; · cases k
    obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k
    rename_i j _ _
    have := limbsOf_holds (τ := plus A.N V (wholes n σ)) (i := i) (w := j - lim) (fun _ => plus_low) (by omega)
    rw [Nat.add_sub_cancel' c.1] at this; exact this _ e ‹_›
theorem short_at {R : Rules} {W L : World} (s : short R) (same : ∀ k : Nm, k.kind ≠ .long → L k = W k) (h : R.At W e) : R.At L e := by
  simp only [short, decide_eq_true_eq, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map] at s
  exact ⟨fun a m => (a.val_congr e fun k c => same k (s.1.1 a m k c)) ▸ h.zero a m, fun q m => by simpa only [Spec.Cell.bits, same _ (s.1.2 q m)] using h.bits q m, fun q m => same _ (s.2 q m) ▸ h.within q m⟩
theorem alikeLeaves_true (hτ : ∀ j < far, τ j = wholes n σ j) {l} (h : True' σ 0 l) : True' τ 0 (alikeLeaves l) := fun y m e he => by
  obtain ⟨k, m⟩ := List.mem_filter.1 m
  split at m; swap; · cases m
  rename_i a as b bs
  obtain ⟨la, lb⟩ := of_decide_eq_true m
  have := h _ k e he
  rw [within_zero] at this ⊢
  simp [Nil, add_neg_eq_zero] at this
  simp [Nil, hτ _ (la.trans (by sized)), hτ _ (lb.trans (by sized)), wholes, la, lb, this]
theorem met_ok (hA : A.Fine p) (hl : longBased long) {B : Both} {R : Props} {own v v' C} (s : short B.plain) (c : (A.whole long H).exacts H.limbs ((A.whole long H).wholeScene (A.scene (said A.pub R) own v)
    (cleared H.limbs none (extents R.debts) ++ alikeLeaves (said A.pub R)) v') none [] B.exact C = []) (pub : Even.Pub σ A.pub) (r : R.Holds Gr σ 0 0) (hold : B.plain.Hold (least (values A v.cells own σ))) : B.Met long (least (values A v.cells own σ)) :=
  have ⟨D, beside, _⟩ := whole_ok (i := 0) (H := H) hA hl values_reads pub (read v'.cells (wholes H.limbs σ))
  ⟨_, beside, fun e he => ⟨short_at s beside.same (hold e he), by
    simpa [subBy] using exacts_ok (A := A.whole long H) ⟨rfl, (stage_blocks rfl).1, (stage_blocks rfl).2⟩ (wholeScene_good (A := A.whole long H) (hA.good pub (said_true pub r)) rfl (fun _ => rfl) D
      (List.forall_mem_append.2 ⟨cleared_true (fun _ => plus_low) (extents_met r), alikeLeaves_true (fun _ => plus_low) (said_true pub r)⟩)) D c ⟨he, nofun⟩⟩⟩

/-! ## Charts -/
theorem chart_ok (hA : A.Fine p) (hl : longBased long) {pl : Plate} {base needs t outer h} (c : chartFaults A (A.whole long H) H.limbs pl base needs t outer h = []) {E} (hE : Gives σ A.free E) (one : pl.WideOn (A.data ++ E) long)
    (hp : ∀ ω : Leaves (ZMod p), (∀ j ∈ base, ω j = σ j) → Even.Pub ω A.pub) (hn : needs.Holds Gr σ 0 0) : t.Single (listed σ outer) := by
  simp only [chartFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.forall_mem_append, List.flatMap_eq_nil_iff] at c
  obtain ⟨⟨⟨⟨cb, cn⟩, co⟩, fr, ⟨s3, ⟨top, l1⟩, l2⟩, c1, c2⟩, c⟩ := c
  generalize h.mid = mid at *
  obtain ⟨cw, cg, cb⟩ : wts < mid ∧ guardWts < mid ∧ ∀ j ∈ base, j < mid := by simpa only [List.forall_mem_cons] using cb
  replace c s := c s (by cases s <;> simp)
  intro i hi
  let up (ω : Leaves (ZMod p)) : Leaves (ZMod p) := fun j => if j < mid then σ j else ω (j - mid)
  let U (ω) := values A h.view.cells (fun _ => wts) (up ω)
  let V (ω) := longs (A.whole long H) (read h.long.cells (wholes H.limbs (up ω))) (least (U ω))
  have low (ω) {j} (k : j < mid) : up ω j = σ j := if_pos k
  have high (ω j) : up ω (mid + j) = ω j := by simp [up]
  have pub (ω) := hp (up ω) fun j m => low ω (cb j m)
  have whole (ω) := whole_ok (i := i) (H := H) hA hl (values_reads (cells := h.view.cells) (own := fun _ => wts)) (pub ω) (read h.long.cells (wholes H.limbs (up ω)))
  have seat {ω} (b : ∀ j ∉ t.T :: t.inner, ω j = listed σ outer j) : up ω ∘ seated mid t outer = ω := funext fun j => by
    unfold seated; dsimp only [comp]; split_ifs with k; · exact high ..
    cases a : outer[j]?; · exact high ..
    rw [b j k, listed, a]; exact low _ (co _ (List.mem_of_getElem? a))
  have good {ω strict} (b : ∀ j ∉ t.T :: t.inner, ω j = listed σ outer j) (d : ∀ e, Ok e → (radix t.ps).val e = i → (∀ r ∈ (t.rules strict).plain, sumT ω e r 0 = 0) ∧ ∀ r ∈ (t.rules strict).exact, r.Met ω e) :
      let hyps := chartSaid A.pub H.limbs needs mid t outer strict; let S := A.scene hyps.1 (fun _ => wts) { h.view with route := (h.routes strict).1 }
      S.Good (plus A.N (U ω) (up ω)) i ∧ ((A.whole long H).wholeScene S hyps.2 { h.long with route := (h.routes strict).2 }).Good (plus A.N (V ω) (wholes H.limbs (up ω))) i ∧
        ∀ e, At i (some (tidyA (radix h.place))) e → let e' v := (subBy h.ps v).val e; Ok e' ∧ ∀ l ≤ pl.lane.top, pl.own.At (least (V ω)) (update e' pl.lane l) ∧ (if strict then pl.more else pl.loose).At (least (V ω)) (update e' pl.lane l) := by
    have d (e) (he : At i (some (tidyA (radix t.ps))) e) := d e he.1 (by rw [← tidyA_val]; exact he.2 _ rfl)
    have hn := (Props.congr (G := Gr) (σ := up ω) _ fun j m => low ω (cn j m)).2 hn
    have S := hA.good (i := i) (own := fun _ => wts) (v := { h.view with route := (h.routes strict).1 }) (hyps := (chartSaid A.pub H.limbs needs mid t outer strict).1) (pub ω)
      (List.forall_mem_append.2 ⟨said_true (pub ω) hn, List.forall_mem_flatMap.2 fun ts m => saidBy_true fun e he => by rw [sumT_reid, seat b, (d e he).1 ts m]⟩)
    have S' := wholeScene_good (A := A.whole long H) (v := { h.long with route := (h.routes strict).2 }) (hyps := (chartSaid A.pub H.limbs needs mid t outer strict).2) S rfl (fun _ => rfl) (whole ω).1
      (List.forall_mem_append.2 ⟨cleared_true (fun _ => plus_low) (extents_met hn), cleared_true (fun _ => plus_low) (List.forall_mem_map.2 fun x m e he => by
        simpa only [Extent.Met, sumT_reid, ints_wide, seat b] using (d e he).2 x m)⟩)
    have both R m e he := have k := (c strict).1.1 R m; ((hA.rules S (hA.defs _ _ _ values_reads (pub ω)) k.1.2).2 e he).imp_right fun a =>
      Both.At.mk (short_at k.1.1 (whole ω).2.1.same a) (exacts_ok (A := A.whole long H) ⟨rfl, (stage_blocks rfl).1, (stage_blocks rfl).2⟩ S' (whole ω).1 k.2 he)
    have lane (e l) : (fun v => (subBy (h.ps.filter (·.1 ≠ pl.lane)) v).val (update e pl.lane l)) = update (fun v => (subBy h.ps v).val e) pl.lane l := funext fun v => by
      have k : (h.ps.filter (·.1 ≠ pl.lane)).lookup v = if v = pl.lane then none else h.ps.lookup v := by
        induction h.ps with
        | nil => simp
        | cons x r ih =>
          obtain ⟨a, b⟩ := x; by_cases c : a = pl.lane
          · rw [List.filter_cons_of_neg (by simp [c]), ih]; split_ifs with d; exacts [rfl, by rw [List.lookup_cons, beq_false_of_ne (c ▸ d)]]
          rw [List.filter_cons_of_pos (by simp [c]), List.lookup_cons, List.lookup_cons, ih]
          by_cases d : v = a; exacts [by simp [d, c], by simp [beq_false_of_ne d]]
      by_cases c : v = pl.lane
      · subst c; rw [subBy, k]; simp
      rw [update_of_ne c, subBy, subBy, k, if_neg c]
      cases z : h.ps.lookup v; · simp [update_of_ne c]
      exact Aff.val_update _ (l2 (v, _) (List.mem_filter.2 ⟨by obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 z; simp [e], by simpa using c⟩)) _
    have at' {e l} (he : At i (some (tidyA (radix h.place))) e) (k : l ≤ pl.lane.top) : At i (some (tidyA (radix h.place))) (update e pl.lane l) := ⟨he.1.update k, by rintro _ ⟨⟩; rw [Aff.val_update _ l1]; exact he.2 _ rfl⟩
    refine ⟨S, S', fun e he => ⟨?_, fun l k => lane e l ▸ ⟨(both _ (.head _) _ (at' he k)).2, (both _ (.tail _ (.head _)) _ (at' he k)).2⟩⟩⟩
    have k := ((subBy h.ps pl.lane).val_le he.1).trans top
    simpa only [lane, update_eq_self] using (both _ (.head _) _ (at' he k)).1
  have alike {ω ω'} (b : ∀ j ∉ t.T :: t.inner, ω j = listed σ outer j) (b' : ∀ j ∉ t.T :: t.inner, ω' j = listed σ outer j) (k) (hk : k ∉ pl.cell.table :: pl.inner) : least (V ω') k = least (V ω) k := by
    have eq (j) (m : j ∉ (t.T :: t.inner).map (mid + ·)) : up ω' j = up ω j := by
      unfold up; split_ifs with a; rfl
      have : j - mid ∉ t.T :: t.inner := fun c => m (List.mem_map.2 ⟨_, c, by omega⟩)
      rw [b _ this, b' _ this]
    unfold V U longs; unfold least values; dsimp only
    rw [low _ cw, low _ cw, low _ cg, low _ cg,
      free_congr (σ := up ω) fun q m => (low _ (cb _ (fr q m))).trans (low _ (cb _ (fr q m))).symm, read_congr (σ := up ω) fun y m a j d => eq j ((c1 y m).resolve_left (a ▸ hk) j d).1,
      read_congr (σ := wholes H.limbs (up ω)) fun y m a j d => by unfold wholes; rw [eq j ((c2 y m).resolve_left (a ▸ hk) j d).1, eq _ ((c2 y m).resolve_left (a ▸ hk) j d).2]]
  replace one ω ω' e s s' := one (least (U ω)) (least (U ω')) (least (V ω)) (least (V ω')) e s s' ⟨hA.isBased (hE.congr fun q m => low ω (cb _ (fr q m))), (whole ω).2.1⟩ ⟨hA.isBased (hE.congr fun q m => low ω' (cb _ (fr q m))), (whole ω').2.1⟩
  refine fun x x' => ⟨fun ⟨ω, a, b, d⟩ ⟨ω', a', b', d'⟩ l hl => ?_, fun s s' ⟨ω, a, b, d⟩ ⟨ω', a', b', d'⟩ o m e he at' => ?_⟩ <;> obtain ⟨S, G, R⟩ := good b d <;> obtain ⟨S', G', R'⟩ := good b' d'
  · have := shape_ok hA.m (c true).1.2 S S' (by omega) (fun e he k lt => ?_) l hl
    · rwa [high, high, a, a'] at this
    have := (one _ _ _ true true (R e he).1 (alike b b') fun l k => ⟨((R e he).2 l k).1, ((R' e he).2 l k).1, ((R e he).2 l k).2, ((R' e he).2 l k).2⟩).2 rfl rfl k lt
    rwa [Spec.Cell.bits, Spec.Cell.bits, (whole ω).2.1.same _ s3, (whole ω').2.1.same _ s3] at this
  obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem m
  replace c s := (c s).2 (t.outs[k], k) (by simp [List.mem_zipIdx_iff_getElem?, lt])
  obtain ⟨free, c₁⟩ := c s
  simp only [Option.any_eq_true, decide_eq_true_eq, Option.bind_eq_some_iff] at c₁ free
  obtain ⟨q, cl, fv, g, cut, cond, y, out, u, ⟨ts, lo, sub⟩, ne, nil⟩ := c₁
  have nil' := (c s').2
  simp only [cl, cut, out, lo, sub, Option.any_some, Option.bind_some, decide_eq_true_eq] at nil'
  have read {ω : Leaves (ZMod p)} {x : List ℕ → ZMod p} (a : ω t.T = fun l => x l.tail) (b : ∀ j ∉ t.T :: t.inner, ω j = listed σ outer j) : sumT (ints (update (listed σ outer) t.T fun l => x l.tail) (2⁻¹ : ℚ)) e t.outs[k] 0 * 2 ^ q.1 =
      toQ (sumT (plus A.N (V ω) (wholes H.limbs (up ω))) e q.2 0) := by
    rw [← clear_val (fun _ => plus_low) cl, sumT_reid, ints_wide, seat b, sumT_congr _ (ints_congr _ (List.forall_mem_map.2 fun j m => ?_)) (fun _ _ => rfl) fun _ _ _ _ => rfl]
    by_cases c : j / 8 = t.T
    exacts [by rw [c, update_self, a], by rw [update_of_ne c, b _ (by simp [c, free j (List.mem_filter.1 m).1])]]
  have val {ω Sc} (S : Scene.Good (plus A.N (V ω) (wholes H.limbs (up ω))) i Sc) (nil : (Eqn.opened A.G 0 Sc.defs ⟨some (tidyA (radix h.place)), [], g.terms.map (Term.inside ⟨(h.scale k).1, [], []⟩) ++ u.terms.map (Term.inside ⟨-(h.scale k).2, [], []⟩)⟩).terms = []) {e} (he : At i (some (tidyA (radix h.place))) e) :
      Int.cast (h.scale k).1 * sumT (plus A.N (V ω) (wholes H.limbs (up ω))) e g.terms 0 = Int.cast (h.scale k).2 * Int.cast (y.ex.val (least (V ω)) fun v => (subBy h.ps v).val e) := by
    have := (Eqn.opened_iff S.defs).1 (nil_of_terms nil) e he
    rw [Nil, sumT_append, sumT_inside _ _ (by simp [Term.vars]), sumT_inside _ _ (by simp [Term.vars]), sumOver_nil, sumOver_nil, (Eqn.sub_at (i := i) sub e).2.2, lower_val _ _ lo] at this
    simpa [add_neg_eq_zero] using this
  refine mul_right_cancel₀ (pow_ne_zero q.1 two_ne_zero) ((read a b).trans (.trans (congrArg _ ?_) (read a' b').symm))
  have at'' (τ : Leaves (ZMod 0)) (e) : sumT τ (envAt _ (((t.outs[k].flatMap Term.free).eraseDups.map var).map (Aff.val e))) q.2 0 = sumT τ e q.2 0 :=
    sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun u m v c => by rw [map_val_var, envAt_map e (fv u m c)]
  refine .trans ((Eqn.cut_iff (i := i) (P := fun l x => x = sumT _ (envAt _ l) q.2 0) cut).1 (fun e he => .trans ?_ ((Eqn.cut_iff (P := fun l x => x = sumT _ (envAt _ l) q.2 0) cut).2 (fun e _ => (at'' _ e).symm) e he))
    e ⟨he, by rintro _ ⟨⟩; exact at'⟩) (at'' ..)
  rw [cond] at he
  have := (one _ _ _ s s' (R e he).1 (alike b b') fun l k => ⟨((R e he).2 l k).1, ((R' e he).2 l k).1, ((R e he).2 l k).2, ((R' e he).2 l k).2⟩).1 y (List.mem_of_getElem? out)
  rw [Dy.val, Dy.val, div_left_inj' (by positivity), Int.cast_inj] at this
  exact mul_left_cancel₀ (by exact ne) ((val G nil he).trans (this ▸ (val G' nil'.2.2.2 he).symm))

/-! ## Sets -/
theorem format_ok (hA : A.Fine p) {sets L v back} (c : formatFaults A sets L v back = []) (pub : Even.Pub σ A.pub) (keys : ∀ j ∈ A.pub.keys, j < far)
    (hF : Gr.Format (σ wts) → (sumT (fun _ => σ wts) (fun _ => 0) A.word 0).val = A.d → ∀ q ∈ sets, q.Holds (tensors .weight A.laid (σ wts))) (hn : L.needs.Holds Gr σ 0 0) : L.gives.Holds Gr σ 0 0 := by
  simp only [formatFaults, hA.m, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.forall_mem_append, par_eq, List.flatten_eq_nil_iff, List.forall_mem_map, Props.names, List.flatMap_eq_nil_iff] at c
  obtain ⟨⟨⟨⟨fm, nm, l1, l2⟩, w⟩, cc⟩, cd⟩ := c
  have D (cells) := hA.defs σ (values A cells (fun _ => wts) σ) 0 values_reads pub
  obtain ⟨word, -⟩ := hA.rules (hA.good pub (said_true pub hn)) (D _) w
  have all := hF (hn.2 _ fm) word.1
  rw [Stage.beside, hA.m] at cc cd
  have S := scene_good (G := A.G) (hyps := List.toArray _) (List.forall_mem_append.2 ⟨said_true (pub_plus pub keys) ((Props.congr _ fun j m => plus_low (l1 j m)).2 hn),
    List.forall_mem_append.2 ⟨stated_true (R := .all (sets.map known)) hA (fun e he => ?_) word.2, (List.forall_mem_flatMap (l := sets) (f := A.short)).2 fun q m x c e he => ?_⟩⟩) (D []) (laid_all (fun _ _ => rfl) v.used) (own_all (fun _ _ => rfl) v.own) back
  · refine (Props.congr (σ := plus A.N (values A [] (fun _ => wts) σ) σ) _ fun j m => plus_low (l2 j m)).1 ⟨fun x m e he ρ _ => ?_, fun d m => ?_⟩
    · rw [(nm.1 x m).1, cube, sumT_congr (ρ' := 0) _ (fun _ _ => rfl) (by simp [(nm.1 x m).2]) fun _ _ _ _ => rfl]; exact Scene.zero_ok S (cc x m) e ⟨he, nofun⟩
    · replace cd := cd d m
      split at cd; exacts [boxed_all (Scene.ranged_ok S cd), nomatch cd]
  swap
  · have fine : (finer q).Holds _ := finer_holds (all q m)
    unfold Stage.short at c; generalize finer q = q at c fine
    obtain ⟨unit, one, c⟩ := List.mem_flatMap.1 c; dsimp only at c; split_ifs at c with b; swap; · cases c
    obtain ⟨ts, k, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 c)
    obtain ⟨y, u, v⟩ : ∃ y : ℤ, tensors .weight A.laid (σ wts) q.layer q.key (vals e q.ixs ++ [(133 - unit) / 64]) = 2 ^ ((133 - unit) % 64) * y ∧ |y| ≤ 2 ^ (71 - (133 - unit) % 64) := by
      rcases List.mem_cons.1 one with rfl | one; · exact (fine.short he.1 (Nat.div_add_mod _ 64).symm ⟨b, Nat.mod_lt _ (by omega)⟩ (by omega)).2
      obtain ⟨z, one⟩ := List.mem_ite_nil_right.1 one; cases List.mem_singleton.1 one
      exact ⟨0, (fine.short (j := 1) (r := 17) he.1 (by omega) (by omega) (by omega)).1 0 one_pos, by positivity⟩
    refine ⟨y, (abs_le.1 v).1, (abs_le.1 v).2, ?_⟩
    rw [lower_val _ e (hA.m ▸ k), sumT_nil, add_zero, Ex.val_mul, Ex.val_num, show Ex.val _ (.leaf _ _) e = _ from (by simp only [Ex.val, vals, List.map_append]; rfl : _ = tensors .weight A.laid (σ wts) q.layer q.key (vals e q.ixs ++ [(133 - unit) / 64])), show tensors _ _ _ _ _ _ = _ from u, Int.cast_mul, (ZMod.intCast_eq_intCast_iff ..).2 (Int.bmod_emod : _ ≡ _ [ZMOD _]), ← Int.cast_mul, ← mul_assoc, ← mul_pow]
    rw [Int.cast_mul, Int.cast_pow, show (((prime + 1) / 2 * 2 : ℤ) : ZMod p) = 1 by rw [show (prime + 1) / 2 * 2 = prime + 1 by decide +kernel, ← hA.prime]; simp, one_pow, one_mul]
  refine ⟨List.forall_mem_flatMap.2 (List.forall_mem_map.2 fun q m a k => ?_), by simp [Rules.all, known], List.forall_mem_flatMap.2 (List.forall_mem_map.2 fun q m => List.forall_mem_singleton.2 ?_)⟩
  · have at' (k) : Ex.val (least (values A [] (fun _ => wts) σ)) (.leaf ⟨.weight, q.layer, q.key⟩ (q.ixs ++ [.num k])) e = tensors .weight A.laid (σ wts) q.layer q.key (vals e q.ixs ++ [k]) := by
      simp only [Ex.val, vals, List.map_append]; rfl
    unfold known at k; dsimp only at k; split_ifs at k with b b'; rotate_left
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 k
      rw [at']; exact Dvd.intro 0 (((all q m).short he (Nat.div_add_mod _ 64).symm ⟨b', Nat.mod_lt _ (by omega)⟩ (by omega)).1 i (List.mem_range.1 hi)).symm
    · cases k
    have := (all q m).bit_limbs he b
    revert a; simp only [List.forall_mem_cons, Ex.val_mul, Ex.val_sub, Ex.val_num, at', this.1, this.2.1, this.2.2.1]
    rcases this.2.2.2 with z | z <;> simp [z]
  · have := abs_lt.1 ((all q m).limbs he _ (he.lt limb))
    simp only [vals, List.map_append, List.map_cons, List.map_nil, Ix.val, val_radix_cons, tops_nil, volume_nil, one_mul, val_radix_nil, add_zero] at this ⊢
    exact ⟨Int.add_one_le_of_lt this.1, Int.le_sub_one_of_lt this.2⟩
theorem bound_ok (hA : A.Fine p) {q : Bound} {L v find} (c : boundFaults A q L v find = []) (pub : Even.Pub σ A.pub) (keys : ∀ j ∈ A.pub.keys, j < far) {E} (hE : Gives σ A.free E) (h : q.Holds (A.data ++ E)) (hn : L.needs.Holds Gr σ 0 0) : L.gives.Holds Gr σ 0 0 := by
  simp only [boundFaults, hA.m, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.flatMap_eq_nil_iff, List.forall_mem_append, Props.names] at c
  obtain ⟨⟨⟨⟨nm, l1, l2⟩, w⟩, cc⟩, cd⟩ := c
  have D := hA.defs σ (values A v.cells (fun _ => wts) σ) 0 values_reads pub
  obtain ⟨word, R⟩ := hA.rules (hA.good (i := 0) pub (said_true pub hn)) D w
  have R := stated_true hA (h _ (hA.isBased hE) fun e he => by simpa [subBy] using (R e ⟨he, nofun⟩).2) word.2
  have K : Defs.Hold (plus A.N (values A v.cells (fun _ => wts) σ) σ) 0 (Defs.addAll {} (v.used.filterMap fun n => if n.kind = .cell then entryDef A.N v.cells (· < far) n else none)) :=
    Defs.hold_empty.addAll (List.forall_mem_filterMap.2 fun z _ y k => let ⟨a, k⟩ := Option.ite_none_right_eq_some.1 k; entryDef_holds k (by rw [values, a]) fun j c => plus_low (of_decide_eq_true c))
  generalize Defs.addAll {} _ = D' at *
  have S (r) := scene_good (G := A.G) (laid := []) (named := []) (hyps := (said A.pub L.needs ++ (A.stated q.gives).map fun h => (h.1.opened A.G p D', h.2)).toArray) (List.forall_mem_append.2 ⟨said_true (pub_plus pub keys) ((Props.congr _ fun j m => plus_low (l1 j m)).2 hn),
    List.forall_mem_map.2 fun x m => (Eqn.opened_iff K).2 (R x m)⟩) D nofun nofun r
  refine (Props.congr (σ := plus A.N (values A v.cells (fun _ => wts) σ) σ) _ fun j m => plus_low (l2 j m)).1 ⟨fun x m e he ρ _ => ?_, fun d m => ?_⟩
  · rw [(nm.1 x m).1, cube, sumT_congr (ρ' := 0) _ (fun _ _ => rfl) (by simp [(nm.1 x m).2]) fun _ _ _ _ => rfl]; exact Scene.zero_ok (S _) (cc x m) e ⟨he, nofun⟩
  · replace cd := cd d m
    split at cd; exacts [boxed_all (Scene.ranged_ok (S _) cd), nomatch cd]
theorem sets_ok (hA : A.m = p) {S : Scene} (hS : S.Good (plus A.N U σ) 0) {R : Props} {sets} (c : setFaults A S R.debts sets = []) (pub : Even.Pub σ A.pub) (h : R.Holds Gr σ 0 0) :
    ∀ q ∈ sets, q.Holds (least U).weights := fun q m e he => by
  simp only [setFaults, List.append_eq_nil_iff, need_nil, par_eq, List.all_eq_true, List.mem_eraseDups, List.flatMap_eq_nil_iff, List.filterMap_map, List.mem_filterMap, comp, id] at c
  obtain ⟨y, a⟩ := Option.isSome_iff_exists.1 (c.2 (q, amongAt A S R.debts q) (by rw [← List.map_id sets, List.map_map, List.zip_map']; exact List.mem_map_of_mem m))
  obtain ⟨f, hf, all⟩ := (Option.any_eq_true ..).1 (c.1 y ⟨q, m, a⟩)
  obtain ⟨j, hj, a⟩ := Option.bind_eq_some_iff.1 a
  have key (P) := Eqn.opened_iff (G := A.G) (P := P) (q := ⟨none, q.ixs.map affOf ++ [var limb], [one (.leaf j, (q.ixs.map affOf ++ [var limb]).map lively)]⟩) hS.defs
  dsimp only at a; rw [hA] at a
  generalize Eqn.opened _ _ _ _ = g at a key
  split at a; swap; · cases a
  rename_i x as hg
  obtain ⟨d, m, a⟩ := List.exists_of_findSome?_eq_some a
  split at a; swap; · cases a
  obtain ⟨⟨rfl, ⟨lt, cond⟩, h1, h2, h3, h4⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 a
  have val := (key fun l x => U ⟨.weight, q.layer, q.key⟩ l = x).2 fun e he => by
    have l : Aff.val e ∘ lively = Aff.val e := funext fun a => (Aff.val_sub ..).trans (congrArg (Aff.val · a) (funext fun v => by split_ifs with c; exacts [(val_num ..).trans (Nat.le_zero.1 (c ▸ he.1 v)).symm, val_var ..]))
    simp [plus_id hj, l, -List.map_append]
  have := (key fun l _ => ∃ word < 2 ^ 16, q.has word ∧ ∀ k < 4, least U ⟨.weight, q.layer, q.key⟩ (l.dropLast ++ [k]) = limbOf word k).1 (fun e he => ?_) e ⟨he, nofun⟩
  · simpa only [List.map_append, List.map_singleton, List.dropLast_concat, affOf_vals, World.weights] using this
  obtain ⟨v, hv, row⟩ := h.2 _ m _ (RulesKit.inShape_val h4 he.1)
  have := List.all_eq_true.1 all v (List.mem_range.2 (Nat.lt_succ_of_le hv))
  simp only [Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map, List.mem_filter, List.mem_range] at this
  obtain ⟨w, ⟨a, b⟩, same⟩ := this
  refine ⟨w, a, b, fun k hk => ?_⟩
  have := val (update e limb k) ⟨he.1.update (Nat.le_of_lt_succ hk), by simp [cond]⟩
  rw [List.forall_mem_append] at h3
  rw [hg, h1, h2, List.map_append, List.map_congr_left fun a m => a.val_update (h3.2 a m) k] at this
  simp only [sumT_cons, Term.val_flat, prodF_cons, Head.val, plus_low lt, List.map_append, List.map_congr_left fun a m => Aff.val_update (e := e) a (h3.1 a m) k] at this
  simp only [limbRow, OfNat.ofNat_ne_zero, if_false] at row
  have r := List.map_inj_left.1 row k (List.mem_range.2 hk); have s := List.map_inj_left.1 same k (List.mem_range.2 hk)
  rw [← least_cast (p := p) (n := limbOf w k) (by have := Big.low (p := p); have := abs_limbOf a k; omega), s, least, ← List.map_dropLast]
  exact congrArg _ (by simpa [r, pub _ _ hf, -List.map_dropLast] using this)

theorem plain {bs : List Late} {d : ℕ} {b} (k : bs[d]? = some b) : (bs.map plainly)[d]? = some (plainly b) := by rw [List.getElem?_map, k]; rfl
theorem again {G N N' data L d pub free defs defs' blocks} {H H' : Hints} (keys : ∀ j ∈ Std.HashMap.keys pub, j < far) (f : (stage G p N data L d pub (H.defs pub) defs free blocks).Fine p) :
    (stage G p N' data L d pub (H'.defs pub) defs' free []).Fine p := ⟨⟨rfl, (stage_blocks rfl).1, (stage_blocks rfl).2⟩, f.prime, f.d, f.word, f.based, stage_defs keys rfl f.based⟩
theorem laws_late {G} {X : Files} (h : X.modulus = p) {Z} {bs : List Late} {h₁ h₂ h₃ K} (c : faults G (X.lawful ordinary) Z (bs.map plainly) h₁ h₂ h₃ = []) (c' : lawsLate X (lateStages G X bs h₂ K) K = [])
    (narrow : ∀ w, Gr.Format w → Format X.layout (bs.map plainly) w) : (∀ b ∈ bs, longBased b.longData) ∧
    ∀ data E, (∀ b ∈ bs, b.Lawful E) → Even.Pub data X.batchData ∧ Gives data X.free E → ∀ σ : Leaves (ZMod p), (∀ j ∈ X.batch.book.base, σ j = data j) → ∀ x ∈ X.batch.laws, ¬ ordinary x → x.needs.Holds Gr σ 0 0 → x.gives.Holds Gr σ 0 0 := by
  simp only [faults, lawsLate, lateStages, h, show (X.lawful ordinary).modulus = p from h, List.append_eq_nil_iff, tag_nil, need_nil, decide_eq_true_eq, parIdx_eq, parAll_eq, List.flatten_eq_nil_iff,
    List.forall_mem_map, List.getElem?_mapIdx, List.all_eq_true] at c c'
  obtain ⟨⟨⟨⟨pr, len, hw, -, -, -, -, -, fr⟩, -⟩, c2⟩, -⟩ := c
  obtain ⟨hl, d3⟩ := c'
  replace hl b (m : b ∈ bs) : longBased b.longData := by obtain ⟨d, lt, rfl⟩ := List.getElem_of_mem m; exact hl _ (List.mem_mapIdx.2 ⟨d, lt, rfl⟩)
  refine ⟨hl, fun _ _ forced ⟨hb, hE⟩ σ k x m odd hn => ?_⟩
  obtain ⟨⟨k2, p2⟩, f2⟩ := part_fine c2 hb pr len hw
  replace d3 := d3 x (List.mem_filter.2 ⟨m, by simpa using odd⟩)
  split_ifs at d3 with data
  · refine ⟨by simp [data.1], fun d m => ?_⟩
    have := data.2 d m
    unfold onData at this; split at this
    · refine ((Bool.or_eq_true ..).mp this).elim (mapWithin_ok (p2 σ k)) fun this => ?_
      exact boxed_all (P := Within _ _) fun e he => (byValues_at (p2 σ k) this he.1).imp fun _ a => ⟨(of_decide_eq_true a.1).1, (of_decide_eq_true a.1).2, a.2⟩
    · simp only [decide_eq_true_eq, List.all_eq_true, Option.any_eq_true, Option.bind_eq_some_iff] at this
      refine (holds_exactly this.1).2 fun e he => ?_
      obtain ⟨q, ⟨us, a, b⟩, c⟩ := this.2 _ (List.mem_range.2 (he.lt _))
      obtain ⟨_, y, z⟩ := ((Bool.or_eq_true ..).mp c).elim (byValues_at (wholePub_ok pr (fun _ _ => rfl) (p2 σ k)) · he) (byDeep_at (wholePub_ok pr (fun _ _ => rfl) (p2 σ k)) · he)
      have := clear_val (σ := σ) (e := e) (fun _ _ => rfl) b
      rw [z, of_decide_eq_true y, sumT_mapM (fun _ _ h => re_val h e) a, at_own] at this
      simpa using this
    · cases this
  split at d3
  · rename_i t outer gives
    cases a : bs[(K.berths x).d]? <;> rw [a] at d3; · cases d3
    rename_i b
    simp only [Option.map_some, Option.bind_some] at d3
    cases a' : b.plates[(K.berths x).j]? <;> rw [a'] at d3; · cases d3
    have f := again (N' := h₂.names (K.berths x).d) (H' := h₂) (defs' := h₂.data (K.berths x).d) k2 (f2 (plain a)); have m := List.mem_of_getElem? a
    rw [gives]
    exact ⟨nofun, List.forall_mem_singleton.2 (chart_ok (by exact ⟨⟨rfl, f.blocks, f.kept⟩, pr, (Big.low (p := p)).pos, nofun, f.based, f.defs⟩) (hl b m) (tag_nil.1 d3) (hE.congr fun q m => k _ (fr q m).2) ((forced b m).2.1 _ (List.mem_of_getElem? a'))
      (fun ω y => p2 ω fun j z => (y j z).trans (k j z)) hn)⟩
  split at d3
  · rename_i y _
    cases a : bs[y.1]? <;> rw [a] at d3; · cases d3
    rename_i b
    simp only [Option.map_some, Option.bind_some] at d3
    cases a' : b.bounds[y.2.1]? <;> rw [a'] at d3; · cases d3
    have f := again (N' := h₂.names y.1) (H' := h₂) (defs' := h₂.data y.1) k2 (f2 (plain a))
    exact bound_ok (by exact ⟨⟨rfl, f.blocks, f.kept⟩, pr, (Big.low (p := p)).pos, nofun, f.based, f.defs⟩) (tag_nil.1 d3) (p2 σ k) k2 (hE.congr fun q m => k _ (fr q m).2) ((forced b (List.mem_of_getElem? a)).2.2 _ (List.mem_of_getElem? a')) hn
  · cases a : bs[(K.formats x).1]? <;> rw [a] at d3; · cases d3
    rename_i b
    refine format_ok (again k2 (f2 (plain a))) (tag_nil.1 d3) (p2 σ k) k2 (fun F w q y => ?_) hn
    obtain ⟨b', z, F⟩ := (narrow _ F).1
    have w : X.layout.branch (σ wts) = _ := w
    rw [w] at z; cases Option.mem_unique z (plain a); rw [Layout.at, w] at F
    obtain ⟨_, -, y⟩ := List.mem_filterMap.1 y
    exact (forced b (List.mem_of_getElem? a)).1 _ F q (List.mem_of_getElem? y)
/-- **The bridge**, for branches with long numbers. -/
theorem soundLate {G} {X : Files} {h : X.modulus = p} {o g : Leaves (ZMod p)} {M : Modes p} {E Z} {bs : List Late} {h₁ h₂ h₃ K} (c : faults G (X.lawful ordinary) Z (bs.map plainly) h₁ h₂ h₃ = [])
    (c' : lateFaults G X Z bs h₁ h₂ K = []) (ho : Even.Pub o X.onceData) (hb : ∀ L, Even.Pub (M.data L) X.batchData ∧ Gives (M.data L) X.free (E L)) (hg : Even.Pub g X.guardData)
    (forced : ∀ b ∈ bs, OwesIf (fun W => ∀ q ∈ b.sets, q.Holds W.weights) (b.exact.Met b.longData) b.toBranch M E Z X.slots X.verdicts ∧ ∀ L, b.Lawful (E L))
    {Fm Sh : (List ℕ → ZMod p) → Prop} (narrow : ∀ w, Fm w → Format X.layout (bs.map plainly) w)
    (whole : ∀ w, Format X.layout (bs.map plainly) w → (∀ e, Ok e → sumT (fun _ => w) e X.layout.word 0 = X.layout.branch w) → ∀ σ : Leaves (ZMod p), σ wts = w → ∀ R ∈ X.once.rules[X.layout.branch w]?, (∀ c ∈ R.claims, c.Holds σ 0 0) → Fm w)
    (shaped : ∀ σ : Leaves (ZMod p), (∀ j ∈ X.guard.once.book.base, σ j = g j) → ∀ R ∈ X.guard.once.rules, R.Holds { Gr with Format := Sh } σ 0 0 → Sh (σ wts)) :
    let S : Guarded p := { systemAt X h Gr o g M Z (bs.map plainly) with Format := Fm, Shaped := Sh }; S.Settled ∧ S.Forces := by
  have c₀ := c
  obtain ⟨hl, laws⟩ := laws_late (Gr := { Gr with Format := Fm }) h c (List.append_eq_nil_iff.1 c').2 narrow
  simp only [faults, lateFaults, lateStages, h, show (X.lawful ordinary).modulus = p from h, List.append_eq_nil_iff, tag_nil, need_nil, decide_eq_true_eq, parIdx_eq, parAll_eq, List.flatten_eq_nil_iff,
    List.forall_mem_map, List.getElem?_mapIdx, List.all_eq_true] at c₀ c'
  obtain ⟨⟨⟨⟨pr, len, hw, -⟩, c1⟩, c2⟩, -⟩ := c₀
  obtain ⟨⟨d1, d2⟩, -⟩ := c'
  obtain ⟨⟨k1, p1⟩, f1⟩ := part_fine c1 ho pr len hw
  have two (L) := part_fine c2 (hb L).1 pr len hw
  have split {A B : Rules} {W} (k : (A ++ B).Hold W) : A.Hold W ∧ B.Hold W := ⟨fun e he => ⟨(List.forall_mem_append.1 (k e he).zero).1, (List.forall_mem_append.1 (k e he).bits).1, (List.forall_mem_append.1 (k e he).within).1⟩,
    fun e he => ⟨(List.forall_mem_append.1 (k e he).zero).2, (List.forall_mem_append.1 (k e he).bits).2, (List.forall_mem_append.1 (k e he).within).2⟩⟩
  refine soundIf (P := fun d W => ∀ b ∈ bs[d]?, ∀ q ∈ b.sets, q.Holds W.weights) (Q := fun d W => ∀ b ∈ bs[d]?, b.exact.plain.Hold W → b.exact.Met b.longData W) c ho hb hg (fun d _ m => ?_) narrow whole shaped
    (fun L => laws _ _ (fun b m => (forced b m).2 L) (hb L)) (fun σ d k _ m R u r b m' => ?_) fun L σ d k _ m R u r b m' hold => ?_
  · rw [List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at m; obtain ⟨b, m, rfl⟩ := m
    have := (forced b (List.mem_of_getElem? m)).1
    exact ⟨fun W x y z => this.format W x y (z b m), this.one, fun _ _ _ _ _ a c d e f x y => this.claim _ _ _ _ _ a c d e f (split x).1 (y b m (split x).2),
      fun _ _ _ _ _ _ _ a c d e f g h i j x x' y => this.right _ _ _ _ _ _ _ a c d e f g h i j (split x).1 (split x').1 (y b m (split x).2)⟩
  · cases Option.mem_unique m (plain m')
    have := d1 _ (List.mem_of_getElem? (i := d) (by rw [List.getElem?_mapIdx, u]; rfl))
    rw [Option.mem_def.1 m'] at this
    exact sets_ok (again k1 (f1 m)).m ((again k1 (f1 m)).good (p1 σ k) (said_true (p1 σ k) r)) (tag_nil.1 this) (p1 σ k) r
  · cases Option.mem_unique m (plain m')
    obtain ⟨⟨k2, p2⟩, f2⟩ := two L
    have := d2 _ (List.mem_of_getElem? (i := d) (by rw [List.getElem?_mapIdx, u]; rfl))
    rw [Option.mem_def.1 m'] at this
    obtain ⟨s, c⟩ := List.append_eq_nil_iff.1 this
    exact met_ok (again k2 (f2 m)) (hl b (List.mem_of_getElem? m')) (need_nil.1 s) c (p2 σ k) r hold
end KL.Bridge
