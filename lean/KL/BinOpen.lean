-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinOpen.lean: the rules that cross between the fields, and the opening of a binary root. -/
import KL.BinKit
import KL.FoldTree
import KL.Rules3
import KL.Zero
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function Bin
open scoped ENNReal NNRat

/-! ## Terms on integers -/
def intF (τ : Leaves ℤ) (e : Env) (f : Factor) : ℤ := let xs := f.2.map (Aff.val e); match f.1 with
  | .leaf id => τ id xs | .tie b => if xs.getD 0 0 / 2 ^ b = xs.getD 1 0 / 2 ^ b then 1 else 0 | _ => 0
def intT (τ : Leaves ℤ) (e : Env) (ts : List Term) : ℤ := (ts.map fun t => t.coef * sumOver t.bound (fun e => (t.fs.map (intF τ e)).prod) e).sum
theorem cast_sumOver {F : Type} [CommRing F] (vs : List Var) (f : Env → ℤ) (e : Env) : ((sumOver vs f e : ℤ) : F) = sumOver vs (fun e => (f e : F)) e := by
  induction vs generalizing e <;> simp_all [sumOver]
theorem mapM_each {α β : Type} {f : α → Option β} {l : List α} {r : List β} (h : l.mapM f = some r) : ∀ a ∈ l, ∃ b, f a = some b := by
  have := mapM_some h
  clear h
  induction this with
  | nil => nofun
  | cons h _ ih => exact List.forall_mem_cons.2 ⟨⟨_, h⟩, ih⟩
theorem cast_intT {F : Type} [CommRing F] (τ : Leaves ℤ) (ρ : Coins F) (e : Env) {bounds : Bounds} {ts : List Term} {ss} (h : ts.mapM (Term.span bounds) = some ss) :
    sumT (fun i l => (τ i l : F)) e ts ρ = intT τ e ts := by
  rw [sumT, intT, Int.cast_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun t ht => ?_)
  obtain ⟨s, hs⟩ := mapM_each h t ht
  obtain ⟨ss, h', -⟩ := Option.map_eq_some_iff.1 hs
  rw [comp_apply, Int.cast_mul, cast_sumOver, Term.val]
  congr 2; funext e
  rw [prodF, Int.cast_list_prod, List.map_map]
  refine congrArg _ (List.map_congr_left fun ⟨hd, args⟩ hf => ?_)
  obtain ⟨s, hs⟩ := mapM_each h' _ hf
  cases hd <;> simp [factorSpan] at hs <;> simp [intF, Head.val]
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {facts : List Fact}
/-- Small terms have one integer value, whichever field reads the leaves' integers. -/
theorem small_int {ts bounds R} (h : small ts bounds R) (hb : bounds.Hold σ) {e : Env} (he : Ok e) : ∃ n : ℤ, -R ≤ n ∧ n ≤ R ∧ (∀ ρ, sumT σ e ts ρ = n) ∧
    ∀ (F : Type) [CommRing F] (ρ : Coins F), sumT (fun i l => ((σ i l).valMinAbs : F)) e ts ρ = n := by
  simp only [small, decide_eq_true_eq, Option.any_eq_true] at h
  obtain ⟨room, ss, h, lo, hi⟩ := h
  obtain ⟨n, a, b, c⟩ := has_terms (σ := fun i l => ((σ i l).valMinAbs : ℚ)) (ρ := 0) (fun b m l hl => by
    obtain ⟨n, h1, h2, h3⟩ := hb b m l hl
    have := Big.low (p := p); have := room b m
    exact ⟨n, h1, h2, congrArg _ ((ZMod.valMinAbs_spec _ _).2 ⟨h3, by omega, by omega⟩)⟩) h he
  rw [cast_intT _ _ _ h, Int.cast_inj] at c
  exact ⟨n, lo.trans a, b.trans hi, fun ρ => by simpa only [ZMod.coe_valMinAbs, c] using cast_intT (fun i l => (σ i l).valMinAbs) ρ e h, fun F _ ρ => c ▸ cast_intT _ ρ e h⟩
/-- An identity mod p of small integers holds in any field. -/
theorem lift_core {ts bounds} (h : small ts bounds (2 ^ 127)) (hb : bounds.Hold σ) (hc : Claim.Holds σ ρ now ⟨[], ts⟩) {F : Type} [CommRing F] (ρ' : Coins F) {e : Env} (he : Ok e) :
    sumT (fun i l => ((σ i l).valMinAbs : F)) e ts ρ' = 0 := by
  obtain ⟨n, a, b, c, d⟩ := small_int h hb he
  have := Big.low (p := p)
  rw [d, Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 ((c ρ).symm.trans (hc e he ρ (.refl _ _)))) (abs_lt.2 ⟨by omega, by omega⟩), Int.cast_zero]
theorem view_ints : view σ ∘ (8 * ·) = fun i l => ((σ i l).valMinAbs : E) := funext₂ view_int
theorem hold_debts {given : Bounds} : (∀ d ∈ given.debts, d.Holds G σ) ↔ given.Hold σ := List.forall_mem_map
theorem lift_sound (_ : ∀ f ∈ facts, f.Says G σ ρ) {ts given more} : Sound G σ ρ now ((Cross.lift ts given more).apply facts) :=
  sound_when fun h => by
    simp only [Props.Holds, hold_debts]
    props
    intro hc hm hg e he r _
    rw [cube_nil, sumT_reid, view_ints]
    exact lift_core h (List.forall_mem_append.2 ⟨hg, hm⟩) hc r he
theorem sumOver_off {R : Type} [AddCommMonoid R] (f : Env → R) : ∀ (vs : List Var) {e e' : Env}, (∀ v ∉ vs, e v = e' v) → sumOver vs f e = sumOver vs f e'
  | [], _, _, h => congrArg f (funext fun v => h v nofun)
  | v :: vs, _, _, h => sum_congr rfl fun i _ => sumOver_off f vs fun u hu => by
    by_cases a : u = v
    · simp [a]
    · simp [a, h u (by simp [a, hu])]
theorem apart_sound (_ : ∀ f ∈ facts, f.Says G σ ρ) {ts bounds hs is} : Sound G σ ρ now ((Cross.apart ts bounds hs is).apply facts) :=
  sound_when fun ⟨h, h3, h64, nd, free⟩ => by
    simp only [Props.Holds, List.forall_mem_cons, hold_debts, sure]
    props
    intro hc hb e he r _
    choose! n lo hi modp any using fun e => small_int h hb (e := e)
    have zero := hc nofun e he 0 nofun
    rw [cube_nil, ← comp_def, ← List.map_map, sumT_inside _ _ (List.forall_mem_map.2 (by simpa [Term.vars, Term.reid] using free))] at zero
    let b (j i : ℕ) : E := sumOver (hs ++ is) (fun e => if (radix hs).val e = j ∧ (radix is).val e = i then (n e : E) else 0) e
    have at' {e'} (he' : Ok e') (off : ∀ v ∉ hs ++ is, e' v = e v) : b ((radix hs).val e') ((radix is).val e') = n e' := by
      refine (sumOver_off _ _ off).symm.trans ((sumOver_single nd he' fun e'' he'' _ ⟨v, hv, ne⟩ => if_neg fun same => ne ?_).trans (if_pos ⟨rfl, rfl⟩))
      exact (List.mem_append.1 hv).elim (radix_inj he'' he' same.1 v) (radix_inj he'' he' same.2 v)
    have := Bin.apart (b := b) (fun j _ i _ => ?_) ?_ _ ((radix_lt he hs).trans_le h3) _ ((radix_lt he is).trans_le h64)
    · rw [at' he fun _ _ => rfl] at this
      have a := lo e he; have a' := hi e he
      rw [cube_nil, modp e he]
      generalize n e = m at *
      interval_cases m <;> simp at this ⊢
    · by_cases hit : ∃ e', Ok e' ∧ (∀ v ∉ hs ++ is, e' v = e v) ∧ (radix hs).val e' = j ∧ (radix is).val e' = i
      · obtain ⟨e', he', off, rfl, rfl⟩ := hit
        have a := lo e' he'; have a' := hi e' he'
        rw [at' he' off]
        generalize n e' = m at *
        interval_cases m <;> simp [CharTwo.neg_eq]
      · exact .inl (sumOver_eq_zero _ he fun e' he' off => if_neg fun same => hit ⟨e', he', off, same⟩)
    · simp only [b, ← sumOver_mul, ← sumOver_sum]
      refine (sumOver_congr _ he fun e' he' _ => ?_).trans (by simpa only [Int.cast_one, one_mul] using zero)
      rw [sumT_reid, view_ints, any e' he']
      simp [ite_and, (radix_lt he' hs).trans_le h3, (radix_lt he' is).trans_le h64, show ∀ l, view σ 6 l = y from fun _ => rfl, show ∀ l, view σ 5 l = x from fun _ => rfl]
theorem byPoint_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {D x h i} : Sound G σ ρ now ((Cross.byPoint D x h i).apply facts) :=
  sound_when fun ⟨h1, ne⟩ => by
    props
    refine fun hc => holds_zero.2 fun e he => ?_
    simpa using hf _ h1 (by simpa [Term.val, sumOver, ne] using hc e he ρ (.refl _ _)) _ (he h) _ (he i)
theorem coefs_zero {w : ℕ → ZMod p} {len : ℕ} (h : len ≤ p) (zero : ∀ x, evalF w len x = 0) : ∀ c < len, w c = 0 := by
  have large : (len : WithBot ℕ) ≤ #(univ : Finset (ZMod p)) := by rw [card_univ, ZMod.card]; exact Nat.cast_le.2 h
  exact CodesKit.polyOf_inj (w' := 0) (Polynomial.eq_of_degrees_lt_of_eval_finset_eq univ ((CodesKit.degree_polyOf _ _).trans_le large) ((CodesKit.degree_polyOf _ _).trans_le large)
    fun v _ => by rw [CodesKit.eval_polyOf, CodesKit.eval_polyOf, zero]; simp [evalF])
theorem point_catch {counts : List ℕ} (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) (l ny nx : ℕ) (fit : Made.points.fits (counts.getD l 0)) (few : counts.sum ≤ 2 ^ 60)
    (low : ny + nx < 2 ^ 127) (D : List ℕ → ZMod p) :
    Pr counts (fun raw => ¬ (∑ h ∈ range (ny + 1), ∑ i ∈ range (nx + 1), D [h, i] * (Made.points.val gen (raw l) [0] ^ h * Made.points.val gen (raw l) [1] ^ i) = 0 →
      ∀ h ≤ ny, ∀ i ≤ nx, D [h, i] = 0)) ≤ up (slack * (ny + nx : ℕ) / p) := by
  by_cases all : ∀ h ≤ ny, ∀ i ≤ nx, D [h, i] = 0
  · exact (Pr_mono fun _ bad => bad fun _ => all).trans (Pr_false.trans_le zero_le)
  have := Big.low (p := p)
  let f (c : Fin 2 → ZMod p) := ∑ h ∈ range (ny + 1), ∑ i ∈ range (nx + 1), D [h, i] * (c 0 ^ h * c 1 ^ i)
  have deg : Deg (ny + nx) f := by
    convert Deg.sum (fun h => Deg.sum (fun i => ((Deg.const (d := 0) (D [h, i])).mul (((Deg.var (0 : Fin 2)).pow (min h ny)).mul ((Deg.var 1).pow (min i nx)))).mono
      (d' := ny + nx) (by omega)) (nx + 1)) (ny + 1) using 1
    exact funext fun c => sum_congr rfl fun h hh => sum_congr rfl fun i hi => by rw [min_eq_left (mem_range_succ_iff.1 hh), min_eq_left (mem_range_succ_iff.1 hi)]
  obtain ⟨c, ne⟩ : ∃ c, ¬ f c = 0 := not_forall.1 fun zero => all fun h hh i hi =>
    coefs_zero (w := fun i => D [h, i]) (len := nx + 1) (by omega) (fun b => coefs_zero (w := fun h => evalF (D [h, ·]) (nx + 1) b) (len := ny + 1) (by omega)
      (fun a => by simpa [f, evalF, sum_mul, mul_assoc, mul_comm (b ^ _)] using zero ![a, b]) h (by omega)) i (by omega)
  have two : 2 ≤ counts.getD l 0 := of_decide_eq_true fit
  refine (Pr_mono fun raw bad => ?_).trans (law_deg (fun i : Fin 2 => (l, i)) (fun i j e => Fin.ext (Prod.ext_iff.1 e).2) (fun i => i.2.trans_le two) few deg ne)
  simpa [f, Made.val, Made.shape, clip, coinsOf] using (Classical.not_imp.1 bad).1

/-! ## The opening -/
def weight : List E → ℕ → E | [], _ => 1 | c :: cs, j => (if j % 2 = 1 then c else 1 - c) * weight cs (j / 2)
theorem fold_sum : ∀ (cs : List E) (g : ℕ → E), Bin.fold cs g 0 = ∑ j ∈ range (2 ^ cs.length), g j * weight cs j
  | [], g => by simp [Bin.fold, weight]
  | c :: cs, g => by
    rw [List.length_cons, pow_succ, sum_range_mul]
    refine (fold_sum cs (line c g)).trans (sum_congr rfl fun j _ => ?_)
    simp [sum_range_succ, weight, line, show (2 * j + 1) / 2 = j by omega]; ring
theorem prod_bits {τ : Leaves E} {r : Coins E} {e : Env} {v : Var} : ∀ (ks : List Name) (s : ℕ),
    prodF τ r (ks.mapIdx fun b k => (.bit k (b + s), [var v])) e = weight (ks.map (r · 0)) (e v / 2 ^ s)
  | [], _ => rfl
  | k :: ks, s => by
    have := prod_bits (τ := τ) (r := r) (e := e) (v := v) ks (s + 1)
    simp only [List.mapIdx_cons, prodF_cons, List.map_cons, weight, add_assoc, add_comm 1 s, this, Nat.div_div_eq_div_mul, pow_succ]; simp
theorem folded_val {τ : Leaves E} {r : Coins E} {e : Env} {v : Var} {ks : List Name} (hr : Ext now (coinsAt τ) r) (past : ∀ k ∈ ks, k.1 < now) (size : v.top + 1 = 2 ^ ks.length)
    {f : Factor} {g : ℕ → E} (hg : ∀ j ≤ v.top, f.1.val τ r (f.2.map (Aff.val (update e v j))) = g j) :
    Term.val τ r e ⟨1, [v], f :: ks.mapIdx fun b k => (.bit k b, [var v])⟩ = Bin.fold ((ks.map (·.2)).map (τ · [0])) g 0 := by
  rw [val_bound, Int.cast_one, one_mul, fold_sum, List.map_map, List.length_map, ← size]
  refine sum_congr rfl fun j hj => ?_
  rw [prodF_cons, hg j (mem_range_succ_iff.1 hj)]
  refine congrArg _ ((prod_bits ks 0).trans ?_)
  rw [update_self, pow_zero, Nat.div_one, List.map_congr_left fun k hk => by rw [hr k (past k hk)]]; rfl
/-- A member of the folded list is the fold of a member. -/
theorem unfolded {O : Root} {js : List ℕ} (len : js.length = O.bits) (h : ∀ a < O.bits, (Luck.fold O (js.take a) (js.getD a 0)).Says σ) : ∀ a ≤ O.bits, ∀ w', O.Has σ (js.take a) w' →
    ∃ w, O.Has σ [] w ∧ ∀ c < O.code.len, ∀ r < 2 ^ (O.bits - a), w' c r = Bin.fold ((js.take a).map (view σ · [0])) (w c) r
  | 0, _, w, hw => ⟨w, hw, fun _ _ _ _ => rfl⟩
  | a + 1, ha, w', hw => by
    have next : js.take (a + 1) = js.take a ++ [js.getD a 0] := by rw [List.getD_eq_getElem _ _ (by omega), List.take_succ_eq_append_getElem]
    rw [next] at hw ⊢
    obtain ⟨u, hu, one⟩ := h a ha w' hw
    obtain ⟨w, hw, rest⟩ := unfolded len h a (by omega) u hu
    refine ⟨w, hw, fun c hc r hr => ?_⟩
    have : 2 ^ (O.bits - a) = 2 ^ (O.bits - (a + 1)) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [one c hc r (by rwa [List.length_take_of_le (by omega)]), line, rest c hc _ (by omega), rest c hc _ (by omega)]
    simp [Bin.fold, line]
section
variable (hf : ∀ f ∈ facts, f.Says G σ ρ) {O : Root} {W g col M cell now' : ℕ} {ks : List Name} {c q i r : Var} (past : ∀ k ∈ ks, k.1 < now') (size : r.top + 1 = 2 ^ ks.length)
  (hc : c.top + 1 = O.code.len) (nd : [c, q, i, r].Nodup)
include hf past size hc nd
theorem cells_close (hcells : .luck (.cells O (ks.map (·.2)) g M (q.top + 1) cell) ∈ facts) (hot : .oneHot M (q.top + 1) (i.top + 1) ∈ facts) (hi : i.top + 1 = O.code.n)
    (pick : (picked col (leaf M [q, i]) O.f q i [r]).Holds σ ρ now) (first : Claim.On (view σ) now' ⟨[], [⟨1, [r], leaf (8 * col + 1) [q, r] :: ks.mapIdx fun b k => (.bit k b, [var r])⟩,
      ⟨-1, [i, c], [leaf (8 * M) [q, i], leaf g [c], leaf 7 [c, i]]⟩]⟩) : near (fun c _ => view σ g [c]) (O.words σ (ks.map (·.2))) 1 O.code := hf _ hcells fun s hs j hj one => by
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at nd
      obtain ⟨⟨cq, ci, cr, -⟩, ⟨qi, qr, -⟩, ⟨ir, -⟩, -⟩ := nd
      obtain ⟨j', -, h⟩ := hf _ hot s hs
      obtain rfl : j = j' := by_contra fun ne => by simp [h, ne] at one
      have he := ok_zero.update (Nat.le_of_lt_succ hs)
      have := first _ he _ (.refl _ _)
      rw [cube_nil, sumT_cons, folded_val (.refl _ _) past size (g := fun a => word (σ O.f [j, a]).val) fun a ha => by
        have := (holds_picked (by simpa using ir)).1 pick _ (he.update ha) ρ (.refl _ _)
        rw [val_leaf, view_word, List.map_cons, this]
        simp [qi, qr, h, hi, hj]] at this
      have unit : (1 : ZMod p).valMinAbs = 1 := (ZMod.valMinAbs_spec _ _).2 ⟨by simp, by have := Big.low (p := p); omega, by have := Big.low (p := p); omega⟩
      simpa [Root.words, enc, Term.val, sumOver, view_int, Ne.symm cq, Ne.symm ci, qi, h, hi, hj, hc, apply_ite ZMod.valMinAbs, unit, add_neg_eq_zero,
        show ∀ a b, view σ 7 [a, b] = basis a (point b) from fun _ _ => rfl] using this
omit hc nd in
theorem value_folded (hW : .is W (.value O) ∈ facts) (hr : r.top + 1 = 2 ^ O.bits) {n} {a : Var} (ha : a.top + 1 + n = O.code.len) (cr : a ≠ r) {w} (hw : O.Has σ [] w)
    (value : ∀ u, O.Has σ [] u → ∀ c < O.code.len, n ≤ c → ∀ r < 2 ^ O.bits, u c r = w c r) (same : ∀ a < O.code.len, view σ g [a] = Bin.fold ((ks.map (·.2)).map (view σ · [0])) (w a) 0) :
    (equal (.leaf g, [shift n a]) [⟨1, [r], (.leaf (8 * W + 2), [shift n a, var r]) :: ks.mapIdx fun b k => (.bit k b, [var r])⟩]).On (view σ) now' := by
    have ex : ∃ w, O.Has σ [] w := ⟨w, hw⟩
    refine holds_equal.2 fun e he k hk => ?_
    have inside : n + e a < O.code.len := by have := he.lt a; omega
    rw [sumT_cons, sumT_nil, add_zero, folded_val hk past size (g := w (n + e a)) fun x hx => ?_]
    · simpa using same _ inside
    · simp only [Head.val_leaf, List.map, val_shift, val_var, update_self, update_of_ne cr]
      rw [view_ext, show σ W = _ from hf _ hW, Ghost.val, show (Ghost.value O).shape = [O.code.len - 1, 2 ^ O.bits - 1] ++ [extTop] from rfl,
        ext_store (.cons (by omega) (.cons (by omega) .nil)), dif_pos ex]
      exact value _ ex.choose_spec _ inside (Nat.le_add_right ..) x (by omega)
end
theorem opened_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {O W g col M cell ks c q i r given now'} :
    Sound G σ ρ now ((Cross.opened O W g col M cell ks c q i r given now').apply facts) :=
  sound_when fun ⟨hW, hout, hfold, hcells, hot, len, past, hc, hi, hr, nd, one⟩ => by
    props
    intro pick first second hg
    have size := len ▸ hr
    have answer := second hg _ ok_zero _ (.refl _ _)
    rw [cube_nil, sumT_cons, folded_val (.refl _ _) past size (g := fun a => ext (σ O.ans) [a]) fun a _ => by simp [view_ext]] at answer
    have len' : (ks.map (·.2)).length = O.bits := by rwa [List.length_map]
    obtain ⟨w, hw, same⟩ := unfolded len' (fun a ha => hf _ (hfold a ha)) _ le_rfl (fun a _ => view σ g [a]) (by
      rw [List.take_of_length_le len'.le, Root.has_one one.1 one.2, len', Nat.sub_self]
      exact ⟨by simpa [enc, val_bound, view_basis, hc, add_neg_eq_zero] using answer, cells_close hf past size hc nd hcells hot hi pick (first hg)⟩)
    have whole {u} (hu : O.Has σ [] u) (a ha) : _ = enc (u · a) O.code.len (ext (σ O.z) [0]) := (hu.1 0 a ha).trans (by rw [one.2, sided_zero]; rfl)
    exact value_folded hf past size hW hr (n := 0) hc (by rintro rfl; simp at nd) hw (fun u hu c x _ => hf _ hout _ _ hu.2 hw.2 (fun a ha => (whole hu a ha).symm.trans (whole hw a ha)) c x)
      fun a ha => by simpa only [List.take_of_length_le len'.le] using same _ ha 0 (Nat.two_pow_pos _)
theorem fold_zero : ∀ ks : List E, Bin.fold ks (Bin.fold [] fun _ => 0) 0 = 0 := fun ks => by rw [fold_sum]; simp [Bin.fold]
theorem tossed {O : Root} : ∀ (plan : Halvings) {ks e js}, js.length = plan.bits → O.Ready σ ks e plan → (∀ l ∈ O.tosses ks e js plan, l.Says σ) → O.Unfolds σ ks e (plan.left e) 1 js
  | [], _, _, [], _, _, _ => Lines.unfolds.nil
  | t :: rest, ks, e, js, len, ready, all => by
    obtain ⟨a, b⟩ := all _ (.head _) ready
    have left : (js.drop t.1.length).length = Halvings.bits rest := by simp [len, Halvings.bits]
    have := tossed rest left b fun l m => all l (.tail _ m)
    unfold Root.Unfolds Root.words Root.pair at *
    rw [← js.take_append_drop t.1.length, List.map_append]
    exact Lines.unfolds.append (by rwa [List.length_map, left, mul_one]) (by simpa only [Lines.fold, List.map_append, List.foldl_append, Halvings.left, List.foldl_cons] using this)
theorem lined_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {O W g col M cell plan ks c q i r j given now'} :
    Sound G σ ρ now ((Cross.lined O W g col M cell plan ks c q i r j given now').apply facts) :=
  sound_when fun ⟨hW, ready, all, hcells, hot, len, past, hc, hi, hr, nd, bits, hj, out, ha, ar, hb⟩ => by
    simp only [Props.Holds, List.forall_mem_append]
    props
    intro pick first second third hg
    have size := len ▸ hr
    simp only [List.mem_cons, not_or] at out
    have le : O.code.skip ≤ O.code.len := by omega
    have said (u x) (hx : x < O.more + 1) : Term.val (view σ) (coinsAt (view σ)) (update (fun _ => 0) j x) ⟨1, [r], (.leaf (8 * u + 2), [radix [j, r]]) :: ks.mapIdx fun b k => (.bit k b, [var r])⟩ =
        Bin.fold ((ks.map (·.2)).map (view σ · [0])) (fun a => ext (σ u) [2 ^ O.bits * x + a]) 0 :=
      folded_val (.refl _ _) past size fun a _ => by simp [view_ext, flat, volume, tops, hr, out.2.1, mul_comm x]
    obtain ⟨w, hw, same⟩ := tossed plan (by rw [List.length_map, len, bits]) (hf _ ready).2 (fun l m => hf _ (all l m)) (fun a _ => view σ g [a]) ⟨fun ⟨x, side⟩ y hy => by
      obtain rfl : y = 0 := by omega
      have he := ok_zero.update (v := j) (i := x) (by omega)
      have both := Single.sided_both O.code.skip O.code.len (basis · (O.spots σ x)) (view σ g [·])
      have ahead := Single.sided_ahead le (basis · (O.spots σ x)) (view σ g [·])
      have answer := second hg _ he _ (.refl _ _)
      rw [cube_nil, List.cons_append, sumT_cons, said _ _ x.2] at answer
      by_cases none : O.code.skip = 0
      · cases side
        · simp [none, val_bound, view_basis, hc, add_neg_eq_zero, out.1] at answer
          simpa [Root.pair, none, sided_zero, Lines.fold, Root.spots] using answer
        · simp only [Root.pair, none, sided, cond_true, if_true, List.map_nil]
          exact (fold_zero _).trans (by simp)
      have b2 := hb none
      have b1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero none)
      cases side
      · simp [none, val_bound, view_basis, hc, out.1, b1, b2.symm] at answer
        simp only [Root.pair, cond_false, List.map_nil, Root.spots] at both ahead ⊢
        exact (eq_of_sub_eq_zero (by simp only [Lines.fold, List.foldl_nil, List.foldl_map, comp_apply] at *; linear_combination answer - both + ahead))
      · rw [if_neg none] at third
        have rest := third _ (.head _) hg _ he _ (.refl _ _)
        rw [cube_nil, sumT_cons, said _ _ x.2] at rest
        simp [val_bound, view_basis, b1, b2.symm, add_neg_eq_zero] at rest
        simp only [Root.pair, cond_true, List.map_nil, Root.spots, if_neg none] at ahead ⊢
        exact (eq_of_sub_eq_zero (by simp only [Lines.fold, List.foldl_nil, List.foldl_map, comp_apply] at *; linear_combination rest - ahead)),
      cells_close hf past size (by exact hc) nd hcells hot hi pick (first hg)⟩
    rw [List.length_map, List.length_map, len, mul_one] at hw
    have has : O.Has σ [] w := ⟨fun x => hw.1 (x, false), hw.2⟩
    exact value_folded hf past size hW hr (by dsimp only; omega) ar has (fun u hu => (hf _ ready).1 _ _ _ hu has) fun a ha => same a ha 0 one_pos
end KL.RulesKit
