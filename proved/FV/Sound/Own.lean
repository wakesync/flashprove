-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Own.lean is sound. -/
import FV.Lower.Own
import FV.Sound.Terms
namespace FV.Low.Own
open KL (Claim Var Env Leaves Coins clip mask)
open KL.Klv (Papers)
open KL.Ends (request Request)
open HashCore.F128 (p128)
variable {ν : Values} {k : Known} {σ : Leaves Z} {ρ : Coins Z} {S : Papers}

/-! ## What is handed over -/

/-- The inputs from 4 on, under μ, are these registers under ν. -/
def Gets (μ ν : Values) (rs : List Reg) : Prop := ∀ j r, rs[j]? = some r → μ (4 + j) = ν r
def Good (ν : Values) (σ : Leaves Z) (ρ : Coins Z) (s : Handed) : Prop := ∀ μ, Gets μ ν s.1 → s.2.Holds μ σ ρ

theorem Gets.snoc {μ rs r} (h : Gets μ ν (rs ++ [r])) : Gets μ ν rs ∧ μ (4 + rs.length) = ν r :=
  ⟨fun j _ e => h j _ (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]), h _ _ (by simp)⟩

theorem handLeaf_ok (h : k.Holds ν σ ρ) {s i} (g : Good ν σ ρ s) : (handLeaf k s i).Post ν (Good ν σ ρ) := by
  mb found_ok => leaf there
  split
  · exact .pure fun μ gets => (g μ gets).add (h.leaves there :)
  mb dense_ok (h.leaves there) => q is
  refine .pure fun μ gets => (g μ gets.snoc.1).add ?_
  simpa only [Leaf.Is, gets.snoc.2] using is

theorem handDraw_ok (h : k.Holds ν σ ρ) {s now} (g : Good ν σ ρ s) : (handDraw k s now).Post ν (Good ν σ ρ) := by
  mb found_ok => q there
  refine .pure fun μ gets => ⟨(g μ gets.snoc.1).leaves, fun {m _} e => ?_⟩
  simp only [Std.TreeMap.getElem?_insert, compare_eq_iff_eq] at e
  split_ifs at e with same
  · cases e; subst same; exact ⟨⟨nofun, nofun⟩, by simpa only [gets.snoc.2] using (h.draws there).2⟩
  · exact (g μ gets.snoc.1).draws e

theorem hand_ok (h : k.Holds ν σ ρ) {s terms} (g : Good ν σ ρ s) : (hand S k s terms).Post ν (Good ν σ ρ) :=
  (M.Post.foldlM (fun _ => Good ν σ ρ) g fun _ _ _ _ => handLeaf_ok h).bind fun _ g => .foldlM (fun _ => Good ν σ ρ) g fun _ _ _ _ => handDraw_ok h

/-! ## Own leaves -/

/-- The leaves of someone who has these masks, and these own leaves by key. -/
noncomputable def seen (S : Papers) (σ : Leaves Z) (masks : List UInt8) (own : String → List ℕ → ℤ) : Leaves Z := fun i =>
  if i ∈ mask :: S.own then (if i = mask then KL.readLeaf S.maskShape masks else fun l => (own (KL.Klv.key S i) l : Z)) else σ i

theorem owned_ok (h : k.Holds ν σ ρ) {leaf : String → List ℕ → M Leaf} {own : String → List ℕ → ℤ}
    (each : ∀ key shape, (leaf key shape).Post ν (·.Is ν fun l => (own key l : Z))) : (owned S k leaf).Post ν (·.Holds ν (seen S σ (ν 3).bytes own) ρ) := by
  let x (i : ℕ) : List ℕ → Z := if i = mask then KL.readLeaf S.maskShape (ν 3).bytes else fun l => (own (KL.Klv.key S i) l : Z)
  refine M.Post.foldlM (fun done (k : Known) => k.Holds ν (fun i => if i ∈ done then x i else σ i) ρ) (by simpa using h) fun done i k _ g => .map ?_
  refine M.Post.mono (P := (·.Is ν (x i))) (.ite (fun e => .pure ?_) fun e => ?_) fun _ is => ?_
  · simp only [x, if_pos e]; rfl
  · simpa only [x, if_neg e] using each _ _
  · convert g.set i is using 1
    funext j; by_cases e : j = i <;> simp [e]

theorem zero_is {shape} : (Leaf.unlaid .F shape []).Is ν fun _ => 0 := ⟨funext fun _ => by simp [clip], rfl⟩

theorem clip_congr {shape} {x y : List ℕ → Z} (h : ∀ l, KL.In l shape → x l = y l) : clip shape x = clip shape y :=
  funext fun l => ite_congr rfl (h l) fun _ => rfl

theorem ofRequest_ok {shape code words} {x : List ℕ → Z} (late : 2 ≤ code)
    (h : ∀ l, KL.In l shape → x l = (Op.Client.ofRequest code ((ν 0).nat 0) (ν 1).nats (ν 2).nats words).f (KL.flat shape l)) :
    (ofRequest shape code words).Post ν (·.Is ν x) := .map <| emit_ok.mono fun r e => by
  rw [OpGroup.eval, Op.Client.eval, if_neg (by omega), if_neg (by omega)] at e
  simp only [Leaf.Is, e]; exact clip_congr h

theorem in_one {l n} (h : KL.In l [n]) : ∃ t, t < n + 1 ∧ l = [t] := by
  rcases h with _ | ⟨a, _ | _⟩; exact ⟨_, Nat.lt_succ_of_le a, rfl⟩
@[simp] theorem flat_one (n t) : KL.flat [n] [t] = t := by simp [KL.flat, KL.volume]

theorem spotJob_is {width blocks last high low : ℕ} {g : List ℕ → Z} (size : width * blocks = last + 1)
    (h : ∀ b < blocks, ∀ l < width, (ν high).f b * (if l = (ν low).byte 0 % width then 1 else 0) = g [width * b + l]) :
    (Leaf.unlaid .F [last] [spotJob width blocks high low]).Is ν (KL.clip [last] g) := by
  have wide : 0 < width := Nat.pos_of_mul_pos_right (b := blocks) (by omega)
  have some : 0 < blocks := Nat.pos_of_mul_pos_left (a := width) (by omega)
  have value (x : List ℕ) : total .F ν [spotJob width blocks high low] (x.map Nat.cast) = KL.clip [last] g x := by
    have listed : KL.clip [last] g x = ∑ v ∈ Finset.range (last + 1), if [v] = x then g [v] else 0 := by
      rcases x with _ | ⟨t, _ | _⟩ <;> simp [KL.clip]
    rw [listed, ← size, total_cons, total_nil, add_zero]
    unfold spotJob
    extract_lets b l
    rw [Job.val, Int.cast_one, one_mul]
    refine (KL.sumOver_congr (g := fun e => if [width * e b + e l] = x then g [width * e b + e l] else 0) _ ok_zero fun e he _ => ?_).trans ?_
    · refine if_congr ?_ ?_ rfl
      · rw [← (List.map_injective_iff.2 (Nat.cast_injective (R := ℤ))).eq_iff (b := x)]
        simp [Lin.val_of he]
      · rw [← h _ (Nat.lt_of_le_sub_one some (he b)) _ (Nat.lt_of_le_sub_one wide (he l))]
        simp [Fac.val, Fac.table, Kind.val, Lin.val_var he]
    · simp [KL.sumOver, b, l, Nat.sub_add_cancel wide, Nat.sub_add_cancel some, sum_blocks]
  simp only [Leaf.Is, value]
  exact ⟨clip_congr fun l hl => if_pos hl, trivial⟩

theorem spot_ok {n} {x : List ℕ → Z} (h : ∀ t, x [t] = if t = (ν 0).nat 0 then 1 else 0) : (spot S n).Post ν (·.Is ν x) := by
  unfold spot; extract_lets width
  have small : width ∣ 256 := Nat.gcd_dvd_right ..
  clear_value width
  refine .ite (fun ⟨wide, divides⟩ => ?_) fun _ => ofRequest_ok le_rfl fun l hl => ?_
  · mb emit_ok => block (hb : _ = Val.numbers [(ν 0).nat 0 / width])
    mb emit_ok => high (hh : _ = Val.prime ((List.range ((n + 1) / width)).map fun i => if i = (ν block).nat 0 then 1 else 0))
    mb emit_ok => low (hl : _ = Val.ofBytes [.ofNat ((ν 0).nat 0)])
    refine .pure (spotJob_is (Nat.mul_div_cancel' divides) fun b lt l lt' => ?_)
    generalize (ν 0).nat 0 = slot at *
    have first : (ν high).f b = if b = slot / width then 1 else 0 := by simp [hh, hb, Val.f, Val.nat, lt]
    have second : (ν low).byte 0 = slot % 256 := by simp [hl, Val.byte]
    have both := Nat.div_mod_unique (a := slot) (c := l) (d := b) (b := width) (by omega)
    rw [first, second, h, Nat.mod_mod_of_dvd _ small, ite_zero_mul_ite_zero, one_mul]
    exact if_congr (by omega) rfl rfl
  · obtain ⟨t, lt, rfl⟩ := in_one hl
    rw [Op.Client.ofRequest, if_pos rfl, flat_one, Val.f_table _ (by exact lt), h]

theorem first_eq {x : List Val} {n v} (h : (OpGroup.eval .client 1 x [n]).nats[0]? = some v) : (List.range n).find? (fun v => x.all (·.f v = 0)) = some v := by
  rw [OpGroup.eval, Op.Client.eval, if_neg (by omega), if_pos rfl, Op.Client.first, Val.nats_numbers, ← List.head?_eq_getElem?, Option.head?_toList] at h
  exact h

/-! ## The reply -/

section
variable {slot : ℕ} {prompt output : List ℕ} (seated : Seated S) (valid : Op.Client.Valid slot prompt output (limits S))
include valid

theorem wellFormed : prompt ≠ [] ∧ prompt.headD 0 < S.classes ∧ ∀ word ∈ prompt.tail.length :: output.length :: prompt.tail ++ output, word < 2 ^ 32 := by
  obtain ⟨⟨c, a, b, len, p, o⟩, -⟩ := valid
  refine ⟨by rintro rfl; simp at a, c, fun w hw => ?_⟩
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.length_tail] at hw
  rcases hw with rfl | rfl | hw | hw
  exacts [by omega, by omega, p _ (List.mem_of_mem_tail hw), o _ hw]

theorem valid_from {o : ℕ} (le : o ≤ 32 * (slot % spans S)) (free : S.terms.prompted = none ∨ o = 0) :
    (request prompt output).Valid { S.terms with rows := S.terms.rows - o } := by
  obtain ⟨⟨-, a, b, -⟩, ⟨heat, start, p, q⟩, most, rows, -⟩ := valid
  simp only [limits, List.getD_cons_succ, List.getD_cons_zero] at start p q most rows
  have open' := most
  replace most := most.trans (show (if S.terms.shut = 0 then _ else min _ _) ≤ _ from (ite_le_sup ..).trans (sup_le le_rfl (min_le_left ..)))
  have len : (request prompt output).length = prompt.length - 10 + output.length := by simp [request, Request.length]
  refine ⟨by simp only [request]; omega, by rw [len]; simp only [request]; omega, heat, List.forall_mem_append.2 ⟨p, q⟩, ⟨fun s hs => ?_, fun n hn => ?_⟩, ?_, fun shut => ?_⟩
  · rw [show S.terms.start = some s from hs] at start
    simp only [Request.token, request]
    rw [List.getD_append _ _ _ _ (by simp; omega)]
    simpa using start
  · rw [show S.terms.prompted = some n from hn] at most free
    obtain rfl : o = 0 := by simpa using free
    simp only [Option.elim_some, Nat.sub_zero] at most ⊢; omega
  · dsimp only; split_ifs at rows ⊢ <;> omega
  · rw [if_neg shut] at open'; dsimp only; omega

include seated
theorem ownIn_eq (key l) : (request prompt output).ownIn S.terms S.spans S.room slot key l =
    if key = "number" ∨ l = [] then (request prompt output).own S.terms slot key l
    else if 32 * (slot % spans S) ≤ l.headD 0 then (request prompt output).own S.terms slot key ((l.headD 0 - 32 * (slot % spans S)) :: l.tail) else 0 := by
  have fits := valid_from valid le_rfl (seated.2.imp_right fun h => by simp [h, Nat.mod_one])
  have low := valid.2.2.2.2
  simp only [limits, List.getD_cons_succ, List.getD_cons_zero] at low
  have : (request prompt output).ownIn S.terms S.spans S.room slot key l = (request prompt output).ownAt S.terms (spans S) slot key l := by
    by_cases z : S.spans = 0
    · rw [if_pos z] at low
      simp only [Request.ownIn, KL.Ends.seated, spans, if_pos (And.intro z (seated.1.1 z)), if_pos z, low.not_ge, and_false, if_false]
    · have room : S.room = #[] := not_not.1 (mt seated.1.2 z)
      simp [Request.ownIn, KL.Ends.seated, spans, z, room]
  rw [this]; exact if_neg fun h => h.2 fits
end

theorem noiseJob_is {m : Tensor} {top blocks last : ℕ} {g : List ℕ → Z} (size : m.depth * blocks = last + 1)
    (h : ∀ t h l, m.entry ν t h l = g [t, m.depth * h + l]) : (Leaf.unlaid .F [top, last] [noiseJob m top blocks]).Is ν (KL.clip [top, last] g) := by
  have wide : 0 < m.depth := Nat.pos_of_mul_pos_right (b := blocks) (by omega)
  have some : 0 < blocks := Nat.pos_of_mul_pos_left (a := m.depth) (by omega)
  have value (x : List ℕ) : total .F ν [noiseJob m top blocks] (x.map Nat.cast) = KL.clip [top, last] g x := by
    have listed : KL.clip [top, last] g x = ∑ t ∈ Finset.range (top + 1), ∑ v ∈ Finset.range (last + 1), if [t, v] = x then g [t, v] else 0 := by
      rcases x with _ | ⟨t, _ | ⟨v, _ | _⟩⟩ <;> simp [KL.clip, ite_and]
    rw [listed, ← size, total_cons, total_nil, add_zero]
    unfold noiseJob
    extract_lets t b l
    rw [Job.val, Int.cast_one, one_mul]
    refine (KL.sumOver_congr (g := fun e => if [e t, m.depth * e b + e l] = x then g [e t, m.depth * e b + e l] else 0) _ ok_zero fun e he _ => ?_).trans ?_
    · refine if_congr ?_ ?_ rfl
      · rw [← (List.map_injective_iff.2 (Nat.cast_injective (R := ℤ))).eq_iff (b := x)]
        simp [Lin.val_of he, Lin.val_var he]
      · simp [Fac.val, Kind.val, Lin.val_var he, h]
    · simp [KL.sumOver, t, b, l, Nat.sub_add_cancel wide, Nat.sub_add_cancel some, sum_blocks]
  simp only [Leaf.Is, value]
  exact ⟨clip_congr fun l hl => if_pos hl, trivial⟩

theorem clientLeaf_ok {width} (seated : Seated S) (valid : Op.Client.Valid ((ν 0).nat 0) (ν 1).nats (ν 2).nats (limits S)) (key shape) :
    (clientLeaf S width key shape).Post ν (·.Is ν fun l => ((request (ν 1).nats (ν 2).nats).ownIn S.terms S.spans S.room ((ν 0).nat 0) key l : Z)) := by
  simp only [ownIn_eq seated valid]
  unfold clientLeaf
  refine .ite (fun e => .pure ?_) fun _ => ?_
  · convert zero_is using 2
    rcases e with rfl | rfl | rfl <;> simp [Request.own]
  split
  · refine .ite ?_ fun _ => .ite ?_ fun _ => .throw <;> rintro rfl <;> refine ofRequest_ok (by omega) ?_ <;> rintro _ ⟨⟩ <;>
      simp [Request.own, Op.Client.ofRequest, Val.f, KL.flat]
  · refine .ite ?_ fun _ => .ite (fun e => ofRequest_ok (by omega) fun l hl => ?_) fun _ => .throw
    · rintro rfl; exact spot_ok fun t => by simp [Request.own]
    · obtain ⟨t, lt, rfl⟩ := in_one hl
      rw [Op.Client.ofRequest, if_neg (c := 6 = 2) (by omega), if_neg (c := 6 = 3) (by omega), if_neg (c := 6 = 4) (by omega), if_neg (c := 6 = 5) (by omega),
        if_neg (c := 6 = 7) (by omega), if_neg (c := 6 = 8) (by omega), flat_one, Val.f_table _ (by exact lt)]
      simp only [rowKeys, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | rfl | rfl | rfl | rfl <;> simp [Request.own, Op.Client.shifted, Op.Client.entry, rowKeys, Request.closer]
  · refine .ite ?_ fun _ => .throw
    rintro ⟨rfl, heats, divides⟩
    refine .pure (noiseJob_is (Nat.mul_div_cancel' divides) fun t h l => congrArg Int.cast ?_)
    simp [noise, Request.own, Request.dealt, heats, Op.Noise.entry, ite_and]
  · exact .throw

theorem client_ok (h : k.Holds ν σ ρ) {mine} : (client S mine k).Post ν fun r => ∀ v, (ν r).nats[0]? = some v →
    Op.Client.Valid ((ν 0).nat 0) (ν 1).nats (ν 2).nats (limits S) ∧
      ∀ c ∈ mine, c.check (seen S σ (ν 3).bytes ((request (ν 1).nats (ν 2).nats).ownIn S.terms S.spans S.room ((ν 0).nat 0))) ρ := by
  mb need_ok => _ seated
  mb M.Post.self => k' made
  mb emit_ok => t flag
  mb M.Post.mapM (R := fun (c : Claim) r => ∀ σ, k'.Holds ν σ ρ → (ν r).f 0 = 0 → c.check σ ρ) (fun c _ => by
    mb M.Post.self => q got
    mb need_ok => _ one
    exact .pure fun σ g z => ((residual_ok g).out got).2 fun i hi => by rwa [show i = 0 by omega]) => rs each
  refine emit_ok.mono fun r e v hv => ?_
  have found := first_eq (e ▸ hv)
  obtain rfl : v = 0 := by simpa using List.mem_of_find?_eq_some found
  have zeros := List.find?_some found
  simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map] at zeros
  have valid : Op.Client.Valid ((ν 0).nat 0) (ν 1).nats (ν 2).nats (limits S) := by
    by_contra no
    have := zeros.1
    simp [flag, OpGroup.eval, Op.Client.eval, Op.Client.ofRequest, no, Val.f] at this
  have holds := (owned_ok h (clientLeaf_ok seated valid)).out made
  refine ⟨valid, ?_⟩
  replace zeros := zeros.2; clear e found made
  induction each with
  | nil => simp
  | cons a _ ih => exact List.forall_mem_cons.2 ⟨a _ holds (zeros _ (by simp)), ih fun r hr => zeros r (by simp [hr])⟩

/-! ## The bits -/

theorem openerLeaf_ok (key shape) : (openerLeaf S key shape).Post ν (·.Is ν fun l => (KL.Ends.unveilOwn ((ν 0).nat 0) 0 key l : Z)) := by
  unfold openerLeaf
  refine .ite ?_ fun e => .pure ?_
  · rintro rfl; split
    exacts [spot_ok fun t => by simp [KL.Ends.unveilOwn], .throw]
  · convert zero_is using 2; simp [KL.Ends.unveilOwn, e]

theorem val_tried {told : ℕ} {v : Var} {t : KL.Term} (free : v ∉ t.bound) (plain : ∀ f ∈ t.fs, f.1 ≠ .power told) (x : List ℕ → Z) (e : Env) :
    (tried told v t).val (Function.update σ told x) ρ e = t.val (Function.update σ told fun _ => x [e v]) ρ e := by
  refine congrArg ((t.coef : Z) * ·) (KL.sumOver_ext _ _ fun e' same => ?_)
  simp only [tried, KL.prodF, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun f hf => ?_)
  have := plain f hf
  obtain ⟨h, args⟩ := f
  by_cases l : h = .leaf told
  · simp [l, KL.Head.val, KL.var, KL.Aff.val, same v free]
  · simp only [Function.comp, if_neg l]
    cases h <;> simp_all [KL.Head.val]

theorem sumT_forOpener {τ : Leaves Z} (zero : ∀ i ∈ S.own, i ≠ mask ∧ i ≠ S.told ∧ KL.Klv.key S i ≠ "reveal" → τ i = 0) (e terms) :
    KL.sumT τ e (forOpener S terms) ρ = KL.sumT τ e terms ρ := by
  unfold forOpener KL.sumT
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filter_cons]; split_ifs with c
    · rw [List.map_cons, List.sum_cons, ih]; rfl
    · obtain ⟨i, own, other, f, hf, reads⟩ := not_not.1 (mt decide_eq_true c)
      have : KL.prodF τ ρ t.fs = fun _ => 0 := funext fun e => List.prod_eq_zero (List.mem_map.2 ⟨f, hf, by simp [reads, KL.Head.val, zero i own other]⟩)
      rw [ih, List.map_cons, List.sum_cons, KL.Term.val, this, KL.sumOver_zero, mul_zero, zero_add]

theorem misses_ok {x : List ℕ → Z} (h : k.Holds ν (Function.update σ S.told x) ρ)
    (zero : ∀ i ∈ S.own, i ≠ mask ∧ i ≠ S.told ∧ KL.Klv.key S i ≠ "reveal" → σ i = 0) (c : Claim) :
    (misses S k c).Post ν fun r => ∀ v < S.verdicts, decide ((ν r).f v = 0) = c.check (Function.update σ S.told fun _ => x [v]) ρ := by
  unfold misses; extract_lets u
  have top : u.top = S.verdicts - 1 := rfl
  clear_value u
  mb need_ok => _ closed
  mb define_ok h => leaf is
  mb dense_ok is => q table
  mb need_ok => _ shape
  refine .pure fun v lt => ?_
  have box : KL.In [v] [S.verdicts - 1] := .cons (by omega) .nil
  have entry := congrFun table [v]
  simp only [KL.bodyVal, shape, KL.tops, List.map_cons, List.map_nil, top, clip, if_pos box, flat_one, KL.cube] at entry
  have none : c.terms.flatMap KL.Term.free = [] := List.flatMap_eq_nil_iff.2 fun t ht => (closed t ht).1
  simp only [Claim.check, none, List.dedup_nil, KL.tops, List.map_nil, KL.box, List.all_cons, List.all_nil, Bool.and_true, ← entry, decide_eq_decide]
  rw [← sumT_forOpener (S := S) (fun i a b => (Function.update_of_ne b.2.1 ..).trans (zero i a b)) _ c.terms]
  refine Eq.congr_left (KL.sumT_map _ _ fun t ht => ?_)
  obtain ⟨free, bound, plain⟩ := closed t (List.mem_of_mem_filter ht)
  rw [val_tried bound plain, show KL.envAt [u] [v] u = v by simp [KL.envAt]]
  exact t.val_env (by simp [free])

theorem opener_ok (h : k.Holds ν σ ρ) {mine} : (opener S mine k).Post ν fun r => S.told ∈ S.own ∧ S.told ≠ mask ∧ ∀ v, (ν r).nats[0]? = some v →
    (List.range S.verdicts).find? (fun v : ℕ => mine.all
      (·.check (Function.update (seen S σ (ν 3).bytes (KL.Ends.unveilOwn ((ν 0).nat 0) 0)) S.told fun _ => (v : Z)) ρ)) = some v := by
  mb need_ok => _ ⟨own, other, -, -⟩
  mb owned_ok h openerLeaf_ok => k' holds
  mb const_ok => all entries
  mb M.Post.mapM (fun c _ => misses_ok (holds.set S.told (leaf := .table [S.verdicts - 1] all) rfl)
    (fun i a b => funext fun _ => by simp [seen, a, b.1, b.2.2, KL.Ends.unveilOwn]) c) => rs each
  refine emit_ok.mono fun r e => ⟨own, other, fun v hv => ?_⟩
  refine Eq.trans (List.find?_congr fun w hw => ?_) (first_eq (e ▸ hv))
  have lt := List.mem_range.1 hw
  have entry : clip [S.verdicts - 1] (fun l => (ν all).f (KL.flat [S.verdicts - 1] l)) [w] = (w : Z) := by
    rw [clip, if_pos (.cons (by omega) .nil), flat_one]
    simpa [lt, Base.ofWord] using entries w (by simpa using lt)
  clear e
  induction each with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.all_cons, List.all_cons, ih, a w lt, entry]
end FV.Low.Own
