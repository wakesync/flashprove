-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Enforce.lean. -/
import KL.Inv
import KL.Argued
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {G : Ground p} {cfg : Config} {z z' : State} {m : Move} {data σ σ' τ mine : Leaves (ZMod p)} {ρ ρ' : Coins (ZMod p)} {now : ℕ}
  {clients : List (Leaves (ZMod p))} {counts : List ℕ}

variable (G cfg z data σ ρ clients) in
/-- The invariant: live claims fail, lucky facts are true, and for every client each side leads to one of its goals. -/
structure Good : Prop extends Sure G cfg z data σ ρ where
  fail : ∀ c ∈ z.live, ¬ c.Holds σ ρ z.now
  lucky : ∀ f ∈ z.lucky, f.Says G σ ρ
  leads : ∀ mine ∈ clients, ∀ s ∈ z.sides, s.todo.Holds G (withOwn cfg σ mine) ρ z.now → ∃ g ∈ s.goals, g.Holds G (withOwn cfg σ mine) ρ z.now

theorem Good.congr (t : Good G cfg z data σ ρ clients) (hσ : ∀ i ∈ z.ids, σ' i = σ i) : Good G cfg z data σ' ρ clients :=
  ⟨t.toSure.congr (fun i hi _ => hσ i hi) (.refl _ _), fun c hc h => t.fail c hc ((c.holds_congr fun i hi => hσ i (t.live c hc i hi).1).1 h),
    fun f hf => t.toTidy.still (List.mem_append_right _ hf) (t.lucky f hf) (fun i hi _ => hσ i hi) (.refl _ _), fun mine hm s hs h =>
    (t.leads mine hm s hs ((s.todo.congr fun i hi => withOwn_congr (hσ i ((t.sides s hs).1 hi)) _).1 h)).imp fun g hg =>
      ⟨hg.1, (g.congr fun i hi => withOwn_congr (hσ i ((t.sides s hs).2 g hg.1 hi)) _).2 hg.2⟩⟩

theorem holds_times {c : Claim} {x : ℕ} (h0 : σ x [] ≠ 0) (h : Claim.Holds σ ρ now ⟨c.pending, c.terms.map (Term.times (leaf x []) 1)⟩) : c.Holds σ ρ now := by
  intro e he r hr
  have := h e he r hr
  rw [times_inside, cube_inside _ _ _ (by simp [Term.vars, varsOf, leaf]) (by simp [names, leaf, Head.names])] at this
  simpa [sumOver, prodF, leaf, Head.val, h0] using this
theorem some_chosen {b : List ℕ} (h : Claim.Holds σ ρ now ⟨[], ⟨-1, [], []⟩ :: b.map fun x => one (leaf x [])⟩) : ∃ x ∈ b, σ x [] ≠ 0 := by
  by_contra! no
  have := h _ ok_zero ρ (.refl _ _)
  rw [cube, sumT, List.map_cons, List.sum_cons, List.sum_eq_zero] at this
  · simp [Term.val, sumOver, prodF] at this
  · simpa [Term.val, sumOver, prodF, one, leaf, Head.val] using no
theorem holds_pull {i l q} {ds : List Debt} (h : pull i l = some q) : Props.Holds G σ ρ now ⟨l, ds⟩ ↔ Props.Holds G σ ρ now ⟨q.1 :: q.2, ds⟩ := by
  simp only [Props.Holds, (pull_perm h).mem_iff]

/-- Every move but a draw keeps the invariant. -/
theorem Good.steps (t : Good G cfg z data σ ρ clients) (one : cfg.book.OneSetting G data) (h : Steps cfg z m z') (n : Next G σ σ' ρ ρ z.now m)
    (still : z'.now = z.now) (right : ∀ d P, m = .trust d P → ∀ mine ∈ clients, ∀ s ∈ z.sides[d]?, P.Holds G (withOwn cfg σ' mine) ρ z.now → s.todo.Holds G (withOwn cfg σ' mine) ρ z.now) : Good G cfg z' data σ' ρ clients := by
  have u := t.congr (n.old h).1
  have rest {i q} (hq : pull i z.live = some q) (stay : Bool) : ∀ c ∈ if stay then z.live else q.2, ¬ c.Holds σ' ρ z.now := fun c a => by
    split at a; exacts [u.fail c a, u.fail c ((pull_sub hq).2 a)]
  refine ⟨t.toSure.steps one h n, ?_, ?_, fun mine hm => ?_⟩
  · cases h <;> try exact u.fail
    case draw => simp at still
    case drop hq => exact rest hq _
    case live hq hx _ => exact List.forall_mem_cons.2 ⟨fun a => u.fail _ (pull_sub hq).1 (Step.sound hx u.holds.1 u.fail a), rest hq _⟩
    case invert defs past =>
      refine List.forall_mem_cons.2 ⟨fun a => ?_, u.fail⟩
      simpa [leaf, show σ' _ [] = 0 from RulesKit.holds_zero.1 a _ ok_zero] using inverse_holds u.units (fun c a => u.holds.1 c (defs a)) past _ ok_zero ρ (.refl _ _)
    case born k h0 hn =>
      refine List.forall_mem_cons.2 ⟨fun a => ?_, u.fail⟩
      have : (k : ZMod p) = 0 := by simpa [cube, sumT, Term.val, sumOver, prodF] using a _ ok_zero ρ (.refl _ _)
      have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff _ _).1 this)
      have := Big.low (p := p); omega
  · cases h <;> try exact u.lucky
    simp at still
  · have v := u.toSure.withOwn mine
    have set {d s s'} (hs : z.sides[d]? = some s) (g : s'.todo.Holds G (withOwn cfg σ' mine) ρ z.now → s.todo.Holds G (withOwn cfg σ' mine) ρ z.now ∧
        ∀ g ∈ s.goals, g.Holds G (withOwn cfg σ' mine) ρ z.now → ∃ g ∈ s'.goals, g.Holds G (withOwn cfg σ' mine) ρ z.now) :
        ∀ s ∈ z.sides.set d s', s.todo.Holds G (withOwn cfg σ' mine) ρ z.now → ∃ g ∈ s.goals, g.Holds G (withOwn cfg σ' mine) ρ z.now := fun w hw =>
      (List.mem_or_eq_of_mem_set hw).elim (u.leads mine hm w) fun e a => by
        subst e; obtain ⟨x, b, c⟩ := u.leads mine hm s (List.mem_of_getElem? hs) (g a).1; exact (g a).2 x b c
    cases h <;> try exact u.leads mine hm
    case draw => simp at still
    case assert hs _ =>
      refine set hs fun a => ⟨(Props.holds_add.1 a).2, fun g b c => ?_⟩
      dsimp only; split
      exacts [⟨_, List.mem_map_of_mem b, Props.holds_add.2 ⟨(Props.holds_add.1 a).1, c⟩⟩, ⟨g, b, c⟩]
    case pay hs hr paid _ =>
      refine set hs fun a => ⟨a.without (Props.holds_add.2 ⟨Rule.sound hr one v.based (fun f b => ⟨?_, (t.facts f b).2⟩)
        ((Props.holds_add.2 ⟨a, v.holds⟩).sub paid), v.holds⟩), fun g b c => ⟨g, b, c⟩⟩
      exact u.toTidy.still b ((List.mem_append.1 b).elim (u.facts_say f) (u.lucky f)) (fun _ _ h => if_neg h) (.refl _ _)
    case claim hs hq hx _ =>
      refine set hs fun a => ⟨(holds_pull hq).2 ⟨?_, a.2⟩, fun g b c => ⟨g, b, c⟩⟩
      have a := List.forall_mem_cons.1 a.1
      exact List.forall_mem_cons.2 ⟨Step.sound hx (List.forall_mem_append.2 ⟨v.holds.1, a.2⟩)
        (fun c b d => u.fail c b ((c.holds_congr (withOwn_clean (u.live c b) mine)).1 d)) a.1, a.2⟩
    case merge hs ha hb hc _ =>
      refine set hs fun a => ⟨(holds_pull ha).2 ⟨?_, a.2⟩, fun g b c => ⟨g, b, c⟩⟩
      have b := List.forall_mem_cons.1 a.1
      have c := (merge_sound hc).1 b.1
      exact List.forall_mem_cons.2 ⟨c.1, ((holds_pull hb).2 ⟨List.forall_mem_cons.2 ⟨c.2, b.2⟩, a.2⟩).1⟩
    case trust hs _ => exact set hs fun a => ⟨right _ _ rfl mine hm _ hs a, fun g b c => ⟨g, b, c⟩⟩
    case first => exact fun s a => u.leads mine hm s (List.mem_of_mem_take a)
    case choose b common len _ _ all =>
      refine List.forall_mem_singleton.2 fun a => ?_
      obtain ⟨x, hx, h0⟩ := some_chosen (a.1 _ (List.mem_cons_self ..))
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hs := List.getElem_mem (len ▸ hj : j < z.sides.length)
      have hz : (b[j], z.sides[j]'(len ▸ hj)) ∈ b.zip z.sides := List.mem_iff_getElem.2 ⟨j, by simp [← len, hj], by simp⟩
      refine (u.leads mine hm _ hs ⟨fun c hc => ?_, fun d hd => a.2 d (List.mem_dedup.2 (List.mem_flatMap_of_mem hs hd))⟩).imp fun _ => .imp_left (List.mem_flatMap_of_mem hs)
      by_cases e : c ∈ common
      · exact a.1 c (by simp [e])
      · exact holds_times h0 (a.1 _ (List.mem_append_right _ (List.mem_flatMap_of_mem hz (List.mem_map_of_mem (List.mem_filter.2 ⟨hc, by simpa using e⟩)))))

/-! ## A draw -/

theorem Pr_degs {α : Type} (l : List α) (E : α → Raw → Prop) (d : α → ℕ) (h : ∀ a ∈ l, Pr counts (E a) ≤ up (slack * d a / p)) :
    Pr counts (fun raw => ∃ a ∈ l, E a raw) ≤ up (slack * (l.map d).sum / p) := by
  refine (Pr_list l E _ h).trans (up_mono (le_of_eq ?_))
  clear h; induction l <;> simp_all [mul_add, add_div]
theorem Pr_deg_or {E E' : Raw → Prop} {d d' : ℕ} (h : Pr counts E ≤ up (slack * d / p)) (h' : Pr counts E' ≤ up (slack * d' / p)) :
    Pr counts (fun raw => E raw ∨ E' raw) ≤ up (slack * (d + d' : ℕ) / p) :=
  (Pr_or _ _).trans ((add_le_add h h').trans (by rw [← up_add, Nat.cast_add, mul_add, add_div]))
theorem deg_mono {d d' : ℕ} (h : d ≤ d') : up (slack * d / p) ≤ up (slack * d' / p) := up_mono (by gcongr)
variable (σ ρ now) in
/-- Not all of the claims held, and now all do. -/
def Turns (cs : List Claim) (raw : Raw) : Prop := (∀ c ∈ cs, c.Holds σ (drawAt ρ now (coinsOf p raw)) (now + 1)) ∧ ¬ ∀ c ∈ cs, c.Holds σ ρ now
theorem Pr_turns {cs : List Claim} (few : counts.sum ≤ 2 ^ 60) (hc : ∀ c ∈ cs, c.covered now counts) :
    Pr counts (Turns σ ρ now cs) ≤ up (slack * most (cs.map (·.deg now)) / p) := Pr_unless fun h => by
  push Not at h
  obtain ⟨c, a, b⟩ := h
  exact (Pr_mono fun _ h => h c a).trans ((draw_claim b (hc c a) few).trans (deg_mono (le_foldr_max (List.mem_map_of_mem a))))
theorem twin_false {a b : Claim} (h : a.twin now b) (no : ¬ a.Holds σ ρ now) {x} (yes : a.Holds σ (drawAt ρ now x) (now + 1)) : ¬ b.Holds σ ρ now := fun H => no fun e he r hr => by
  obtain ⟨pa, pb, -, same⟩ := of_decide_eq_true h
  generalize List.zip _ _ = pairs at same
  have cut (c : Claim) {r r' : Coins (ZMod p)} (g : Ext now r r') : sumT σ e c.terms r - sumT σ e (c.warm now) r = sumT σ e c.terms r' - sumT σ e (c.warm now) r' := by
    simp only [← sumT_perm (List.filter_append_perm (fun t => ∃ k ∈ names [t], now ≤ k.1) c.terms), sumT_append, Claim.warm, add_sub_cancel_left]
    refine sumT_congr _ (fun _ _ => rfl) (fun k hk => (g k ?_).symm) fun _ _ _ _ => rfl
    obtain ⟨t, ht, f, u, v⟩ := mem_names.1 hk
    by_contra w
    exact absurd (List.mem_filter.1 ht).2 (by simpa using ⟨k.1, ⟨k.2, mem_names.2 ⟨t, by simp, f, u, v⟩⟩, not_lt.1 w⟩)
  have flat (r) (hr : Ext now ρ r) : sumT σ e (a.warm now) r = sumT σ e (b.warm now) ρ - sumT σ e b.terms ρ := by
    have g : Ext now ρ fun k => r (if k.1 < now then k else (pairs.lookup k).getD k) := fun k hk => by simp only [if_pos hk, hr k hk]
    have := H e he _ g
    rw [pb, cube_nil] at this
    rw [← neg_sub, cut b g, this, zero_sub, neg_neg, same]
    refine sumT_map _ _ fun t _ => congrArg _ (congrFun (congrArg _ (funext fun e => ?_)) _)
    simp only [prodF, List.map_map]
    exact congrArg _ (List.map_congr_left fun ⟨f, _⟩ _ => by cases f <;> rfl)
  have := yes e he _ (.refl _ _)
  rw [pa, cube_nil] at this ⊢
  linear_combination this + cut a (.drawAt (ρ := ρ) x) - cut a hr + flat r hr - flat _ (.drawAt x)
theorem Pr_charge {cs : List Claim} {q : Claim → Bool} {l : List (Leaves (ZMod p))} {n} (many : l.length ≤ n) (few : counts.sum ≤ 2 ^ 60) (hc : ∀ c ∈ cs, c.covered now counts) :
    Pr counts (fun raw => ∃ mine ∈ l, Turns (withOwn cfg σ mine) ρ now (cs.filter fun c => !c.shared cfg && q c) raw) ≤
      up (slack * charge now n ((cs.filter fun c => c.deg now ≠ 0 ∧ ¬ c.shared cfg).filter q) / p) := by
  unfold charge
  generalize hw : (cs.filter fun c => c.deg now ≠ 0 ∧ ¬ c.shared cfg).filter q = warm
  generalize hd : most ((warm.filter fun a => !warm.any (a.twin now)).map (·.deg now)) = d
  generalize hD : most (warm.map (·.deg now)) = D
  have mem c : c ∈ warm ↔ c.deg now ≠ 0 ∧ c ∈ cs.filter fun c => !c.shared cfg && q c := by simp [← hw]; tauto
  refine (Pr_list l _ (fun _ => slack * (d / p + D / p * (D / p))) fun mine _ => Pr_unless fun h => ?_).trans (up_mono ?_)
  · push Not at h
    obtain ⟨c, a, b⟩ := h
    have one := (Pr_mono fun _ (h : ∀ c ∈ cs.filter fun c => !c.shared cfg && q c, _) => h c a).trans (draw_claim b (hc c (List.mem_filter.1 a).1) few)
    by_cases zero : c.deg now = 0
    · exact one.trans (up_mono (by simp [zero]))
    by_cases two : warm.any (c.twin now)
    · obtain ⟨c', a', twin⟩ := List.any_eq_true.1 two
      have le {c} (a : c ∈ warm) : c.deg now ≤ D := hD ▸ le_foldr_max (List.mem_map_of_mem a)
      have m := ((mem _).1 a').2
      by_cases b' : c'.Holds (withOwn cfg σ mine) ρ now
      · exact (Pr_mono fun _ h => twin_false twin b (h c a) b').trans (Pr_false.trans_le zero_le)
      refine (Pr_mono fun _ h => ⟨h c a, h c' m⟩).trans ((draw_both b b' (hc c (List.mem_filter.1 a).1) (hc c' (List.mem_filter.1 m).1) few (of_decide_eq_true twin).2.2.1).trans (up_mono ?_))
      refine mul_le_mul_right (le_add_left ?_) _
      gcongr; exacts [le ((mem _).2 ⟨zero, a⟩), le a']
    · refine one.trans (up_mono ?_)
      rw [mul_div_assoc]
      refine mul_le_mul_right (le_add_right ?_) _
      gcongr; exact hd ▸ le_foldr_max (List.mem_map_of_mem (List.mem_filter.2 ⟨(mem _).2 ⟨zero, a⟩, by simpa using two⟩))
  · have low := Big.low (p := p)
    have : n * D ^ 2 ≤ (n * D ^ 2 + (2 ^ 127 - 1)) / 2 ^ 127 * p := le_trans (by omega) (Nat.mul_le_mul_left _ (show 2 ^ 127 ≤ p by omega))
    generalize (n * D ^ 2 + (2 ^ 127 - 1)) / 2 ^ 127 = u at this
    have pos : (0 : ℚ≥0) < p := by exact_mod_cast (by omega : 0 < p)
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_left_comm, mul_div_assoc, Nat.cast_add, add_div, mul_add (l.length : ℚ≥0), Nat.cast_mul, mul_div_assoc]
    gcongr
    rw [div_mul_div_comm, ← mul_div_assoc, div_le_div_iff₀ (by positivity) pos, ← mul_assoc _ (p : ℚ≥0)]
    exact mul_le_mul_left (by exact_mod_cast le_trans (by rw [sq]; gcongr) this) _

theorem mute_holds {q} {c : Claim} (h : c.mute q) (zero : ∀ i ∈ q, σ i = 0) {now} : c.Holds σ ρ now := fun e _ r _ => by
  have : sumT σ e c.terms = fun _ => 0 := funext fun r => List.sum_eq_zero (List.forall_mem_map.2 fun t a => by
    obtain ⟨⟨f, args⟩, b, d⟩ := List.any_eq_true.1 (List.all_eq_true.1 h t a)
    cases f <;> try cases d
    have : prodF σ r t.fs = fun _ => 0 := funext fun e => List.prod_eq_zero (List.mem_map.2 ⟨_, b, by simp [Head.val, zero _ (of_decide_eq_true d)]⟩)
    rw [Term.val, this, sumOver_zero, mul_zero])
  rw [this, cube_zero]
theorem Good.draw {work made watch} (t : Good G cfg z data σ ρ clients) (one : cfg.book.OneSetting G data) (hp : cfg.p = p) (far : Certified G cfg.certs)
    (many : Holders cfg clients) (h : Steps cfg z (.draw work counts made watch) z') {E : Raw → Prop} (more : Pr counts (¬ E ·) ≤ up (charged watch)) :
    Pr counts (fun raw => ¬ (Good G cfg z' data (make G raw made σ) (drawAt ρ z.now (coinsOf p raw)) clients ∧ E raw)) ≤ up (drawErr cfg z counts made watch) := by
  have sure raw := t.toSure.steps one h ⟨raw, rfl, rfl⟩
  cases h with | draw _ few apart new may covered =>
  have cov s (hs : s ∈ z.sides) q c (hc : c ∈ s.todo.claims.filter q) := covered c (List.mem_append_right _ (List.mem_flatMap_of_mem hs (List.mem_filter.1 hc).1))
  have a := Pr_degs z.live _ _ fun c hc => draw_claim (t.fail c hc) (covered c (List.mem_append_left _ hc)) few
  obtain ⟨A, B, rfl, many, many', hA, hB⟩ := many
  have kind {l : List (Leaves (ZMod p))} {n} (many : l.length ≤ n) (q) s (hs : s ∈ z.sides) := Pr_charge (cfg := cfg) (σ := σ) (ρ := ρ) (q := (!·.mute q)) many few
    fun c hc => covered c (List.mem_append_right _ (List.mem_flatMap_of_mem (f := (·.todo.claims)) hs hc))
  have b := Pr_degs z.sides _ _ fun s hs => Pr_deg_or (Pr_turns (σ := σ) (ρ := ρ) few (cov s hs (·.shared cfg))) (Pr_deg_or (kind many cfg.mute.1 s hs) (kind many' cfg.mute.2 s hs))
  have c := Pr_list (counts := counts) watch (fun f raw => ¬ f.Says G (make G raw made σ) (drawAt ρ z.now (coinsOf p raw)))
    (fun f => if f matches .charge .. then 0 else (watchErr cfg z counts made f).getD 0) fun f hf => by
      obtain ⟨err, he⟩ := Option.isSome_iff_exists.1 (may f hf)
      cases f
      case charge => exact (Pr_mono fun _ h => h trivial).trans (Pr_false.trans_le zero_le)
      all_goals simpa [he] using watch_bound hp far few new t.lucky he
  have sum : (watch.map fun f => if f matches .charge .. then 0 else (watchErr cfg z counts made f).getD 0).sum + charged watch = (watch.map fun f => (watchErr cfg z counts made f).getD 0).sum := by
    rw [charged, ← List.sum_map_add]; exact congrArg _ (List.map_congr_left fun f _ => by cases f <;> first | exact zero_add _ | exact add_zero _)
  refine (Pr_mono fun raw => ?_).trans ((Pr_or _ _).trans ((add_le_add ((Pr_or _ _).trans (add_le_add (Pr_deg_or a b) c)) more).trans (by rw [← up_add, ← up_add, add_assoc, sum, drawErr, hp]; rfl)))
  clear a b c
  contrapose!
  rintro ⟨⟨⟨a, b⟩, c⟩, e⟩
  refine ⟨?_, e⟩
  have old := make_fixed (G := G) (σ := σ) (fun q hq => (new q hq).1) raw
  refine ⟨sure raw, fun c hc d => a c hc ((c.holds_congr fun i hi => old i (t.live c hc i hi).1).1 d), List.forall_mem_append.2 ⟨c, fun f hf =>
    t.toTidy.still (List.mem_append_right _ hf) (t.lucky f hf) (fun i hi _ => old i hi) (.drawAt _)⟩, fun mine hm s hs d => ?_⟩
  have d := (s.todo.congr fun i hi => withOwn_congr (old i ((t.sides s hs).1 hi)) mine).1 d
  have same {c : Claim} (hc : c.shared cfg) {ρ now} : c.Holds (withOwn cfg σ mine) ρ now ↔ c.Holds σ ρ now := c.holds_congr fun i hi => if_neg (of_decide_eq_true hc i hi)
  refine (t.leads mine hm s hs ⟨fun c hc => ?_, d.2⟩).imp fun g ⟨hg, e⟩ =>
    ⟨hg, e.later (fun i hi => withOwn_congr (old i ((t.sides s hs).2 g hg hi)) _) (.drawAt _) z.now.le_succ⟩
  simp only [Turns, not_and, not_not, List.mem_filter] at b
  by_cases e : c.shared cfg
  · exact (same e).2 ((b s hs).1 (fun c hc => (same hc.2).1 (d.1 c hc.1)) c ⟨hc, e⟩)
  · have fin q (zero : ∀ i ∈ q, i ∈ cfg.own ∧ mine i = 0) (h : c.mute q = false → c.Holds (withOwn cfg σ mine) ρ z.now) : c.Holds (withOwn cfg σ mine) ρ z.now := by
      cases m : c.mute q; exacts [h m, mute_holds m fun i a => (if_pos (zero i a).1).trans (zero i a).2]
    exact (List.mem_append.1 hm).elim (fun x => fin _ (hA _ x) fun m => (b s hs).2.1 mine x (fun c hc => d.1 c hc.1) c ⟨hc, by simp [e, m]⟩)
      fun x => fin _ (hB _ x) fun m => (b s hs).2.2 mine x (fun c hc => d.1 c hc.1) c ⟨hc, by simp [e, m]⟩

/-! ## The schedule -/

variable (z σ) in
/-- The committed leaves are what the oracles hold. -/
def Stored (oracles : List (ℕ × Oracle)) : Prop := ∀ f ∈ z.oracles, ∃ word, oracles.lookup f = some word ∧ ∀ a b, (f, [a, b]) ∈ z.fixed → σ f = oracleAt (width f) (a + 1) (b + 1) word
theorem Stored.old {oracles} (h : Stored z σ oracles) (t : Tidy cfg z) (s : Steps cfg z m z') (n : Next G σ σ' ρ ρ' z.now m) :
    ∀ f ∈ z.oracles, ∃ word, oracles.lookup f = some word ∧ ∀ a b, (f, [a, b]) ∈ z'.fixed → σ' f = oracleAt (width f) (a + 1) (b + 1) word := fun f hf =>
  (h f hf).imp fun _ => .imp_right fun g a b c => ((n.old s).1 f (t.oracles f hf).1).trans (g a b ((s.fixed _ c).resolve_right fun d => d (t.oracles f hf).1))

theorem run_cons {ms} (h : step cfg z m = some z') : run cfg (m :: ms) z = run cfg ms z' := by simp [run, h]

theorem Good.fair (t : Good G cfg z data σ ρ clients) : Standing G cfg z data σ ρ := ⟨t.based, t.holds, List.forall_mem_append.2 ⟨t.facts_say, t.lucky⟩, t.clipped, t.units.2⟩
theorem argued_plain : ∀ {ms : List Move} {z σ ρ}, ms.all (!·.trusts) → Argued G cfg data clients ms z σ ρ
  | [], _, _, _, _ => trivial
  | m :: ms, _, _, _, h => fun _ _ _ => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    cases m
    case draw => exact (Pr_mono fun _ h => h (argued_plain b)).trans (Pr_false.trans_le zero_le)
    case trust => cases a
    case ghost => exact ⟨_, .inl rfl, argued_plain b⟩
    all_goals first | exact argued_plain b | exact fun _ => argued_plain b
theorem argues_plain {ms : List Move} (h : ms.all (!·.trusts)) : Argues cfg ms z := fun _ _ _ _ _ _ _ _ _ _ _ => argued_plain h

/-- **The verifier of a schedule enforces what follows from the invariant at its end.** -/
theorem enforce {α : Type} {out : Leaves (ZMod p) → Coins (ZMod p) → α} {claim : α → Prop} (one : cfg.book.OneSetting G data) (hp : cfg.p = p)
    (far : Certified G cfg.certs) (many : Holders cfg clients) (ms : List Move) : ∀ {z σ τ ρ oracles}, Argued G cfg data clients ms z σ ρ → Good G cfg z data σ ρ clients →
    Sees z.shown σ τ → Stored z σ oracles →
    (∀ z' σ' τ' ρ', run cfg ms z = some z' → z'.final cfg → Good G cfg z' data σ' ρ' clients → Sees z'.shown σ' τ' → (∀ i ∈ z.ids, σ' i = σ i) →
      (∀ c ∈ z'.checks, c.shared cfg → c.check τ' ρ') → claim (out τ' ρ')) →
    (verifier cfg G out ms z τ ρ).Enforces claim oracles ((tosses cfg ms z).map (up ·.2)) := by
  induction ms with
  | nil =>
    intro z σ τ ρ oracles _ t see _ fin
    rw [verifier]; split
    · rename_i h; exact fin z σ τ ρ rfl h.1 t see (fun _ _ => rfl) fun c a b => List.all_eq_true.1 h.2 c (List.mem_filter.2 ⟨a, b⟩)
    · trivial
  | cons m ms ih =>
    intro z σ τ ρ oracles arg t see store fin
    cases hs : step cfg z m with
    | none => simp only [verifier, hs]; trivial
    | some z' =>
      have s := step_cases hs
      replace arg := arg z' hs t.fair
      have go {σ' τ' ρ' oracles'} (n : Next G σ σ' ρ ρ' z.now m) (arg' : Argued G cfg data clients ms z' σ' ρ') (t' : Good G cfg z' data σ' ρ' clients) (see' : Sees z'.shown σ' τ') (store' : Stored z' σ' oracles') :=
        ih arg' t' see' store' fun y σ'' τ ρ a b c d e => fin y σ'' τ ρ (run_cons hs ▸ a) b c d fun i hi => (e i (s.ids hi)).trans ((n.old s).1 i hi)
      have go' {σ' τ' oracles'} (n : Next G σ σ' ρ ρ z.now m) (still : z'.now = z.now) (arg') (right) := @go σ' τ' ρ oracles' n arg' (t.steps one s n still right)
      have keep {σ' ρ'} := @Stored.old p _ G cfg z z' m σ σ' ρ ρ' oracles store t.toTidy s
      have hid {σ'} (n : Next G σ σ' ρ ρ z.now m) := see.old t.toTidy (n.old s).1
      simp only [verifier, tosses, hs]
      cases id s
      case draw =>
        refine le_trans (chance_le_of_imp fun coins _ => mt fun t' => ?_) (t.draw one hp far many s arg)
        exact go ⟨_, rfl, rfl⟩ t'.2 t'.1 (see.make _ _) (keep ⟨_, rfl, rfl⟩)
      case send => exact fun bytes _ => go' ⟨_, rfl, rfl⟩ rfl (arg _) (fun _ _ e => nomatch e) (see.both _ _) (keep ⟨_, rfl, rfl⟩)
      case commit id n rows new _ _ _ =>
        intro word _
        have n : Next G σ (update σ id (oracleAt (width id) n rows word)) ρ ρ z.now (.commit id n rows) := ⟨_, rfl, rfl⟩
        refine go' n rfl (arg _) (fun _ _ e => nomatch e) (see.old t.toTidy (update_old new _)) (List.forall_mem_cons.2 ⟨⟨word, by simp, fun a b c => ?_⟩, fun f hf => ?_⟩)
        · obtain ⟨rfl, rfl⟩ : a = _ - 1 ∧ b = rows - 1 := by
            simpa using (List.mem_cons.1 c).resolve_right fun d => new (List.mem_map_of_mem (f := (·.1)) d)
          exact update_self ..
        · rw [List.lookup_cons, beq_false_of_ne (ne_of_mem_of_not_mem (t.oracles f hf).1 new)]; exact keep n f hf
      case query new hf shape hM _ _ =>
        intro found h
        obtain ⟨word, a, b⟩ := store _ hf
        dsimp only
        rw [columnsLeaf_oracle a h, ← b _ _ (mem_of_lookup shape), see _ hM]
        exact go' ⟨rfl, rfl⟩ rfl arg (fun _ _ e => nomatch e) (see.both _ _) (keep ⟨rfl, rfl⟩)
      case define => exact go' ⟨rfl, rfl⟩ rfl arg (fun _ _ e => nomatch e) (see.define t.toTidy s) (keep ⟨rfl, rfl⟩)
      case ghost =>
        obtain ⟨_, k, arg⟩ := arg
        refine go' ⟨k, rfl⟩ rfl arg (fun _ _ e => nomatch e) ?_ (keep ⟨k, rfl⟩)
        obtain rfl | ⟨_, _, _, rfl, -⟩ := id k
        exacts [see.ghost t.toTidy s, hid ⟨k, rfl⟩]
      case trust => exact go' ⟨rfl, rfl⟩ rfl arg.2 (fun _ _ e => by cases e; exact arg.1) (hid ⟨rfl, rfl⟩) (keep (ρ' := ρ) ⟨rfl, rfl⟩)
      all_goals exact go' ⟨rfl, rfl⟩ rfl arg (fun _ _ e => nomatch e) (hid ⟨rfl, rfl⟩) (keep (ρ' := ρ) ⟨rfl, rfl⟩)

/-- At the end a client whose checks pass has one of the goals. -/
theorem Good.goal (t : Good G cfg z data σ ρ clients) (fin : z.final cfg) (see : Sees z.shown σ τ) (hm : mine ∈ clients)
    (shared : ∀ c ∈ z.checks, c.shared cfg → c.check τ ρ) (own : ∀ c ∈ z.checks, ¬ c.shared cfg → c.check (withOwn cfg τ mine) ρ) :
    ∃ g ∈ z.goals, g.Holds G (withOwn cfg σ mine) ρ z.now := by
  obtain ⟨s, hs⟩ := List.length_eq_one_iff.1 fin.1
  have hs' : s ∈ z.sides := by simp [hs]
  refine (t.leads mine hm s hs' ⟨fun c hc => ?_, fun d hd => ?_⟩).imp fun _ => .imp_left (List.mem_flatMap_of_mem hs')
  · have hc : c ∈ z.checks := List.mem_flatMap_of_mem hs' hc
    by_cases e : c.shared cfg
    exacts [(see.check_shared fin hc e).1 (shared c hc e), (see.check fin hc).1 (own c hc e)]
  · exact absurd (List.mem_flatMap_of_mem (f := (·.todo.debts)) hs' hd) (by simp [fin.2.1])

theorem enforces_always {α : Type} {claim : α → Prop} (h : ∀ a, claim a) (v : Iop.Verifier ℕ α) : ∀ oracles errors, v.Enforces claim oracles errors := by
  induction v with
  | accept => exact fun _ _ => h _
  | reject => exact fun _ _ => trivial
  | message _ _ ih | query _ _ _ ih => exact fun _ _ _ _ => ih ..
  | oracle _ _ _ ih => exact fun _ _ _ _ => ih ..
  | toss _ _ ih => exact fun _ _ => chance_never fun _ h => h (ih ..)
end KL
