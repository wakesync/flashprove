-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The body of an array, as definitions and checks keep it. -/
import Direct.Expression
noncomputable section
namespace Readable.Direct
open KL Function
theorem fraction_cast (m n : ℤ) : (fraction m n : F) = ((m / n : ℚ) : F) := by
  rw [fraction, Rat.cast_def, Int.cast_mul, ZMod.intCast_mod, div_eq_mul_inv (_ : F), ← ZMod.val_natCast]; rfl
theorem fraction_eq {m n : ℤ} (h : (n : F) ≠ 0) : (fraction m n : F) = m / n := by
  rw [fraction_cast, ← Rat.divInt_eq_div, Rat.cast_divInt_of_ne_zero _ h]
theorem two_unit : (2 : F) ≠ 0 := by decide
variable [Setting] {ω : World} {a : Arr}
@[den] theorem den_rational {c : ℚ} : den ω (Ex.rational c) (c : F) := by
  unfold Ex.rational
  split_ifs with h g
  · rw [Rat.cast_def, h, Nat.cast_one, div_one]; exact den_number
  · obtain ⟨k, e⟩ := g
    rw [Rat.cast_def, e, Nat.log2_two_pow, div_eq_mul_inv, Nat.cast_pow, ← inv_pow]; exact den_mul den_number den_half
  · convert den_number; rw [fraction_cast, Int.cast_natCast, Rat.num_div_den]

section
variable {seen : Seen → Prop} {τ : Leaves F} {ρ : Coins F} {e : Env}
theorem factor_settled {f : Factor} (h : overP.H seen f) (no : ∀ i ∈ f.1.ids, 2 ^ 40 ≤ i → ¬i % 8 = 7) (tame : halves f = none → Tame f.1.ids) :
    let v := f.1.val (overP.T τ) (overP.C τ ρ) (f.2.map (Aff.val e))
    (∀ c ∈ halves f, v = 2⁻¹ ^ c) ∧ (halves f = none → v = f.1.val τ ρ (f.2.map (Aff.val e)) ∧
      (∀ i ∈ f.1.ids, seen (.leaf i)) ∧ ∀ k ∈ f.1.names, ∃ n, seen (.coin k n)) := by
  obtain ⟨c, rfl⟩ | ⟨i, u, v, w⟩ | ⟨u, v⟩ := h
  · simp [halves, overP, Itself, Advised, isAdvised, ints, num, Aff.val]
  · exact absurd v (no i (by simp [w, Head.ids]) u)
  have half : (1 : F) - 2⁻¹ = 2⁻¹ := by have := two_unit; field_simp; ring
  refine ⟨fun c m => ?_, fun m => ?_⟩
  · unfold halves at m
    split at m <;> (try split at m) <;> cases m
    · exact ((u _ (.head _)).elim (fun a => by have := a.1.range; omega) fun a => by have := a.2.2.1; omega : False).elim
    all_goals simp [Head.val, overP, *]
  · have real k (g : k ∈ f.1.names) : k ≠ noCoin := by
      rintro rfl; obtain ⟨f, _⟩ := f
      cases f <;> simp [Head.names] at g <;> simp [halves, ← g] at m
    replace u i g := (u i g).resolve_right fun a => by have := of_decide_eq_true (tame m a.1 i g); have := a.2; omega
    exact ⟨Head.congr _ (fun i g => if_pos (u i g).1) (fun k g => if_neg (real k g)) _, fun i g => (u i g).2,
      fun k g => (v k g).resolve_left (real k g)⟩
omit [Setting] in
theorem overPrime_fs (t : KL.Term) : (overPrime t).fs = t.fs.filter (halves · = none) ∧ (overPrime t).bound = t.bound ∧
    ((overPrime t).coef : F) = t.coef * 2⁻¹ ^ (t.fs.filterMap halves).sum := by
  unfold overPrime; dsimp only; split
  · rename_i h; rw [List.isEmpty_iff] at h
    exact ⟨(List.filter_eq_self.2 fun f m => decide_eq_true (List.filterMap_eq_nil_iff.1 h f m)).symm, rfl, by simp [h]⟩
  · exact ⟨rfl, rfl, by rw [fraction_eq (by simp [two_unit])]; simp [div_eq_mul_inv]⟩
def Maskless (seen : Seen → Prop) (t : KL.Term) : Prop := ∀ f ∈ t.fs, overP.H seen f ∧ ∀ i ∈ f.1.ids, 2 ^ 40 ≤ i → ¬i % 8 = 7
theorem Tame.factor {ts : List KL.Term} (h : Tame (ids (ts.map overPrime))) {t f} (m : t ∈ ts) (u : f ∈ t.fs) (e : halves f = none) : Tame f.1.ids :=
  fun a i v => h a i (mem_ids.2 ⟨_, List.mem_map_of_mem m, f, (overPrime_fs t).1 ▸ List.mem_filter.2 ⟨u, decide_eq_true e⟩, v⟩)
theorem sumT_settled {ts : List KL.Term} (h : ∀ t ∈ ts, Maskless seen t) (tame : Tame (ids (ts.map overPrime))) :
    sumT τ e (ts.map overPrime) ρ = sumT (overP.T τ) e ts (overP.C τ ρ) := by
  refine sumT_map _ _ fun t m => ?_
  have tame f := tame.factor (f := f) m
  have ht : ∀ f ∈ t.fs, _ := h t m
  obtain ⟨p, q, r⟩ := overPrime_fs t
  rw [Term.val, Term.val, p, q, r, mul_assoc, ← sumOver_mul]
  congr 2; funext e; clear p q r
  generalize t.fs = fs at ht tame
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have := factor_settled (τ := τ) (ρ := ρ) (e := e) (ht f (.head _)).1 (ht f (.head _)).2 (tame f (.head _))
    rw [prodF_cons, ← ih (fun u m => ht u (.tail _ m)) fun u m => tame u (.tail _ m)]
    cases z : halves f
    · simp [z, (this.2 z).1, mul_left_comm]
    · simp [z, this.1 _ z, pow_add, mul_assoc, -inv_pow]
theorem unmasked_ok {ts : List KL.Term} (h : ∀ t ∈ ts, ∀ f ∈ t.fs, overP.H seen f) (first : ∀ a, Seen.first a → seen a) :
    (∀ t ∈ unmasked classed ts, Maskless seen t ∧ ∃ u ∈ ts, t.free = u.free) ∧ sumT (overP.T τ) e (unmasked classed ts) ρ = sumT (overP.T τ) e ts ρ := by
  unfold unmasked; dsimp only; split
  · refine ⟨List.forall_mem_map.2 fun t m => ⟨List.forall_mem_map.2 fun f c => ?_, t, m, by simp [Term.free, Term.vars, Term.reid, varsOf, List.flatMap_map]⟩, ?_⟩
    · obtain ⟨_, rfl⟩ | ⟨i, u, v, w⟩ | ⟨u, v⟩ := h t m f c
      · exact ⟨.inl ⟨_, rfl⟩, by simp [Head.reid, Head.ids]⟩
      · simp only [w, Head.reid, u, v, Head.ids, and_self, decide_true, if_true]
        exact ⟨.inr (.inr ⟨List.forall_mem_singleton.2 (.inl ⟨.inl (by decide), first _ (Setting.worded (by simpa [classed] using ‹classed = true›))⟩), nofun⟩), by decide⟩
      · have no i (m : i ∈ f.1.ids) : 2 ^ 40 ≤ i → ¬i % 8 = 7 := (u i m).elim (fun a => by have := a.1.range; omega) fun a => by have := a.2.2.1; omega
        rw [show f.1.reid _ = f.1 by obtain ⟨f, _⟩ := f; cases f <;> simp_all [Head.reid, Head.ids]]; exact ⟨.inr (.inr ⟨u, v⟩), no⟩
    · rw [sumT_reid]; refine congrArg (sumT · e ts ρ) (funext fun i => ?_); rw [Function.comp]; split; swap; · rfl
      have := of_decide_eq_true ‹_›
      simp only [overP]; rw [if_pos (.inl (by decide)), if_neg (fun h => by have := h.range; omega), if_pos this.2, if_pos ‹_›]
  refine ⟨fun t m => ⟨fun f c => ⟨h t (List.mem_of_mem_filter m) f c, fun i u => ?_⟩, t, List.mem_of_mem_filter m, rfl⟩, ?_⟩
  · have := (List.mem_filter.1 m).2; simp [ids, -Nat.reducePow, -not_le] at this; exact this f.1 f.2 c i u
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filter_cons, sumT_cons, ← ih fun u m => h u (.tail _ m)]; split; · rfl
    rename_i g; simp [ids, -Nat.reducePow, -not_le] at g
    obtain ⟨f, ⟨args, m⟩, i, u, v⟩ := g
    have : prodF (overP.T τ) ρ t.fs = fun _ => 0 := funext fun e => List.prod_eq_zero (List.mem_map.2 ⟨_, m, by
      obtain ⟨c, ⟨⟩⟩ | ⟨j, p, q, ⟨⟩⟩ | ⟨p, -⟩ := h t (.head _) _ m
      · cases List.mem_singleton.1 u; cases v.2
      · simp only [Head.val, overP]; rw [if_neg (fun h => by have := h.range; omega), if_pos q, if_neg ‹_›]; rfl
      · exact ((p i u).elim (fun a => by have := a.1.range; omega) fun a => by have := a.2.2.1; omega : False).elim⟩)
    rw [Term.val, this, sumOver_zero, mul_zero, zero_add]
omit [Setting] in
theorem unmasked_same {c} {ts : List KL.Term} (h : ∀ i ∈ ids ts, ¬(2 ^ 40 ≤ i ∧ i % 8 = 7)) : unmasked c ts = ts := by
  have no t (m : t ∈ ts) f (u : f ∈ t.fs) i v := h i (mem_ids.2 ⟨t, m, f, u, v⟩)
  unfold unmasked; dsimp only; split
  · refine (List.map_congr_left fun t m => congrArg (Term.mk _ _) ((List.map_congr_left fun ⟨f, a⟩ u => ?_).trans (List.map_id _))).trans (List.map_id _)
    have := no t m _ u; cases f <;> simp_all [Head.reid, Head.ids]
  · exact List.filter_eq_self.2 fun t m => by simpa [ids, -Nat.reducePow, -not_and] using fun f a u i (v : _ ∧ _) => no t m (f, a) u i v.1 v.2
theorem advice_of {ts : List KL.Term} (h : ∀ t ∈ ts, ∀ f ∈ t.fs, overP.H seen f) (some : advisedIn ts ≠ []) : Setting.parameters.lazy := by
  obtain ⟨i, m⟩ := List.exists_mem_of_ne_nil _ some
  obtain ⟨d, a⟩ := List.mem_filter.1 (List.mem_eraseDups.1 m)
  obtain ⟨t, b, f, d, g⟩ := mem_ids.1 d; replace a := of_decide_eq_true a
  obtain ⟨_, rfl⟩ | ⟨j, -, p, q⟩ | ⟨p, -⟩ := h t b f d
  · cases List.mem_singleton.1 g; omega
  · rw [q] at g; cases List.mem_singleton.1 g; omega
  · exact (p i g).elim (·.1.elim (by omega) (·.elim (by omega) (·.1))) (·.1)
omit [Setting] in
theorem check_iff_body {vs ts} (apart : vs.Nodup) (closed : ∀ t ∈ ts, Term.free t ⊆ vs) :
    Claim.check τ ρ ⟨[], ts⟩ ↔ ∀ l, In l (KL.tops vs) → bodyVal τ ρ vs [] ts l = 0 := by
  have past k (m : k ∈ names ts) : k.1 < most ((names ts).map (·.1)) + 1 := Nat.lt_succ_of_le (le_foldr_max (List.mem_map_of_mem m))
  rw [Claim.check_iff rfl past, Claim.holds_closed fun k m => .inl (past k m)]
  refine ⟨fun h l m => ?_, fun h e m => (bodyVal_env closed m).symm.trans (h _ (In.env m vs))⟩
  obtain ⟨e, ok, rfl, -⟩ := In.exists_env apart m ok_zero
  exact (bodyVal_env closed ok).trans (h e ok)
end

variable (top : ω.level = 0 ∧ ∀ v, ¬ω.seen (.var v))
include top
theorem body_reads {R} [CommRing R] {I : Reading R} {f : List ℕ → R} (h : ∀ ω', ω ≤ ω' → ∀ is l, den ω' is l → Reads I ω' (a is) (f l)) :
    KL.tops a.body.1 = tops a.shape ∧ a.body.1.Nodup ∧ (∀ t ∈ a.body.2, (∀ g ∈ t.fs, I.H ω.seen g) ∧ t.free ⊆ a.body.1) ∧
    ∀ x, ω.has x → bodyVal (I.T x.τ) (I.C x.τ x.ρ) a.body.1 [] a.body.2 = clip (tops a.shape) f := by
  have named : a.body.1.map (·.name) = .range a.body.1.length := List.ext_getElem (by simp) (by simp [Arr.body])
  have shape : KL.tops a.body.1 = tops a.shape := List.ext_getElem (by simp [Arr.body, KL.tops, tops]) (by simp [Arr.body, KL.tops, tops])
  have apart : a.body.1.Nodup := .of_map _ (named ▸ List.nodup_range)
  have low v (m : v ∈ a.body.1) : v.name < a.body.1.length := List.mem_range.1 (named ▸ List.mem_map_of_mem m)
  let at' (g : Env) : World := { ω with
    level := a.body.1.length, has x := ω.has x ∧ ∀ v ∈ a.body.1, x.e v = g v, base x m := ω.base x m.1
    seen s := ω.seen s ∨ ∃ v ∈ a.body.1, s = .var v, first s m := .inl (ω.first s m)
    free x u i m b := ⟨ω.free x u i (by omega) b.1, fun v c => (update_of_ne (by rintro rfl; have := low _ c; omega) ..).trans (b.2 v c)⟩ }
  have key g (ok : Ok g) : Tidy (I.H (at' g).seen) (at' g).seen _ _ a.body.2 ∧
      ∀ x, (at' g).has x → sumT (I.T x.τ) x.e a.body.2 (I.C x.τ x.ρ) = f (a.body.1.map g) :=
    h (at' g) ⟨top.1.trans_le (Nat.zero_le _), fun _ => And.left, fun _ => .inl, fun _ _ => id⟩
      (a.body.1.map fun v => if v.top = 0 then 0 else var v) _ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun v m => by
        split
        · rw [show g v = 0 by have := ok v; omega]; exact den_num
        · exact ⟨List.forall_mem_singleton.2 ⟨low v m, .inr ⟨v, m, rfl⟩⟩, fun x b => (val_var ..).trans (b.2 v m)⟩))) _ le_rfl
  have static t (m : t ∈ a.body.2) : (∀ g ∈ t.fs, I.H ω.seen g) ∧ t.free ⊆ a.body.1 := have u := (key _ ok_zero).1.2 t m
    ⟨fun g b => I.mono (fun _ e d => d.resolve_right fun ⟨v, _, c⟩ => e v c) (u.1 g b), fun v b => by
      obtain ⟨b, c⟩ := Term.mem_free.1 b
      obtain d | d | ⟨_, d, ⟨⟩⟩ := (u.2.2 v b).2; exacts [absurd d c, absurd d (top.2 v), d]⟩
  refine ⟨shape, apart, static, fun x m => funext fun l => ?_⟩
  rw [← shape]
  refine if_ctx_congr .rfl (fun b => ?_) fun _ => rfl
  obtain ⟨g, ok, rfl, -⟩ := In.exists_env apart b ok_zero
  have set (vs : List Var) : ∃ e, ω.has { x with e } ∧ ∀ v ∈ vs, e v = g v := by
    induction vs with
    | nil => exact ⟨_, m, nofun⟩
    | cons v vs ih =>
      obtain ⟨e, p, q⟩ := ih
      refine ⟨_, ω.free { x with e } v (g v) (by omega) p, fun u c => ?_⟩
      by_cases z : u = v; exacts [z ▸ update_self .., (update_of_ne z ..).trans (q u ((List.mem_cons.1 c).resolve_left z))]
  obtain ⟨e, p⟩ := set a.body.1
  exact (sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun t c v d => have := (static t c).2 d
    (envAt_map g this).trans (p.2 v this).symm).trans ((key g ok).2 _ p)
theorem body_means {b} (h : den ω a b) : let ts := (unmasked classed a.body.2).map overPrime
    Tame (ids ts) → ω.Scopes a.body.1 ts ∧ ∀ x, ω.has x → bodyVal x.τ x.ρ a.body.1 [] ts = clip (tops b.shape) b ∧
      (Claim.check x.τ x.ρ ⟨[], ts⟩ ↔ ∀ l, In l (tops b.shape) → b l = 0) := by
  obtain ⟨shape, apart, static, value⟩ := body_reads top h.2
  intro ts tame
  have ok {τ e ρ} := unmasked_ok (τ := τ) (e := e) (ρ := ρ) (fun t m => (static t m).1) ω.first
  have each t (m : t ∈ ts) : t.free ⊆ a.body.1 ∧ ∀ f ∈ t.fs, (∀ i ∈ f.1.ids, ω.seen (.leaf i)) ∧ ∀ k ∈ f.1.names, ∃ n, ω.seen (.coin k n) := by
    obtain ⟨t, m₁, rfl⟩ := List.mem_map.1 m; clear m
    obtain ⟨no, u, m, free⟩ := (@ok 0 0 0).1 t m₁
    obtain ⟨p, q, -⟩ := overPrime_fs t
    refine ⟨fun v c => (static u m).2 (free ▸ (?_ : v ∈ t.free)), fun f c => ?_⟩
    · simp only [Term.mem_free, Term.vars, mem_varsOf, p, q] at c ⊢
      exact c.imp_left (.imp fun _ => .imp_left List.mem_of_mem_filter)
    · obtain ⟨c, d⟩ := List.mem_filter.1 (p ▸ c)
      exact ((factor_settled (τ := 0) (ρ := 0) (e := 0) (no f c).1 (no f c).2 (tame.factor m₁ c)).2 (of_decide_eq_true d)).2
  refine ⟨⟨fun i m => ?_, fun k m => ?_, fun t m => (each t m).1, apart⟩, fun x m => ?_⟩
  · obtain ⟨t, p, f, q, r⟩ := mem_ids.1 m; exact .inl (((each t p).2 f q).1 i r)
  · obtain ⟨t, p, f, q, r⟩ := mem_names.1 m; exact ((each t p).2 f q).2 k r
  have v : bodyVal x.τ x.ρ a.body.1 [] ts = clip (tops b.shape) b :=
    (congrArg _ (funext fun _ => (sumT_settled (fun t m => ((@ok 0 0 0).1 t m).1) tame).trans ok.2)).trans (h.1 ▸ value x m)
  rw [check_iff_body apart fun t m => (each t m).1, v, shape, h.1]
  exact ⟨rfl, forall₂_congr fun l c => by rw [clip, if_pos c]⟩
theorem body_unmasked {b} (h : den ω a b) : (advisedIn (unmasked classed a.body.2) ≠ [] → Setting.parameters.lazy) ∧
    ∀ x, ω.has x → bodyVal (overP.T x.τ) (overP.C x.τ x.ρ) a.body.1 [] (unmasked classed a.body.2) = clip (tops b.shape) b :=
  let ⟨_, _, static, value⟩ := body_reads top h.2
  have ok {τ e ρ} := unmasked_ok (τ := τ) (e := e) (ρ := ρ) (fun t m => (static t m).1) ω.first
  ⟨advice_of fun t m f c => (((@ok 0 0 0).1 t m).1 f c).1, fun x m => (congrArg _ (funext fun _ => ok.2)).trans (h.1 ▸ value x m)⟩
end Readable.Direct
