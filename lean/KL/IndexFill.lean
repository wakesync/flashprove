-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexFill.lean: some index meets its claims. A plan without moves makes the rows; tables that don't read the string serve at every string. -/
import KL.IndexHides
import KL.Fill
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference RulesKit

variable {p : ℕ} [Big p] {S : Spun p} {H : PairPlans} {F : List Fill} (yes : S.passes)
/-- The system without the string. -/
abbrev Guarded.unspun (S : Guarded p) (A A' : List (ℕ × List ℕ)) (B : Part) (D : S.Mode → Leaves (ZMod p)) (D' : Leaves (ZMod p)) (I : Index) : Guarded p :=
  { S with batch := { S.batch with data := A }, guard := { S.guard with once := { S.guard.once with data := A', rules := S.plain }, batch := B }, batchData := D, guardData := D', index := I }
theorem Props.sub.ids {P Q : Props} (h : P.sub Q) : P.ids ⊆ Q.ids := fun _ a => List.mem_append.2 ((List.mem_append.1 a).imp
  (fun a => let ⟨c, x, y⟩ := List.mem_flatMap.1 a; List.mem_flatMap.2 ⟨c, h.1 x, y⟩) fun a => let ⟨c, x, y⟩ := List.mem_flatMap.1 a; List.mem_flatMap.2 ⟨c, h.2 x, y⟩)
namespace Spun
open _root_.KL.Guarded
/-- The safeguard with an empty index. -/
def pad (S : Spun p) (s : S.Bare) : S.safe.Weights := ⟨s.1, s.2.1 ▸ funext fun l => by unfold clip; split_ifs with a b b; exacts [rfl, rfl, absurd (bare_in b) a, rfl], s.2.2⟩
/-- The index meets what the fill holds. -/
def Fills (S : Spun p) (f : Fill) (string : List Bytes) (s : S.Bare) (index : List ℕ → ZMod p) : Prop := ∀ σ : Leaves (ZMod p),
  σ guardWts = S.full s.1 index → (∀ i ∈ S.index.reads, σ i = S.feed string S.guardData i) → ∀ c ∈ f.held S.toPair, c.Holds σ 0 0
include yes
theorem exists_index (one : S.Settled) (granted : S.Granted) (first : S.Mode) {f : Fill} (ok : f.passes S.toPair H) (string) (x : S.Secrets) : ∃ index, S.Fills f string x.2 index := by
  rcases Bool.or_eq_true_iff.1 ok with ok | ok
  · exact ⟨0, fun _ _ _ => List.isEmpty_iff.1 ok ▸ nofun⟩
  obtain ⟨reads, ok⟩ := Bool.and_eq_true_iff.1 ok
  obtain ⟨⟨none, -⟩, -, g, b, e, -, ran, k, t⟩ := Draft.check_ok (D := fun _ => { f with }) (h := fun _ => _) ok (by simp +contextual [PairPlans.begin, Pair.begin, Programs.start, Props.ids])
  obtain ⟨shape, t⟩ := of_decide_eq_true t
  let R : Guarded p := { S.at string with Shaped _ := True }
  have : R.Fed := ⟨(one string).2.1⟩
  let y : R.Secrets := (x.1, ⟨_, (S.pad x.2).2.1, trivial⟩)
  obtain ⟨c, tr, -⟩ := both_core (S := R) (H := H) (W := ⟨⟨0, 0, nofun, nofun, y.1, nofun, nofun⟩, ⟨0, 0, nofun, nofun, y.2, nofun, nofun⟩, 0, fun _ _ => True, 0⟩) (x := y) (drawn := (0, 0)) (mode := first)
    (texts := []) (rand := 0) yes true ⟨⟨0, rfl⟩, 0, rfl⟩ fun _ => cp_clip_zero
  obtain ⟨-, σ, ρ, ⟨-, old, c, tr⟩, -⟩ := (CpCore.ends (h := { PairPlans.begin S.toPair true with left := [] }) ⟨c.1, c.2, c.3, c.4, c.5, c.6⟩ ((one string).1.1.2 first) e (.refl _) (tr _ _ _)).play (result := fun _ _ => ()) (keeps := fun _ _ _ => True) 0 [] [] []
  have all := (tr.holds (mine := false) (fun _ _ => rfl) ⟨fun d m => absurd (none rfl ▸ Plan.cp_mem_hopes.2 m) List.not_mem_nil, fun P sub _ => ⟨fun _ m => (nomatch sub.1 m), fun _ m => (nomatch sub.2 m)⟩, nofun⟩).sub (k.holds t)
  rw [← Option.some.inj ran] at all
  obtain ⟨how, made, shape⟩ := Option.bind_eq_some_iff.1 shape
  have full : S.full x.2.1 (σ f.rows) = σ f.rows := by
    refine (clip_congr fun l _ => ite_eq_right_iff.2 fun a => ?_).trans (c.clipped (mem_of_lookup ((k.made _).symm.trans made)) shape)
    obtain ⟨u, hu, v, hv, rfl⟩ := a.two
    have := holds_same.1 (all.1 _ (.head _)) _ ((ok_zero.update (v := ⟨_, 0⟩) hu).update (v := ⟨_, 1⟩) hv)
    rw [old _ (List.mem_append_left _ (Pair.low yes (i := guardWts) (by decide)).1)] at this
    simp [Pair.bare] at this; exact this.symm
  refine ⟨σ f.rows, fun τ a d q m => (q.holds_congr fun i hi => ?_).2 fun e he r _ => (q.holds_reid _).1 (all.1 _ (.tail _ (List.mem_map_of_mem m))) e he r nofun⟩
  by_cases u : i = guardWts; · subst u; exact a.trans full
  have r := (List.mem_cons.1 (of_decide_eq_true (List.all_eq_true.1 reads q m) hi)).resolve_left u
  rw [d i r, comp_apply, show reidBy [(guardWts, f.rows)] i = i by simp [reidBy, List.lookup, beq_false_of_ne u], c.sure.based.2 i ((of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.2.2.1.1 r)]
  exact congrArg (Option.elim _ · _) ((granted first).2 i r).symm
/-- **Tables for the function's own rules give the third debt at every string**, with any index that meets the fills; there is one. -/
theorem meets_of_index (one : S.Settled) (granted : S.Granted) (blind : S.Blind) (first : S.Mode) (ok : H.fills S.toPair F) (len : S.once.rules.length = S.batch.rules.length) 
    {A A' B D D' I} {V : (S.unspun A A' B D D' I).Witnesses} (meets : (S.unspun A A' B D D' I).Meets H V)
    (base : ∀ i ∉ S.index.made.map Prod.fst, ((i ∈ A.map (·.1) ↔ i ∈ S.batch.book.base) ∧ ∀ mode, D mode i = S.batchData mode i) ∧ (i ∈ A'.map (·.1) ↔ i ∈ S.guard.once.book.base) ∧ D' i = S.guardData i)
    (said : ∀ mode w (r r' : S.safe.Weights), clip S.toPair.bare r.1 = r'.1 → V.verdict mode (w, r) = V.verdict mode (w, r')) :
    (∀ string (x : S.Secrets), ∃ index, S.Fills (F.getD (V.model.branch x.1) {}) string x.2 index) ∧ ∀ index, (∀ string (x : S.Secrets), S.Fills (F.getD (V.model.branch x.1) {}) string x.2 (index string x)) →
    ∃ W : S.Witnesses, (S.Meets (H.filled S.toPair F) W ∧ W.admits = V.admits ∧ ∀ mode x, W.verdict mode x = V.verdict mode (x.1, S.pad x.2)) ∧ W.index = index ∧ W.model.branch = V.model.branch := by
  obtain ⟨ok, free⟩ := of_decide_eq_true ok
  obtain ⟨-, -, -, -, -, reads, -⟩ := of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2
  have lt w : V.model.branch w < S.batch.rules.length := (meets.1 w).1.trans_eq ((List.length_map _).trans len)
  refine ⟨fun string x => exists_index yes one granted first (ok _ (lt x.1)) string x, fun index held => ?_⟩
  have big i (m : i ∈ S.index.reads) : i ≠ wts ∧ i ≠ guardWts := by have := Pair.big yes (List.mem_append_left _ (reads.1 m)); unfold wts guardWts; omega
  have read {c i} (m : c ∈ S.index.carried) (a : i ∈ ids c.terms) (e : i ≠ wts) : i ∈ S.index.reads := List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, m, a⟩, decide_eq_true e⟩
  have carries string (x : S.Secrets) : (S.at string).Shaped (S.full x.2.1 (index string x)) := ⟨(blind _ (clip_clip _ _)).1.1 ((bare_full x.2 _).symm ▸ x.2.2.2), fun c m =>
    (c.holds_congr fun i a => by
      by_cases e : i = wts; · subst e; rfl
      rw [update_of_ne e, comp_apply, show reidBy [(wts, guardWts)] i = i by simp [reidBy, List.lookup, beq_false_of_ne e], update_of_ne (big i (read m a e)).2]).2
      ((c.holds_reid _).1 (held string x (update (S.feed string S.guardData) guardWts _) (update_self ..) (fun i m => update_of_ne (big i m).2 ..) _ (List.mem_append_left _ (List.mem_map_of_mem m))))⟩
  let blank : S.Bare := ⟨_, clip_clip _ _, (blind _ V.safe.blank.2.1).1.2 V.safe.blank.2.2⟩
  let down {string} (r : (S.at string).safe.Weights) : S.safe.Weights := ⟨r.1, r.2.1, r.2.2.1⟩
  refine ⟨⟨V.model, fun s => ⟨fun r => V.safe.branch (down r), fun r => V.safe.once (down r), nofun, nofun, ⟨_, clip_clip _ _, carries s (V.model.blank, blank)⟩, nofun, nofun⟩, index, carries, blank,
    fun s mode x => V.batch mode (x.1, down ⟨_, clip_clip _ _, carries s x⟩), V.admits, fun mode x => V.verdict mode (x.1, S.pad x.2)⟩, ⟨⟨fun w => ⟨(meets.1 w).1, (meets.1 w).2.1, nofun⟩, fun s r => ?_, fun s x mode requests a => ?_⟩, rfl, fun _ _ => rfl⟩, rfl, rfl⟩
  · obtain ⟨b, k, -⟩ := meets.2.1 (down r)
    replace b : V.safe.branch (down r) < S.guard.once.rules.length := b.trans_eq ((List.length_map _).trans (List.length_map _))
    replace k := (Props.congr (σ' := (S.at s).safe.beside false (S.feed s S.guardData) r (V.safe.once (down r))) _ fun i m => ite_congr rfl (fun _ => rfl) fun _ => have n n := (free i n).2 _ b m
      ite_congr (propext (base i n).2.1) (fun _ => (base i n).2.2.trans (make_old n).symm) fun _ => rfl).1 k
    change Props.Holds _ _ _ _ (.add ((S.guard.once.rules.map _).getD _ {}) _) at k
    rw [List.getD_eq_getElem _ _ (by simpa using b), List.getElem_map, ← List.getD_eq_getElem _ {} b] at k
    refine ⟨b.trans_eq (List.length_map _).symm, ⟨fun c m => ?_, fun d m => by have := k.2 d m; cases d <;> first | exact this | exact r.2.2⟩, nofun⟩
    by_cases u : c ∈ S.index.carried; swap
    · exact k.1 c (List.mem_append.2 ((List.mem_append.1 m).imp_left fun m => List.mem_filter.2 ⟨m, decide_eq_true u⟩))
    refine (c.holds_congr fun i a => ?_).2 (r.2.2.2 c u)
    by_cases e : i = wts; · subst e; rfl
    exact ((if_neg e).trans (if_pos (reads.2 (read u a e)))).trans (update_of_ne e ..).symm
  obtain ⟨few, shared, own, told⟩ := meets.2.2 (x.1, down ⟨_, clip_clip _ _, carries s x⟩) mode requests a
  refine ⟨few, ?_⟩
  intro texts ω owed
  have e : owed = ((S.batch.rules.getD (V.model.branch x.1) {}).add ((H.promised.getD (V.model.branch x.1) {}).add ⟨(F.getD (V.model.branch x.1) {}).held S.toPair, []⟩)) :=
    congrArg (Props.add _) ((List.getD_eq_getElem _ _ ((lt x.1).trans_eq (List.length_range.symm.trans (List.length_map _).symm))).trans ((List.getElem_map _).trans (by rw [List.getElem_range])))
  have key {P : Props} (sub : P.sub owed) (mine) (h : ∀ Q : Props, Q.sub P → Q.sub (H.owed S.toPrograms true (V.model.branch x.1)) → Q.Holds S.toGround (withOwn S.config
      ((S.unspun A A' B D D' I).beside true (D mode) x.1 (tables _ V mode (x.1, down ⟨_, clip_clip _ _, carries s x⟩) texts)) mine) 0 0) : P.Holds S.toGround (withOwn S.config ω mine) 0 0 := by
    rw [e] at sub
    let Q : Props := ⟨P.claims.filter (· ∉ (F.getD (V.model.branch x.1) {}).held S.toPair), P.debts⟩
    have low : Q.sub (H.owed S.toPrograms true (V.model.branch x.1)) := ⟨fun c m => List.mem_append.2 ((List.mem_append.1 (sub.1 (List.mem_of_mem_filter m))).imp_right fun a =>
      (List.mem_append.1 a).resolve_right (of_decide_eq_true (List.mem_filter.1 m).2)), fun d m => List.mem_append.2 ((List.mem_append.1 (sub.2 m)).imp_right fun a => (List.mem_append.1 a).resolve_right List.not_mem_nil)⟩
    have k := (Props.congr (σ' := withOwn S.config ω mine) _ fun i m => ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => have n n := (free i n).1 _ (lt _) (low.ids m)
      ite_congr (propext (base i n).1.1) (fun _ => ((base i n).1.2 mode).trans (make_old n).symm) fun _ => rfl).1 (h Q ⟨List.filter_subset_self _, .refl _⟩ low)
    refine ⟨fun c m => (em _).elim (held s x _ ?_ (fun i r => ?_) c) fun u => k.1 c (List.mem_filter.2 ⟨m, decide_eq_true u⟩), k.2⟩
    · exact (if_neg (Pair.low yes (by decide)).2).trans ((if_neg (by decide)).trans ((if_neg fun a => absurd (Pair.big yes (List.mem_append_left _ a)) (by decide)).trans (update_self ..)))
    · exact (if_neg (Pair.based yes i (reads.1 r)).2).trans ((if_neg (big i r).1).trans ((if_pos (reads.1 r)).trans (congrArg (Option.elim _ · _) ((granted mode).2 i r))))
  refine ⟨fun P sub a => (P.congr fun i m => if_neg (a i m)).1 (key sub 0 fun Q u v => (Q.congr fun i m => if_neg (a i (u.ids m))).2 (shared Q v fun i m => a i (u.ids m))),
    fun slot text m rel mine i => key ⟨.refl _, .refl _⟩ mine fun Q _ => (own slot text m rel mine i).sub, fun slot hs => ?_⟩
  have := told slot hs
  rw [verdictAt, said mode x.1 _ (S.pad x.2) (bare_full ..)] at this
  exact ⟨this.1, key ⟨.refl _, .refl _⟩ _ fun Q _ => this.2.sub⟩
theorem meets_of_plain (one : S.Settled) (granted : S.Granted) (blind : S.Blind) (first : S.Mode) (ok : H.fills S.toPair F) (len : S.once.rules.length = S.batch.rules.length)
    {A A' B D D' I} {V : (S.unspun A A' B D D' I).Witnesses} (meets : (S.unspun A A' B D D' I).Meets H V)
    (base : ∀ i ∉ S.index.made.map Prod.fst, ((i ∈ A.map (·.1) ↔ i ∈ S.batch.book.base) ∧ ∀ mode, D mode i = S.batchData mode i) ∧ (i ∈ A'.map (·.1) ↔ i ∈ S.guard.once.book.base) ∧ D' i = S.guardData i)
    (said : ∀ mode w (r r' : S.safe.Weights), clip S.toPair.bare r.1 = r'.1 → V.verdict mode (w, r) = V.verdict mode (w, r')) :
    ∃ W : S.Witnesses, S.Meets (H.filled S.toPair F) W ∧ W.admits = V.admits ∧ ∀ mode x, W.verdict mode x = V.verdict mode (x.1, S.pad x.2) := by
  obtain ⟨a, b⟩ := meets_of_index yes one granted blind first ok len meets base said
  choose index held using a
  exact (b index held).imp fun _ => And.left
end Spun
end KL
