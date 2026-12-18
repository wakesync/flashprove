-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardServe.lean: where the hopes come true, the batch's checks pass, clients accept and each verdict is read. -/
import KL.GuardProver
import KL.GuardSound
import KL.Complete
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference RulesKit
open scoped ENNReal NNRat
variable {p : ℕ} [Big p]

section
variable {G : Ground p} {cfg : Config} {ω σ σ' : Leaves (ZMod p)} {rand : ℕ → List ℕ → List ℕ → ZMod p} {ρ : Coins (ZMod p)} {z : State}
def Alive (now : ℕ) (ρ : Coins (ZMod p)) : Prop := ∀ k : Name, k.1 < now → ∀ i, ρ k i ≠ 0
theorem Alive.after (h : Alive z.now ρ) (src coins m) : Alive ((step cfg z m).getD z).now (cpAfter G σ ρ src z.now coins m).2 := by
  have drawn (raw) : Alive (z.now + 1) (drawAt ρ z.now (coinsOf p raw)) := fun k hk i => by
    unfold drawAt; split
    exacts [(coinOf_ne _).1, h k (by omega) i]
  cases e : step cfg z m with
  | none => cases m <;> first | exact h | exact fun k hk => drawn _ k (Nat.lt_succ_of_lt hk)
  | some z' => cases step_cases e <;> first | exact h | exact drawn _
theorem CpEnds.alive {Q as ms} (e : CpEnds G cfg ω rand Q as ms z σ ρ) (h : Alive z.now ρ) : CpEnds G cfg ω rand (fun z σ ρ => Q z σ ρ ∧ Alive z.now ρ) as ms z σ ρ := by
  induction as generalizing ms z σ ρ with
  | nil => exact ⟨e, h⟩
  | cons a as ih =>
    cases a
    case next => cases ms; exacts [ih e h, fun c => ih (e c) (h.after _ _ _)]
    all_goals exact ih e h
/-- A check that pins a leaf passes at one value of it. -/
theorem Claim.pinned {c : Claim} {id now} {u v : ZMod p} (h : c.pins id) (alive : Alive now ρ) (past : ∀ k ∈ names c.terms, k.1 < now) :
    (∀ e, Ok e → sumT (update σ id fun _ => u) e c.terms ρ = 0) → (∀ e, Ok e → sumT (update σ id fun _ => v) e c.terms ρ = 0) → u = v := by
  unfold Claim.pins at h
  split at h
  swap; · cases h
  rename_i a i args fs e
  obtain ⟨rfl, sign, l, hl, units⟩ := of_decide_eq_true h
  have mem : (⟨a, [], (.leaf i, args) :: fs⟩ : Term) ∈ c.terms := List.mem_of_mem_filter (e ▸ List.mem_cons_self)
  intro x y
  have ok := ok_envAt (mem_box.1 hl)
  generalize envAt _ l = env at units ok
  have each (f) (hf : f ∈ fs) : f.1.ids = [] ∧ f.1.val σ ρ (f.2.map (Aff.val env)) ≠ 0 := by
    have one := List.all_eq_true.1 units f hf
    have past k hk := alive k (past k (mem_names.2 ⟨_, mem, f, List.mem_cons_of_mem _ hf, hk⟩))
    unfold unit at one
    split at one
    · exact ⟨rfl, pow_ne_zero _ (past _ List.mem_cons_self _)⟩
    · exact ⟨rfl, past _ List.mem_cons_self _⟩
    · exact ⟨rfl, by simp [Head.val, of_decide_eq_true one]⟩
    · cases one
  have key (w : ZMod p) : sumT (update σ i fun _ => w) env c.terms ρ = a * (w * prodF σ ρ fs env) + sumT σ env (c.terms.filter fun t => !decide (i ∈ ids [t])) ρ := by
    rw [← sumT_perm (List.filter_append_perm (i ∈ ids [·]) c.terms), e, sumT_append, sumT_cons, sumT_nil, add_zero, Term.val_flat, prodF_cons, Head.val, update_self]
    congr 1
    · rw [prodF_congr (σ' := σ) fs (fun j hj => ?_) (fun _ _ => rfl) fun _ _ => rfl]
      obtain ⟨f, hf, hj⟩ := List.mem_flatMap.1 hj
      simp [(each f hf).1] at hj
    · refine sumT_congr _ (fun j hj => update_of_ne ?_ _ _) (fun _ _ => rfl) fun _ _ _ _ => rfl
      rintro rfl
      obtain ⟨t, ht, hj⟩ := mem_ids.1 hj
      simpa [mem_ids.2 ⟨t, List.mem_singleton_self t, hj⟩] using (List.mem_filter.1 ht).2
  have := (x env ok).trans (y env ok).symm
  rw [key, key, add_left_inj] at this
  refine mul_right_cancel₀ (List.prod_ne_zero fun a => ?_) (mul_left_cancel₀ (by rcases sign with rfl | rfl <;> simp) this)
  obtain ⟨f, hf, a⟩ := List.mem_map.1 a
  exact (each f hf).2 a
end

theorem System.value_word {S : System p} (yes : S.accepts) (τ x) (w : S.Weights) : S.rowsOf τ w.1 =
    valueF S.pt (S.wordOf τ w.1) (answersF S.code S.rows x (S.rowsOf τ w.1)) x S.rows (S.codeAt true) ∧ w.1 = S.payload (S.rowsOf τ w.1) := by
  obtain ⟨he, ht, en, el, er⟩ := System.cp_sizes yes
  refine ⟨(clip_clip _ _).symm.trans ((clip_congr fun l hl => ?_).trans (clip_clip _ _)), by rw [S.payload_rows ht, w.2.1]⟩
  obtain ⟨c, hc, r, hr, rfl⟩ := hl.two
  exact (value_encoded S.toGround he (show c < S.code.len by omega) (by omega) _ _).symm
theorem System.CpIndex.ans {S : System p} {w τ index} (h : S.CpIndex w τ index) :
    readLeaf [1, S.rows - 1] (index.drop 32) = answersF S.code S.rows (readLeaf [1] index) (S.rowsOf τ w.1) := by
  obtain ⟨x, rfl⟩ := h
  rw [List.drop_left' (i := 32) (writeLeaf_length [1] _), readLeaf_writeLeaf, readLeaf_append, clip_answersF]
  refine clip_congr fun l hl => ?_
  obtain ⟨i, hi, j, -, rfl⟩ := hl.two
  rw [List.headD_cons, clip_in _ (In.single hi)]

namespace Guarded
variable {S : Guarded p} {H : PairPlans} {W : S.Witnesses} {mode : S.Mode} {x : S.Secrets} {drawn : S.Both H} {index index' : Bytes}
variable (H x drawn) in
noncomputable abbrev copies : Iop.Words ℕ := [(given, ⟨(S.codeAt true).n, 16 * S.rows⟩, column S.rows (S.model.wordOf (S.model.tailOf _ drawn.1 1) x.1.1)),
  (guardWord, ⟨(S.guard.codeAt true).n, 16 * S.guard.rows⟩, column S.guard.rows (S.safe.wordOf (S.safe.tailOf _ drawn.2 1) x.2.1))]
variable (H x drawn index index') in
abbrev Indexed : Prop := S.model.CpIndex x.1 (S.model.tailOf _ drawn.1 1) index ∧ S.safe.CpIndex x.2 (S.safe.tailOf _ drawn.2 1) index'
theorem planSides (plans : H.passes S.toPair) : (S.plansOf H false).accepts S.model.toPrograms ∧ (S.plansOf H true).accepts S.safe.toPrograms :=
  ⟨(of_decide_eq_true plans).1 false, (of_decide_eq_true plans).1 true⟩
theorem branch_lt (plans : H.passes S.toPair) {w} (h : W.model.branch w < S.model.batch.rules.length) : W.model.branch w < S.batch.rules.length :=
  h.trans_eq ((List.length_map _).trans (of_decide_eq_true plans).2.1)
variable (yes : S.passes) (plans : H.passes S.toPair)
include yes
theorem both_sees : Sees S.begin.shown (S.startBoth H mode x drawn index index') (S.seenBoth mode index index') := start_sees yes _ _ _ _ _ _
theorem both_visible : visible S.begin (S.startBoth H mode x drawn index index') = S.seenBoth mode index index' := funext fun i => by
  unfold visible; split
  · exact (both_sees yes i ‹_›).symm
  · rename_i hi
    simp only [Pair.begin, List.mem_append, List.mem_cons, not_or] at hi
    rw [seenBoth, if_neg hi.1.1, if_neg hi.1.2.1]
    exact (System.cp_seen_zero hi.2).symm
theorem both_core [fed : S.Fed] {texts rand} (second) (true' : S.Indexed H x drawn index index')
    (tape : ∀ slot shape, clip shape (rand slot shape) = rand slot shape := by exact fun _ _ => clip_clip _ _) : let σ := S.startBoth H mode x drawn index index'
    CpCore S.toGround S.config (S.batchData mode) (S.tables W mode x texts) σ rand 0 H.slots H.size (PairPlans.begin S.toPair second) ∧
    (∀ fin owed plan, CpTruth S.toGround S.config (S.tables W mode x texts) σ 0 (PairPlans.begin S.toPair second) fin owed plan) ∧ CpWords σ S.begin (S.copies H x drawn) := by
  intro σ
  obtain ⟨-, -, en, el, er⟩ := System.cp_sizes (sides yes).1
  obtain ⟨-, -, en', el', er'⟩ := System.cp_sizes (sides yes).2
  have low {i} (hi : i < 13 ∧ i ≠ 7) : (PairPlans.begin S.toPair second).cpClean S.config i := (Pair.low yes hi).imp_left (List.mem_append_left _)
  have a : σ givenAns = _ := true'.1.ans
  have a' : σ guardAns = _ := true'.2.ans
  have sure : Sure S.toGround S.config S.begin (S.batchData mode) σ 0 :=
    begin_sure yes (both_sees yes) (by rw [a]; exact (System.value_word (sides yes).1 _ _ _).1) (System.value_word (sides yes).1 _ 0 _).2
      (by rw [a']; exact (System.value_word (sides yes).2 _ _ _).1) (System.value_word (sides yes).2 _ 0 _).2
      (List.forall_mem_cons.2 ⟨clip_clip _ _, List.forall_mem_singleton.2 (by rw [show σ copy = 0 from start_copy yes _ _ _ _ _ _, cp_clip_zero])⟩) (clip_clip _ _)
  refine ⟨⟨sure.firm, List.forall_mem_singleton.2 ⟨low (i := guardWts) (by decide), nofun, rfl, (update_self guardWts x.2.1 (W.batch mode x texts)).symm⟩, fun f m => have k := (of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.2.1 f (List.mem_append_left _ m)
      ⟨fun _ => told_at yes sure.based.2 (List.mem_append_left _ m) (fed.holds mode f m), k.2, fun i a => (Pair.based yes i (k.1 a)).imp_left (List.mem_append_left _)⟩, ?_, tape, nofun⟩,
    fun _ _ _ σ' _ n _ => ⟨⟨?_, List.forall_mem_singleton.2 ?_⟩, fun _ => ⟨nofun, nofun⟩⟩, List.forall_mem_cons.2 ⟨fun n r e => ?_, List.forall_mem_singleton.2 fun n r e => ?_⟩⟩
  · refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun i hi => low (i := i) (by revert i; decide), List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨List.forall_mem_map.2 (List.forall_mem_append.2 ⟨fun i (hi : i ∈ [dom, givenZ, wts]) => low (by revert i; decide), fun i hi => (Pair.based yes i hi).imp_left (List.mem_append_left _)⟩),
      List.forall_mem_map.2 fun i hi => low (i := i) (by revert i; decide)⟩, nofun⟩⟩
  · have near i hi := n i (low hi)
    have short (R : System p) (a : R.accepts) : R.code.skip < R.code.len := (of_decide_eq_true a).2.2.2.2.1.2.trans_lt (of_decide_eq_true a).2.1
    have known := (sure.congr (fun i a b => n i ⟨List.mem_append_left _ a, b⟩) (.refl _ _)).holds.1
    refine List.forall_mem_cons.2 ⟨known _ (by simp [Pair.begin, Programs.start, Props.add]), List.forall_mem_cons.2 ⟨cp_evaluated_holds (by simp) ?_, List.forall_mem_cons.2 ⟨answered_holds (short S.model (sides yes).1) ?_,
      List.forall_mem_cons.2 ⟨known _ (by simp [Pair.begin, Props.add]), List.forall_mem_cons.2 ⟨cp_evaluated_holds (by simp) ?_, List.forall_mem_singleton.2 (answered_holds (short S.safe (sides yes).2) ?_)⟩⟩⟩⟩⟩ <;> simp (disch := decide) only [near]
    · erw [en, el, er]; rfl
    · erw [a]; rfl
    · erw [en', el', er']; rfl
    · erw [a']; rfl
  · rw [Debt.Holds, n _ (low (by decide))]; exact x.1.2.2
  · obtain ⟨rfl, rfl⟩ : (S.codeAt true).n - 1 = n ∧ S.rows - 1 = r := by simpa using (Option.some.inj (lookup_of_mem sure.apart e) : [_, _] = [n, r])
    exact ⟨_, by erw [en, er]; rfl, (clip_encoded ..).symm, .inl rfl⟩
  · obtain ⟨rfl, rfl⟩ : (S.guard.codeAt true).n - 1 = n ∧ S.guard.rows - 1 = r := by simpa using (Option.some.inj (lookup_of_mem sure.apart e) : [_, _] = [n, r])
    exact ⟨_, by erw [en', er']; rfl, (clip_encoded ..).symm, .inl rfl⟩
include plans
theorem final_of (second : Bool) {d} (hd : d < S.batch.rules.length) : ∃ fin, H.final S.toPair second d = some fin ∧ fin.left = [] ∧ fin.z = S.final second ∧
    (∀ c ∈ fin.z.checks, c ∈ (fin.holds (!c.shared S.config)).claims) ∧ (¬second → fin.look.hides S.toPrograms true H.view ∨ fin.Veils (PairPlans.begin S.toPair false) S.toPrograms true S.config H.view H.slots H.size [(S.word, givenVal), (S.other, guardVal)]) := by
  obtain ⟨fin, e, a⟩ := (Option.any_eq_true _ _).mp (((of_decide_eq_true plans).2.2.2.2.2.2 d hd).2 second).2.2
  obtain ⟨a, hides⟩ := of_decide_eq_true a
  obtain ⟨done, a⟩ := of_decide_eq_true a
  rw [List.isEmpty_iff] at done
  have ran : run S.config (S.online second) S.begin = some fin.z := (Mind.cp_run_below e).2.1.symm.trans (by rw [done]; rfl)
  exact ⟨fin, e, done, Option.some.inj (ran.symm.trans (Pair.ran yes second).1), a, hides⟩
/-- The verdict under which the checks pass is read. -/
theorem read_eq {second τ ρ slot masks v} (alive : Alive (S.final second).now ρ) (lt : v < S.verdicts) (pass : S.ownPass (second, τ, ρ) (S.reading mode slot v) masks) :
    S.read mode (second, τ, ρ) slot masks = some v := by
  obtain ⟨-, -, -, -, ⟨few, own, pins⟩, -⟩ := of_decide_eq_true plans
  obtain ⟨pins, flat, past, red⟩ := pins second
  have mine : S.told ∈ S.config.own := List.mem_cons_of_mem _ own
  have ne : S.told ≠ mask := fun e => absurd ((Pair.big yes (List.mem_append_right _ own)).trans_eq e) (by decide)
  obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨v, List.mem_range.2 lt, pass⟩ : (S.read mode (second, τ, ρ) slot masks).isSome)
  have pass' := List.find?_some e
  have lt' := List.mem_range.1 (List.mem_of_find?_eq_some e)
  have same := Claim.pinned (σ := withOwn S.config τ (update (S.unveil mode slot) mask (readLeaf S.maskShape masks))) (u := u) (v := v) pins alive past
  have check {n : ℕ} (h : S.ownPass (second, τ, ρ) (S.reading mode slot n) masks) (e) (he : Ok e) : sumT (update (withOwn S.config τ
      (update (S.unveil mode slot) mask (readLeaf S.maskShape masks))) S.told fun _ => n) e (H.pin second).1.terms ρ = 0 := by
    have := entails_sound red (fun c hc => have a := (Pair.ran yes second).2.1.2.2 c (List.mem_filter.1 hc).1; (Claim.check_iff a.1 a.2.1).1 (List.all_eq_true.1 h c hc)) e he ρ (.refl _ _)
    rw [flat, cube] at this
    convert this using 2
    funext i
    rw [reading, update_comm ne]
    by_cases a : i = S.told
    · subst a; simp only [withOwn, if_pos mine, update_self]
    · simp only [withOwn, update_of_ne a]
  have big := Big.low (p := p)
  have few : S.verdicts ≤ 2 ^ 127 := few
  rw [read, e, ((ZMod.natCast_eq_natCast_iff _ _ _).1 (same (check pass') (check pass))).eq_of_lt_of_lt (by omega) (by omega)]

variable [S.Fed]
theorem ends_at (one : S.Settled) (hd : W.model.branch x.1 < S.batch.rules.length) {requests} (tape second) (met : S.Met H W x mode requests) (true' : S.Indexed H x drawn index index') :
    let plan := H.plan true second (W.model.branch x.1); let texts := System.texts requests
    CpEnds S.toGround S.config (S.tables W mode x texts) (tapeLeaf tape) (fun z σ ρ => S.hoped plan σ → allPass S.config z σ ρ ∧ S.Served H W mode x tape texts (second, visible z σ, ρ))
      plan.acts (S.online second) S.begin (S.startBoth H mode x drawn index index') 0 := by
  intro plan texts
  obtain ⟨blind, more⟩ := (of_decide_eq_true plans).2.2.2.2.2.2 _ hd
  obtain ⟨s1, s2, s3⟩ := of_decide_eq_true (more second).2.1
  obtain ⟨fin, e, -, last, all, -⟩ := final_of yes plans second hd
  have final : fin.z.final S.config := last ▸ (Pair.ran yes second).2.1
  obtain ⟨c, t, -⟩ := both_core (W := W) (texts := texts) (rand := tapeLeaf tape) (mode := mode) yes second true'
  obtain ⟨few, shared, own, reads⟩ := met
  obtain ⟨below, -, made, hopes⟩ := Mind.cp_run_below e
  refine ((c.ends (one.1.2 mode) e (List.Subset.refl _) (t _ _ _)).alive nofun).mono ?_
  rintro _ σ ρ ⟨⟨rfl, old, c, t⟩, alive⟩ hoped
  have low := Pair.low yes (i := wts) (by decide)
  have hw : σ wts = x.1.1 := old _ (List.mem_append_left _ low.1)
  have pass (mine mine') (met : (H.owed S.toPrograms true (W.model.branch x.1)).Holds S.toGround (withOwn S.config (S.beside true (S.batchData mode) x.1 (S.tables W mode x texts)) mine) 0 0)
      (alike : ∀ i ≠ S.told, mine' i = mine i) : S.ownPass (second, visible fin.z σ, ρ) mine (S.sealed H W mode x tape mine') := by
    rw [ownPass, show S.final second = fin.z from last.symm]
    refine List.all_eq_true.2 fun k hk => ?_
    obtain ⟨hk, apart⟩ := List.mem_filter.1 hk
    rw [cp_visible_sees.check final hk]
    generalize hμ : update mine mask _ = μ
    have n : fin.CpNear S.config σ (withOwn S.config σ μ) := fun _ hi => if_neg hi.2
    have at' {i} (a : i ∈ S.config.own) (b : i ≠ mask) (τ) : withOwn S.config σ μ i = withOwn S.config τ mine i := by
      rw [withOwn, withOwn, if_pos a, if_pos a, ← hμ, update_of_ne b]
    refine (t.holds n ⟨fun d hd => ?_, fun P sub a => ?_, fun _ reads fixed closed => ?_⟩).1 k (all k hk)
    · exact (d.congr fun i hi => if_neg (hopes d hd i hi)).2 (hoped d (Plan.cp_mem_hopes.2 hd))
    · refine (P.congr fun i hi => ?_).2 (met.sub sub)
      by_cases y : i ∈ S.config.own
      · rw [if_pos (List.mem_append_right _ y), at' y (a i hi y).2]
      · exact (System.cp_beside_at (b := true) (c.near n).sure.based ((if_neg low.2).trans hw) y).trans (if_neg y).symm
    · have shape : S.maskShape = _ := cp_lookup_same c.sure.apart (below.2.1 (by simp [PairPlans.begin, Pair.begin, Programs.start])) fixed
      rw [withOwn, if_pos (show mask ∈ S.config.own from List.mem_cons_self), show μ mask = _ from hμ ▸ update_self .., sealed, readLeaf_writeLeaf, s1, s2, shape]
      refine (clip_clip _ _).trans (bodyVal_congr closed (fun i hi => ?_) (.refl _ _))
      by_cases y : i ∈ S.config.own
      · rw [at' y (reads i hi).1 σ, withOwn, withOwn, if_pos y, if_pos y]
        exact alike i (ne_of_mem_of_not_mem (s2 ▸ hi) (blind _ (.head _)))
      rw [withOwn, withOwn, if_neg y, if_neg y, s3 i (s2 ▸ hi)]
      cases u : List.lookup i (H.plan true second (W.model.branch x.1)).randoms with
      | some q => exact (c.made _ ((made (i, _)).2 (.inr (Plan.cp_mem_randoms.1 (mem_of_lookup u))))).2.2.2.symm
      | none =>
        rcases (reads i hi).2 with v | ⟨s, shape, v⟩
        · exact (c.sure.based.2 i ((List.mem_append.1 v).resolve_right y)).symm
        · simpa using List.lookup_eq_none_iff.1 u (i, s, shape) (Plan.cp_mem_randoms.2 (((made _).1 v).resolve_left (by simp [PairPlans.begin])))
  refine ⟨List.all_eq_true.2 fun k hk => ?_, fun slot hs => ⟨fun rel => ?_, read_eq yes plans (last ▸ alive) (reads slot hs).1
    (pass _ _ (reads slot hs).2 fun i hi => (update_of_ne hi _ _).symm)⟩⟩
  · obtain ⟨hk, both⟩ := List.mem_filter.1 hk
    rw [cp_visible_sees.check_shared (mine := σ) final hk both, show withOwn S.config σ σ = σ from funext fun _ => ite_self _]
    refine (t.holds (mine := false) (fun _ _ => rfl) ⟨fun d hd => hoped d (Plan.cp_mem_hopes.2 hd), fun P sub a => ?_, nofun⟩).1 k (by simpa [both] using all k hk)
    have a i hi e : False := nomatch (a i hi e).1
    exact (P.congr fun i hi => System.cp_beside_at (b := true) c.sure.based hw (a i hi)).2 (shared P sub a)
  · simp only [entry, List.getD_eq_getElem?_getD] at rel ⊢
    cases ht : texts[slot]? with
    | none => rw [ht] at rel; exact absurd rfl (of_decide_eq_true rel.2.1).1
    | some text =>
      simp only [ht, Option.getD_some] at rel ⊢
      obtain ⟨mine, hm⟩ := Option.isSome_iff_exists.1 (rel.2.2 slot hs)
      refine decide_eq_true ⟨rel.2.1, ?_⟩
      rw [hm, Option.any_some]
      exact pass _ _ (own slot text ht rel mine hm) fun _ _ => rfl
end Guarded
end KL
