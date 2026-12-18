-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardCore.lean: the shown leaves of a kept batch follow from uniform seeds. -/
import KL.GuardSim
import KL.GuardServe
import KL.HidesCore
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]

theorem Priv.showingAt {cfg : Config} {G : Ground p} {tosses : Tosses} {slots size : ℕ} {ω : Leaves (ZMod p)} {h : Mind} {σ₀ σ : Tape p slots size → Leaves (ZMod p)} {I S}
    (a : Priv ω h σ₀ σ I) (b : Based G h σ S true) {z₀ done view pub more} (c : ∀ t, Pub cfg G tosses z₀ h.z done (σ t))
    (hides : h.look.hides S true view) (known : ∀ t, ∀ i ∈ more ++ drawn done, σ t i = pub i) (points : ∀ q ∈ view.answers, q.2.2 ∈ more ++ drawn done)
    {u} (hu : u ∈ showings G pub view done) {q} (e : h.look.rowsOf S true u.f = some q) (t) :
    σ t u.id = encoded u.count q.2.1 (q.2.2.map (·.cnt)).sum u.x (beyond u.skip (σ t q.1)) := by
  rcases List.mem_append.1 hu with hu | hu
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    dsimp only at e ⊢
    rw [← known t _ (points v hv)]
    have h1 := ((if_neg (Look.rowsOf_plain e)).mp ((of_decide_eq_true hides).1 v hv)).resolve_left (fun x => x.1 rfl) |>.resolve_left (fun x => x.1 rfl) |>.2
    rw [show (if v.2.1 ∈ [given, copy] then 0 else view.skip v.2.1) = view.skip v.2.1 from ite_eq_right_iff.2 fun x => (if_pos x).symm]
    exact a.answer (by rwa [e, Option.any_some] at h1) t
  · obtain ⟨m, hm, g⟩ := List.mem_filterMap.1 hu
    cases m <;> cases g
    obtain ⟨-, -, h1, h2, h3⟩ := (c t).did _ hm
    obtain ⟨-, n, h4, h5⟩ := a.coded b e
    have := fixed_unique b.apart h2 h4
    simp only [List.cons.injEq, and_true] at this
    dsimp only at h5 ⊢
    rw [beyond_zero, h3, ← known t _ (List.mem_append_right _ h1), (h5 t).2, this.2]
    refine clip_congr fun l hl => ?_
    obtain ⟨x, -, y, hy, rfl⟩ := hl.two
    exact clip_in _ (In.pair (this.1 ▸ Nat.le_of_lt_succ (placeOf_lt (Nat.succ_pos _) _)) hy)

namespace Guarded
variable {S : Guarded p} {H : PairPlans} {W : S.Witnesses}
theorem Fitting.unique (h : H.follows S.toPair) {size tosses seen table} {seeds : Tape p H.view.items.length size} {σ σ'}
    (c : S.Fitting H.view tosses seen table seeds σ) (c' : S.Fitting H.view tosses seen table seeds σ') : ∀ i ∈ (S.final false).shown, σ i = σ' i := by
  have known (i hi) := (c.known i hi).trans (c'.known i hi).symm
  have fold : ∀ (xs : List Solve) (K K' : Known), xs ⊆ H.view.solve → xs.foldlM (Known.step S.config (S.online false) (S.final false)) K = some K' → K.Agree σ σ' → K'.Agree σ σ' := by
    intro xs
    induction xs with
    | nil => intro K K' _ e a; obtain rfl := Option.some.inj e; exact a
    | cons x xs ih =>
      intro K K' sub e a
      obtain ⟨K₁, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      refine ih _ _ (fun _ m => sub (.tail _ m)) e2 (a.step e1 (fun q hq s l g => ?_) (fun _ _ _ m s => ⟨c.defined _ _ _ m s, c'.defined _ _ _ m s⟩) (fun _ _ m s => ⟨c.ghosts _ _ m s, c'.ghosts _ _ m s⟩)
        (fun d hd s => ⟨c.checks d hd s, c'.checks d hd s⟩) fun _ _ u b => ⟨c.made _ _ (sub (u ▸ .head _)) b, c'.made _ _ (sub (u ▸ .head _)) b⟩)
      by_cases b : q.1 ∈ S.batch.book.base
      · rw [known _ (List.mem_append_left _ (List.mem_append_right [_, _, _, _, _] b))]
      · rw [← (c.clipped q hq s).resolve_left b, ← (c'.clipped q hq s).resolve_left b]
        unfold clip; split
        · exact g ‹_›
        · rfl
  obtain ⟨h, -, all⟩ := of_decide_eq_true h
  have pass {σ} (c : S.Fitting H.view tosses seen table seeds σ) : Passing S.toGround S.config tosses (S.online false) (S.final false) H.view σ :=
    ⟨fun i hi => (c.known i (List.mem_append_right _ hi)).trans (if_pos hi), c.clipped, c.defined, c.ghosts, c.checks, c.made, c.domain⟩
  refine (fun a => h.elim (fun h => let ⟨K, e, sub⟩ := (Option.any_eq_true ..).1 h; fun i hi => (fold _ _ _ (fun _ m => m) e a).1 i (of_decide_eq_true sub hi))
    fun h => h p _ tosses σ σ' S.prime a (pass c) (pass c')) ⟨fun i hi => ?_, parts_agree c.items c'.items fun _ _ _ _ m => known _ (of_decide_eq_true (List.all_eq_true.1 all _ m))⟩
  · rcases List.mem_append.1 hi with hi | hi
    · rcases List.mem_append.1 hi with hi | hi
      · exact known i hi
      · simp only [queried, List.mem_map, List.mem_filter, List.mem_filterMap, decide_eq_true_eq] at hi
        obtain ⟨q, ⟨⟨m, hm, g⟩, e⟩, rfl⟩ := hi
        split at g
        · obtain rfl := Option.some.inj g
          exact (c.columns _ _ _ _ _ _ hm e).trans (c'.columns _ _ _ _ _ _ hm e).symm
        · cases g
    · obtain ⟨item, hj, g⟩ := List.mem_filterMap.1 hi
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hj
      split at g
      · obtain rfl := Option.some.inj g
        exact (c.items j _ hj).trans (c'.items j _ hj).symm
      · cases g

theorem fitted_eq (h : H.follows S.toPair) {size tosses seen table} {seeds : Tape p H.view.items.length size} {σ} (c : S.Fitting H.view tosses seen table seeds σ) :
    S.fitted H.view tosses seen table seeds = visible (S.final false) σ := funext fun i => by
  unfold fitted visible
  split
  · exact (Classical.epsilon_spec ⟨σ, c⟩).unique h c i ‹_›
  · rfl

theorem both_view (yes : S.passes) (plans : H.passes S.toPair) {x : S.Secrets} (hd : W.model.branch x.1 < S.batch.rules.length) (tosses : Tosses) (mode : S.Mode)
    (drawn' : S.Both H) (texts : Texts) (index index' : Bytes) (table : ℕ → ℕ → Bytes) (extra : Item → ℕ → Finset ℕ)
    (few : ∀ f lo cnt T, .rows f lo cnt T ∈ H.view.items → H.view.weight f * (H.view.answers.filter (·.2.1 = f)).length + asked (S.online false) f + #(extra (.rows f lo cnt T) f) ≤ H.view.reach f T)
    (shown : ∀ q ∈ S.copies H x drawn', ∀ place ∈ S.openedOf tosses q.1, place < q.2.1.symbols → table q.1 place = q.2.2 place) :
    ∃ seeds : S.Reel H → Tape p H.view.items.length H.size, (PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧ ∀ t,
      let play := (S.attemptBoth H W false mode x drawn' t texts index index' false).play tosses (S.copies H x drawn') [] []
      play.kept → ∃ σ, S.Fitting H.view tosses (S.seenBoth mode index index') table (seeds t) σ ∧
        play.moves = movesOf (visible (S.final false) σ) (S.online false) ∧ play.result = (false, visible (S.final false) σ, (S.toss true tosses).coins) ∧
        S.Served H W mode x t texts play.result ∧ Pub S.config S.toGround tosses S.begin (S.final false) (S.online false) σ ∧
        Sent (S.final false) σ (play.sent.reverse ++ S.copies H x drawn') ∧
        ∀ (j : ℕ) (item : Item), H.view.items[j]? = some item → item.Spare S.toGround (S.final false) (extra item) σ (tapeLeaf (seeds t) j) := by
  have tidy := Pair.tidy yes
  obtain ⟨h, hh, done', hz, -, hides⟩ := final_of yes plans false hd
  replace hides := hides nofun
  obtain ⟨-, points, -⟩ := of_decide_eq_true (of_decide_eq_true plans).2.2.2.2.2.1
  have sub : S.begin.shown ⊆ S.begin.ids := fun i hi => (tidy.shown i hi).1
  set σ₀ := S.startBoth H mode x drawn' index index'
  have words (f) (hf : f ∈ S.begin.oracles) : ∃ n r, (f, [n, r]) ∈ S.begin.fixed ∧ (f, ⟨n + 1, 16 * (r + 1)⟩, column (r + 1) (σ₀ f)) ∈ S.copies H x drawn' ∧
      @List.lookup _ _ instBEqOfDecidableEq f (S.copies H x drawn') = some (⟨n + 1, 16 * (r + 1)⟩, column (r + 1) (σ₀ f)) := by
    obtain ⟨-, -, en, -, er⟩ := System.cp_sizes (sides yes).1
    obtain ⟨-, -, en', -, er'⟩ := System.cp_sizes (sides yes).2
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact ⟨(S.codeAt true).n - 1, S.rows - 1, by simp [Pair.begin, Programs.start], by erw [en, er]; exact ⟨List.mem_cons_self, rfl⟩⟩
    · exact ⟨(S.guard.codeAt true).n - 1, S.guard.rows - 1, List.mem_cons_self, by erw [en', er']; exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩⟩
  have clipped : ∀ q ∈ S.begin.fixed, q.1 ∈ S.batch.book.base ∨ clip q.2 (σ₀ q.1) = σ₀ q.1 := by
    simp only [Pair.begin, Programs.start, Programs.lent_batch, List.append_nil, List.forall_mem_append, List.forall_mem_cons]
    refine ⟨⟨.inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr x.2.2.1, nofun⟩,
      ⟨⟨.inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr x.1.2.1,
        S.seen_clip (batch := true) (z := 0) (ans := 0) (by decide) _, S.seen_clip (batch := true) (z := 0) (ans := 0) (by decide) _, nofun⟩,
      fun q hq => .inl (List.mem_map_of_mem hq)⟩, fun q hq => ?_⟩
    have := Pair.big yes (List.mem_append_right _ (List.mem_map_of_mem hq))
    simp (disch := omega) only [σ₀, startBoth, seenBoth, given, givenVal, wts, guardWord, guardVal, guardWts, guardAns, guardZ, if_neg]
    exact S.seen_clip (batch := true) (by omega) _
  obtain ⟨done, σ, left, pub, ⟨priv, timed⟩, play⟩ := walkTimed (G := S.toGround) (tosses := tosses) (z₀ := S.begin) (σ₀ := fun _ => σ₀) (done := []) (ω := S.tables W mode x texts) _
    (fun t => ⟨rfl, rfl, tidy.apart, sub, ⟨fun _ x => x, fun _ x => x⟩, by simp [PairPlans.begin, Pair.begin, Programs.start], nofun, nofun, fun q a _ => clipped q a⟩)
    ⟨fun i hi => ⟨hi, fun _ => rfl⟩, List.forall_mem_singleton.2 ⟨nofun, 0, 0, nofun, rfl, fun _ => (update_self guardWts x.2.1 (W.batch mode x texts)).symm⟩,
      fun q hq => ⟨List.mem_append_left _ (by
        revert q
        exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun i hi => (Pair.low yes (i := i) (by revert i; decide)).1, List.forall_mem_append.2 ⟨List.forall_mem_append.2
          ⟨List.forall_mem_map.2 (List.forall_mem_append.2 ⟨fun i (hi : i ∈ [dom, givenZ, wts]) => (Pair.low yes (by revert i; decide)).1, fun i hi => (Pair.based yes i hi).1⟩),
          List.forall_mem_map.2 fun i hi => (Pair.low yes (i := i) (by revert i; decide)).1⟩, List.forall_mem_nil _⟩⟩), fun _ _ _ => rfl⟩⟩ hh
  rw [done', List.append_nil] at left
  obtain rfl : done = S.online false := left
  have first (t) : ∀ i ∈ S.begin.ids, σ t i = σ₀ i := fun i hi => (priv.first i (List.mem_append_left _ hi)).2 t
  have b : Based S.toGround h σ S.toPrograms true := ⟨(pub 0).apart, fun t => first t _ (Pair.low yes (by decide)).1, (absurd rfl ·), (absurd rfl ·), (absurd rfl ·)⟩
  have knows (t) : ∀ i ∈ S.begin.shown ++ drawn (S.online false), σ t i = S.pub true tosses (S.seenBoth mode index index') i := fun i hi => by
    unfold System.pub
    split
    next a => exact ((pub t).draws i a).2
    next a => have hi := (List.mem_append.1 hi).resolve_right a; exact (first t i (sub hi)).trans (both_sees yes i hi).symm
  have timed₁ := timed.1 (by simp [Timed, PairPlans.begin, How.bare])
  obtain ⟨seeds, uniform, fits, solved⟩ : ∃ seeds : S.Reel H → Tape p H.view.items.length H.size, (PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧
      (∀ t (j : ℕ) (item : Item), H.view.items[j]? = some item → item.Fits h.z (showings S.toGround (S.pub true tosses (S.seenBoth mode index index')) H.view (S.online false)) (σ t) (tapeLeaf (seeds t) j) ∧
        item.Spare S.toGround h.z (extra item) (σ t) (tapeLeaf (seeds t) j)) ∧ ∀ t id how, .made id how ∈ H.view.solve → how.bare → σ t id = how.val 0 0 (σ t) (S.toss true tosses).coins := by
    rcases hides with hides | veils
    · skip
      obtain ⟨seeds, uniform, fits⟩ := priv.seedsBy b (extra := extra) (fun u hu q e t => priv.showingAt b pub hides knows points hu e t) (priv.rooted pub hides knows points) hides (fun f lo cnt T hi => by
        rw [points_length]
        exact (few f lo cnt T hi).trans (View.reach_le ..)) fun f lo cnt T hi => padded_showings (few f lo cnt T hi) fun _ => .inl rfl
      exact ⟨seeds, uniform.1, fits, timed₁.made (S := S.toPrograms) (batch := true) rfl (timed.2 nofun) hides⟩
    obtain ⟨seeds, _, k⟩ := veils p _ _ _ σ tosses _ extra S.prime (List.forall_mem_cons.2 ⟨fun _ => rfl, List.forall_mem_singleton.2 fun _ => rfl⟩) priv ⟨b.1, b.2, b.3, b.4, b.5⟩ pub timed₁ (timed.2 nofun) (fun t i m _ => knows t i m) few fun _ _ _ _ _ _ => .inl rfl
    exact ⟨seeds, k.even, k.fits, k.made⟩
  refine ⟨seeds, uniform, fun t => ?_⟩
  intro run kept
  obtain ⟨sent, was, e⟩ := play (fun σ ρ => ((false, σ, ρ) : System.Outcome p)) (fun z σ ρ => if false then S.hoped (H.plan true false (W.model.branch x.1)) σ else
    allPass S.config z σ ρ ∧ S.Served H W mode x t texts (false, visible z σ, ρ)) t (S.copies H x drawn') [] fun f hf => by
      obtain ⟨n, r, a, -, c⟩ := words f hf
      refine ⟨mem_ids_of a, _, c, fun x y e place _ => ?_⟩
      cases fixed_unique tidy.apart e a
      rcases List.mem_pair.1 hf with rfl | rfl <;> rfl
  replace e : run = _ := e
  rw [e] at kept ⊢
  rw [hz] at kept pub fits was ⊢
  obtain ⟨pass, served⟩ := @of_decide_eq_true _ (_) kept
  refine ⟨σ t, ⟨knows t, fun id f M s i r hm hf => ?_, fun j item e => (fits t j item e).1, (pub t).clipped, fun id ps body hm => ((pub t).did _ hm).2.2.2, fun id g hm => ((pub t).did _ hm _ _ rfl).2.2,
    fun c => allPass_holds (Pair.ran yes false).2.1 pass, solved t, b.dom t⟩, ((pub t).moves fun i hi => if_pos hi).symm, rfl, served, pub t, was, fun j item e => (fits t j item e).2⟩
  · obtain ⟨-, -, h1, h2, h3⟩ := (pub t).did _ hm
    obtain ⟨n, r', a, c, -⟩ := words f hf
    cases fixed_unique (pub t).apart h2 ((pub t).first.2 a)
    rw [h3, ((pub t).draws M h1).2, first t _ (mem_ids_of a)]
    refine clip_congr fun l hl => ?_
    obtain ⟨u, hu, y, hy, rfl⟩ := hl.two
    rw [shown _ c _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, hm, by simpa using ⟨u, hu, rfl⟩⟩)) (placeOf_lt i.top.succ_pos _)]
    exact ((congrFun (readLeaf_writeLeaf _ fun l => σ₀ f (_ :: l)) _).trans (clip_in _ (In.single hy))).symm
end Guarded
end KL
