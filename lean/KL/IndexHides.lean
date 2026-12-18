-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexHides.lean: completeness, rare drops and hiding at every string. -/
import KL.IndexProver
import KL.IndexCompile
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Spun
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted _root_.KL.Guarded
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] (S : Spun p) (H : PairPlans) (W : S.Witnesses) (T : ServiceTypes) (proof : T.Package → ProofFiles) (safeguard : T.Provider → S.Bare)
  (first : S.Mode) {ε : ℝ≥0∞} (yes : S.passes) (plans : H.passes S.toPair) (one : S.Settled) (total : S.Meets H W)
abbrev laidAll := Iop.FamilyLayout.at (T := S.honestKinds H T proof) S.strings S.spun
abbrev clad := (S.customs H W T proof safeguard first).honest.dress (S.laidAll H T proof) (S.even H W T proof safeguard first)
variable {S H W} in
theorem Meets.few (total : S.Meets H W) (mode requests) (ok : W.admits mode requests) : requests.length ≤ S.slots := (total.2.2 [] (W.model.blank, W.blank) mode requests (.inl ok)).1
include plans total
theorem branch_lt (w) : W.model.branch w < S.batch.rules.length := (total.1 w).1.trans_eq ((List.length_map _).trans (of_decide_eq_true plans).2.1)
theorem entry_at (string mode x) : (S.at string).entry H (W.at string x) mode (W.load string x) = S.entry H W mode x := by
  have blind := ((of_decide_eq_true plans).2.2.2.2.2.2 _ (S.branch_lt H W plans total x.1)).1
  have key (tape mine) : (S.at string).sealed H (W.at string x) mode (W.load string x) tape mine = (S.at []).sealed H (W.at [] x) mode (W.load [] x) tape mine := by
    refine congrArg (writeLeaf _) (congrArg (clip _) (funext fun l => sumT_congr _ (fun i hi => ite_congr rfl (fun _ => rfl) fun _ => congrArg (Option.elim _ · _) ?_) (fun _ _ => rfl) fun _ _ _ _ => rfl))
    have : i ∉ S.index.made.map (·.1) := fun m => blind i (.tail _ m) hi
    exact (make_old this).trans (make_old this).symm
  funext tape texts slot
  simp only [entry, Guarded.entry, key]; rfl
include yes one
theorem seldom {certs tails} (ok : H.hopeful S.toPair certs tails) (far : Tailed S.toGround certs) : S.Seldom H W T proof safeguard first (up tails.count) := by
  obtain ⟨once, -⟩ := of_decide_eq_true ok
  have a := sides yes; have b := planSides plans; have c : S.model.OneSetting := ⟨(one []).1.1.1, nofun⟩
  refine ⟨fun x string coins => (ENNReal.tsum_le_tsum fun drawn => mul_le_mul_right (add_le_add ?_ ((add_zero _).trans_le ?_)) _).trans ((mean_pair _ _).trans_le ((add_le_add
      (tails.tails.mean false (W.model.branch x.1) fun _ => le_rfl) ((tails.side true).mean false ((W.safe string).branch (W.load string x).2) fun _ => le_rfl)).trans_eq (up_add _ _).symm)),
    fun ⟨x, string, batch, coins, drawn⟩ admits => (tails.tails.mean true (W.model.branch x.1) fun tape => ?_).trans (up_mono le_self_add)⟩
  · obtain ⟨k, t, -⟩ := System.cp_core_once (ω := W.model.once x.1) (w := x.1) a.1 b.1 drawn.1 (digestBytes (coins 0).1) false
    exact (System.once_dropped a.1 b.1 c total.1 _ _ _).trans
      (System.tails_run (b := false) (tails := tails.side false) a.1 b.1 (total.1 _).1 far (once false) c.1 k t rfl fun P sub _ => (total.1 _).2.1.sub sub)
  · obtain ⟨k, t, -⟩ := System.cp_core_once (S := (S.at string).safe) (ω := (W.safe string).once (W.load string x).2) (w := (W.load string x).2) a.2 b.2 drawn.2 (digestBytes (coins 1).1) false
    exact (System.once_dropped (S := (S.at string).safe) a.2 b.2 (one string).1.2 (total.2.1 string) _ _ _).trans
      (System.tails_run (S := (S.at string).safe) a.2 b.2 (total.2.1 _ _).1 far (once true) (one string).1.2.1 k t rfl fun P sub _ => (total.2.1 _ _).2.1.sub sub)
  have := (one string).2; have hd := S.branch_lt H W plans total x.1
  have fit := total.2.2 string x _ _ (admits.imp_right (congrArg (List.map Prod.fst)))
  have key (u v) (e : (S.at string).Indexed H (W.load string x) drawn u v) := (CpEnds.dropped (ends_at (S := S.at string) yes plans (one string).1 hd tape false fit e)).trans
    ((S.at string).hazard_at _ _ yes plans ok (one string).1 far hd fit tape e)
  rw [System.texts, List.map_map] at key
  exact key _ _ ⟨(System.once_index a.1 b.1 c total.1 _ _ _ _ _).2, (System.once_index (S := (S.at string).safe) a.2 b.2 (one string).1.2 (total.2.1 string) _ _ _ _ _).2⟩
theorem accepts (x drawn string) {next : Iop.Words ℕ → Bytes × Bytes → Prop} (h : ∀ index, (S.at string).safe.CpIndex (W.load string x).2 (S.safe.tailOf (S.plansOf H true) drawn 1) index →
      next [(guardWord, ⟨(S.safe.codeAt true).n, 16 * S.safe.rows⟩, column S.safe.rows (S.safe.wordOf (S.safe.tailOf (S.plansOf H true) drawn 1) (W.load string x).2.1))] (index, [])) :
    S.indexScheme.Accepts string (S.guardProver H W x drawn) 1 next := by
  obtain ⟨a, b, c⟩ := System.once_accepts (S := (S.at string).safe) (sides yes).2 (planSides plans).2 (one string).1.2 (total.2.1 string) guardWord string _ drawn h
  refine ⟨a, b, fun point second e => ⟨(c point second e).1, ?_⟩⟩
  have := (c point second e).2
  change Iop.Verifier.Accepts _ _ ((S.at string).safe.proofOnce _ _ _) ((S.at string).safe.attemptOnce _ _ _ _ _ _ _) _ at this ⊢
  exact this
/-- **Completeness at all strings and coins.** -/
theorem complete (right : S.Rights) (x : S.Secrets) : (S.customs H W T proof safeguard first).honest.Complete x x.1 x.2 W.admits fun mode entry outcome =>
    ∀ slot < S.slots, (entry slot).verdictMasks.length = 16 * volume S.maskShape ∧ ∃ v ∈ S.read mode outcome slot (entry slot).verdictMasks,
      S.relation x.1 mode (entry slot).prompt (entry slot).output → S.IsRight mode x.1.1 x.2.1 (entry slot).prompt (entry slot).output v := by
  intro mode drawn tape requests admits committers prover
  have hd := S.branch_lt H W plans total x.1
  have key (property : System.Outcome p → Prop) (hp : ∀ out, (S.at []).Served H (W.at [] x) mode (W.load [] x) tape (System.texts requests) out → property out) :
      Iop.Protocol.AcceptsBatch _ committers prover property := by
    refine fun string _ => System.once_accepts (sides yes).1 (planSides plans).1 ⟨(one []).1.1.1, nofun⟩ total.1 given string x.1 drawn.1 fun index a => ⟨nofun, ?_⟩
    rintro _ ⟨⟩
    refine S.accepts H W yes plans one total x drawn.2 string fun index' b later => ⟨rfl, ?_⟩
    have := (one string).2
    obtain ⟨fin, e, done, last, -⟩ := final_of yes plans later hd
    obtain ⟨c, -, words⟩ := both_core (S := S.at string) (H := H) (W := W.at string x) (x := W.load string x) (drawn := drawn) (texts := System.texts requests) (rand := tapeLeaf tape) (mode := mode) yes later ⟨a, b⟩
    have none := (((of_decide_eq_true plans).2.2.2.2.2.2 _ hd).2 later).1
    have drop {σ} {K A : Prop} (h : S.hoped (H.plan true later (W.model.branch x.1)) σ → K) (a : K → A) : ¬later ∧ ¬K ∨ A := by
      by_cases k : K
      exacts [.inr (a k), .inl ⟨fun s => k (h fun d hd => absurd (none s ▸ hd) List.not_mem_nil), k⟩]
    replace hp out (k : (S.at string).Served H (W.at string x) mode (W.load string x) tape (System.texts requests) out) := hp out (by rw [Guarded.Served, S.entry_at H W plans total] at k; exact k)
    cases later <;> exact Eq.mp (congrArg (Iop.Verifier.Accepts (Name := ℕ) _ _ · _ _) (congrArg (verifier _ _ _ _ _ · _) (both_visible (S := S.at string) yes)))
      (c.accepts ((one string).1.1.2 mode) e done (last ▸ (Pair.ran yes _).2.1) words
        ((ends_at (S := S.at string) yes plans (one string).1 hd tape _ (total.2.2 string x mode requests (.inl admits)) ⟨a, b⟩).mono fun z σ ρ h => drop h fun k => ⟨k.1, hp _ k.2⟩))
  refine ⟨rfl, by rintro _ ⟨⟩; rfl, key _ fun out h slot hs => ⟨writeLeaf_length _ _, _, (h slot hs).2, fun rel => ?_⟩, fun i request hi rel => ?_⟩
  · rw [← bare_full x.2 (W.index [] x), (right.2 (S.full _ _) (clip_clip _ _)).2]
    exact (S.at []).verdict_at H _ yes (right.1 []) hd (total.2.2 [] x mode requests (.inl admits)) hs rel
  have text : (System.texts requests).getD i ([], []) = (request.prompt, request.output) := by simp [System.texts, hi]
  have lt := (List.getElem?_eq_some_iff.1 hi).1.trans_le (total.few mode requests admits)
  exact ⟨congrArg Prod.fst text, congrArg Prod.snd text, lt, key _ fun out h => ⟨writeLeaf_length _ _, (h i lt).1 (by simp only [Guarded.entry, text]; exact rel)⟩⟩
omit one
variable {S H T proof} in
/-- The same start in the system at its string. -/
abbrev Witnesses.ahead (b : Iop.Before (S.honestKinds H T proof) S.Secrets) : Iop.Before ((S.at b.string).honestKinds H T proof) (S.at b.string).Secrets := ⟨W.load b.string b.secrets, b.string, b.batch, b.coins, b.randomness⟩
/-- **The simulators at the string meet the library's notion.** -/
def hides (rare : S.Seldom H W T proof safeguard first ε) : (S.customs H W T proof safeguard first).honest.Hides (S.tells W) W.admits H.opens H.serves H.spare ε where
  offline string := (S.at string).simulateStart H
  places _ _ tosses i := S.openedOf tosses (if i = 0 then given else guardWord)
  online mode string tosses _ := (S.at string).simulateBoth H.view H.size mode tosses
  abort _ := ε
  commitments x string coins places _ few := by
    intro cut
    obtain ⟨a, ea, ha⟩ := System.once_view W.model (sides yes).1 (planSides plans).1 x.1 (total.1 _).1 given string (coins 0) (places 0) (few 0)
    obtain ⟨b, eb, hb⟩ := System.once_view (W.safe string) (sides yes).2 (planSides plans).2 (W.load string x).2 (total.2.1 _ _).1 guardWord string (coins 1) (places 1) (few 1)
    have : (S.at string).simulateStart H coins = (PMF.uniformOfFintype (S.Both H)).map fun t => [a t.1, b t.2] := by
      refine (congrArg₂ (fun u v : PMF (List (Iop.Offline ℕ)) => u.bind fun a => v.map (a ++ ·)) ea eb).trans ?_
      simp only [uniform_pair, PMF.bind_map, PMF.map_bind, PMF.map_comp]
      rfl
    refine dominated_seeds this.symm fun t kept => ?_
    exact congrArg₂ (fun u v => [u, v]) (ha t.1 (kept (_, 0) List.mem_cons_self)) (hb t.2 (kept (_, 1) (List.mem_cons_of_mem _ List.mem_cons_self)))
  batch before tosses _ := by
    obtain ⟨seeds, even, core⟩ := batch_view _ H (W.at _ before.secrets) T proof (fun _ => (W.ahead before).secrets.2) first yes plans (W.ahead before) (S.branch_lt H W plans total _) tosses
    refine dominated_copy (even := even) fun t kept => ?_
    obtain ⟨moves, result, -⟩ := core t kept
    exact congrArg₂ (fun m r => (1, (([0, 0] : Bytes), m, r), _)) moves.symm result.symm
  few _ _ tosses i := (S.openedOf_le tosses _).trans ((of_decide_eq_true plans).2.2.1 _ (by split <;> simp [Pair.begin]))
  masks before tosses runs _ t _ kept := by
    obtain ⟨seeds, -, core⟩ := batch_view _ H (W.at _ before.secrets) T proof (fun _ => (W.ahead before).secrets.2) first yes plans (W.ahead before) (S.branch_lt H W plans total _) tosses
    obtain ⟨-, result, served⟩ := core t kept
    rw [Guarded.Served, S.entry_at H W plans total] at served
    erw [result]
    refine ⟨fun member mem => ?_, fun _ slot (lt : slot < S.slots) => ?_⟩
    · have found := List.mem_zipIdx_iff_getElem?.1 mem
      have lt : member.2 < S.slots := by
        have := (List.getElem?_eq_some_iff.1 found).1
        have : _ ≤ S.slots := (total.2.2 [] before.secrets _ _ (runs.1.imp And.right fun h => congrArg _ h.2)).1
        rw [List.length_map] at this; omega
      have text : (before.batch.members.map fun member => (member.1.prompt, member.1.output)).getD member.2 ([], []) = (member.1.1.prompt, member.1.1.output) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, found]; rfl
      refine ⟨lt, fun _ h => ne_of_lt h, fun rel => ⟨congrArg Prod.fst text, congrArg Prod.snd text, ?_⟩⟩
      obtain ⟨mine, input⟩ := Option.isSome_iff_exists.1 (rel.2.2 _ lt)
      have := (served _ lt).1
      change _ → S.client .. = true at this
      change (S.input _ member.2 _ _).map _ = some ((S.entry H W _ _ t _ member.2).masks, _)
      simp only [entry, Guarded.entry, text, client, input] at this ⊢
      exact congrArg (fun x => some (x, List.replicate 20 0)) (S.unsealed_eq H yes plans (of_decide_eq_true (this rel)).2)
    · have pass := List.find?_some (served _ lt).2
      refine (S.unsealed_eq H yes plans pass).symm.trans (congrArg (fun v => S.unsealed H _ (S.reading _ slot v)) ?_)
      show W.verdict .. = Option.getD ((S.reports W _ _ _)[slot]?.bind some) 0
      simp [reports, lt, System.texts, comp_def]
  rare := by rw [Compiler.mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  abortOffline x string coins _ := rare.1 x string coins
  abortOnline before runs := rare.2 before (runs.1.imp And.right And.right)
theorem noGuess (admits) : (S.customs H W T proof safeguard first).honest.LeavesUnguessable (S.laidAll H T proof) admits (S.guess H) :=
  ⟨fun _ _ _ _ => unguessable_none fun _ (i, _) => Option.bind_eq_none_iff.2 fun _ _ => by split <;> exact Option.bind_eq_none_iff.2 fun _ _ => rfl,
    fun before tosses _ => guess_online _ H (W.at _ before.secrets) T proof (fun _ => (W.ahead before).secrets.2) first yes plans (W.ahead before) (S.branch_lt H W plans total _) tosses⟩
omit plans total
omit yes in
theorem shares {a b c : ℕ} : a ≤ a + b + c - c ∧ b ≤ a + b + c - c - a := by omega
theorem few_string : Few (drawString S.index.pieces) S.index.counts.sum (·.length = S.index.pieces.length) := few_le (few_mapM (c := 1) fun _ _ => few_hash _) (by rw [mul_one, Index.length_pieces])
theorem cladSmall (small : 0 < S.slots) (admits) : (S.clad H W T proof safeguard first).Small admits S.toPair.sizes :=
  have at' string x := Guarded.cladSmall (S.at string) H (W.at string x) T proof (fun _ => (W.load string x).2) first yes small fun _ _ => True
  { draws := ⟨fun _ => trivial, fun _ _ => trivial⟩
    oneRelease _ _ _ := rfl
    slots _ := ⟨small, le_rfl⟩
    offline x string coins _ drawn m := by
      refine ⟨FewAlg.queryBound (Q := Any) (Counted.step (m := DeterministicOracleAlgorithm) (a := S.toPair.sizes.start) (P := Any)
        (Counted.step (S.few_string yes) (fun string _ => ?_) (Nat.le_add_left _ _)) (fun _ _ => done trivial) le_rfl), ((at' string x).offline (W.load string x) [] coins ⟨.inl trivial, rfl, nofun⟩ drawn m).2⟩
      exact Counted.step (S.model.named_release _ W.model given "weights" "link" "sample" (sides yes).1 x.1 drawn.1) (fun _ _ => Counted.step ((S.at string).safe.named_release _ (W.safe string) guardWord "safeguard" "link2" "sample2" (sides yes).2 (W.load string x).2 drawn.2)
        (fun _ _ => done trivial) shares.2) shares.1
    online b r := (at' b.string b.secrets).online ⟨W.load b.string b.secrets, [], b.batch, b.coins, b.randomness⟩ ⟨.inl ⟨trivial, trivial⟩, ⟨rfl, nofun⟩, r.2.2⟩ }
theorem cladWithin : (S.clad H W T proof safeguard first).Within S.forest (2 ^ 35) :=
  have at' string x := Guarded.cladWithin (S.at string) H (W.at string x) T proof (fun _ => (W.load string x).2) first yes
  { two := ⟨Nat.le_add_left _ _, by norm_num⟩
    offline := fun x string => (at' string x).offline (W.load string x) string
    online := fun mode x drawn tape texts => ⟨(Nat.le_add_left _ _).trans (Nat.le_add_right _ _), _,
      shapes_fit' (S.lengths.2.2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) (Option.isSome_of_eq_some (Pair.ran yes false).1),
      fun string _ _ => ((S.at string).both_follows H (W.at string x) yes mode (W.load string x) drawn tape texts _ _ false).sends'⟩ }
theorem setApart : (S.customs H W T proof safeguard first).honest.Apart (S.laidAll H T proof) :=
  have at' string x := Guarded.setApart (S.at string) H (W.at string x) T proof (fun _ => (W.load string x).2) first yes
  ⟨fun _ => (pieces_ok yes).imp_right And.left, (at' [] (W.model.blank, W.blank)).cells, fun _ => ⟨show dom ≠ given by decide, by rintro _ ⟨⟩; exact show dom ≠ given by decide⟩,
    fun mode x string => (at' string x).seals mode (W.load string x) string⟩
theorem fitsFound (light : ∀ second, S.toils second 32) : (S.workers H W T proof safeguard).FitFound S.spun := fun _ _ _ _ _ _ low =>
  ⟨S.index.length_pieces, ⟨show dom ≠ given by decide, by rintro _ ⟨⟩; exact show dom ≠ given by decide⟩, ⟨show 1 < 2 ^ 32 by norm_num, low.trans_lt (of_decide_eq_true yes).2.1, rfl⟩,
    fun second => ⟨fun j => (S.model.low' _ _ j).2 _ ((of_decide_eq_true (light second)).1 false), fun j => (S.safe.low' _ _ j).2 _ ((of_decide_eq_true (light second)).1 true)⟩,
    fun _ _ _ _ j => (S.work_le _ j).2 _ (of_decide_eq_true (light _)).2⟩
end KL.Spun
