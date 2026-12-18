-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexValid.lean: KL/IndexHides and IndexZk for provers whose secrets are valid only in some pairs. -/
import KL.IndexLift
import KL.GuardTwoZk
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Spun.Valid
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted _root_.KL.Guarded
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] (S : Spun p) (H : PairPlans) (W : S.Witnesses) (T : ServiceTypes) (proof : T.Package → ProofFiles) (safeguard : T.Provider → S.Bare) (first : S.Mode) (V : S.Secrets → Prop) {ε : ℝ≥0∞}
/-- **The third debt**, the batch's only for valid secrets, such as the simulator's. -/
def Meets : Prop := S.model.Total (S.plansOf H false) W.model ∧ (∀ string, (S.at string).safe.Total (S.plansOf H true) (W.safe string)) ∧ V (W.model.blank, W.blank) ∧
  ∀ string x mode requests, V x → W.admits mode requests ∨ requests = [] → (S.at string).Met H (W.at string x) (W.load string x) mode requests
def customs : Iop.Hiding (S.workers H W T proof safeguard) ℕ := { S.customs H W T proof safeguard first with Valid := V }
def Seldom (ε : ℝ≥0∞) : Prop := let honest := (customs S H W T proof safeguard first V).honest
  (∀ x string coins, ∑' drawn, honest.sample drawn * ((honest.held first x string coins drawn).map (·.attempt.dropped)).sum ≤ ε) ∧
  ∀ before : Iop.Before _ _, V before.secrets → W.admits before.batch.mode (before.batch.members.map (·.1)) ∨ before.batch.members = [] →
    ∑' tape, honest.tape before.batch.mode tape * (honest.attempt before tape).2.dropped ≤ ε
variable {V} (yes : S.passes) (plans : H.passes S.toPair) (one : S.Settled) (total : Meets S H W V)
include plans total
theorem branch_lt (w) : W.model.branch w < S.batch.rules.length := (total.1 w).1.trans_eq ((List.length_map _).trans (of_decide_eq_true plans).2.1)
theorem entry_at (string mode x) : (S.at string).entry H (W.at string x) mode (W.load string x) = S.entry H W mode x := by
  have blind := ((of_decide_eq_true plans).2.2.2.2.2.2 _ (branch_lt S H W plans total x.1)).1
  have key (tape mine) : (S.at string).sealed H (W.at string x) mode (W.load string x) tape mine = (S.at []).sealed H (W.at [] x) mode (W.load [] x) tape mine := by
    refine congrArg (writeLeaf _) (congrArg (clip _) (funext fun l => sumT_congr _ (fun i hi => ite_congr rfl (fun _ => rfl) fun _ => congrArg (Option.elim _ · _) ?_) (fun _ _ => rfl) fun _ _ _ _ => rfl))
    have : i ∉ S.index.made.map (·.1) := fun m => blind i (.tail _ m) hi
    exact (make_old this).trans (make_old this).symm
  funext tape texts slot
  simp only [entry, Guarded.entry, key]; rfl
include yes one
theorem seldom {certs tails} (ok : H.hopeful S.toPair certs tails) (far : Tailed S.toGround certs) : Seldom S H W T proof safeguard first V (up tails.count) := by
  obtain ⟨once, -⟩ := of_decide_eq_true ok
  have a := sides yes; have b := planSides plans; have c : S.model.OneSetting := ⟨(one []).1.1.1, nofun⟩
  refine ⟨fun x string coins => (ENNReal.tsum_le_tsum fun drawn => mul_le_mul_right (add_le_add ?_ ((add_zero _).trans_le ?_)) _).trans ((mean_pair _ _).trans_le ((add_le_add
      (tails.tails.mean false (W.model.branch x.1) fun _ => le_rfl) ((tails.side true).mean false ((W.safe string).branch (W.load string x).2) fun _ => le_rfl)).trans_eq (up_add _ _).symm)),
    fun ⟨x, string, batch, coins, drawn⟩ valid admits => (tails.tails.mean true (W.model.branch x.1) fun tape => ?_).trans (up_mono le_self_add)⟩
  · obtain ⟨k, t, -⟩ := System.cp_core_once (ω := W.model.once x.1) (w := x.1) a.1 b.1 drawn.1 (digestBytes (coins 0).1) false
    exact (System.once_dropped a.1 b.1 c total.1 _ _ _).trans
      (System.tails_run (b := false) (tails := tails.side false) a.1 b.1 (total.1 _).1 far (once false) c.1 k t rfl fun P sub _ => (total.1 _).2.1.sub sub)
  · obtain ⟨k, t, -⟩ := System.cp_core_once (S := (S.at string).safe) (ω := (W.safe string).once (W.load string x).2) (w := (W.load string x).2) a.2 b.2 drawn.2 (digestBytes (coins 1).1) false
    exact (System.once_dropped (S := (S.at string).safe) a.2 b.2 (one string).1.2 (total.2.1 string) _ _ _).trans
      (System.tails_run (S := (S.at string).safe) a.2 b.2 (total.2.1 _ _).1 far (once true) (one string).1.2.1 k t rfl fun P sub _ => (total.2.1 _ _).2.1.sub sub)
  have := (one string).2; have hd := branch_lt S H W plans total x.1
  have fit := total.2.2.2 string x _ _ valid (admits.imp_right (congrArg (List.map Prod.fst)))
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
theorem complete (right : S.Rights) (x : S.Secrets) (valid : V x) : (customs S H W T proof safeguard first V).honest.Complete x x.1 x.2 W.admits fun mode entry outcome =>
    ∀ slot < S.slots, (entry slot).verdictMasks.length = 16 * volume S.maskShape ∧ ∃ v ∈ S.read mode outcome slot (entry slot).verdictMasks,
      S.relation x.1 mode (entry slot).prompt (entry slot).output → S.IsRight mode x.1.1 x.2.1 (entry slot).prompt (entry slot).output v := by
  intro mode drawn tape requests admits committers prover
  have hd := branch_lt S H W plans total x.1
  have key (property : System.Outcome p → Prop) (hp : ∀ out, (S.at []).Served H (W.at [] x) mode (W.load [] x) tape (System.texts requests) out → property out) :
      Iop.Protocol.AcceptsBatch _ committers prover property := by
    refine fun string _ => System.once_accepts (sides yes).1 (planSides plans).1 ⟨(one []).1.1.1, nofun⟩ total.1 given string x.1 drawn.1 fun index a => ⟨nofun, ?_⟩
    rintro _ ⟨⟩
    refine accepts S H W yes plans one total x drawn.2 string fun index' b later => ⟨rfl, ?_⟩
    have := (one string).2
    obtain ⟨fin, e, done, last, -⟩ := final_of yes plans later hd
    obtain ⟨c, -, words⟩ := both_core (S := S.at string) (H := H) (W := W.at string x) (x := W.load string x) (drawn := drawn) (texts := System.texts requests) (rand := tapeLeaf tape) (mode := mode) yes later ⟨a, b⟩
    have none := (((of_decide_eq_true plans).2.2.2.2.2.2 _ hd).2 later).1
    have drop {σ} {K A : Prop} (h : S.hoped (H.plan true later (W.model.branch x.1)) σ → K) (a : K → A) : ¬later ∧ ¬K ∨ A := by
      by_cases k : K
      exacts [.inr (a k), .inl ⟨fun s => k (h fun d hd => absurd (none s ▸ hd) List.not_mem_nil), k⟩]
    replace hp out (k : (S.at string).Served H (W.at string x) mode (W.load string x) tape (System.texts requests) out) := hp out (by rw [Guarded.Served, entry_at S H W plans total] at k; exact k)
    cases later <;> exact Eq.mp (congrArg (Iop.Verifier.Accepts (Name := ℕ) _ _ · _ _) (congrArg (verifier _ _ _ _ _ · _) (both_visible (S := S.at string) yes)))
      (c.accepts ((one string).1.1.2 mode) e done (last ▸ (Pair.ran yes _).2.1) words
        ((ends_at (S := S.at string) yes plans (one string).1 hd tape _ (total.2.2.2 string x mode requests valid (.inl admits)) ⟨a, b⟩).mono fun z σ ρ h => drop h fun k => ⟨k.1, hp _ k.2⟩))
  refine ⟨rfl, by rintro _ ⟨⟩; rfl, key _ fun out h slot hs => ⟨writeLeaf_length _ _, _, (h slot hs).2, fun rel => ?_⟩, fun i request hi rel => ?_⟩
  · rw [← bare_full x.2 (W.index [] x), (right.2 (S.full _ _) (clip_clip _ _)).2]
    exact (S.at []).verdict_at H _ yes (right.1 []) hd (total.2.2.2 [] x mode requests valid (.inl admits)) hs rel
  have text : (System.texts requests).getD i ([], []) = (request.prompt, request.output) := by simp [System.texts, hi]
  have lt := (List.getElem?_eq_some_iff.1 hi).1.trans_le (total.2.2.2 [] x mode requests valid (.inl admits)).1
  exact ⟨congrArg Prod.fst text, congrArg Prod.snd text, lt, key _ fun out h => ⟨writeLeaf_length _ _, (h i lt).1 (by simp only [Guarded.entry, text]; exact rel)⟩⟩
omit one
/-- **The simulators at the string meet the compiler's notion of hiding.** -/
def hides (rare : Seldom S H W T proof safeguard first V ε) : (customs S H W T proof safeguard first V).honest.Hides (S.tells W) W.admits H.opens H.serves H.spare ε where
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
    obtain ⟨seeds, even, core⟩ := batch_view _ H (W.at _ before.secrets) T proof (fun _ => (W.ahead before).secrets.2) first yes plans (W.ahead before) (branch_lt S H W plans total _) tosses
    refine dominated_copy (even := even) fun t kept => ?_
    obtain ⟨moves, result, -⟩ := core t kept
    exact congrArg₂ (fun m r => (1, (([0, 0] : Bytes), m, r), _)) moves.symm result.symm
  few _ _ tosses i := (S.openedOf_le tosses _).trans ((of_decide_eq_true plans).2.2.1 _ (by split <;> simp [Pair.begin]))
  masks before tosses runs valid t _ kept := by
    obtain ⟨seeds, -, core⟩ := batch_view _ H (W.at _ before.secrets) T proof (fun _ => (W.ahead before).secrets.2) first yes plans (W.ahead before) (branch_lt S H W plans total _) tosses
    obtain ⟨-, result, served⟩ := core t kept
    rw [Guarded.Served, entry_at S H W plans total] at served
    erw [result]
    refine ⟨fun member mem => ?_, fun _ slot (lt : slot < S.slots) => ?_⟩
    · have found := List.mem_zipIdx_iff_getElem?.1 mem
      have lt : member.2 < S.slots := by
        have := (List.getElem?_eq_some_iff.1 found).1
        have : _ ≤ S.slots := (total.2.2.2 [] before.secrets _ _ valid (runs.1.imp And.right fun h => congrArg _ h.2)).1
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
  abortOnline before runs := rare.2 before (runs.1.elim And.left fun h => h.1 ▸ total.2.2.1) (runs.1.imp And.right And.right)
theorem noGuess (admits) : (customs S H W T proof safeguard first V).honest.LeavesUnguessable (S.laidAll H T proof) admits (S.guess H) :=
  ⟨fun _ _ _ _ => unguessable_none fun _ (i, _) => Option.bind_eq_none_iff.2 fun _ _ => by split <;> exact Option.bind_eq_none_iff.2 fun _ _ => rfl,
    fun before tosses _ => guess_online _ H (W.at _ before.secrets) T proof (fun _ => (W.ahead before).secrets.2) first yes plans (W.ahead before) (branch_lt S H W plans total _) tosses⟩
omit plans total

/-! ## Compiled -/
variable (V)
def even : (customs S H W S.bareKinds id id first V).honest.Draws := let e := S.even H W S.bareKinds id id first; ⟨e.sample, e.tape, e.laws⟩
def manners : Iop.Hiding (S.staff H W) ℕ := saltedLaws (customs S H W S.bareKinds id id first V) (even S H W first V) S.forest (2 ^ 35)
/-- The compiled honest side. -/
abbrev kernel := ((manners S H W first V).laidOut S.spun (S.lots H) (saltedUniform (customs S H W S.bareKinds id id first V) (even S H W first V) S.forest (2 ^ 35))).honest
abbrev clad := (customs S H W S.bareKinds id id first V).honest.dress (S.laidAll H S.bareKinds id) (even S H W first V)
theorem small (some : 0 < S.slots) : (clad S H W first V).Small W.admits S.toPair.sizes := have a := S.cladSmall H W S.bareKinds id id first yes some W.admits
  ⟨a.draws, a.oneRelease, a.slots, fun x s c k => a.offline x s c ⟨.inl trivial, k.2⟩, fun b k => a.online b ⟨k.1.imp_left fun h => ⟨trivial, h.2⟩, k.2⟩⟩
theorem within : (clad S H W first V).Within S.forest (2 ^ 35) := have b := S.cladWithin H W S.bareKinds id id first yes; ⟨b.two, b.offline, b.online⟩
theorem apart : (customs S H W S.bareKinds id id first V).honest.Apart (S.laidAll H S.bareKinds id) := have a := S.setApart H W S.bareKinds id id first yes; ⟨a.1, a.2, a.3, a.4⟩
variable {S H W V} {certs tails}
include plans one total
/-- **At valid secrets** the files of both commitments, of all batches, clients and reports show only the leak; and clients are served and bit checks answered in every run. -/
theorem serves (right : S.Rights) (hopes : H.hopeful S.toPair certs tails) (far : Tailed S.toGround certs) (some : 0 < S.slots) (light : ∀ second, S.toils second 32) (batches queries bitChecks) (x : S.Secrets) (valid : V x) :
    ZeroKnowledgeBy (kernel S H W first V).simulator (((kernel S H W first V).service x).underRule endRule) (S.tells W x) ⟨W.admits, batches, queries, bitChecks⟩ (S.leakError H (up tails.count) batches queries + 1 / 2 ^ 250) ∧
    let A := S.bitCheckedService H W batches queries bitChecks
    HoldsInEveryRun ((ruledBitCheck A).service x.2 x.1) A.limits fun hash view => (ruledBitCheck A).ServesClients x.2 x.1 hash (view.onRequests fun _ => id) ∧ (ruledBitCheck A).ServesBits x.2 x.1 hash (view.onRequests fun _ => id) := by
  constructor
  · obtain ⟨kept⟩ := Iop.Proof.compiledProversHide (bounds := ⟨H.opens, H.serves, H.spare, _, S.guess H⟩) (manners S H W first V) S.spun (S.lots H) (saltedUniform _ (even S H W first V) S.forest (2 ^ 35))
      (hides_salted _ _ _ _ (hides S H W S.bareKinds id id first yes plans total (seldom S H W S.bareKinds id id first yes plans one total hopes far)))
      (unguessable_salted _ _ _ _ (noGuess S H W S.bareKinds id id first yes plans total _)) (apart_salted _ _ _ _ (apart S H W first V yes))
    have form : (kernel S H W first V).Form W.admits S.toPair.sizes := form_salted _ _ _ _ (small S H W first V yes some) (within S H W first V yes)
    have core := Twin2.atAll (kernel S H W first V) ⟨W.admits, batches, queries, bitChecks⟩ kept form (.inr rfl) x valid
    exact ZeroKnowledgeBy.underRule endRule_rare core
  have fit : (S.staff H W).FitFound S.spun := fun mode secrets r tape texts slot le =>
    let f := S.fitsFound H W S.bareKinds id id yes light mode secrets r.1 tape.1 texts slot le; ⟨f.1, f.2, f.3, f.4, f.5⟩
  have done : (S.staff H W).Complete (S.terms H W batches queries bitChecks) x.2 x.1 (Iop.Reads (S.terms H W batches queries bitChecks) x.1 fun mode w => S.IsRight mode w.1 x.2.1) := fun mode sent ok drawn tape => by
    obtain ⟨-, -, batch, seated⟩ := complete S H W S.bareKinds id id mode yes plans one total right x valid mode drawn.1 tape.1 sent ok
    have e : sent.map ((S.terms H W batches queries bitChecks).claimed () x.1 mode) = sent := List.map_id _
    dsimp only
    rw [show (S.terms H W batches queries bitChecks).claimChoice x.2 = () from rfl, e]
    exact ⟨batch, fun i request entry => ⟨(List.getElem?_eq_some_iff.1 entry).1.trans_le (total.2.2.2 [] x _ _ valid (.inl ok)).1, seated i request entry⟩⟩
  exact Crew.ruled_at (Iop.Proof.completeFound (T := S.bitCheckKinds H) _ _ _ _ _ x.2 done fit (papersFit batches queries bitChecks))
    (Iop.Proof.bitsReadFound (T := S.bitCheckKinds H) _ _ _ _ _ x.2 (S.bitChecking H W) done fit (bitCheckingFits batches queries bitChecks yes x.2 x.1))
end KL.Spun.Valid
