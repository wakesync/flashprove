-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexTwoZk.lean: the service with several programs on one index is complete and hides. As KL/GuardTwoZk, whose lemmas hold at each string. -/
import KL.IndexTwo
import KL.GuardTwoZk
import KL.IndexZk
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Troupe
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted CodeToy.Argument Compiler.Proof _root_.KL.Guarded
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] {I : Type} {C : Troupe p I} {w b n : ℕ} {g ε : ℝ≥0∞} (r : C.Steady w b n g ε)
  (first : C.Mode) (blank : C.Secrets) {Valid : C.Secrets → Prop} {admits : C.Mode → List ClientRequest → Prop}
/-- The same start in the crew at its string. -/
abbrev ahead (b : Iop.Before (C.kinds (C.S.Both C.H)) C.Secrets) (string := b.string) : Iop.Before ((C.crew b.string b.secrets).kinds ((C.crew b.string b.secrets).S.Both C.H)) (C.crew b.string b.secrets).S.Secrets :=
  ⟨C.W.load b.string b.secrets, string, b.batch, b.coins, b.randomness⟩
include r
theorem Steady.one : (C.crew [] (C.W.model.blank, C.W.blank)).Steady w b n g ε := r.1 _ _
theorem Steady.entry_at (string) (m : C.Mode) (x) : ((C.crew string x).at m.1).entry (C.plan m.1) ((C.crew string x).wit m.1) m.2 (C.W.load string x) = C.entry m x := by
  have blind := ((of_decide_eq_true (r.one.plans m.1).1).2.2.2.2.2.2 _ (r.one.branch m.1 x.1)).1
  have key (tape mine) : ((C.crew string x).at m.1).sealed (C.plan m.1) ((C.crew string x).wit m.1) m.2 (C.W.load string x) tape mine = ((C.crew [] x).at m.1).sealed (C.plan m.1) ((C.crew [] x).wit m.1) m.2 (C.W.load [] x) tape mine := by
    refine congrArg (writeLeaf _) (congrArg (clip _) (funext fun l => sumT_congr _ (fun i hi => ite_congr rfl (fun _ => rfl) fun _ => congrArg (Option.elim _ · _) ?_) (fun _ _ => rfl) fun _ _ _ _ => rfl))
    have : i ∉ (C.room m.1).index.made.map (·.1) := fun m => blind i (.tail _ m) hi
    exact (make_old this).trans (make_old this).symm
  funext tape texts slot
  simp only [entry, Guarded.entry, key]; rfl
variable (met : ∀ x m requests, Valid x ∧ admits m requests ∨ x = blank ∧ requests = [] → C.Met x m requests)
include met
def Steady.hides : (C.customs first blank Valid).honest.Hides C.tells admits C.H.opens C.H.serves C.H.spare ε where
  offline string coins := (C.S.at string).simulateStart C.H coins
  places m _ tosses i := (C.room m.1).openedOf tosses (if i = 0 then given else guardWord)
  online m string tosses _ := ((C.fed string).at m.1).simulateBoth (C.plan m.1).view C.H.size m.2 tosses
  abort _ := ε
  commitments x string coins places _ few := by
    intro cut
    have k := r.1 string x
    obtain ⟨a, ea, ha⟩ := System.once_view C.W.model (Guarded.sides k.base.1.passes).1 k.sides.1 x.1 (k.once.1 _).1 given string (coins 0) (places 0) (few 0)
    obtain ⟨b, eb, hb⟩ := System.once_view (C.W.safe string) (Guarded.sides k.base.1.passes).2 k.sides.2 (C.W.load string x).2 (k.once.2 _).1 guardWord string (coins 1) (places 1) (few 1)
    have : (C.S.at string).simulateStart C.H coins = (PMF.uniformOfFintype (C.S.Both C.H)).map fun t => [a t.1, b t.2] := by
      refine (congrArg₂ (fun u v : PMF (List (Iop.Offline ℕ)) => u.bind fun a => v.map (a ++ ·)) ea eb).trans ?_
      simp only [uniform_pair, PMF.bind_map, PMF.map_bind, PMF.map_comp]
      rfl
    refine dominated_seeds this.symm fun t kept => ?_
    exact congrArg₂ (fun u v => [u, v]) (ha t.1 (kept (_, 0) List.mem_cons_self)) (hb t.2 (kept (_, 1) (List.mem_cons_of_mem _ List.mem_cons_self)))
  batch before tosses _ := by
    obtain ⟨seeds, even, core⟩ := (r.1 before.string before.secrets).view first (ahead before).secrets (Valid := fun _ => True) (ahead before) tosses
    refine dominated_copy (even := even) fun t kept => ?_
    obtain ⟨moves, result, -⟩ := core t kept
    exact congrArg₂ (fun m r => (1, (([0, 0] : Bytes), m, r), _)) moves.symm result.symm
  few m _ tosses i := (((C.room m.1).openedOf_le tosses _).trans ((of_decide_eq_true (r.one.plans m.1).1).2.2.1 _ (by split <;> simp [Pair.begin]))).trans (r.one.small.2 _).2.2.2
  masks before tosses runs _ t _ kept := by
    obtain ⟨seeds, -, core⟩ := (r.1 before.string before.secrets).view first (ahead before).secrets (Valid := fun _ => True) (ahead before) tosses
    obtain ⟨-, result, served⟩ := core t kept
    have yes : (C.room before.batch.mode.1).passes := (r.one.each before.batch.mode.1).passes
    have plans : (C.plan before.batch.mode.1).passes (C.room before.batch.mode.1).toPair := (r.one.plans before.batch.mode.1).1
    rw [Guarded.Served] at served
    erw [r.entry_at before.string before.batch.mode before.secrets] at served
    erw [result]
    refine ⟨fun member mem => ?_, fun _ slot (lt : slot < (C.room before.batch.mode.1).slots) => ?_⟩
    · have found := List.mem_zipIdx_iff_getElem?.1 mem
      have lt : member.2 < (C.room before.batch.mode.1).slots := by
        have := (List.getElem?_eq_some_iff.1 found).1
        have : _ ≤ (C.room before.batch.mode.1).slots := (met before.secrets _ _ (runs.1.imp_right (And.imp_right (congrArg _))) []).1
        rw [List.length_map] at this; omega
      have text : (before.batch.members.map fun member => (member.1.prompt, member.1.output)).getD member.2 ([], []) = (member.1.1.prompt, member.1.1.output) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, found]; rfl
      refine ⟨lt, fun _ h => ne_of_lt h, fun rel => ⟨congrArg Prod.fst text, congrArg Prod.snd text, ?_⟩⟩
      obtain ⟨mine, input⟩ : ∃ mine, (C.room before.batch.mode.1).input before.batch.mode.2 member.2 member.1.1.prompt member.1.1.output = some mine := Option.isSome_iff_exists.1 (rel.2.2 _ lt)
      have := (served _ lt).1
      change _ → (C.room before.batch.mode.1).client .. = true at this
      change ((C.room before.batch.mode.1).input _ member.2 _ _).map _ = some ((C.entry _ _ t _ member.2).masks, _)
      simp only [entry, Guarded.entry, text, client, input] at this ⊢
      exact congrArg (fun x => some (x, List.replicate 20 0)) (Guarded.unsealed_eq _ _ yes plans (of_decide_eq_true (this rel)).2)
    · have pass := List.find?_some (served _ lt).2
      refine (Guarded.unsealed_eq _ _ yes plans pass).symm.trans (congrArg (fun v => (C.room before.batch.mode.1).unsealed (C.plan before.batch.mode.1) _ ((C.room before.batch.mode.1).reading before.batch.mode.2 slot v)) ?_)
      show C.verdict .. = Option.getD ((C.reports _ _ _)[slot]?.bind some) 0
      simp [reports, lt, System.texts, comp_def]
  rare := by rw [Compiler.mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  abortOffline x string coins _ := by
    have k := r.1 string x
    obtain ⟨certs, tails, h, le⟩ := k.base.2
    obtain ⟨once, -⟩ := of_decide_eq_true h.hopes
    have a := Guarded.sides k.base.1.passes; have b := k.sides; have one := k.base.1.settled; have c : C.S.model.OneSetting := ⟨one.1.1, nofun⟩
    refine ((ENNReal.tsum_le_tsum fun drawn => mul_le_mul_right (add_le_add ?_ ((add_zero _).trans_le ?_)) _).trans ((mean_pair _ _).trans_le ((add_le_add
      (tails.tails.mean false (C.W.model.branch x.1) fun _ => le_rfl) ((tails.side true).mean false ((C.W.safe string).branch (C.W.load string x).2) fun _ => le_rfl)).trans_eq (up_add _ _).symm))).trans le
    · obtain ⟨q, t, -⟩ := System.cp_core_once (ω := C.W.model.once x.1) (w := x.1) a.1 b.1 drawn.1 (digestBytes (coins 0).1) false
      exact (System.once_dropped a.1 b.1 c k.once.1 _ _ _).trans
        (System.tails_run (b := false) (tails := tails.side false) a.1 b.1 (k.once.1 _).1 h.overflow (once false) c.1 q t rfl fun P sub _ => (k.once.1 _).2.1.sub sub)
    · obtain ⟨q, t, -⟩ := System.cp_core_once (S := (C.S.at string).safe) (ω := (C.W.safe string).once (C.W.load string x).2) (w := (C.W.load string x).2) a.2 b.2 drawn.2 (digestBytes (coins 1).1) false
      exact (System.once_dropped (S := (C.S.at string).safe) a.2 b.2 one.2 k.once.2 _ _ _).trans
        (System.tails_run (S := (C.S.at string).safe) a.2 b.2 (k.once.2 _).1 h.overflow (once true) one.2.1 q t rfl fun P sub _ => (k.once.2 _).2.1.sub sub)
  abortOnline before runs := by
    obtain ⟨x, string, batch, coins, drawn⟩ := before
    have k := r.1 string x
    obtain ⟨plans, -, certs, tails, ok, far, le⟩ := k.plans batch.mode.1
    have c := k.each batch.mode.1; have := c.fed; have yes := Guarded.sides k.base.1.passes; have one := k.base.1.settled
    have fit := met x _ _ (by exact (runs.1.imp_right fun h => ⟨h.1, congrArg (List.map Prod.fst) h.2⟩ : _ ∨ _ ∧ batch.members.map (·.1) = [])) string
    refine ((tails.tails.mean true (C.W.model.branch x.1) fun tape => ?_).trans (up_mono le_self_add)).trans le
    have key (a a') (e : ((C.crew string x).at batch.mode.1).Indexed (C.plan _) (C.W.load string x) drawn a a') := (CpEnds.dropped (ends_at c.passes plans c.settled (k.branch _ _) tape false fit e)).trans
      (Guarded.hazard_at _ _ _ c.passes plans ok c.settled far (k.branch _ _) fit tape e)
    rw [System.texts, List.map_map] at key
    exact key _ _ ⟨(System.once_index yes.1 k.sides.1 ⟨one.1.1, nofun⟩ k.once.1 _ _ _ _ _).2, (System.once_index yes.2 k.sides.2 one.2 k.once.2 _ _ _ _ _).2⟩
omit met
abbrev laidAll (C : Troupe p I) := Iop.FamilyLayout.at (T := C.kinds (C.S.Both C.H)) C.strings C.spun
theorem Steady.noGuess : (C.customs first blank Valid).honest.LeavesUnguessable C.laidAll admits g :=
  ⟨fun _ _ _ _ => unguessable_none fun _ (i, _) => Option.bind_eq_none_iff.2 fun _ _ => by split <;> exact Option.bind_eq_none_iff.2 fun _ _ => rfl, fun before tosses runs =>
    ((r.1 before.string before.secrets).noGuess first (ahead before).secrets (Valid := fun _ => True) (admits := fun _ _ => True)).2 (ahead before []) tosses ⟨.inl ⟨trivial, trivial⟩, ⟨rfl, nofun⟩, runs.2.2⟩⟩
abbrev clad (C : Troupe p I) (first blank Valid) := (C.customs first blank Valid).honest.dress C.laidAll (C.even first blank Valid)
theorem Steady.cladSmall : (C.clad first blank Valid).Small admits ⟨2 * w + 1, 4 * w + 2, w, n, C.S.toPair.sizes.start, b⟩ :=
  have at' string x := (r.1 string x).cladSmall first (C.W.load string x) (Valid := fun _ => True) (admits := fun _ _ => True)
  have yes : C.S.passes := r.one.base.1.passes
  { draws := ⟨fun _ => trivial, fun _ _ => trivial⟩
    oneRelease _ _ _ := rfl
    slots m := (r.one.small.2 m.1).1.1
    offline x string coins _ drawn m := by
      refine ⟨FewAlg.queryBound (Q := Any) (Counted.step (m := DeterministicOracleAlgorithm) (a := C.S.toPair.sizes.start) (P := Any)
        (Counted.step (Spun.few_string C.S yes) (fun string _ => ?_) (Nat.le_add_left _ _)) (fun _ _ => done trivial) le_rfl), ((at' string x).offline (C.W.load string x) [] coins ⟨.inl trivial, rfl, nofun⟩ drawn m).2⟩
      exact Counted.step (C.S.model.named_release _ C.W.model given "weights" "link" "sample" (sides yes).1 x.1 drawn.1) (fun _ _ => Counted.step ((C.S.at string).safe.named_release _ (C.W.safe string) guardWord "safeguard" "link2" "sample2" (sides yes).2 (C.W.load string x).2 drawn.2)
        (fun _ _ => done trivial) Spun.shares.2) Spun.shares.1
    online before _ tape _ := by
      let m := before.batch.mode; let K := C.crew before.string before.secrets; let S := K.at m.1; have k := r.1 before.string before.secrets; have yes := (k.each m.1).passes
      have follows index index' := S.both_follows (C.plan m.1) (K.wit m.1) yes m.2 (C.W.load before.string before.secrets) before.randomness tape
        (before.batch.members.map fun member => (member.1.prompt, member.1.output)) index index' false
      refine ⟨⟨rfl, (follows _ _).regular' (fun j => (S.work_le _ j).1) (S.trees_begin yes rfl rfl), fun tosses => ?_⟩,
        fun _ _ => FewAlg.queryBound (few_le (few_first ((follows _ _).runs' fun x => by rw [Nat.zero_add]; rfl) _ _ _) (k.small.2 m.1).2.1)⟩
      have index := fun index index' => (follows index index').play' (cards := (S.cards.getD · 0)) (work := (S.batchLayout false).work) tosses
      have le : spokenIn (S.online false) ≤ w := S.lengths.2.2.trans (k.small.2 m.1).1.2.1
      refine ⟨(index ..).1.trans ?_, (states_le _ _).trans ((Nat.mul_le_mul_left 2 (index ..).1).trans ?_), (index ..).2.trans ?_⟩
      exacts [show 0 + _ ≤ 2 * w + 1 by omega, show 2 * (0 + _) ≤ 4 * w + 2 by omega, show 0 + _ ≤ w by omega] }
theorem Steady.cladWithin {trees} (wide : w + n + 2 ≤ trees) : (C.clad first blank Valid).Within trees (2 ^ 35) :=
  have at' string x := (r.1 string x).cladWithin first (C.W.load string x) (Valid := fun _ => True) wide
  { two := ⟨by omega, by norm_num⟩
    offline := fun x string => (at' string x).offline (C.W.load string x) string
    online := fun m x drawn tape texts => ⟨(r.one.small.2 m.1).1.1.2.trans (by omega), _,
      shapes_fit' (((C.room m.1).lengths.2.2.trans (r.one.small.2 m.1).1.2.1).trans (by omega)) (Option.isSome_of_eq_some (Pair.ran (r.one.each m.1).passes false).1),
      fun string _ _ => (((C.crew string x).at m.1).both_follows (C.plan m.1) ((C.crew string x).wit m.1) (r.one.each m.1).passes m.2 (C.W.load string x) drawn tape texts _ _ false).sends'⟩ }
theorem Steady.setApart : (C.customs first blank Valid).honest.Apart C.laidAll :=
  have at' string x := (r.1 string x).setApart first (C.W.load string x) (Valid := fun _ => True)
  ⟨fun _ => (pieces_ok (S := C.S) r.one.base.1.passes).imp_right And.left, (at' [] blank).cells, fun _ => ⟨show dom ≠ given by decide, by rintro _ ⟨⟩; exact show dom ≠ given by decide⟩,
    fun mode x string => (at' string x).seals mode (C.W.load string x) string⟩
theorem Steady.fitsBare : C.workers.FitFound C.spun := fun m _ _ _ _ _ low => let ⟨_, _, h, _⟩ := r.one.base.2; have light : ∀ second, C.S.toils second 32 := h.light
  have slots : (C.room m.1).slots < 2 ^ 32 := r.one.slots m.1; have more : ∀ second, (C.room m.1).toils second 32 := (r.one.plans m.1).2.1
  ⟨C.S.index.length_pieces, ⟨show dom ≠ given by decide, by rintro _ ⟨⟩; exact show dom ≠ given by decide⟩, ⟨show 1 < 2 ^ 32 by norm_num, low.trans_lt slots, rfl⟩,
    fun second => ⟨fun j => (C.S.model.low' _ _ j).2 _ ((of_decide_eq_true (light second)).1 false), fun j => (C.S.safe.low' _ _ j).2 _ ((of_decide_eq_true (light second)).1 true)⟩,
    fun _ _ _ _ j => ((C.room m.1).work_le _ j).2 _ (of_decide_eq_true (more _)).2⟩
theorem Steady.accepts (x drawn string) {next : Iop.Words ℕ → Bytes × Bytes → Prop} (h : ∀ index, (C.S.at string).safe.CpIndex (C.W.load string x).2 (C.S.safe.tailOf (C.S.plansOf C.H true) drawn 1) index →
      next [(guardWord, ⟨(C.S.safe.codeAt true).n, 16 * C.S.safe.rows⟩, column C.S.safe.rows (C.S.safe.wordOf (C.S.safe.tailOf (C.S.plansOf C.H true) drawn 1) (C.W.load string x).2.1))] (index, [])) :
    C.S.indexScheme.Accepts string (Spun.guardProver C.S C.H C.W x drawn) 1 next := by
  have k := r.1 string x
  obtain ⟨a, b, c⟩ := System.once_accepts (S := (C.S.at string).safe) (Guarded.sides k.base.1.passes).2 k.sides.2 k.base.1.settled.2 k.once.2 guardWord string _ drawn h
  refine ⟨a, b, fun point second e => ⟨(c point second e).1, ?_⟩⟩
  have := (c point second e).2
  change Iop.Verifier.Accepts _ _ ((C.S.at string).safe.proofOnce _ _ _) ((C.S.at string).safe.attemptOnce _ _ _ _ _ _ _) _ at this ⊢
  exact this
theorem Steady.complete (limits : Limits C.Mode) (s x) (fit : ∀ m requests, limits.admits m requests → C.Met (x, s) m requests) :
    C.staff.Complete (C.terms limits) s x (Iop.Reads (C.terms limits) x fun m w => (C.shift m.1).IsRight m.2 w.1 s.1) := fun m requests ok drawn tape => by
  have e : requests.map ((C.terms limits).claimed () x m) = requests := List.map_id _
  dsimp only
  rw [show (C.terms limits).claimChoice s = () from rfl, e]
  obtain ⟨drawn, salts⟩ := drawn; obtain ⟨tape, salts'⟩ := tape
  let S string := (C.crew string (x, s)).at m.1; let H := C.plan m.1; let W string := (C.crew string (x, s)).wit m.1; let y string := C.W.load string (x, s)
  have met := fit m requests ok
  have key (property : System.Outcome p → Prop) (hp : ∀ out, (S []).Served H (W []) m.2 (y []) tape (System.texts requests) out → property out) :
      let held := C.workers.committers (x, s) drawn
      Iop.Protocol.AcceptsBatch (Iop.Family.at (T := C.kinds (C.S.Both C.H)) C.strings m) ⟨held.model, held.safeguard⟩ (C.workers.prover m (x, s) drawn tape (System.texts requests)) property := by
    intro held string _
    have k := r.1 string (x, s); have c := k.each m.1; have := c.fed; have plans := (k.plans m.1).1; have hd := k.branch m.1 x
    have yes := Guarded.sides k.base.1.passes; have one := k.base.1.settled
    refine System.once_accepts yes.1 k.sides.1 ⟨one.1.1, nofun⟩ k.once.1 given string x drawn.1 fun index a => ⟨nofun, ?_⟩
    rintro _ ⟨⟩
    refine r.accepts (x, s) drawn.2 string fun index' b later => ⟨rfl, ?_⟩
    obtain ⟨fin, e, done, last, -⟩ := final_of c.passes plans later hd
    obtain ⟨core, -, words⟩ := both_core (S := S string) (H := H) (W := W string) (x := y string) (drawn := drawn) (texts := System.texts requests) (rand := tapeLeaf tape) (mode := m.2) c.passes later ⟨a, b⟩
    have none := (((of_decide_eq_true plans).2.2.2.2.2.2 _ hd).2 later).1
    have drop {σ} {K A : Prop} (h : (S string).hoped (H.plan true later ((W string).model.branch x)) σ → K) (a : K → A) : ¬later ∧ ¬K ∨ A := by
      by_cases k : K
      exacts [.inr (a k), .inl ⟨fun s => k (h fun d hd => absurd (none s ▸ hd) List.not_mem_nil), k⟩]
    replace hp out (k : (S string).Served H (W string) m.2 (y string) tape (System.texts requests) out) := hp out (by rw [Guarded.Served] at k; erw [r.entry_at string m (x, s)] at k; exact k)
    cases later <;> exact Eq.mp (congrArg (Iop.Verifier.Accepts (Name := ℕ) _ _ · _ _) (congrArg (verifier _ _ _ _ _ · _) (both_visible (S := S string) c.passes)))
      (core.accepts (c.settled.1.2 m.2) e done (last ▸ (Pair.ran c.passes _).2.1) words
        ((ends_at c.passes plans c.settled hd tape _ (met string) ⟨a, b⟩).mono fun z σ ρ h => drop h fun k => ⟨k.1, hp _ k.2⟩))
  have k := r.1 [] (x, s); have c := k.each m.1
  refine ⟨key _ fun out h slot hs => ⟨writeLeaf_length _ _, _, (h slot hs).2, fun rel => ?_⟩, fun i request hi => ?_⟩
  · have := (S []).verdict_at H (W []) c.passes c.rights (k.branch m.1 x) (met []) hs rel
    have e := (r.2 m.1 (C.S.full s.1 (C.W.index [] (x, s))) (clip_clip _ _)).2 m.2 x.1
    erw [bare_full s] at e
    exact Eq.mp (congrFun₃ e _ _ _).symm this
  have text : (System.texts requests).getD i ([], []) = (request.prompt, request.output) := by simp [System.texts, hi]
  have lt := (List.getElem?_eq_some_iff.1 hi).1.trans_le (met []).1
  exact ⟨lt, fun rel => ⟨congrArg Prod.fst text, congrArg Prod.snd text, lt, key _ fun out h => ⟨writeLeaf_length _ _, (h i lt).1 (by simp only [Guarded.entry, text]; exact rel)⟩⟩⟩
end KL.Troupe
