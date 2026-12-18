-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysGuard.lean: beside blank weights, a safeguard may be blank. -/
import KL.KeysPair
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits Function
open KL (mergeSalts merge_table)
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {V Report : Type} {h : Hash}
theorem values_none {α : Type} (a : RA α) : (a.withValues fun _ => none).run h = a.run h := run_withValues h a
/-- The draft at given draws. -/
def drafted (K : Keys V Report) (h : Hash) (z : K.Secrets) (y : K.Kept) (m : K.Mode) (t : (K.desk m.1).Tape m.2 × Salts) (drawn : ℕ → Bytes) : Draft K.Outcome := let at' slot kind := digestIn (drawn (4 * slot + kind)) 0
  let u := (writeOn (K.protocol m) (K.lengths m.1) (y.2.1.2, (y.2.2 m.1).2) y.1 (K.prover z y m t []) ((List.range (K.protocol m).slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (at' slot kind)) false).evaluate h
  ⟨u.1, top u.2.1, ⟨m, u.2.2⟩, fun slot => ⟨at' slot 0, at' slot 1, at' slot 2, at' slot 3, t.2 (0, slot, 0), t.2 (0, slot, 1), neighbours u.2.1 [slot]⟩⟩
theorem list_law (n) : (drawList n 32).run h = lawOf (drawList n 32) := run_quiet _ _ _ (Twin2.drawList_quiet ..)
theorem draft_law {K : Keys V Report} {m : K.Mode} (quiet : ((K.desk m.1).tape m.2).QueryBound 0) (z y) : (K.draft z y m).run h =
    (lawOf ((K.desk m.1).tape m.2)).bind fun t => (saltLaw K.trees K.leaves 40).bind fun σ => (lawOf (drawList (4 * (K.protocol m).slots) 32)).map (K.drafted h z y m (t, σ)) := by
  rw [draft, Ride.run_bind, show (K.reel m).run h = _ from (run_quiet _ _ _ (withSalts_noQuery quiet ..)).trans (drawn_withSalts ..), PMF.bind_bind]
  refine congrArg _ (funext fun t => (PMF.bind_map ..).trans (congrArg _ (funext fun σ => (Ride.run_bind ..).trans ?_)))
  rw [list_law]; exact congrArg _ (funext fun _ => step_map ..)
theorem remix {α A B : Type} {S : PMF A} {L : PMF B} {f : A → A → A} {g : B → B → B} (a : (S.bind fun s => S.map (f s)) = S) (b : (L.bind fun s => L.map (g s)) = L) {F : A → B → α} {G : A → B → PMF α}
    (e : ∀ σ ∈ S.support, ∀ a, G σ a = S.bind fun s => L.map fun b => F (f s σ) (g a b)) : (S.bind fun σ => L.bind (G σ)) = S.bind fun σ => L.map (F σ) := by
  have one σ : L.map (F σ) = L.bind fun a => L.map fun b => F σ (g a b) := by
    conv_lhs => rw [← b, PMF.map_bind]
    simp only [PMF.map_comp, comp_def]
  conv_rhs => rw [← a]
  simp only [PMF.bind_bind, PMF.bind_map, comp_def, one]
  exact (bind_on fun σ u => (congrArg _ (funext (e σ u))).trans (PMF.bind_comm ..)).trans (PMF.bind_comm ..)
theorem Mirrors.two {Ω B A S S' : Type} {ψ : S' → S} {Inv} {μ : PMF Ω} {ν : Ω → PMF B} {f : Ω → B → A × S'} {g : B → A × S} (e : ∀ ω b, Prod.map id ψ (f ω b) = g b) (i : ∀ ω b, Inv (f ω b).2) :
    Mirrors ψ Inv (μ.bind fun ω => (ν ω).bind fun b => .pure (f ω b)) ((μ.bind ν).bind fun b => .pure (g b)) :=
  ⟨by simp only [PMF.map_bind, PMF.pure_map, e, PMF.bind_bind], fun _ u => let ⟨ω, _, u⟩ := (PMF.mem_support_bind_iff ..).1 u; let ⟨b, _, u⟩ := (PMF.mem_support_bind_iff ..).1 u; (PMF.mem_support_pure_iff ..).1 u ▸ i ω b⟩
theorem Mirrors.of {Ω A S S' : Type} {ψ : S' → S} {Inv} {μ : PMF Ω} {f : Ω → A × S'} {g : Ω → A × S} (e : ∀ ω, Prod.map id ψ (f ω) = g ω) (i : ∀ ω, Inv (f ω).2) : Mirrors ψ Inv (μ.bind fun ω => .pure (f ω)) (μ.bind fun ω => .pure (g ω)) := by
  simpa only [PMF.pure_bind] using Mirrors.two (μ := .pure ()) (ν := fun _ => μ) (fun _ => e) fun _ => i
theorem distance_comm {α : Type} (a b : Set α → ℝ≥0∞) : statisticalDistance a b = statisticalDistance b a := iSup_congr fun _ => max_comm ..
namespace Guard
variable (K : Keys V Report) (k : Fin K.n)
/-- The toy: safeguard k alone, with public blank weights, on empty batches. -/
abbrev desk : Desk ((K.guard k).Root × Unit) ((K.guard k).Drawn × Unit) V Report :=
  (K.desk k).fixing K.model.part.copy.1 (fun (_ : Pub K.model K.model.blank) y => (K.model.blank, y.1)) (fun π e => (π.1.1, e.1)) (fun π a => (π.1.2.1, a)) (·.1.2.2) fun _ l => l = []
abbrev toy : Keys V Report := lone (K.guard k) K.model.part.copy.1 (desk K k) K.verdictOf K.pieces K.trees K.leaves
def atK (m : K.Mode) : Option (K.desk k).Mode := if e : m.1 = k then some (e ▸ m.2) else none
/-- What the veil keeps of the start: its own releases, what the toy posts, and the three statements. -/
structure Held where
  kept : K.Kept
  real : Posted
  (M G D : Bytes)
variable {K k} (form : ∀ k m, List Bytes → Bytes → Data → Data → Rounds ℕ ((K.desk k).Q m).Outcome) (x z : K.Secrets) (any : Pub K.model K.model.blank)
def other (σ : Held K) (m : K.Mode) : RA (Draft K.Outcome) := through (named true σ.D) (K.draft z σ.kept m)
/-- The draft from what the toy shows. -/
def rebuilt (σ : Held K) (m : (K.desk k).Mode) (file : Bytes) (seals : ℕ → Digest × Digest × Digest) : RA (Draft K.Outcome) := let slots := (K.protocol ⟨k, m⟩).slots; let a := σ.kept.2.1
  (K.mending true form z ⟨k, m⟩ σ.kept.1 a (σ.kept.2.2 k) (a.2.data 1, dataIn (K.guard k).part.indexLength σ.real) σ.M σ.G σ.D file).asExperimentStep.bind fun r => r.2.elim (other z σ ⟨k, m⟩) fun o =>
  (((List.range slots).mapM fun slot => hash (tagged 22 (digestBytes (seals slot).1 ++ digestBytes (seals slot).2.1 ++ digestBytes (seals slot).2.2))) >>= levels).asExperimentStep.bind fun lv =>
  (withSalts (.done ()) K.trees K.leaves 40).bind fun s => (drawList (4 * slots) 32).bind fun fresh =>
  .done ⟨⟨a.2.weightsFile, a.2.namesFile 1, r.1, [], σ.real.1, σ.real.2.1, σ.real.2.2⟩, top lv, ⟨⟨k, m⟩, o⟩,
    fun slot => ⟨(seals slot).1, (seals slot).2.1, (seals slot).2.2, digestIn (fresh (4 * slot + 3)) 0, s.2 (0, slot, 0), s.2 (0, slot, 1), neighbours lv [slot]⟩⟩
variable (k) in
def veil : Veil (toy K k).face K.face where
  State := Held K × K.Drafts × List (List Report)
  start _ p := (K.begin z).bind fun y => (said K.model.part.indexLength (posted y.2.1.2)).asExperimentStep.bind fun M => (said (K.guard k).part.indexLength p.1).asExperimentStep.bind fun G =>
    (said 0 (p.2 0)).asExperimentStep.bind fun D => .done (y.shown.1, (y.shown.2.1, update y.shown.2.2 k p.1), ⟨y, p.1, M, G, D⟩, (fun _ => none, []), [])
  laid σ := σ.2.1.1
  name σ := named true σ.1.D
  call σ b := (atK K k b.mode).map fun m => ⟨⟨0, m, .of any σ.1.kept.2.1 σ.1.M⟩, []⟩
  batch σ b shown := (((atK K k b.mode).bind fun m => shown.map fun y => rebuilt form z σ.1 m y.2.1.1.batch y.2.1.2.2).getD (other z σ.1 b.mode)).bind fun d =>
    let u := K.fitting σ.2.1 b.mode d b.corrupted (K.told x b).1
    .done ((b.mode, u.1, b.corrupted.zipIdx.map fun member => (member.1, u.2.1 member.2)), σ.1, u.2.2, σ.2.2 ++ [(K.told x b).2])
  ask _ _ _ := none
  part σ t _ _ := σ.2.2[t]?.elim (.done (none, σ)) fun later => (K.opening σ.2.1 t later).bind fun u => .done (u.1, σ.1, u.2, σ.2.2)
variable {form x z} {bounds sizes once asks} (good : K.Good x bounds sizes once asks)
variable (K sizes once asks) in
def cost : ℕ := (K.n + 2) * once.start + 2 * sizes.slots + 2 * asks + 8
theorem opening_quiet (σ t l) : (K.opening σ t l).QueryBound 0 := by
  unfold opening; split; exacts [trivial, trivial, qb_done (ManyProofsKit.qb_bind (n := 0) (Twin2.drawList_quiet ..) fun _ => qb_done (Twin2.drawList_quiet ..) _) _]
theorem empty_at {name trees leaves a} (m : a ∈ (((empty name).make trees leaves ()).run h).support) : (empty name).At h () a := by
  obtain ⟨d, u, m⟩ := mem_bind m; rw [step_map, PMF.mem_support_pure_iff] at m; subst m
  exact ⟨rfl, fun i => (length_tableOver (mem_withSalts.1 (always_of_quiet h (withSalts_noQuery (program := .done ()) trivial ..) u)).2).trans (ite_self _)⟩
theorem only_said {n p} : Only h (¬First ·) (said n p) := (lets.1.tagged 9 _).bind ((lets.1.tagged 9 _).bind (only_pure _))
include good
theorem begin_same (z c D) : (K.begin z).run (under h c D) = (K.begin z).run h :=
  Avoids.same ((good.model.avoids _).1.bind fun _ _ => (Avoids.each fun k => ((good.guard k).avoids _).1).bind fun _ _ => (Avoids.step (lets.1.string _)).map _)
theorem few_draft (z y m) : (K.draft z y m).QueryBound (2 * sizes.slots + asks + 5) := by
  have small := ((good.desk m.1).plain m.2).2.2.1
  refine (Nat.zero_add _ ▸ ManyProofsKit.qb_bind (withSalts_noQuery ((good.desk m.1).quiet _) ..) fun t => Nat.zero_add _ ▸ ManyProofsKit.qb_bind (Twin2.drawList_quiet ..) fun _ => qb_done (FewAlg.queryBound (Q := Any) ?_) _ :)
  refine step (few_mapM (c := 1) fun _ _ => few_hash _) (fun l e => step (few_levels _ l) (fun _ _ => step (few_statement ..) (fun _ _ => step (few_statement ..) (fun _ _ => step (a := asks + 1) (P := Any) ?_ (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_
  · simp only [Attempts.write, Bool.false_eq_true, false_and, if_false, bind_pure]
    exact step (few_chain ..) (fun _ _ => step ((SameQueries.run _ _ _ _ [] _ []).few (((good.desk m.1).turn _ _ _ _ _ _ _ _ false).2 ..)) (fun _ _ => done trivial) (by omega)) (by omega)
  all_goals simp at *; omega
theorem fair : (veil k (fun k => (good.formed k).form) x z any).Fair false (cost K sizes once asks) (fun b => (toy K k).admits b.mode (b.members.map (·.1))) fun b => K.admits b.mode (b.members.map (·.1)) where
  start _ _ := qb_mono _ (ManyProofsKit.qb_bind (ManyProofsKit.qb_bind (good.model.asks _) fun _ => ManyProofsKit.qb_bind (qb_each fun j => (good.guard j).asks _) fun _ => qb_done (FewAlg.queryBound (few_strings _)) _) fun _ =>
    ManyProofsKit.qb_bind (FewAlg.queryBound (few_statement ..)) fun _ => ManyProofsKit.qb_bind (FewAlg.queryBound (few_statement ..)) fun _ => qb_done (FewAlg.queryBound (few_statement ..)) _) (by have := good.pieces; unfold cost; nlinarith)
  batch σ b shown := by
    have o m : (other z σ.1 m).QueryBound (2 * sizes.slots + asks + 5) := through_asks _ (few_draft good ..)
    refine qb_done (qb_mono _ (p := asks + 1 + (2 * sizes.slots + asks + 5)) ?_ (by unfold cost; omega)) _
    rcases atK K k b.mode with _ | m; · exact qb_mono _ (o _) (by omega)
    rcases shown with _ | y; · exact qb_mono _ (o _) (by omega)
    refine ManyProofsKit.qb_bind (FewAlg.queryBound (few_mend fun _ => (good.formed k).costs ..)) fun r => ?_
    rcases r.2 with _ | o; · exact o _
    have small := ((good.desk k).plain m).2.2.1
    refine qb_mono _ (ManyProofsKit.qb_bind (n := 0) (FewAlg.queryBound (Q := Any) (n := 2 * sizes.slots) (step (few_mapM (c := 1) fun _ _ => few_hash _) (fun l e => few_le (few_levels _ l) (by simp at e ⊢; omega)) (by simp; omega))) fun _ =>
      ManyProofsKit.qb_bind (n := 0) (withSalts_noQuery (program := .done ()) trivial ..) fun _ => qb_done (Twin2.drawList_quiet ..) _) (by omega)
  part σ t _ _ := by unfold veil; dsimp only; cases σ.2.2[t]?; exacts [trivial, qb_done (opening_quiet ..) _]
  call σ b _ := ⟨nofun, fun _ e => let ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e; e ▸ rfl⟩
  ask := nofun
/-- The draft that is rebuilt from the toy's has the law of the draft under the other names. -/
theorem rebuilt_law (z' : K.Secrets) (y : K.Kept) (blank : z'.1 = K.model.blank) (first : z.1 = z'.1) (a : K.model.At h z'.1 y.2.1) (g : (K.guard k).At h (z'.2 k) (y.2.2 k)) (hol : Fin 1 → (empty K.model.part.copy.1).Made) (e : (empty _).At h () (hol 0))
    (σ : Held K) (kept : σ.kept.1 = y.1 ∧ σ.kept.2.1 = y.2.1 ∧ σ.real = posted (y.2.2 k).2) (M : σ.M = (said K.model.part.indexLength (posted y.2.1.2)).evaluate h)
    (G : σ.G = (said (K.guard k).part.indexLength (posted (y.2.2 k).2)).evaluate h) (D : σ.D = (said 0 (posted (hol 0).2)).evaluate h) (m) :
    ((((toy K k).draft (z'.2 k, fun _ => ()) (y.1, y.2.2 k, hol) ⟨0, m, .of any y.2.1 σ.M⟩).run h).bind fun d =>
      (rebuilt (fun k => (good.formed k).form) z σ m d.files.batch fun slot => ((d.slot slot).requestSeal, (d.slot slot).nameSeal, (d.slot slot).verdictSeal)).run h) = (K.draft z' y ⟨k, m⟩).run (under h true σ.D) := by
  obtain ⟨⟨s, a', gs⟩, _, _, _, _⟩ := σ; obtain ⟨z₁, z₂⟩ := z; obtain ⟨_, z'⟩ := z'
  obtain ⟨rfl, rfl, rfl⟩ := kept; subst blank first M G D
  obtain ⟨T, junk⟩ := empty_trees (h := h) K.model.part.copy.1 (hol 0).1; rw [← e.1] at junk
  have fit : K.model.Fit K.model.blank y.2.1.1.1 (y.2.1.2.data 1) := a.1 ▸ (good.model.made _ _).1
  have read : dataIn (K.guard k).part.indexLength (posted (y.2.2 k).2) = (y.2.2 k).2.data 1 := g.1 ▸ (good.guard k).read _ _
  have quiet := (good.desk k).quiet m
  have table : (withSalts (.done ()) K.trees K.leaves 40).run h = (saltLaw K.trees K.leaves 40).map ((), ·) := ((run_quiet _ _ _ (withSalts_noQuery (program := .done ()) trivial ..)).trans (drawn_withSalts ..)).trans (PMF.pure_bind ..)
  rw [Pub.of, dif_pos ⟨fit, length_said ..⟩, draft_law (K := toy K k) (by exact quiet), draft_law (m := ⟨k, m⟩) quiet, PMF.bind_bind]
  refine congrArg _ (funext fun t => (PMF.bind_bind ..).trans (.trans (congrArg _ (funext fun σ => PMF.bind_map ..)) (remix (merge_table _) (merge_list _ 32 (· % 4 = 3)) fun σ u drawn => ?_)))
  let seals := (List.range (K.protocol ⟨k, m⟩).slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (digestIn (drawn (4 * slot + kind)) 0)
  have key (s : Salts) := mend_on good true (K.model.blank, z') y ⟨k, m⟩ (t, mergeSalts s σ) [] a g
    (by rintro ⟨_ | n, i⟩ ne; exacts [absurd rfl ne, (length_tableOver u).trans (if_neg (Nat.succ_ne_zero n))]) (K.guard k).part K.model.part.copy.1 _ (hol 0).2 junk (fun _ => ⟨[], [], [], [], [], [], [], [], []⟩) seals false rfl
  have anew (fresh : ℕ → Bytes) : ((List.range (K.protocol ⟨k, m⟩).slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (digestIn (@ite _ ((4 * slot + kind) % 4 = 3) (Classical.propDecidable _) (fresh (4 * slot + kind)) (drawn (4 * slot + kind))) 0)) = seals :=
    List.map_congr_left fun slot _ => List.flatMap_congr fun kind m => by rw [if_neg (by have := List.mem_range.1 m; omega)]
  simp only [comp_def, rebuilt, Ride.run_bind, run_step, PMF.pure_bind, read]
  erw [(key σ).2.2.2]
  simp only [Option.elim, Ride.run_bind, run_step, PMF.pure_bind, table, list_law, PMF.bind_map, comp_def]
  refine congrArg _ (funext fun s => congrArg (PMF.bind _) (funext fun fresh => congrArg PMF.pure ?_))
  obtain ⟨a₁, b₁, -, c₁⟩ := key s
  have lv : (((List.range (K.protocol ⟨k, m⟩).slots).mapM fun slot => hash (tagged 22 (digestBytes (digestIn (drawn (4 * slot + 0)) 0) ++ digestBytes (digestIn (drawn (4 * slot + 1)) 0) ++ digestBytes (digestIn (drawn (4 * slot + 2)) 0)))) >>= levels).evaluate h = _ :=
    Eq.trans (by simp only [writeOn, evaluate_bind, evaluate_pure, seals, List.mapM_map, comp_def]; simp [List.range_succ]) (congrArg (·.1) a₁)
  have equal := (key σ).2.2.2.symm.trans c₁
  unfold drafted; dsimp only at anew ⊢
  rw [anew fresh]
  erw [lv, b₁, (Prod.mk.inj equal).1, Option.some.inj (Prod.mk.inj equal).2]
  refine congrArg (Draft.mk _ _ _) (funext fun slot => ?_)
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl
abbrev Hollow (K : Keys V Report) : Type := (Fin 1 → (empty K.model.part.copy.1).Made) × Bytes
omit good in
def hollows (K : Keys V Report) : RA (Hollow K) := (each fun _ : Fin 1 => (empty K.model.part.copy.1).make K.trees K.leaves ()).bind fun e => (said 0 (posted (e 0).2)).asExperimentStep.bind fun D => .done (e, D)
/-- **Veil and toy at the secret y are the simulator's program with y in place k.** -/
theorem mirror (blank : z.1 = K.model.blank) (y : (K.guard k).Root) (limits) : let L := toy K k; let told := L.told (x.2 k, fun _ => ()); let P := L.program (y, fun _ => ())
    let W := (K.program (z.1, update z.2 k y)).world (K.told x); let W' := (veil k (fun k => (good.formed k).form) x z any).world (P.layer told) (P.begin told)
    Below W W' limits 0 ∧ Below W' W limits 0 := by
  intro L told P W W'
  let kept (σ : Held K) (τ : L.Kept) : K.Kept := (σ.kept.1, σ.kept.2.1, update σ.kept.2.2 k τ.2.1)
  refine mirrored (W := W) (W' := W') (d := hollows K) (ι := fun v => named true v.2) (fun v => names _ _) (fun h => (Avoids.each fun _ => empty_avoids ..).bind fun _ _ => (Avoids.step (only_said)).map _)
    (fun s => ((kept s.1.1 s.2.1.1, s.1.2.1), s.1.2.2)) (fun h v s => let σ := s.1.1; let τ := s.2.1.1
      s.2.1.2.1 = (fun _ => none) ∧ τ = (σ.kept.1, τ.2.1, v.1) ∧ σ.D = v.2 ∧ v ∈ ((hollows K).run h).support ∧ K.model.At h z.1 σ.kept.2.1 ∧ (K.guard k).At h y τ.2.1 ∧ σ.real = posted τ.2.1.2 ∧
      σ.M = (said K.model.part.indexLength (posted σ.kept.2.1.2)).evaluate h ∧ σ.G = (said (K.guard k).part.indexLength (posted τ.2.1.2)).evaluate h) (fun _ => ⟨rfl, rfl⟩) (fun h => ?_) ?_
  · refine ⟨fun v => (((K.guard k).make K.trees K.leaves y).run h).bind fun r => ((K.begin z).run h).map fun u => (u.shown.1, (u.shown.2.1, update u.shown.2.2 k (posted r.2)),
      (⟨u, posted r.2, (said K.model.part.indexLength (posted u.2.1.2)).evaluate h, (said (K.guard k).part.indexLength (posted r.2)).evaluate h, v.2⟩, (fun _ => none, []), []),
      (((drawString K.pieces).evaluate h, r, v.1), fun _ => none, []), []), ?_, fun v m => ⟨?_, fun s u => ?_⟩⟩
    · simp only [W', Veil.world, P, L, Program.begin, Program.layer, program, veil, begin, hollows, Ride.run_bind, values_none, run_step, PMF.bind_bind, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      rw [PMF.bind_comm]; rfl
    · refine Eq.symm ((Ride.run_map ..).trans ((congrArg (PMF.map _) ((Ride.run_map ..).trans (congrArg (PMF.map _) (begin_same good ..)))).trans ?_))
      simp only [begin, Ride.run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map]
      rw [each_first (g := fun j => (K.guard j).make K.trees K.leaves (z.2 j)) k fun j ne => by rw [update_of_ne ne], update_self]
      simp only [PMF.bind_bind, PMF.bind_map, comp_def]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun r => congrArg _ (funext fun a => congrArg _ (funext fun g => congrArg PMF.pure ?_)))
      exact Prod.ext rfl (Prod.ext (Prod.ext rfl (funext (apply_update (fun j (m : (K.guard j).Made) => posted m.2) g k r))) rfl)
    · obtain ⟨r, p, u⟩ := (PMF.mem_support_bind_iff ..).1 u; obtain ⟨w, q, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
      obtain ⟨a, p', q⟩ := mem_bind q; obtain ⟨g, -, q⟩ := mem_bind q
      rw [step_map, PMF.mem_support_pure_iff] at q; subst q
      exact ⟨rfl, rfl, rfl, m, Store.at_make good.model p', Store.at_make (good.guard k) p, rfl, rfl, rfl⟩
  rintro h v ⟨⟨σ, drafts, reports⟩, ⟨τ, _, toys⟩, heard⟩ inv
  obtain ⟨⟨⟩, e, D, m, a, g, real, M, G⟩ := id inv
  refine ⟨fun y => ?_, fun b _ => ?_, fun t _ => ?_⟩
  · simp only [W, W', Veil.world, Star.Layer.world, run_ask]
    exact ⟨(PMF.pure_map ..).trans (congrArg (fun d => PMF.pure (d, _)) (by rw [← D]; exact congrArg (Option.getD · _) Option.or_none)), fun _ u => (PMF.mem_support_pure_iff ..).1 u ▸ inv⟩
  · obtain ⟨⟨j, mode⟩, members⟩ := b
    simp only [W, W', P, Veil.world, Star.Layer.world, Program.layer, program, veil, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    by_cases c : j = k
    · subst c
      obtain ⟨hol, p, q⟩ := mem_bind m; rw [step_map, PMF.mem_support_pure_iff] at q; subst q
      have law := rebuilt_law (z := z) any good (z.1, update z.2 j y) (kept σ τ) blank rfl a (by simpa only [kept, update_self] using g) hol ⟨(empty_at (mem_each p 0)).1, (empty_at (mem_each p 0)).2⟩ σ
        ⟨rfl, rfl, by simpa only [kept, update_self] using real⟩ M (by simpa only [kept, update_self] using G) D mode
      simp only [kept, update_self] at law
      have laid m d : (L.fitting (fun _ => none, toys) m d (VerifiableInference.Batch.corrupted ⟨m, []⟩) (told ⟨m, []⟩).1).2.2.1 = fun _ => none := congrArg (programAll _) (List.flatMap_eq_nil_iff.2 fun _ _ => rfl)
      simp only [atK, dite_true, Option.map_some, Option.elim, Option.bind_some, Option.getD_some, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, laid, values_none]
      obtain ⟨s, r, u⟩ := τ; obtain ⟨rfl, rfl⟩ : s = σ.kept.1 ∧ hol = u := ⟨congrArg (·.1) e, (congrArg (·.2.2) e).symm⟩
      rw [show under h true σ.D = _ from congrArg (under h true) D] at law
      erw [← law]
      exact .two (fun _ _ => rfl) fun _ _ => ⟨laid .., inv.2⟩
    · have o : K.draft (z.1, update z.2 k y) (kept σ τ) ⟨j, mode⟩ = K.draft z σ.kept ⟨j, mode⟩ := by simp only [draft, prover, kept, update_of_ne c]
      simp only [atK, dif_neg c, Option.map_none, Option.elim, Option.bind_none, Option.getD_none, values_none, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, other, through_run, o]
      rw [show σ.D = v.2 from D]; exact .of (fun _ => rfl) fun _ => inv
  · simp only [W, W', P, Veil.world, Star.Layer.world, Program.layer, program, veil, Option.elim, Ride.run_bind, values_none]
    cases reports[t]?
    · exact ⟨(congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..), fun _ u => (PMF.mem_support_pure_iff ..).1 ((PMF.pure_bind ..) ▸ u :) ▸ inv⟩
    simp only [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, run_quiet _ h _ (opening_quiet ..)]
    exact .of (fun _ => rfl) fun _ => inv
/-- **The step for one safeguard.** -/
theorem step (blank : z.1 = K.model.blank) (at' : z.2 k = x.2 k) {b} (few : b ≤ bounds.serves) (q p) :
    Below ((K.program z).world (K.told x)) ((K.program (z.1, update z.2 k (K.guard k).blank)).world (K.told x)) ⟨K.admits, b, q, p⟩ (2 * loneError bounds sizes once asks b (q + (b + 1) * cost K sizes once asks)) := by
  obtain ⟨⟨a, _⟩, m⟩ := ((K.model.make K.trees K.leaves K.model.blank).run fun _ => default).support_nonempty
  let any : Pub K.model K.model.blank := ⟨(a.1, _, List.replicate 96 0), (good.model.made (h := fun _ => default) _ a).1, List.length_replicate⟩
  have ne := good.names.1; have name := good.names.2 k
  have lone (y) (is : y = x.2 k ∨ y = (K.guard k).blank) :=
    have g := (good.desk k).fixing (g := K.model.part.copy.1) (copies' := (toy K k).copies 0) (join := fun (_ : Pub K.model K.model.blank) y => (K.model.blank, y.1)) (draw := fun π e => (π.1.1, e.1)) (data := fun π a => (π.1.2.1, a))
      (head := (·.1.2.2)) (admits := fun _ l => l = []) (Runs' := fun v => (v.x.1 = x.2 k ∧ (desk K k).admits v.batch.mode (v.batch.members.map (·.1)) ∨ v.x.1 = y ∧ v.batch.members = []) ∧
        Coins K.pieces.length v.string ∧ (K.guard k).Fit v.x.1 v.d.1 v.a ∧ v.b = ([], [])) (fun π => (K.model.copy K.model.blank π.1.1).2)
      (fun _ _ _ => by simp [copies, Store.copy, List.lookup_cons, name, beq_false_of_ne ne.symm]) (fun _ _ _ n c => by simp [copies, Store.copy, List.lookup_cons, beq_false_of_ne c])
      fun v ⟨r, c, f, _⟩ => ⟨.inr ⟨r.elim (fun r => .inl (Prod.ext rfl r.1)) fun r => is.imp (fun e => Prod.ext rfl (r.1.trans e)) fun e => Prod.ext rfl (r.1.trans e), r.elim (fun r => List.map_eq_nil_iff.1 r.2) (·.2)⟩, c, v.batch.mode.2.2.1, f⟩
    alone (z := y) ⟨good.guard k, g.some, name ▸ ne.symm, good.pieces, (good.some k).map (·, any)⟩ few (q + (b + 1) * cost K sizes once asks) p
  let L := toy K k; let told := L.told (x.2 k, fun _ => ()); let P y := L.program (y, fun _ => ())
  have both : ((P (x.2 k)).world told).Near ((P (K.guard k).blank).world told) ⟨L.admits, b, q + (b + 1) * cost K sizes once asks, p⟩ _ := fun run =>
    (Extending.triangle _ _ _).trans (add_le_add ((distance_comm ..).trans_le (lone _ (.inl rfl) run)) (lone _ (.inr rfl) run))
  have near := Veil.near (fair (k := k) (z := z) any good) both
  have first := (mirror any good blank (x.2 k) ⟨K.admits, b, q, p⟩).1
  have last := ((first.trans near).trans (mirror any good blank _ _).2)
  rw [zero_add, add_zero, ← two_mul, ← at', update_eq_self] at last
  exact last
end Guard
end FlashProve.Compiler.Keys
