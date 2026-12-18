-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardFleet.lean: troupes by names of any type, on one stack for the weights and one for each safeguard, as a yard. After KL/KeysTroupe, KL/KeysServe and KL/KitsFleet. -/
import KL.YardGood
import KL.KeysOnceShare
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard
open VerifiableInference Ride Counted Star Kits Keys Function
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} {x : Y.Secrets}
theorem master_quiet (n) : (master Tail n).QueryBound 0 := noQuery_bind (fun _ => noQuery_bind (fun _ => noQuery_bind (fun _ => by trivial) _ (Twin2.drawBytes_quiet _)) _ (Twin2.drawList_quiet ..)) _ fun _ => by trivial
theorem master_tame (n) : Tame 0 (master Tail n) := ⟨fun _ _ _ => .quiet (master_quiet n), master_quiet n⟩
theorem meek {start slots asks} (make : ∀ link μ, Tame start (Y.model.make Y.trees Y.leaves link x.1 μ) ∧ ∀ g, Tame start ((Y.guard g).make Y.trees Y.leaves link (x.2 g) μ)) (mild : ∀ i, (Y.keys i).Mild (Y.at' x i) start slots asks) :
    Meek (Y.service x) 0 (3 * start + (6 * slots + 2 * asks + 6)) := by
  have copies i link μ ν : Tame (3 * start) (Y.copiesOn x i link μ ν) := (make link μ).1.bind (fun _ => ((make link ν).2 _).bind (fun _ => (mild i).string.map _ le_rfl) le_rfl) (by omega)
  refine ⟨(Tame.map (master_tame _) _ le_rfl).map _, fun σ => ⟨fun m l => Tame.map (n := 3 * start + (6 * slots + 2 * asks + 6)) ?_ _, fun _ _ => .done ..⟩⟩
  obtain ⟨i, move⟩ | i := m <;> simp only [Ground.turn]
  · split; swap; · exact .done ..
    split; swap; · exact .done ..
    cases move; exacts [(copies ..).map _, (((mild i).batch ..).map _ le_rfl).map _]
  split; swap; · exact .done ..
  refine Tame.bind (m := 0) ?_ (fun _ => (copies ..).map _ le_rfl); cases σ.late (Y.ward i); exacts [master_tame _, .done ..]
/-- All copies that sites keep have the property. -/
def Ground.All {Own} (σ : Y.Ground Own) (P : ∀ i, (Y.keys i).Kept → Prop) : Prop := ∀ i, ∀ s ∈ σ.site i, P i s.2.1
theorem Ground.All.turn {Own X} {σ : Y.Ground Own} {P} (all : σ.All P) {h} (made : ∀ i link μ ν, ∀ y ∈ ((Y.copiesOn x i link μ ν).run h).support, P i y) (a b) (u : X) (serve m) :
    ∀ z ∈ ((σ.turn x a b u serve m).run h).support, z.2.2.1.All P := fun z m' => by
  have put {i s} (k : P i (s : List Served × (Y.keys i).Kept × Own i).2.1) j : ∀ s' ∈ update σ.site i (some s) j, P j s'.2.1 := by
    by_cases e : j = i; · subst e; rw [update_self]; rintro _ ⟨⟩; exact k
    rw [update_of_ne e]; exact all j
  obtain ⟨i, move⟩ | i := m <;> simp only [Ground.turn] at m'
  · split at m'; swap; · obtain rfl := Proof.mem_done m'; exact all
    rename_i e _; split at m'; swap; · obtain rfl := Proof.mem_done m'; exact put (all _ _ e :)
    cases move <;> obtain ⟨y, v, rfl⟩ := mem_map_run m'; exacts [put (made _ _ _ _ y v), put (all _ _ e :)]
  split at m'; swap; · obtain rfl := Proof.mem_done m'; exact all
  obtain ⟨_, -, m'⟩ := mem_bind m'; obtain ⟨y, v, rfl⟩ := mem_map_run m'; exact put (made _ _ _ _ y v)
theorem Ground.turn_congr {Own X} (σ : Y.Ground Own) {h} (a b) (u : X) {serve serve'} (m) (e : ∀ i k, m = .inl ⟨i, some k⟩ → ∀ s ∈ σ.site i, (serve i s.2.1 s.2.2 k).run h = (serve' i s.2.1 s.2.2 k).run h) :
    (σ.turn x a b u serve m).run h = (σ.turn x a b u serve' m).run h := by
  obtain ⟨i, move⟩ | i := m <;> simp only [Ground.turn]
  split; swap; · rfl
  rename_i s _; split; swap; · rfl
  cases move; · rfl
  exact (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (e _ _ rfl _ s)).trans (Ride.run_bind ..).symm)
end FlashProve.Compiler.Yard
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits FlashProve.Compiler.Keys
open _root_.KL.Guarded
variable {p : ℕ} [Big p]
namespace Stack
variable {D : Stack p} (L : D.Link) (N : ℕ)
/-- The stack of first proofs, or of links. -/
abbrev Link.at : Bool → Stack p | false => D | true => L.stack
def Link.lode : Lode (Slot p N) where
  Root := D.Root
  Drawn := D.Drawn
  blank := D.blank
  draw := CodeToy.uniform D.Drawn
  Secret _ := D.A.Weights
  whole | false => D.store.part | true => L.stack.store.part
  committer | false => D.store.committer | true => L.stack.store.committer
  Fit := D.store.Fit
  part
    | false => Troupe.forget ((D.A.renamed D.name).dress (D.A.labelled D.layout.label "" D.layout.sampleLabel))
    | true => Troupe.forget ((L.stack.A.renamed D.name).dress (L.stack.A.labelled D.layout.linkLabel "" D.layout.sampleLabel))
  put t d := renew t.tape d
  word x t := column D.A.rows (D.A.wordOf (D.A.tailOf D.H t.tape 0) (D.root x).1 false)
  answer x t := D.A.scheme.answer [] (D.root x) (D.A.tailOf D.H t.tape 0)
  copy := D.word
  tries
    | false, x, t, o, z => fun second => ([0, second.toUInt8], ((D.A.holder D.H D.W D.name "" "" "" (D.root x) (renew t.tape o)).attempts [] [] z second).2)
    | true, x, t, o, z => fun second => ([1, second.toUInt8], ((L.stack.A.holder L.stack.H L.W D.name "" "" "" (D.root x) (renew t.tape o)).attempts [] [] z second).2)
  asked | false => D.A.askedOnce | true => L.stack.A.askedOnce
variable (D) in
def stamp : Stamp p := ⟨D.A.code.n, D.A.code.len, D.A.rows, D.A.tail, D.A.frame, domLeaf D.A.toGround, D.A.code.skip⟩
def Link.points (link : Bool) : ℕ := asked ((L.at link).A.offline false).moves given
variable {L N} {moves once trees : ℕ} {ε : ℝ≥0∞} (f : D.Firm moves once ε) (f' : L.stack.Firm moves once ε)
include f
theorem Firm.covers (size : D.H.size ≤ N) {firsts links} (room : firsts * L.points false + links * L.points true + 2 ≤ D.stamp.reach) (x) : (L.lode N).Covers x firsts links := fun τ τ' z => by
  let all := (List.finRange firsts).flatMap (fun i => (D.A.askedOnce (τ i)).flatten) ++ (List.finRange links).flatMap fun i => (L.stack.A.askedOnce (τ' i)).flatten
  have k (R : System p) τ : #(R.askedOnce τ).flatten.toFinset ≤ _ := (card_le_card fun _ m => (R.mem_askedOnce.1 (List.mem_toFinset.1 m)).1).trans (R.openedOnce_le τ)
  have sum {n q} (g : Fin n → List ℕ) (le : ∀ i, #(g i).toFinset ≤ q) : #((List.finRange n).flatMap g).toFinset ≤ n * q :=
    (card_le_card (t := univ.biUnion fun i => (g i).toFinset) fun y m => by simpa using m).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun i _ => le i).trans_eq (by simp)))
  have few : #all.toFinset + 2 ≤ D.stamp.reach := by
    refine le_trans (Nat.add_le_add_right ?_ 2) room; rw [List.toFinset_append]; exact (card_union_le ..).trans (add_le_add (sum _ fun _ => k ..) (sum _ fun _ => k ..))
  have word y (t : Slot p N) : (L.lode N).word y t = D.stamp.word t (D.root y).1 ∧ (L.lode N).answer y t = D.stamp.answer t (D.root y).1 := by
    unfold Stamp.word Stamp.answer; erw [← System.tail_eq f.yes f.plans t]; exact ⟨rfl, rfl⟩
  refine ⟨D.stamp.shift all (digestBytes z) (D.root x).1 (D.root D.blank).1, fun t => ?_⟩
  have := Stamp.kept D.stamp t (D.root x).1 (z := digestBytes z) (v := (D.root D.blank).1) few ⟨(of_decide_eq_true f.yes).2.1, D.H.pad_room f.plans⟩ (of_decide_eq_true f.yes).2.2.1 ((of_decide_eq_true f.plans).2.2.1.trans size)
  rw [(word ..).1, (word ..).1, (word ..).2, (word ..).2]
  exact ⟨fun place m => this.1 place (List.mem_append.2 (m.imp (fun ⟨i, m⟩ => List.mem_flatMap.2 ⟨i, List.mem_finRange i, m⟩) fun ⟨i, m⟩ => List.mem_flatMap.2 ⟨i, List.mem_finRange i, m⟩)), this.2⟩
include f'
theorem Firm.made (link x) (μ : Master (Slot p N)) {leaves h} : ∀ a ∈ (((L.lode N).make trees leaves link x μ).run h).support, D.store.Fit x a.1.1 (a.2.data 1) := fun _ m => by
  obtain ⟨d, -, m⟩ := mem_bind m; obtain ⟨_, v, rfl⟩ := mem_map_run m; rw [Ride.run_step, PMF.mem_support_pure_iff] at v; subst v
  have e : D.A.tailOf D.H (renew μ.1.tape d.1) 1 = D.A.tailOf D.H d.1 1 := congrFun (tapeLeaf_congr fun _ => if_neg one_ne_zero) _
  have all point second t trees : D.A.CpIndex (D.root x) (D.A.tailOf D.H d.1 1) ((((((L.lode N).prover link x μ.1 d.1).salted (μ.onto d.2)).attempts [] [] point second).2.run t trees []).evaluate h).2.1.1 := by
    refine Strategy.Always.run (property := fun r : (Bytes × (ℕ → Bytes)) × Bool => D.A.CpIndex (D.root x) (D.A.tailOf D.H d.1 1) r.1.1) h ((Strategy.always_salted ..).2 ?_) ..
    rw [← e]; cases link
    · exact Iop.Proof.always_mono (fun r ⟨_, _, _, k, e⟩ => e ▸ k.2) _ ((System.cp_ends_once (w := D.root x) f.yes f.plans f.one f.total (renew μ.1.tape d.1) point second).always ..)
    exact Iop.Proof.always_mono (fun r ⟨_, _, _, k, e⟩ => e ▸ k.2) _ ((System.cp_ends_once (S := L.stack.A) (w := D.root x) f'.yes f'.plans f'.one f'.total (renew μ.1.tape d.1) point second).always ..)
  simp only [Committed.release, Attempts.write, evaluate_bind, evaluate_pure]
  split <;> simp only [evaluate_bind, evaluate_pure] <;> exact all ..
theorem Firm.tame (link x) (μ : Master (Slot p N)) {leaves} : Tame once ((L.lode N).make trees leaves link x μ) := by
  have quiet := withSalts_noQuery (program := CodeToy.uniform D.Drawn) (fun _ => trivial) trees leaves 32
  refine Tame.bind (m := 0) ⟨fun _ _ _ => .quiet quiet, quiet⟩ (fun d => Tame.map (n := once) ⟨fun _ _ u => .step (u.release (part := (filled ((L.lode N).part link)).salted) [] _ ?_ ?_ fun _ z c => ?_).1, FewAlg.queryBound (Q := Any) ?_⟩ _ le_rfl) (Nat.zero_add _).le
  · cases link <;> exact ⟨nofun, nofun, rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _ | _⟩ := D <;> cases link <;> simp [Joint.Other, Link.lode, Troupe.forget, Iop.Scheme.dress]
  · cases link; exacts [((D.A.once_follows _ _ f.yes _ (renew μ.1.tape d.1) ..).even (cards := fun _ => 0)).salted _, ((L.stack.A.once_follows L.stack.H L.W f'.yes (D.root x) (renew μ.1.tape d.1) ..).even (cards := fun _ => 0)).salted _]
  cases link
  · exact Counted.mono (Spun.few_release (filled ((L.lode N).part false)).salted (small_salted (D.A.sizes f.yes).1) (small_salted (D.A.sizes f.yes true).1) ⟨rfl, rfl, rfl, rfl⟩ [] _
      fun _ point => ⟨Spun.runs_once _ _ _ f.yes _ _ point false _, Spun.runs_once _ _ _ f.yes _ _ point true _⟩) (fun _ _ => trivial) f.cheap
  exact Counted.mono (Spun.few_release (filled ((L.lode N).part true)).salted (small_salted (L.stack.A.sizes f'.yes).1) (small_salted (L.stack.A.sizes f'.yes true).1) ⟨rfl, rfl, rfl, rfl⟩ [] _
    fun _ point => ⟨Spun.runs_once L.stack.A L.stack.H L.W f'.yes _ _ point false _, Spun.runs_once L.stack.A L.stack.H L.W f'.yes _ _ point true _⟩) (fun _ _ => trivial) f'.cheap
omit f f' in
theorem tail_later (u d : D.Drawn) : D.A.tailOf D.H (renew u d) 1 = D.A.tailOf D.H d 1 := congrFun (tapeLeaf_congr fun _ => if_neg one_ne_zero) _
omit f f' in
variable (L) in
/-- Light work, and answers on the master only where the plans give them. -/
def Link.Light : Prop := ∀ link, let E := L.at link; E.A.works false (E.A.offline false).moves 32 ∧ ∀ q ∈ E.H.viewOnce.answers, q.2.1 = given → q.1 = givenAns
set_option maxHeartbeats 800000 in
def Firm.lode {room long} (wide : moves + 2 ≤ trees) (few : room ≤ D.H.opens * D.H.serves ∧ room ≤ L.H.opens * L.H.serves) (size : D.H.size ≤ N) (light : L.Light) (le : 2 * moves + 1 ≤ long) :
    (L.lode N).Good trees (2 ^ 35) room ε ⟨2 * moves + 1, 4 * moves + 2, moves, 1, once, 0⟩ long :=
  have a x d := System.neatOnce (H := D.H) D.W f.yes D.name "" "" "" (D.root x) d [] f.long (show moves ≤ trees by omega) f.cheap
  have a' x d := System.neatOnce (H := L.stack.H) L.W f'.yes D.name "" "" "" (D.root x) d [] f'.long (show moves ≤ trees by omega) f'.cheap
  have more {s trees shapes} (k : Neat (N := ℕ) (α := Bytes × (ℕ → Bytes)) s none trees shapes (2 * moves + 1) once) : Neat s none trees shapes long once := { k with short τ y := (k.short τ y).imp (·.trans le) (·.trans le) }
  { store := fun | false => f.good wide few.1 | true => f'.good wide few.2
    same := fun
      | false, x, t, d, z | true, x, t, d, z => rfl
    kept _ _ _ := (congrArg (_ ∈ PMF.support ·) (law_uniform D.Drawn)).mpr <| PMF.mem_support_uniformOfFintype (α := D.Drawn) _
    copied := fun | false | true => ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
    fits := fun
      | false, x, t, d, z, c => by have := ((f.good wide few.1).fits x (renew t.tape d) [] z c).2; simp only [store, tail_later] at this; exact this
      | true, x, t, d, z, c => by have := ((f'.good wide few.2).fits x (renew t.tape d) [] z c).2; simp only [store] at this; erw [tail_later (D := D)] at this; exact this
    plain := fun
      | false => ⟨⟨nofun, nofun, rfl, rfl⟩, rfl, show given ≠ dom by decide, (a D.blank 0).1⟩
      | true => ⟨⟨nofun, nofun, rfl, rfl⟩, rfl, show given ≠ dom by decide, (a' D.blank 0).1⟩
    anchor := ⟨rfl, rfl, rfl, rfl⟩
    labels link := by
      have : ((L.lode N).part link).label = (bif link then D.layout.linkLabel else D.layout.label) ∧ ((L.lode N).part link).sampleLabel = D.layout.sampleLabel := by cases link <;> exact ⟨rfl, rfl⟩
      simp only [this, layout, System.labelled]; cases link <;> cases D.guard <;> simp [Ride.Fit, Lode.taken, innerLabels] <;> decide
    neat := fun
      | false, x, t, o => (a x (renew t.tape o)).2.imp fun _ => .imp_right fun k z => ⟨more (k z).1, fun c => ⟨rfl, (k z).2 c⟩⟩
      | true, x, t, o => (a' x (renew t.tape o)).2.imp fun _ => .imp_right fun k z => ⟨more (k z).1, fun c => ⟨rfl, (k z).2 c⟩⟩
    long := fun
      | false, x, t, o, z => have k := D.A.named_small _ D.W D.name "" "" "" f.yes (D.root x) (renew t.tape o) [] z (x := 0) (y := 0) (z := 0) le_rfl; ⟨k.2.1, k.2.2.1, k.2.2.2.2.2 1 le_rfl le_rfl⟩
      | true, x, t, o, z => have k := L.stack.A.named_small L.stack.H L.W D.name "" "" "" f'.yes (D.root x) (renew t.tape o) [] z (x := 0) (y := 0) (z := 0) le_rfl; ⟨k.2.1, k.2.2.1, k.2.2.2.2.2 1 le_rfl le_rfl⟩
    inner := fun | false, _, _, m | true, _, _, m => ((System.mem_askedOnce _).1 m).2
    opened := fun
      | false, x, t, o, z => System.openedBy D.W f.yes f.plans D.name "" "" "" (D.root x) (renew t.tape o) [] (f.total _).1 (light false).1 f.cheap z
      | true, x, t, o, z => System.openedBy L.W f'.yes f'.plans D.name "" "" "" (D.root x) (renew t.tape o) [] (f'.total _).1 (light true).1 f'.cheap z
    law := fun | false => D.A.lawOnce D.H 0 | true => L.stack.A.lawOnce L.stack.H 1
    beside := fun
      | false, x, t, z, places, small => by
        obtain ⟨u, e, k⟩ := System.besideOnce D.W f.yes f.plans D.name "" "" "" 0 (D.root x) t.tape [] (f.total _).1 (light false).2 z (small.trans few.1)
        exact dominated_seeds (seeds := u) ((congrArg (PMF.map u) (law_uniform D.Drawn)).trans e.symm) fun o kept => k o kept
      | true, x, t, z, places, small => by
        obtain ⟨u, e, k⟩ := System.besideOnce L.W f'.yes f'.plans D.name "" "" "" 1 (D.root x) t.tape [] (f'.total _).1 (light true).2 z (small.trans few.2)
        exact dominated_seeds (seeds := u) ((congrArg (PMF.map u) (law_uniform D.Drawn)).trans e.symm) fun o kept => k o kept
    drops := fun link x z => by
      have mean (g : D.Drawn → ℝ≥0∞) : ∑' t, PMF.uniformOfFintype (Slot p N) t * ∑' d, lawOf (CodeToy.uniform D.Drawn) d * g (renew t.tape d) = ∑' d, PMF.uniformOfFintype _ d * g d := by
        rw [law_uniform]; conv_rhs => rw [← Slot.uniform size]
        simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]; rw [ENNReal.tsum_comm]; exact tsum_congr fun t => by rw [ENNReal.tsum_mul_left]; rw [← tsum_push (PMF.uniformOfFintype D.Drawn) (renew t.tape) g]; convert rfl
      have e : (fun a b : Fintype (Slot p N) => a = b) ‹_› inferInstance := Subsingleton.elim ..
      cases e; cases link
      · refine (Eq.trans ?_ (mean _)).trans_le (f.drops x z); exact tsum_congr fun _ => congrArg _ (tsum_congr fun _ => congrArg _ (Iop.Proof.dropped_dress (by rintro _ _ ⟨⟩; exact fun _ _ => Cell.place.inj) ..))
      refine (Eq.trans ?_ (mean _)).trans_le (f'.drops x z); exact tsum_congr fun _ => congrArg _ (tsum_congr fun _ => congrArg _ (Iop.Proof.dropped_dress (by rintro _ _ ⟨⟩; exact fun _ _ => Cell.place.inj) ..)) }
end Stack
theorem Troupe.shade_tails {I} (C : Troupe p I) {d d' : C.S.Both C.H} (u : C.S.model.tailOf _ d.1 1 = C.S.model.tailOf _ d'.1 1) (v : C.S.safe.tailOf _ d.2 1 = C.S.safe.tailOf _ d'.2 1) (m x) : C.shade m x d = C.shade m x d' := by
  funext t l s a b c
  have e : ((C.crew s x).at m.1).startBoth (C.plan m.1) m.2 (C.W.load s x) d a b = ((C.crew s x).at m.1).startBoth (C.plan m.1) m.2 (C.W.load s x) d' a b := by unfold startBoth; dsimp only; erw [u, v]; rfl
  have k : C.words x d s = C.words x d' s := by unfold Troupe.words Guarded.copies; erw [u, v]; rfl
  unfold Troupe.shade Troupe.real attemptBoth; rw [k]; erw [e]
/-- Troupes by name, on one first stack and on the second stack of their safeguard. -/
structure Camp (p : ℕ) [Big p] where
  (Site Guard : Type)
  I : Site → Type
  C : ∀ i, Troupe p (I i)
  model : Stack p
  guard : Guard → Stack p
  link : model.Link
  relink : ∀ g, (guard g).Link
  ward : Site → Guard
  mix : ∀ i, model.Root × (guard (ward i)).Root → (C i).Secrets
  join : ∀ i, model.Drawn × (guard (ward i)).Drawn → (C i).S.Both (C i).H
  budget : Site → LinkBudget
  (firsts links : Option Guard → ℕ)
  (masters copies size trees : ℕ)
namespace Camp
variable (B : Camp p)
abbrev Admits : Type := ∀ i, (B.C i).Mode → List ClientRequest → Prop
def yard (admits : B.Admits) (tries : ∀ i, (B.C i).Tries) : Yard ℕ ℕ (Slot p B.size) :=
  ⟨B.Site, B.Guard, B.link.lode B.size, fun g => (B.relink g).lode B.size, B.ward, fun i => (B.C i).desk (B.mix i) (B.join i) id (admits i) (tries i), fun i => (B.C i).S.index.pieces, B.budget, B.firsts, B.links, B.masters, B.copies, some, guardWord, B.trees, 2 ^ 35⟩
variable (admits : B.Admits)
abbrev real := B.yard admits fun i => (B.C i).real
abbrev shade := B.yard admits fun i => (B.C i).shade
/-- The stacks hold the copies that the troupes open, at every string. -/
structure Lends : Prop where
  sides : B.model.guard = false ∧ ∀ g, (B.guard g).guard = true
  copies : ∀ i x d s, [B.model.store.copy x.1 d.1, (B.guard (B.ward i)).store.copy x.2 d.2] = clothe ((B.C i).words (B.mix i x) (B.join i d) s)
  index : ∀ i x d s a b, B.model.store.Fit x.1 d.1 a → (B.guard (B.ward i)).store.Fit x.2 d.2 b → (B.C i).Indexed (B.mix i x) (B.join i d) s a.1 b.1
  tails : ∀ i d, let S := (B.C i).S; S.model.tailOf _ (B.join i d).1 1 = B.model.A.tailOf _ d.1 1 ∧ S.safe.tailOf _ (B.join i d).2 1 = (B.guard (B.ward i)).A.tailOf _ d.2 1
def Firm (w start : ℕ) (ε : ℝ≥0∞) : Prop := (B.model.Firm w start ε ∧ B.link.stack.Firm w start ε) ∧ ∀ g, (B.guard g).Firm w start ε ∧ (B.relink g).stack.Firm w start ε
variable {B admits} {w b n start asks : ℕ} {g ε : ℝ≥0∞} (r : ∀ i, (B.C i).Steady w b n g ε) (firm : B.Firm w start ε)
include r firm
theorem meek (room : w + n + 2 ≤ B.trees) (few : ∀ i k second, effort (((B.C i).room k).online second) ≤ asks) (pieces : ∀ i, (B.C i).S.index.pieces.length ≤ start) (x) : Meek ((B.real admits).service x) 0 (3 * start + (6 * n + 2 * asks + 6)) := by
  refine Yard.meek (fun link μ => ⟨firm.1.1.tame firm.1.2 .., fun g => (firm.2 g).1.tame (firm.2 g).2 ..⟩) fun i => ⟨⟨(firm.1.1.good (room := 0) (show w + 2 ≤ B.trees by omega) (Nat.zero_le _)).tame (Band.other _).1 _,
    fun _ => ((firm.2 _).1.good (room := 0) (show w + 2 ≤ B.trees by omega) (Nat.zero_le _)).tame (Band.other _).1 _⟩, pieces i, fun _ m => ⟨fun _ => trivial, rfl, ((r i).one.small.2 m.1).1.1.2, fun y d t l s a b c => ?_⟩⟩
  have f : Follows ((B.C i).room m.1).config ((B.C i).room m.1).begin (((B.C i).room m.1).online c) ((B.C i).real m (B.mix i y) (B.join i d) t l s a.1 b.1 c) := Guarded.both_follows _ _ _ (((r i).1 _ _).each m.1).passes ..
  cases c <;> exact ⟨f.aside, fun _ _ _ => few_le (f.runs' (fun x => by rw [Nat.zero_add]; rfl) _ _ _) (few ..)⟩
/-- **The honest provers write what their shadows write.** -/
theorem Lends.same (lends : B.Lends) {x : (B.shade admits).Secrets} (met : ∀ i m l, admits i m l → (B.C i).Met (B.mix i (x.1, x.2 (B.ward i))) m l) {q a n'} (run : Run (B.shade admits).face ⟨(B.shade admits).takes, n', q, a⟩) (h) :
    (((B.real admits).service x).world.experiment run.scheduler run.adversary run.batchCount).run h = (((B.shade admits).service x).world.experiment run.scheduler run.adversary run.batchCount).run h := by
  let P (i) (y : ((B.shade admits).keys i).Kept) := B.model.store.Fit x.1 y.2.1.1.1 (y.2.1.2.data 1) ∧ (B.guard (B.ward i)).store.Fit (x.2 _) (y.2.2 0).1.1 ((y.2.2 0).2.data 1)
  refine Keys.alike ((B.shade admits).service x) run h ((B.real admits).service x).batch (fun σ => σ.All P)
    (fun _ m => by obtain ⟨y, u, rfl⟩ := mem_map_run m; obtain ⟨_, -, rfl⟩ := mem_map_run u; exact fun _ => nofun) (fun σ m l ok z => ⟨?_, fun _ u => ?_⟩) fun σ _ _ z _ u => by obtain rfl := Proof.mem_done u; exact z
  swap
  · obtain ⟨y, v, rfl⟩ := mem_map_run u; refine z.turn (fun i link μ ν y m => ?_) _ _ _ _ _ y v
    obtain ⟨a, u, m⟩ := mem_bind m; obtain ⟨b, v, m⟩ := mem_bind m; obtain ⟨_, -, rfl⟩ := mem_map_run m
    exact ⟨firm.1.1.made firm.1.2 link _ μ a u, (firm.2 _).1.made (firm.2 _).2 link _ ν b v⟩
  have one i m (ok : admits i m l) y bitChecks (z : P i y) : ((((B.real admits).keys i).service ((B.real admits).at' x i)).batch (y, bitChecks) ⟨0, m⟩ l).run h = ((((B.shade admits).keys i).service ((B.shade admits).at' x i)).batch (y, bitChecks) ⟨0, m⟩ l).run h := by
    have fit := lends.index i (x.1, x.2 _) (y.2.1.1.1, (y.2.2 0).1.1) y.1 _ _ z.1 z.2
    refine (Ride.run_bind ..).trans ((congrArg (PMF.bind _) (funext fun t => (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((Ride.run_step ..).trans ((congrArg PMF.pure ?_).trans (Ride.run_step ..).symm))).trans (Ride.run_bind ..).symm))).trans (Ride.run_bind ..).symm)
    exact Keys.proveOn_twin (((B.shade admits).keys i).prover ((B.shade admits).at' x i) y ⟨0, m⟩ t (Desk.texts l)) (tries := (((B.real admits).keys i).prover ((B.real admits).at' x i) y ⟨0, m⟩ t (Desk.texts l)).attempts) h fun _ _ _ =>
      Keys.write_twin (fun c => ⟨by rfl, ((r i).near.same m _ _ t.1 l _ _ _ c (met _ _ _ ok) fit).salted _⟩) h ..
  have e (f) : Yard.Ground.turn (Y := B.real admits) σ x (fun _ => []) (fun _ => List.length) () f m = Yard.Ground.turn (Y := B.shade admits) σ x (fun _ => []) (fun _ => List.length) () f m := by
    delta Yard.Ground.turn Yard.Ground.turn.match_1 Yard.Ground.turn.match_3 Yard.Ground.turn.match_6; rfl
  refine (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((congrArg _ (e _)).trans (Yard.Ground.turn_congr (Y := B.shade admits) σ _ _ _ m ?_))).trans (Ride.run_bind ..).symm)
  rintro i m rfl ⟨_, y, own⟩ s; exact (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (one i m ok y own (z i _ s))).trans (Ride.run_bind ..).symm)
end Camp
end KL
