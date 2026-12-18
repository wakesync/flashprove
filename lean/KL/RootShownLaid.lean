-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RootShownLaid.lean: beside given roots, a simulator may make the bonds from what its copies show, whatever these hold. After KL/JointSites and KL/RootShownRing. -/
import KL.RootShownRing
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option linter.auxLemma false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Counted Star Kits Prob
open RandomizedOracleAlgorithm (each)
/-- The same program, under answers that its start lays. -/
def Star.Program.under {I A B X} (P : Program I A B) (start : RandomizedOracleAlgorithm (Commitment × (I.Published × X) × Entries × P.State)) : Program (I.also X) A B :=
  ⟨Entries × P.State, fun σ y => (σ.1.lookup y).or (P.laid σ.2 y), start, fun σ m l a => (P.batch σ.2 m l a).bind fun y => .done (y.1, y.2.1, σ.1, y.2.2), fun σ t a b => (P.part σ.2 t a b).bind fun y => .done (y.1, σ.1, y.2)⟩
namespace Joint
open Lay.Given
theorem under_below {I A B X} (P : Program I A B) (told start limits) :
    Below ((laid (P.layer told) X).world (start.bind fun y => .done (y.1, y.2.1, y.2.2.1, y.2.2.2, []))) ((P.under (X := X) start).world told) limits 0 := .of_along fun h => by
  refine ⟨fun _ _ _ σ σ' => σ' = ((σ.1, σ.2.1), σ.2.2), ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
  · rintro _ _ _ σ _ z rfl
    simp only [World.at, Layer.world, run_ask]; exact .pure ⟨rfl, rfl⟩
  · rintro _ _ _ σ _ b - rfl
    simp only [World.at, Layer.world, topped, Program.layer, Program.under, Ride.run_map, PMF.map_comp]
    exact .maps fun _ _ => ⟨rfl, rfl⟩
  · rintro _ _ _ σ _ t a rfl
    simp only [World.at, Layer.world, topped, Program.layer, Program.under]
    cases σ.2.2[t]?; · exact .pure ⟨rfl, rfl⟩
    simp only [Option.elim_some, Ride.run_map, PMF.map_comp]
    exact .maps fun _ _ => ⟨rfl, rfl⟩
  exact .of (Ride.run_map ..) (Ride.run_map ..) (.maps fun _ _ => ⟨rfl, rfl, rfl⟩)
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {S : Sites Report Tail} {T : Star Report} {nodeOf : Fin T.k → Fin S.m}
/-- Kits.program, with more files and answers from the first copies. -/
def laidCopies (K : Kits Report Tail) {m n} (find : Fin m → Fin K.n) (more : Fin (n + 1) → (Fin m → Seen) → RandomizedOracleAlgorithm (X × Entries)) : Program (K.face.also X) (Option (List Bool × List ℕ)) (Option (List Report)) :=
  K.program.under (.sample n fun c => (begun K.blank).bind fun w => (each fun e => (sides (K.life e).lengths (w.2 e).2).asExperimentStep).bind fun s => (more c fun i => s (find i)).bind fun y => .done (default, (shown w, y.1), y.2, (feigned K.blank w.2).1))
variable (S) in
def laying {n} (more : Fin (n + 1) → (Fin S.m → Seen) → RandomizedOracleAlgorithm (X × Entries)) : Program ((nodes S.node).also X) (Option (List Bool × List ℕ)) (Option (List Report)) :=
  before (turns S X) (laidCopies S.toKits (S.find · 0) more)
/-- States and coins ahead, the given roots, and bonds from the places that these coins open. -/
def faking (U : Star Report) (M : ℕ) (mk : ∀ j, RandomizedOracleAlgorithm ((U.stock j).Drawn × Posted × Side)) (c : Fin (labels (U.box M) + 1)) (s : U.Sides) := let L := labelAt _ c; moreBy M L mk (cut L s)
theorem sites_any {x y} (L : S.Lives x y) {more : _ → RandomizedOracleAlgorithm X} (Y : Program (S.face.also X) _ _) {b q p ε}
    (near : Below (extended (real y) y (more ∘ draws S L.first)) (Y.world (leakOfAll fun e => (S.life e).node.tells (y e))) (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    Below (service S more x).world ((before (turns S X) Y).world (leakOfAll fun i => (S.node i).tells (x i))) (Limits.all (fun i => (S.node i).takes) b q p) ε := by
  have := ((real_below L more).trans (Wrap.near (w := turns S X) (c := also (plainly (S.toKits.service y)) X) (cost := 0) (admits' := fun m => (S.node m.1).takes m.2) (seen := fun σ _ => σ.2.2.count true) (fun σ m _ => ?_) (fun _ _ _ _ _ e => ?_) near.near
    (fun _ _ _ => trivial) (fun _ => rfl) ⟨nofun, fun σ ⟨i, m⟩ _ l u k => ?_⟩)).trans (feigned_below L Y)
  · rwa [zero_add, add_zero] at this
  · show List.count true (_ ++ [(S.turns.pass σ m).isLeft]) = _ + (S.turns.pass σ m).isLeft.toNat; cases (S.turns.pass σ m).isLeft <;> simp
  · obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact count_less m
  simp only [turns, Sites.turns] at u; split at u; swap; · cases u
  obtain _ | m := m <;> cases u
  generalize S.find i _ = e; obtain ⟨e, rfl⟩ := e
  exact ((L.each e).2.1 m).1 l k
theorem ring_laid {side x y} {z : (onSites S T nodeOf).Secrets} {mk : ∀ j, RandomizedOracleAlgorithm ((T.stock j).Drawn × Posted × Side)} (node : Fin S.m → Node Report) (L : S.Lives x y) {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks) {room abort guess once' M asks' extra}
    (roots : Good (onSites S T nodeOf) (First S.toKits) room abort guess once' M asks') (made : Lay.Given.Aside (S := onSites S T nodeOf) mk) (cheap : ∀ j, (mk j).QueryBound (extra + (once'.start + 2)))
    (k : SidedBy side L.first y) (r : ReadyOn side z mk abort)
    {shows : Fin S.m → ℕ} (some : ∀ e, shows (nodeOf e) ≠ 0) (first : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2 ∧ ∀ τ, ((onSites S T nodeOf).atNode τ (S.site e) g).flatten.toFinset.card ≤ shows (S.site e) * (bounds e).opens) {b q p ε}
    (near : let shows e := if S.number e = 0 then shows (S.site e) else 0; ∀ lists (more : _ → RandomizedOracleAlgorithm ((onSites S T nodeOf).Files × Entries)), (∀ e g, ∀ place ∈ (lists e g).flatten, place < ((S.life e).part g).copy.2.leaves) → (∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens) →
      (∀ s, (more s).QueryBound (T.m * (extra + (once'.start + 2)) + T.k * (asks' + (M * 2 ^ 41 + 5)))) → Below (above (real y) y shows lists more) (above (feigned y) S.blank shows lists more) (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    Below (service S (filesOn side z mk) x).world ((laying S (faking { T with n := S.m, node, nodeOf } M mk)).world (leakOfAll fun i => (S.node i).tells (x i))) (Limits.all (fun i => (S.node i).takes) b q p)
      (ε + 2 * bondError (onSites S T nodeOf) M abort guess once' asks' (S.n * (9 * once + 18) + T.m * extra) (turn sizes once asks) b q) := by
  have zero i := L.counts i 0 (Nat.zero_le _)
  let U := onSites S T nodeOf; let a := pre T nodeOf L.first (feigned y) S.blank
  have begun : Lay.Given.Begun (S := U) mk (pre T nodeOf L.first (real y) y) (S.n * (9 * once + 18) + T.m * extra + T.m * (once'.start + 2)) :=
    ⟨made, qb_mono _ (ManyProofsKit.qb_bind (tame_real good).few.1 fun _ => qb_done (qb_each cheap) _) (by rw [Nat.add_assoc, ← Nat.mul_add])⟩
  have last L' : Below (lastBy (S := U) M L' mk (pre T nodeOf L.first (real y) y)) (lastBy (S := U) M L' mk a) (Limits.all (fun e => (S.life e).node.takes) b q p) ε := by
    rw [lastOn zero some, lastOn zero some]
    refine near _ _ (fun e g => ?_) (fun e g => ?_) fun _ => Lay.Given.more_bound roots cheap .. <;> simp only [listsAt] <;> split
    exacts [(first e g ‹_›).1 ▸ lists_inside roots _ _ _, nofun, (first e g ‹_›).2 _, Nat.zero_le _]
  rw [show laying S (faking { T with n := S.m, node, nodeOf } M mk) = laying S (faking U M mk) from rfl]
  refine sites_any L _ fun run E => ((same_start _ (servedOn (φ := real y) k) _ run E).trans_eq (add_zero _)).trans ((served_last run roots (tame_real good) begun (readyOn k r) E).1.trans ?_)
  refine (add_le_add ((expect_mono _ fun L' => last L' run E).trans (((expect_add ..).trans (congrArg _ (expect_const ..))).trans_le (add_le_add (le_trans (le_of_eq ?_) ((under_below _ _ _ _ run E).trans_eq (add_zero _))) le_rfl))) le_rfl).trans
    ((add_assoc ..).trans_le (add_le_add le_rfl (add_le_add le_rfl (by rw [two_mul]; exact le_self_add))))
  have e := prob_quiet (a := .sample (labels (U.box M)) .done) (fun _ => trivial) (fun i => (lastBy (S := U) M (labelAt _ i) mk a).experiment run.scheduler run.adversary run.batchCount) E
  rw [show lawOf (.sample _ .done) = unif _ from PMF.bind_pure _, mean_labels (U.box M) fun L' => VerifiableInference.Prob ((lastBy (S := U) M L' mk a).experiment run.scheduler run.adversary run.batchCount) E] at e
  refine e.symm.trans (congrArg (VerifiableInference.Prob · E) (congrArg (RandomizedOracleAlgorithm.sample _) (funext fun c => ?_)))
  simp only [lastBy, a, pre, World.experiment, Layer.world, bind, Ride.assoc]
  show (Joint.begun S.blank).bind _ = _
  refine congrArg _ (funext fun _ => congrArg _ (funext fun s => congrArg (RandomizedOracleAlgorithm.bind (faking U M mk c fun i => s (S.find i 0))) (funext fun _ => ?_)))
  exact Kits.steps_start ((laid (feigning y) U.Files).world _) ..
theorem fixed_laying {n} {Y : _ → Type} (D : ∀ e, (S.life e).Other (Y e)) (more : Fin (n + 1) → _ → RandomizedOracleAlgorithm (X × Entries)) : laying (S.over D) more = laying (S.over fun e => (D e).fixed) more := by
  delta laying laidCopies Kits.program; delta Life.program; delta Node.program Life.draft; delta Node.turn Node.bitCheck; delta Node.turn.match_1 Node.bitCheck.match_1 Node.bitCheck.match_3 Life.program.match_1; rfl
theorem over_laying {n} {Y : _ → Type} (D : ∀ e, (S.life e).Other (Y e)) (same : ∀ e, (D e).fixed = (S.life e).own.fixed) (more : Fin (n + 1) → _ → RandomizedOracleAlgorithm (X × Entries)) : laying (S.over D) more = laying S more := by
  have k {D D' : ∀ e, (S.life e).Other Unit} (e : D = D') : laying (S.over D) more = laying (S.over D') more := by subst e; rfl
  exact (fixed_laying D more).trans ((k (funext same)).trans (fixed_laying (fun e => (S.life e).own) more).symm)
end Joint
end FlashProve.Compiler
namespace KL
open Finset Function HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Compiler.Joint Ride Kits
open RandomizedOracleAlgorithm (each)
namespace Final
variable {n m k : ℕ} (rootOf : Fin k → Fin m) (cut : Fin k → List ℕ)
set_option maxHeartbeats 1600000 in
theorem straps_laid [Lifetime] {N} {S : Kits.Sites ℕ (Slot p128 N)} {x y} (L : S.Lives x y) {bounds : _ → HidingBounds} (good : S.Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53))
    (memberOf : Fin k → Fin S.m) (most : S.n ≤ 2 ^ 16 ∧ m ≤ 32 ∧ k ≤ 32) (wide : m ≤ 32 * S.n) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (S.life e).batches ≤ 2 ^ 15)
    (valid : ∀ e, (S.life e).bare.Valid (y e)) (tied : S.Tied y) (matched : S.Matched y) {shows : Fin S.m → ℕ} (room : ∀ e, (S.life e).batches + shows (S.site e) ≤ (bounds e).serves)
    (rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10) (some : ∀ e, shows (memberOf e) ≠ 0) (shape : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2)
    {side : Sides S} (sided : SidedBy side L.first y)
    {Z A : Fin k → Type} {D : ∀ e, Ridden p128 (Z e) (A e)} (z : ∀ e, Z e) (any : ∀ e, Z e × A e) (f : ∀ e, (S.node (memberOf e)).T.Randomness → A e) (node : Fin S.m → Star.Node ℕ)
    {R : Fin m → Type} {F : ∀ j, Ridden p128 Unit (R j)} (fits : ∀ j, ∃ Shared certs tails, (F j).Each Shared certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48)) {draw : ∀ _, _} (drawing : ∀ j, Star.Drawing (draw j))
    {Shared : ∀ e, Z e → List Bytes → A e → ℕ × Iop.Size × (ℕ → Bytes) → Bytes → Prop} (straps : ∀ e, ∃ certs tails, (D e).Each (Shared e) certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48) ∧ Strap ((D e).only (z e)) (F (rootOf e)) (cut e) (Shared e (z e)) certs tails)
    (shown : ∀ e h, ∀ r ∈ (lawOf (S.node (memberOf e)).honest.sample).support, let a := ((side _ r).evaluate h); let g := (D e).front; ∃ w, Shared e (z e) a.1 (f e r) w (a.2 g).data.1 ∧ Shows (a.2 g) w)
    (facts : ∀ e, ((D e).B.guess (D e).H ≤ 1 / 2 ^ 381 ∧ (D e).B.toils false 32) ∧ let B := (D e).bond (any e); (∀ c, (B.copy c).2 = B.order (F (rootOf e)).rider.part.copy.2 (S.node (memberOf e)).shape c) ∧
      ∀ y, B.Begins y → ¬ First S.toKits y ∧ ∀ j, ¬ Star.Begins (F j).rider.part y)
    (atCopies : ∀ u g, S.number u = 0 → ∑ e with memberOf e = S.site u ∧ (D e).front = g, (D e).H.opens ≤ shows (S.site u) * (bounds u).opens) (q) (le : q ≤ Lifetime.turns * 2 ^ 56) :
    let root j := ((F j).stock ()).from () (draw j); let U : Compiler.Star ℕ := ⟨S.m, m, k, node, fun j => (F j).stock (), fun e => (D e).bond (any e), memberOf, rootOf⟩
    Star.Below (service S (strapsOn memberOf rootOf cut (fun e => ((D e).only (z e)).via (f e)) side root) x).world ((laying S (faking U (2 ^ 25) root)).world (leakOfAll fun i => (S.node i).tells (x i))) (.all (fun i => (S.node i).takes) Lifetime.turns q (2 ^ 64))
      (S.n * Lifetime.turns / 2 ^ (if q ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 157) := by
  choose certs tails each straps using straps
  choose _ _ _ fits using fits
  let T : Compiler.Star ℕ := ⟨S.m, m, k, S.node, fun j => (F j).stock (), fun e => (D e).bond (any e), memberOf, rootOf⟩
  let U := onSites S T memberOf; let own : U.Secrets := ⟨x, fun _ => (), fun e r d => (z e, f e r, Tied.retape (cut e) d)⟩
  have few e τ c : ((U.bond e).lists τ c).flatten.toFinset.card ≤ (D e).H.opens := Ridden.few_lists (each e) (any e) τ c
  let roots : Compiler.Joint.Good U (First S.toKits) _ _ _ _ _ _ := ⟨fun j => (Ridden.stockGood (fits j) ()).open (fun _ => rfl) _, fun e => Ridden.bondGood (each e) (any e) (facts e).1.1 (facts e).1.2,
    fun e => (facts e).2.1, fun τ j => card_lists _ _ _ fun e => few e _ _, fun e => (facts e).2.2, First.form⟩
  have ready : ReadyOn side own (fun j => ((F j).stock ()).from () (draw j)) (1 / 2 ^ 180) := fun e h r drawn a made => let ⟨w, u⟩ := shown e h r drawn
    Ridden.ready (w := w) (each e) (any e) _ _ _ _ ((straps e).carried _ _ (Ridden.madeFrom (fits _) _ _ h (drawing _) a made)) u
  have := ring_laid (z := own) node L good roots (aside_from roots _ drawing) (fun j => Star.Stock.from_few (roots.stock j) _ (drawing j)) sided ready some (fun e g zero => ⟨shape e g zero, fun τ => (card_lists _ _ _ fun e => few e _ g).trans (atCopies e g zero)⟩)
    (b := Lifetime.turns) (q := q) (p := 2 ^ 64) fun lists more inner few cheap => above_hides good most.1 small valid tied matched (fun e => le_trans (add_le_add le_rfl (by split; exacts [le_rfl, Nat.zero_le _])) (room e)) rare inner few cheap
      (c := if q ≤ Lifetime.turns * 2 ^ 50 then 71 else 252) (by change q + (m * (2 ^ 43 + (2 ^ 53 + 2 ^ 48 + 2)) + k * _) ≤ _ ∧ _ ∨ q + (m * (2 ^ 43 + (2 ^ 53 + 2 ^ 48 + 2)) + k * _) ≤ _ ∧ _; split <;> omega) _
  refine fun run E => (this run E).trans (add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul_right (bondError_le (n := S.n) most.2.1 most.2.2 most.1 (show S.n * _ + m * _ ≤ _ by omega) (by norm_num [Kits.turn]) le) 2)).trans ?_))
  have sum {n a b : ℝ≥0∞} (u : a + 2 * (Lifetime.turns / 2 ^ 159) ≤ Lifetime.turns / b) (v : (1 / 2 ^ 249 + 2 * (Lifetime.turns / 2 ^ 160) : ℝ≥0∞) ≤ Lifetime.turns / 2 ^ 157) : n * a + 1 / 2 ^ 249 + 2 * (n * Lifetime.turns / 2 ^ 159 + Lifetime.turns / 2 ^ 160) ≤ n * Lifetime.turns / b + Lifetime.turns / 2 ^ 157 :=
    le_of_eq_of_le (by rw [mul_div_assoc n]; ring) (add_le_add ((mul_le_mul_right u n).trans_eq (mul_div_assoc ..).symm) v)
  refine sum ?_ ?_ <;> (try split_ifs) <;> over_turns
end Final
/-- Joint.laying, by what it reads. -/
def relayedLaid {R Tail X} [Fintype Tail] [Nonempty Tail] (K : Kits R Tail) {m n : ℕ} (M : Fin m → Type) (budget : Fin m → LinkBudget) (site : Fin K.n → Fin m) (find : ∀ i, ℕ → {e // site e = i}) (mode : ∀ e, M (site e) → (K.life e).T.Mode)
    (more : Fin (n + 1) → (Fin m → Star.Seen) → RandomizedOracleAlgorithm (X × Star.Entries)) : Star.Program (((Ride.Linked Unit R).all fun i => Option (M i)).also X) (Option (List Bool × List ℕ)) (Option (List R)) :=
  before ({ relay K M budget site find mode with start := fun _ p _ => .done ((fun i => p.1 (find i 0), p.2), p.1, fun _ => [], []) } : Star.Wrap (K.face.also X) (Σ i, Option (M i)) ((Fin m → Commitment × List ProofFiles) × X)) (laidCopies K (find · 0) more)
theorem relayed_laid {R Tail X n} [Fintype Tail] [Nonempty Tail] (S : Sites R Tail) (more : Fin (n + 1) → _ → RandomizedOracleAlgorithm (X × Star.Entries)) :
    laying S more = relayedLaid S.toKits (fun i => (S.node i).T.Mode) (fun i => (S.node i).budget) S.site S.find S.mode more := rfl
namespace Fleet.Bands
variable {F : Fleet p128} {X : Type} {B : F.Bands X} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} {y : Fin F.m → X} (first : ∀ i, (F.C i).Mode) (blank : F.Secrets) (ready : B.Ready)
variable (B admits y) in
theorem laying_also {Y n} (more : Fin (n + 1) → (Fin F.m → Star.Seen) → RandomizedOracleAlgorithm (Y × Star.Entries)) : @Eq (Star.Program (F.face.also Y) _ _) (laying (B.sites admits y first blank) more) (laying B.standing more) :=
  let G := B.standing.over (B.others admits)
  let P := relayedLaid G.toKits (fun i => (F.C i).Mode) F.budget (fun e => (F.split e).1) F.find (fun e => (B.carry e).1) more
  have u : @Eq (Star.Program (F.face.also Y) _ _) (laying (B.sites admits y first blank) more) P := relayed_laid ..
  have v : @Eq (Star.Program (F.face.also Y) _ _) (laying G more) P := relayed_laid ..
  have c : laying G more = laying B.standing more := over_laying _ (B.others_fixed admits) ..
  u.trans (v.symm.trans c)
variable (k : B.Tied y) (k' : B.Tied B.blanks) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
  (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
  (met : ∀ i, (B i).Met (admits i)) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
  (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
  {places shows : Fin F.m → ℕ} (wide : ∀ i, let H := (F.C i).H; H.opens ≤ places i ∧ places i * ((F.budget i).batches + shows i) ≤ H.opens * H.serves)
include ready k' size met work serves only wide k room
set_option maxHeartbeats 400000 in
theorem ringed_laid [Lifetime] (valid : ∀ i, (B i).Valid (y i)) {m n : ℕ} (most : (F.m ≤ 16 ∧ ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) ∧ m ≤ 32 ∧ n ≤ 32) (memberOf : Fin n → Fin F.m) (rootOf : Fin n → Fin m) (used : Fin m → Fin n) (cut : Fin n → List ℕ)
    (some : ∀ i, shows i ≤ 64 ∧ ∀ e, memberOf e = i → shows i ≠ 0) {Z : Fin n → Type} {D : ∀ e, Ridden p128 (Z e) ((F.C (memberOf e)).S.Both (F.C _).H)} (z : ∀ e, Z e) (any : ∀ e, Z e × _) (node : Fin F.m → Star.Node ℕ)
    {R : Fin m → Type} {G : ∀ j, Ridden p128 Unit (R j)} (fits : ∀ j, ∃ Shared certs tails, (G j).Each Shared certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48)) {draw : ∀ _, _} (drawing : ∀ j, Star.Drawing (draw j))
    {Shared : ∀ e, Z e → _} (straps : ∀ e, ∃ certs tails, (D e).Each (Shared e) certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48) ∧ Final.Strap ((D e).only (z e)) (G (rootOf e)) (cut e) (Shared e (z e)) certs tails)
    (own : ∀ e, let i := memberOf e; Shared e (z e) = Spun.Shares (F.C i).S (F.C i).H ((B i).W (y i)) (D e).front ((B i).secret (y i)))
    (facts : ∀ e, ((D e).B.guess (D e).H ≤ 1 / 2 ^ 381 ∧ (D e).B.toils false 32) ∧ let A := (D e).bond (any e); (∀ c, (A.copy c).2 = A.order (G (rootOf e)).rider.part.copy.2 (F.C (memberOf e)).copyShape c) ∧
      ∀ y, A.Begins y → ¬ First B.standing.toKits y ∧ ∀ j, ¬ Star.Begins (G j).rider.part y)
    (atCopies : ∀ i g, ∑ e with memberOf e = i ∧ (D e).front = g, (D e).H.opens ≤ shows i * places i) (q) (le : q ≤ Lifetime.turns * 2 ^ 56) :
    let T := (B.fleet y first).narrowed blank (B.secrets y) admits; let root j := ((G j).stock ()).from () (draw j)
    Star.Below (I := F.face.also ((Fin m → Star.Posted) × (Fin n → List Bytes)))
      (service T (Final.strapsOn (R := fun i => (F.C i).S.Both (F.C i).H × Salts) memberOf rootOf cut (fun e => ((D e).only (z e)).via Prod.fst) ((B.fleet y first).sides blank (B.secrets y)) root) (B.secrets y)).world
      (Star.Program.world (I := F.face.also _) (laying B.standing (faking ⟨F.m, m, n, node, fun j => (G j).stock (), fun e => (D e).bond (any e), memberOf, rootOf⟩ (2 ^ 25) root)) (leakOfAll fun i => (T.node i).tells (B.secrets y i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ (if q ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 157) := by
  intro T root
  obtain ⟨_, ⟨good⟩⟩ := eased (y := y) first blank ready k' size met work serves only wide
  let S := B.sites admits y first blank; let L := lived admits y first blank ready
  have shape i : (S.node i).shape = (F.C i).copyShape := by funext c; cases c <;> rfl
  have rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10 := ((F.split.sum_comp fun u => if u.2.1 = 0 then shows u.1 else 0).trans (Fintype.sum_sigma _)).trans_le
    ((Finset.sum_le_card_nsmul _ _ 64 fun i _ => by rw [Fin.sum_univ_succ]; simpa using (some i).1).trans (by rw [Finset.card_fin]; exact Nat.mul_le_mul_right 64 most.1.1))
  have some' : m ≤ 32 * S.n := (Nat.eq_zero_or_pos m).elim (·.trans_le (Nat.zero_le _)) fun u => most.2.1.trans (Nat.le_mul_of_pos_right _ (S.find (memberOf (used ⟨0, u⟩)) 0).1.pos)
  have := Final.straps_laid rootOf cut L good memberOf ⟨most.1.2, most.2⟩ some' (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩) (fun e => (congrFun (Troupe.Band.lives_marks ..).2.1 _).mpr (valid _))
    (tied admits y first blank ready k) (matched admits first blank ready k k' size room) (shows := shows) (fun e => add_le_add (L.each e).1.le le_rfl) rare (fun e => (some _).2 e rfl)
    (fun e g zero => ((B _).lives_sides F.size (F.L _) (F.K _) (F.first _) (admits _) (2 ^ 26) ((ready y).steady _).1.1.one.base.1.passes (F.budget _) ((F.split e).2.1 != 0) (bne_eq_false_iff_eq.2 zero) (y _) (first _) (blank _)).1 g)
    (sided first blank ready y first blank) z any (fun _ => Prod.fst) node fits drawing straps (fun e h r u => by rw [own]; exact shown first blank ready y first blank _ h r u _)
    (fun e => by rw [shape]; exact facts e) (fun u g _ => atCopies _ g) q le
  rw [← service_also first blank ready, ← laying_also B admits y first blank]
  exact this
end Fleet.Bands
end KL
