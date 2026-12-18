-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainLater.lean: services on common trees whose present copies are tied again at any turn hide behind the program of any other tables. After KL/AgainFleet. -/
import KL.AgainBands
import KL.AgainSites
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Star Kits
variable {R Tail X : Type} [Fintype Tail] [Nonempty Tail]
section
variable (S : Sites R Tail) {Z : Fin S.n → Type} (n : Fin S.m → ℕ) (take : ∀ e, (S.life e).types.Randomness → Z e) (more : (Fin S.k → Master Tail) → (∀ e, Z e) → RandomizedOracleAlgorithm (X × Ahead n S.site))
/-- The tries are made from the draws alone. -/
abbrev laterBy := laterTies S n fun w => more w.1 fun e => take e (w.2 e).1
theorem fixed_later {Y : _ → Type} (D : ∀ e, (S.life e).Other (Y e)) : laterBy (S.over D) n take more = laterBy (S.over fun e => (D e).fixed) n take more := by
  delta laterBy laterTies copies Kits.program; delta Life.program; delta Node.program Life.draft; delta Node.turn Node.bitCheck; delta Node.turn.match_1 Node.bitCheck.match_1 Node.bitCheck.match_3 Life.program.match_1; rfl
theorem over_later {Y : _ → Type} (D : ∀ e, (S.life e).Other (Y e)) (same : ∀ e, (D e).fixed = (S.life e).own.fixed) : laterBy (S.over D) n take more = laterBy S n take more := by
  have k {D D' : ∀ e, (S.life e).Other Unit} (e : D = D') : laterBy (S.over D) n take more = laterBy (S.over D') n take more := by subst e; rfl
  exact (fixed_later S n take more D).trans ((k (funext same)).trans (fixed_later S n take more fun e => (S.life e).own).symm)
end
def relayedLater (K : Kits R Tail) {m : ℕ} (M : Fin m → Type) (budget : Fin m → LinkBudget) (site : Fin K.n → Fin m) (find : ∀ i, ℕ → {e // site e = i}) (mode : ∀ e, M (site e) → (K.life e).T.Mode) (n : Fin m → ℕ) (more : Begun K → RandomizedOracleAlgorithm (X × Ahead n site)) :
    Star.Program ((((Ride.Linked Unit R).all fun i => Option (M i)).also X).retied (Fin m)) (Option (List Bool × List ℕ)) (Option (List R)) := before (retier M budget find n R X)
  (before ({ relay K M budget site find mode with start := fun _ p _ => .done ((fun i => p.1 (find i 0), p.2), p.1, fun _ => [], []) } : Star.Wrap (K.face.also (X × Ahead n site)) (Σ i, Option (M i)) ((Fin m → Commitment × List ProofFiles) × X × Ahead n site)) (copies more))
theorem relayed_later (S : Sites R Tail) (n) (more : _ → RandomizedOracleAlgorithm (X × _)) : laterTies S n more = relayedLater S.toKits (fun i => (S.node i).T.Mode) (fun i => (S.node i).budget) S.site S.find S.mode n more := rfl
def retyingBy {m : ℕ} {M : Type} (node : Fin m → Node R) (masters : RandomizedOracleAlgorithm M) (write : ∀ i, M → (node i).T.Randomness → (node i).T.Randomness) (x : ∀ i, (node i).Secrets) (re : ∀ i, (node i).T.Randomness → (node i).T.Randomness → (node i).T.Randomness)
    (re' : ∀ i, (node i).later.Fresh → (node i).later.Fresh → (node i).later.Fresh) (n : Fin m → ℕ) (own : (∀ i, (node i).T.Randomness) → RandomizedOracleAlgorithm X) : Service (((nodes node).also X).retied (Fin m)) :=
  ((together (I := Ride.Linked Unit R) masters (fun i => (node i).service (x i)) fun i μ => outset _ (x i) (write i μ)).also fun σ => own fun i => (σ.1 i).2.2.1).retying (fun σ i => (σ.1 i).1.count .link)
    (fun σ i => (tieAgain (node i) (x i) (re i) (re' i) (σ.1 i).2.1 (σ.1 i).2.2.1).bind fun f => .done (some (.inr f))) n none
theorem retying_by (S : Sites R Tail) (x re re' n) (own : _ → RandomizedOracleAlgorithm X) : retying S x re re' n own = retyingBy S.node S.masters S.write x re re' n own := rfl
theorem later_on {S : Sites R Tail} (D : Again.Plan S.toKits) (write) {x y re re' n own join} (L : (D.sites write).Lives x y)
    (grafts : ∀ e μ r r', re _ (write _ μ (L.first e r)) (L.first e r') = write _ μ (L.first e (join e r r')) ∧ re' _ (L.fresh e r) (L.fresh e r') = L.fresh e (join e r r')) {more more' : Begun D.kits → RandomizedOracleAlgorithm (X × Ahead n S.site)}
    (shows : ∀ h w, (more w).run h = (tries (S := D.sites write) h).bind fun g => ((own (draws (D.sites write) L.first w)).run h).map (·, filesAt (S := D.sites write) (y := y) join h w.1 (fun e => (w.2 e).1) g)) {b q p ε}
    (near : Below (extended (K := D.kits) (real (K := S.toKits) y) y more) (extended (K := D.kits) (feigned (K := S.toKits) y) S.toKits.blank more') (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    Below (retying (D.sites write) x re re' n own).world ((laterTies (D.sites write) n more').world (laterTold (D.sites write) x)) ((Limits.all (fun i => (S.node i).takes) b q p).retied _) ε :=
  later_below (S := D.sites write) L join grafts shows (more' := more') (by
    delta Star.plainly Kits.feigning Star.Program.layer Kits.service Kits.program Kits.together Kits.programs Service.world at near ⊢; dsimp only at near ⊢; exact near)
end FlashProve.Compiler.Joint
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits FlashProve.Compiler.Joint
open RandomizedOracleAlgorithm (each)
variable {p : ℕ} [Big p]
theorem Troupe.Band.lives_tie {I X} {C : Troupe p I} (B : C.Band X) (N L K first admits trees) (yes : C.S.passes ∧ (Spun.atLink C.S).passes) (budget : LinkBudget) (k : ℕ) (link) (is : link = (k != 0)) (y first' blank h μ) :
    let A := (B.member y).node L first' blank trees budget; let Z := B.lives N L K first admits trees budget.batches link; let f := (B.member B.blank).carried N L K first (B.secret B.blank) trees budget.batches link; ∀ r₀ : Z.types.Randomness,
    (tieAgain A (B.secret y) C.retried C.retried (if k = 0 then none else some (k, f.2.2 r₀)) (C.written N μ (f.2.2 r₀))).run h =
      (Z.honest.sample.run h).map fun r => ((Z.made y μ (B.graftAt N L K first admits trees budget.batches link r₀.1 r.1, Again.grafted r₀.2 r.2)).evaluate h).files := by
  by_cases z : k = 0
  · subst z; subst is; intro A Z f r₀
    exact (B.lives_again N L K first admits trees yes budget false rfl y first' blank h μ r₀).trans ((Ride.run_bind ..).trans (congrArg _ (funext fun _ => Star.step_map ..)))
  obtain rfl : link = true := is.trans (bne_iff_ne.2 z)
  intro A Z f r₀
  have u := (Troupe.Band.lives_run (B := B) (L := L) (K := K) N first admits trees true yes budget y first' blank (fun _ => True) fun _ _ => True).2.2 h
  rw [if_neg z]
  exact (Ride.run_bind ..).trans <| (congrArg (PMF.bind · _) u.1.2).trans <| (PMF.bind_map ..).trans <| congrArg _ (funext fun r => (Star.step_map ..).trans (congrArg PMF.pure ((u.2 μ (C.retried r₀ r)).2 rfl k r₀).1))
namespace Fleet
open HashCore.F128
variable (F : Fleet p128) (tries : Fin F.m → ℕ)
/-- All tries on all copies, from the draws of masters and copies. -/
def ahead (blank x : F.Secrets) (μ : Fin F.k → Master (Slot p128 F.size)) (r : ∀ e, (F.C (F.split e).1).S.Both (F.C (F.split e).1).H × Salts) : RandomizedOracleAlgorithm (Joint.Ahead tries fun e => (F.split e).1) := each fun e => each fun _ =>
  let i := (F.split e).1; let k := (F.split e).2.1; let C := F.C i
  tieAgain (C.node (F.L i) (F.first i) (blank i) (2 ^ 26) (F.budget i)) (x i) C.retried C.retried (if k = 0 then none else some (k, r e)) (C.written F.size (μ ∘ F.base i) (r e))
/-- The simulator's program at these secrets, with further files on the first copies. -/
def laterProgram {Y} (x : F.Secrets) (own : (∀ i, (F.C i).S.Both (F.C i).H × Salts) → RandomizedOracleAlgorithm Y) := laterBy (F.sites x) tries (fun e => (F.carry x e).2.2) fun μ r =>
  (F.ahead tries x x μ r).bind fun a => (own fun i => (F.C i).written F.size (μ ∘ F.base i) ((F.find i 0).2 ▸ r (F.find i 0).1)).bind fun b => .done (b, a)
namespace Bands
variable {F} {tree : Fin F.k → Fin F.k} {X : Type} {B : F.Bands X} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} {y : Fin F.m → X} (first : ∀ i, (F.C i).Mode) (blank : F.Secrets)
theorem later_eq {Y} (n more) : @Eq (Star.Program ((F.face.also Y).retied (Fin F.m)) _ _) (laterBy (B.treed tree n admits y first blank) tries (fun e => (B.carry e).2.2) more) (laterBy (Bands.standing (F := F.onTrees tree) B) tries (fun e => (B.carry e).2.2) more) :=
  let G := (Bands.standing (F := F.onTrees tree) B).over (Bands.others (F := F.onTrees tree) B admits)
  let P := relayedLater G.toKits (fun i => (F.C i).Mode) F.budget (fun e => (F.split e).1) F.find (fun e => (B.carry e).1) tries fun w => more w.1 fun e => (B.carry e).2.2 (w.2 e).1
  have u : @Eq (Star.Program ((F.face.also Y).retied (Fin F.m)) _ _) (laterBy (B.treed tree n admits y first blank) tries (fun e => (B.carry e).2.2) more) P := relayed_later ..
  have v : @Eq (Star.Program ((F.face.also Y).retied (Fin F.m)) _ _) (laterBy G tries (fun e => (B.carry e).2.2) more) P := relayed_later ..
  u.trans (v.symm.trans (over_later _ _ _ _ _ (Bands.others_fixed (F := F.onTrees tree) B admits)))
variable (ready : B.Ready) (trees : F.Trees tree) (k : B.Tied y) (k' : B.Tied B.blanks) (g : B.OnTrees tree y) (g' : B.OnTrees tree B.blanks) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
  (room : ∀ j, ∑ i, ∑ c with tree (F.base i c) = j, ((tries i + 1) * (F.C i).points false c + (F.budget i).links * ((tries i + 1) * (F.C i).points true c)) ≤ (F.stampOf j).skip ∧ 2 * #(univ.filter (tree · = j)) + (F.stampOf j).skip ≤ (F.stampOf j).tail)
  (met : ∀ i, (B i).Met (admits i)) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
  (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
  (pads : ∀ i, let room (C : Troupe p128 (F.I i)) m := m = 0 ∨ ∀ c, (C.S.toPair.side c).Tries (C.S.plansOf C.H c).viewOnce m; room (F.C i) (tries i) ∧ room ((F.C i).atLink (F.L i) (F.K i)) (tries i))
  {places shows : Fin F.m → ℕ} (wide : ∀ i, let H := (F.C i).H; H.opens ≤ places i ∧ places i * ((F.budget i).batches + shows i) ≤ H.opens * H.serves)
include ready trees k k' g g' size room met work serves only pads wide
set_option maxHeartbeats 800000 in
theorem ringedLater [Lifetime] (valid : ∀ i, (B i).Valid (y i)) {m n : ℕ} (most : (F.m ≤ 16 ∧ ∑ i, (tries i + 1 + (F.budget i).links * (tries i + 1)) ≤ 2 ^ 16) ∧ m ≤ 32 ∧ n ≤ 32) (memberOf : Fin n → Fin F.m) (rootOf : Fin n → Fin m) (maker : Fin m → Fin n) (cut : Fin n → List ℕ)
    (some : ∀ i, shows i ≤ 64 ∧ ∀ e, memberOf e = i → shows i ≠ 0) {E : Bool → ∀ e, Ridden p128 Unit ((F.C (memberOf e)).S.Both (F.C _).H × Salts)} (pair : ∀ e, ∃ D : Ridden p128 Bool _, ∀ b, D.only b = E b e)
    (straps : ∀ e, ∃ certs tails, ∀ b, let i := memberOf e; let z := bif b then y i else (B i).blank
      Final.Strap (E b e) (E b (maker (rootOf e))) (cut e) (fun s r => Spun.Shares (F.C i).S (F.C i).H ((B i).W z) (E false e).front ((B i).secret z) s r.1) certs tails)
    (facts : ∀ e, let D := E false e; (D.B.guess D.H ≤ 1 / 2 ^ 381 ∧ D.B.toils false 32) ∧ ∀ u, let A := D.bond u; (∀ c, (A.copy c).2 = A.order (E false (maker (rootOf e))).rider.part.copy.2 (F.C (memberOf e)).copyShape c) ∧
      ∀ y, A.Begins y → ¬ First B.standing.toKits y ∧ ∀ j, ¬ Star.Begins (E false (maker j)).rider.part y)
    (atRoots : ∀ j, let D := E false (maker j); ∑ e with rootOf e = j, (E false e).H.opens ≤ D.plans.opens * D.plans.serves)
    (atCopies : ∀ i g, ∑ e with memberOf e = i ∧ (E false e).front = g, (E false e).H.opens ≤ shows i * places i) (q) (le : q ≤ Lifetime.turns * 2 ^ 50) :
    let T := (Bands.fleet (F := F.onTrees tree) B y first).narrowed blank (B.secrets y) admits
    let roots E side := Final.strapFiles (R := fun i => (F.C i).S.Both (F.C i).H × Salts) memberOf rootOf maker cut E side; let I := (F.face.also ((Fin m → Star.Posted) × (Fin n → List Bytes))).retied (Fin F.m)
    Star.Below (I := I) (retying T (B.secrets y) (fun i => (F.C i).retried) (fun i => (F.C i).retried) tries (roots (E true) ((B.fleet y first).sides blank (B.secrets y)))).world
      (Star.Program.world (I := I) ((Bands.fleet (F := F.onTrees tree) B B.blanks F.first).laterProgram tries (B.secrets B.blanks) (roots (E false) ((B.fleet B.blanks F.first).sides (B.secrets B.blanks) (B.secrets B.blanks)))) (laterTold T (B.secrets y)))
      ((Limits.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)).retied _) ((∑ i, (tries i + 1 + (F.budget i).links * (tries i + 1)) : ℕ) * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) := by
  intro T roots I
  let each' i (_ : Bool) := tries i
  obtain ⟨_, ⟨good⟩⟩ := goodOn each' (y := y) first blank ready trees k' g' size met work serves only pads fun i => ⟨(wide i).1, (wide i).2, Nat.le_add_right ..⟩
  let S := B.sites admits y first blank; let L := livedOn tree each' admits y first blank ready; let D := B.plan tree each' admits y first blank
  let side (b : Bool) i (r : (F.C i).S.Both (F.C i).H × Salts) := bif b then (B.fleet y first).sides blank (B.secrets y) i r else (B.fleet B.blanks F.first).sides (B.secrets B.blanks) (B.secrets B.blanks) i r
  let U := B.treed tree each' admits y first blank
  let tried (b : Bool) (w : Begun D.kits) := bif b then D.further (fun e => y (F.split e).1) w else (Bands.fleet (F := F.onTrees tree) B B.blanks F.first).ahead tries (B.secrets B.blanks) (B.secrets B.blanks) w.1 fun e => (B.carry e).2.2 (w.2 e).1
  let more (b : Bool) (w : Begun D.kits) := (tried b w).bind fun a => (roots (E b) (side b) (draws U L.first w)).bind fun z => .done (z, a)
  have far z h (w : Begun D.kits) : (D.further z w).run h = ((each fun e => each fun _ : Fin (D.tries e) => (S.life e).honest.sample).run h).map fun d e t => (((S.life e).made (z e) (w.1 ∘ D.kits.of e) (D.join (w.2 e).1 (d e t))).evaluate h).files :=
    Star.each_map (fun e (d : Fin (D.tries e) → _) t => (((S.life e).made (z e) (w.1 ∘ D.kits.of e) (D.join (w.2 e).1 (d t))).evaluate h).files) fun e => Star.each_map _ fun _ => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => Star.step_map ..))
  have shape i : (S.node i).shape = (F.C i).copyShape := by funext c; cases c <;> rfl
  have rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10 := ((F.split.sum_comp fun u => if u.2.1 = 0 then shows u.1 else 0).trans (Fintype.sum_sigma _)).trans_le
    ((Finset.sum_le_card_nsmul _ _ 64 fun i _ => by rw [Fin.sum_univ_succ]; simpa using (some i).1).trans (by rw [Finset.card_fin]; exact Nat.mul_le_mul_right 64 most.1.1))
  have blanks : (fun e => B.blanks (F.split e).1) = S.blank := funext fun e => (form admits y first blank e false).2.1.2.symm
  have seen b h w : (tried b w).run h = (D.further (bif b then fun e => y (F.split e).1 else S.blank) w).run h := by
    cases b; swap; · rfl
    rw [cond_false, ← blanks, far]
    exact Star.each_map (fun e (d : Fin (D.tries e) → _) t => (((S.life e).made (B.blanks (F.split e).1) (w.1 ∘ D.kits.of e) (D.join (w.2 e).1 (d t))).evaluate h).files) fun e => Star.each_map _ fun _ =>
      (B _).lives_tie F.size (F.L _) (F.K _) (F.first _) (admits _) (2 ^ 26) (((ready y).steady (F.split e).1).1.imp (·.one.base.1.passes) (·.one.base.1.passes)) (F.budget _) _ _ rfl _ _ _ h _ (w.2 e).1
  have near := Final.straps_tried rootOf maker cut (P := D) (fun i => L.counts i 0 (Nat.zero_le _)) good memberOf ⟨(B.plan_ties tree each' admits y first blank).trans_le most.1.2, most.2⟩ (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩)
    (fun e => (congrFun (Troupe.Band.lives_marks ..).2.1 _).mpr (valid _)) (tiedOn each' admits y first blank ready trees k g) (matchedOn each' admits first blank ready trees k k' g g' size room) (shows := shows) (fun e => add_le_add (L.each e).1.le le_rfl) rare (fun e => (some _).2 e rfl)
    (fun e g zero => ((B _).lives_sides F.size (F.L _) (F.K _) (F.first _) (admits _) (2 ^ 26) ((ready y).steady _).1.1.one.base.1.passes (F.budget _) ((F.split e).2.1 != 0) (bne_eq_false_iff_eq.2 zero) (y _) (first _) (blank _)).1 g)
    (side := side) ⟨sidedOn each' first blank ready trees y first blank, Eq.mp (congrArg (SidedBy (S := B.treed tree each' admits y first blank) _ L.first) blanks) (sidedOn each' first blank ready trees B.blanks F.first _)⟩ (E := E) pair straps
    (fun | true, e, h, r, u => shown first blank ready y first blank _ h r u _ | false, e, h, r, u => shown first blank ready B.blanks F.first _ _ h r u _)
    (fun e => by rw [shape]; exact facts e) atRoots (fun u g _ => atCopies _ g) q le (fun a => (a.2, a.1))
    (more := more) fun b h w => (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (seen b h w)).trans (congrArg _ (funext fun _ => Ride.run_map ..)))
  rw [show D.ties = _ from B.plan_ties ..] at near
  have same (own) : @Eq (Service I) (retying U (B.secrets y) (fun i => (F.C i).retried) (fun i => (F.C i).retried) tries own) (retying T (B.secrets y) (fun i => (F.C i).retried) (fun i => (F.C i).retried) tries own) :=
    let N i := (((B i).member (y i)).node (F.L i) (first i) (blank i) (2 ^ 26) (F.budget i)).narrow (· = B.secrets y i) (admits i)
    let P ms : Service I := retyingBy N ms (fun i μ => ((B i).member (y i)).written F.size (μ ∘ fun c => tree (F.base i c))) (B.secrets y) (fun i => (F.C i).retried) (fun i => (F.C i).retried) tries own
    have a : @Eq (Service I) _ (P U.masters) := retying_by U ..
    have b : @Eq (Service I) _ (P T.masters) := retying_by T ..
    a.trans ((congrArg P (show U.masters = T.masters from masters_eq admits y first blank ready)).trans b.symm)
  have c e (r r' : (S.life e).types.Randomness) : (B.carry e).2.2 (D.join r r') = (F.C _).retried ((B.carry e).2.2 r) ((B.carry e).2.2 r') := by
    revert r r'; dsimp only [D, plan, Again.Plan.join, S, sites, standing, Sites.over, Fleet.sites, carry, Fleet.carry]; generalize ((F.split e).2.1 != 0) = link; cases link <;> exact fun _ _ => rfl
  rw [← same, laterProgram, ← later_eq tries first blank each']
  have shows h (w : Begun D.kits) : (more true w).run h = (Joint.tries (S := U) (n := tries) h).bind fun g => ((roots (E true) (side true) (draws U L.first w)).run h).map (·, filesAt (S := U) (y := fun e => y (F.split e).1) (fun e => D.join (e := e)) h w.1 (fun e => (w.2 e).1) g) :=
    (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (far _ h w)).trans ((PMF.bind_map ..).trans ((congrArg _ (funext fun _ => Ride.run_map ..)).trans (Eq.symm ((PMF.bind_map ..).trans rfl)))))
  exact later_on D _ (re := fun i => (F.C i).retried) (re' := fun i => (F.C i).retried) (own := roots (E true) (side true)) (join := fun e => D.join (e := e)) L (fun e μ r r' => ⟨((F.C _).written_again ..).symm.trans (congrArg _ (c e r r').symm), (c e r r').symm⟩) shows near
end Bands
end Fleet
end KL
