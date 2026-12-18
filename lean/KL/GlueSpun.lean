-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueSpun.lean: honest sides whose tables are part of the secrets. The simulators of the oracle proof read the plans alone, so all tables hide behind one simulator. -/
import KL.IndexValid
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]
/-- The debt of a one-time proof, at one vector. -/
def System.Owes (R : System p) (P : Plans) (W : Witness R) (w : R.Weights) : Prop :=
  W.branch w < R.batch.rules.length ∧ (P.owed R.toPrograms false (W.branch w)).Holds R.toGround (R.beside false R.onceData w (W.once w)) 0 0
/-- One rule at one vector, another elsewhere. -/
def Witness.orElse {R : System p} (W W₀ : Witness R) (w : R.Weights) : Witness R :=
  { branch v := if v = w then W.branch v else W₀.branch v, once v := if v = w then W.once v else W₀.once v, batch := W₀.batch, admits := W₀.admits, blank := w }
theorem Witness.orElse_total {R : System p} {P} {W W₀ : Witness R} {w} (none : R.Mode → False) (own : R.Owes P W w) (total : R.Total P W₀) : R.Total P (W.orElse W₀ w) := fun v => by
  refine and_assoc.1 ⟨?_, fun m => (none m).elim⟩
  by_cases e : v = w <;> simp only [Witness.orElse, e, if_true, if_false]
  exacts [own, ⟨(total v).1, (total v).2.1⟩]
theorem Witness.orElse_once {R : System p} (P) (W W₀ : Witness R) (w h) : R.attemptOnce P (W.orElse W₀ w) h w = R.attemptOnce P W h w := by
  unfold System.attemptOnce; rw [show (W.orElse W₀ w).branch w = _ from if_pos rfl, show (W.orElse W₀ w).once w = _ from if_pos rfl]
/-- On a batch, the provers read the branch, the batch's tables and the verdicts. -/
theorem Guarded.same {S : Guarded p} (H) {W W' : S.Witnesses} {x : S.Secrets} (e : W'.model.branch x.1 = W.model.branch x.1) (b : W'.batch = W.batch) (v : W'.verdict = W.verdict) :
    S.Met H W' x = S.Met H W x ∧ ∀ mode, S.entry H W' mode x = S.entry H W mode x ∧ ∀ h, S.attemptBoth H W' h mode x = S.attemptBoth H W h mode x := by
  refine ⟨?_, fun mode => ⟨?_, fun h => ?_⟩⟩
  · unfold Guarded.Met Guarded.tables Guarded.verdictAt; rw [e, b, v]
  · unfold Guarded.entry Guarded.sealed; rw [e]
  · unfold Guarded.attemptBoth Guarded.Served Guarded.entry Guarded.sealed Guarded.tables Guarded.verdictAt; rw [e, b, v]
namespace Spun
open _root_.KL.Guarded
variable (S : Spun p) (H : PairPlans)
/-- The debts of both one-time proofs, at one pair of secrets. -/
def Owes (W : S.Witnesses) (x : S.Secrets) : Prop := S.model.Owes (S.plansOf H false) W.model x.1 ∧ ∀ string, (S.at string).safe.Owes (S.plansOf H true) (W.safe string) (W.load string x).2
/-- **The third debt at one pair of secrets.** -/
def MeetsAt (admits : S.Mode → List ClientRequest → Prop) (W : S.Witnesses) (x : S.Secrets) : Prop := S.Owes H W x ∧
  ∀ string mode requests, admits mode requests ∨ requests = [] → (S.at string).Met H (W.at string x) (W.load string x) mode requests
/-- Both one-time debts at all vectors. -/
def Totals (W : S.Witnesses) : Prop := S.model.Total (S.plansOf H false) W.model ∧ ∀ string, (S.at string).safe.Total (S.plansOf H true) (W.safe string)
variable {S H}
theorem Totals.owes {W} (k : S.Totals H W) (x) : S.Owes H W x := ⟨⟨(k.1 _).1, (k.1 _).2.1⟩, fun s => ⟨(k.2 s _).1, (k.2 s _).2.1⟩⟩
theorem Meets.totals {W} (k : S.Meets H W) : S.Totals H W := ⟨k.1, k.2.1⟩
theorem Meets.at {W} (k : S.Meets H W) (x) : S.MeetsAt H W.admits W x := ⟨k.totals.owes x, (k.2.2 · x)⟩
theorem MeetsAt.less {W x a b} (k : S.MeetsAt H a W x) (le : ∀ m l, b m l → a m l) : S.MeetsAt H b W x := ⟨k.1, fun s m l y => k.2 s m l (y.imp_left (le m l))⟩
theorem Owes.branch {W x} (k : S.Owes H W x) (plans : H.passes S.toPair) : W.model.branch x.1 < S.batch.rules.length := k.1.1.trans_eq ((List.length_map _).trans (of_decide_eq_true plans).2.1)
/-- Tables for one pair of secrets, with another rule's one-time tables at all other vectors. -/
def Witnesses.mend (W W₀ : S.Witnesses) (admits : S.Mode → List ClientRequest → Prop) (x : S.Secrets) : S.Witnesses :=
  { W with model := W.model.orElse W₀.model x.1, safe := fun s => (W.safe s).orElse (W₀.safe s) (W.load s x).2, blank := x.2, admits }
theorem Owes.mend {W W₀ x} (k : S.Owes H W x) (t : S.Totals H W₀) (a) : S.Totals H (W.mend W₀ a x) := ⟨Witness.orElse_total nofun k.1 t.1, fun s => Witness.orElse_total nofun (k.2 s) (t.2 s)⟩
theorem mend_same (H) (W W₀ : S.Witnesses) (a x s) : type_of% (Guarded.same H (S := S.at s) (W := W.at s x) (W' := (W.mend W₀ a x).at s x) (x := W.load s x) (if_pos rfl) rfl rfl) :=
  Guarded.same H (if_pos rfl) rfl rfl
theorem MeetsAt.mend {W W₀ x a} (k : S.MeetsAt H a W x) (t : S.Totals H W₀) : Valid.Meets S H (W.mend W₀ a x) (· = x) :=
  ⟨(k.1.mend t a).1, (k.1.mend t a).2, rfl, by rintro s _ m l rfl y; exact (congrFun₂ (mend_same H W W₀ a _ s).1 m l).mpr (k.2 s m l y)⟩
theorem mend_workers (H) (W W₀ : S.Witnesses) (a x) : let P W := S.workers H W S.bareKinds id id
    (P (W.mend W₀ a x)).committers x = (P W).committers x ∧ ∀ mode, (P (W.mend W₀ a x)).prover mode x = (P W).prover mode x := by
  refine ⟨funext fun d => ?_, fun mode => ?_⟩
  · have a' : S.guardProver H (W.mend W₀ a x) x = S.guardProver H W x := funext fun d => congrArg (Iop.Scheme.Prover.mk _ _ _) (funext fun s => congrFun (Witness.orElse_once _ (W.safe s) (W₀.safe s) _ false) d)
    have b' : S.model.attemptOnce (S.plansOf H false) (W.mend W₀ a x).model false x.1 = _ := Witness.orElse_once _ W.model W₀.model _ false
    simp only [workers, a', b']
  · funext d t q
    have a' : S.entry H (W.mend W₀ a x) mode x = S.entry H W mode x := ((mend_same H W W₀ a x []).2 mode).1
    have b' s : (S.at s).attemptBoth H ((W.mend W₀ a x).at s x) false mode ((W.mend W₀ a x).load s x) = _ := ((mend_same H W W₀ a x s).2 mode).2 false
    simp only [workers, a', b']

variable (S) in
/-- Secrets that come with their tables. -/
structure Band (X : Type) where
  tables : X → S.Witnesses
  secret : X → S.Secrets
  hold : S.Secrets → X
  holds : ∀ x, (secret (hold x)).1 = x.1
  blank : X
  Valid : X → Prop
variable (S) in
/-- All pairs of tables and secrets; a provider picks its tables by its secrets. -/
abbrev band (pick : S.Secrets → S.Witnesses) (blank : S.Witnesses × S.Secrets) (V : S.Witnesses × S.Secrets → Prop) : S.Band (S.Witnesses × S.Secrets) := ⟨Prod.fst, Prod.snd, fun x => (pick x, x), fun _ => rfl, blank, V⟩
namespace Band
variable {X : Type} (B : S.Band X) (H) (first : S.Mode)
abbrev Workers (_ : S.Band X) := Iop.Provers (T := S.honestKinds H S.bareKinds id) S.strings X fun _ => S.Reel H
def workers : B.Workers H where
  secrets s w := B.hold (w, s)
  randomness drawn := S.model.tailOf _ drawn.1 0
  committers y := (S.workers H (B.tables y) S.bareKinds id id).committers (B.secret y)
  holds _ _ _ := ⟨B.holds _, rfl⟩
  prover mode y := (S.workers H (B.tables y) S.bareKinds id id).prover mode (B.secret y)
  slot _ i := i
def laws (P : B.Workers H) : Iop.Hiding P ℕ :=
  { S.customs H (B.tables B.blank) S.bareKinds id id first with
    relation y := S.relation (B.secret y).1, reports y mode requests _ := S.reports (B.tables y) (B.secret y) mode requests, Valid := B.Valid, blank := B.blank }
abbrev customs := B.laws H first (B.workers H)
def tells (y : X) := S.tells (B.tables y) (B.secret y)
def even : (B.customs H first).honest.Draws := ⟨CodeToy.uniform (S.Both H), fun _ => CodeToy.uniform (S.Reel H), CodeToy.map_uniform _, fun _ => CodeToy.map_uniform _⟩
abbrev clad := (B.customs H first).honest.dress (S.laidAll H S.bareKinds id) (B.even H first)
abbrev dressed (trees : ℕ) := (B.customs H first).honest.laidOut (S.laidAll H S.bareKinds id) (B.even H first) trees (2 ^ 35)
/-- Valid secrets meet their debts, the simulator's on empty batches; some rule meets the one-time debts everywhere. -/
structure Meets (admits : S.Mode → List ClientRequest → Prop) : Prop where
  valid : ∀ y, B.Valid y → S.MeetsAt H admits (B.tables y) (B.secret y)
  blank : S.MeetsAt H (fun _ _ => False) (B.tables B.blank) (B.secret B.blank)
  some : ∃ W₀, S.Totals H W₀
variable {B H} {admits} (yes : S.passes) (plans : H.passes S.toPair) (one : S.Settled) (total : B.Meets H admits)
theorem Meets.owes (total : B.Meets H admits) {y} (k : B.Valid y ∨ y = B.blank) : S.Owes H (B.tables y) (B.secret y) := k.elim (fun v => (total.valid y v).1) fun e => e ▸ total.blank.1
abbrev down {T} (B : S.Band X) (b : Iop.Before T X) : Iop.Before T S.Secrets := ⟨B.secret b.secrets, b.string, b.batch, b.coins, b.randomness⟩
include yes plans total
theorem noGuess : (B.customs H first).honest.LeavesUnguessable (S.laidAll H S.bareKinds id) admits (S.guess H) :=
  ⟨fun _ _ _ _ => unguessable_none fun _ (i, _) => Option.bind_eq_none_iff.2 fun _ _ => by split <;> exact Option.bind_eq_none_iff.2 fun _ _ => rfl,
    fun b tosses r => let W := B.tables b.secrets; guess_online _ H (W.at _ (B.secret b.secrets)) S.bareKinds id (fun _ => (W.ahead (B.down b)).secrets.2) first yes plans (W.ahead (B.down b))
      ((total.owes (r.1.imp And.left And.left)).branch plans) tosses⟩
omit total in
include one in
set_option maxHeartbeats 800000 in
theorem hidesOf {certs tails ε} (hopes : H.hopeful S.toPair certs tails) (far : Tailed S.toGround certs) (rare : up tails.count ≤ ε)
    (met : ∀ y, B.Valid y ∨ y = B.blank → Valid.Meets S H (B.tables y) (· = B.secret y)) (takes : ∀ y m l, B.Valid y ∧ admits m l → (B.tables y).admits m l) :
    ∃ h : (B.customs H first).honest.Hides B.tells admits H.opens H.serves H.spare ε, h.abort = fun _ => ε := by
  have r y k := Valid.seldom S H (B.tables y) S.bareKinds id id first yes plans one (met y k) hopes far
  have runs {b} (r : (B.customs H first).honest.Runs b admits) : (Valid.customs S H (B.tables b.secrets) S.bareKinds id id first (· = B.secret b.secrets)).honest.Runs (B.down b) (B.tables b.secrets).admits :=
    ⟨r.1.imp (⟨rfl, takes _ _ _ ·⟩) fun u => ⟨(met _ (.inr u.1)).2.2.1.symm, u.2⟩, r.2⟩
  exact ⟨{
    offline string := (S.at string).simulateStart H
    places _ _ tosses i := S.openedOf tosses (if i = 0 then given else guardWord)
    online mode string tosses _ := (S.at string).simulateBoth H.view H.size mode tosses
    abort _ := ε
    commitments y s c q k := (Valid.hides S H _ _ _ _ _ yes plans (met y k.1) (r y k.1)).commitments _ s c q ⟨.inl rfl, k.2⟩
    batch b t u := have k := u.1.imp And.left And.left; (Valid.hides S H _ _ _ _ _ yes plans (met _ k) (r _ k)).batch (B.down b) t (runs u)
    few := (Valid.hides S H _ _ _ _ _ yes plans (met _ (.inr rfl)) (r _ (.inr rfl))).few
    masks b t u v := (Valid.hides S H _ _ _ _ _ yes plans (met _ (.inl v)) (r _ (.inl v))).masks (B.down b) t (runs u) rfl
    rare := by rw [Compiler.mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    abortOffline y s c k := ((r y k.1).1 _ s c).trans rare
    abortOnline b u := ((r _ (u.1.imp And.left And.left)).2 (B.down b) rfl ((runs u).1.imp And.right And.right)).trans rare }, rfl⟩
omit yes plans total in
theorem mended (W₀) (a : X → _) : B.workers H = Band.workers H { B with tables y := (B.tables y).mend W₀ (a y) (B.secret y) } := by
  have u y := mend_workers H (B.tables y) W₀ (a y) (B.secret y)
  simp only [workers, (u _).1, (u _).2]
include one in
/-- **One pair of simulators for all tables.** -/
theorem hides {certs tails ε} (hopes : H.hopeful S.toPair certs tails) (far : Tailed S.toGround certs) (rare : up tails.count ≤ ε) :
    ∃ h : (B.customs H first).honest.Hides B.tells admits H.opens H.serves H.spare ε, h.abort = fun _ => ε := by
  obtain ⟨W₀, t⟩ := total.some
  have := hidesOf (B := { B with tables y := (B.tables y).mend W₀ (fun m l => B.Valid y ∧ admits m l) (B.secret y) }) first yes plans one hopes far rare (fun y k => MeetsAt.mend (by
    by_cases v : B.Valid y
    exacts [(total.valid y v).less fun _ _ => And.right, (k.resolve_left v ▸ total.blank :).less fun _ _ u => v u.1]) t) fun _ _ _ => id
  unfold customs at this ⊢; rw [← mended] at this
  exact this
omit plans total
variable (B H)
theorem small (some : 0 < S.slots) (admits) : (B.clad H first).Small admits S.toPair.sizes := have a y := S.cladSmall H (B.tables y) S.bareKinds id id first yes some fun _ _ => True
  ⟨(a B.blank).draws, fun _ _ _ => rfl, (a B.blank).slots, fun y s c k => (a y).offline _ s c ⟨.inl trivial, k.2⟩,
    fun b k => (a b.secrets).online ⟨B.secret b.secrets, b.string, b.batch, b.coins, b.randomness⟩ ⟨.inl ⟨trivial, trivial⟩, k.2⟩⟩
theorem within : (B.clad H first).Within S.forest (2 ^ 35) := have b y := S.cladWithin H (B.tables y) S.bareKinds id id first yes; ⟨(b B.blank).two, fun y => (b y).offline _, fun m y => (b y).online m _⟩
theorem apart : (B.customs H first).honest.Apart (S.laidAll H S.bareKinds id) := have a y := S.setApart H (B.tables y) S.bareKinds id id first yes
  ⟨(a B.blank).1, (a B.blank).2, (a B.blank).3, fun m y => (a y).4 m _⟩
variable {B H}
include plans one total
variable {certs tails ε} (hopes : H.hopeful S.toPair certs tails) (far : Tailed S.toGround certs) (rare : up tails.count ≤ ε)
include hopes far rare
theorem laidHides {sizes trees} (some : 0 < S.slots) (le : SizesBelow S.toPair.sizes sizes) (big : S.forest ≤ trees) :
    (∃ h : (B.dressed H first trees).Hides B.tells admits ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩, h.abort = fun _ => ε) ∧ (B.dressed H first trees).Form admits sizes :=
  let ⟨h, e⟩ := hides first yes plans one total hopes far rare
  (Iop.Proof.laidOutHidesAndForm (bounds := ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩) h (noGuess first yes plans total) (B.apart H first yes)
    (small_mono (B.small H first yes some _) le) (within_mono (B.within H first yes) big)).imp_left fun ⟨k, u⟩ => ⟨k, u.trans e⟩
end Band
end Spun
end KL
