-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueFleet.lean: services on common masters hide behind the simulator of any other tables. After KL/KitsFleet, AfterFleet. -/
import KL.GlueLife
import KL.WholeSealedFleet
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.auxLemma false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Star
variable {R Tail : Type} [Fintype Tail] [Nonempty Tail] (K : Kits R Tail) {m : ℕ} (M : Fin m → Type) (budget : Fin m → LinkBudget) (site : Fin K.n → Fin m) (find : ∀ i, ℕ → {e // site e = i}) (mode : ∀ e, M (site e) → (K.life e).T.Mode)
/-- Sites.turns, by what it reads. -/
def relay : Wrap K.face (Σ i, Option (M i)) (Fin m → Commitment × List ProofFiles) :=
  let pass (σ : K.face.Published × (Fin m → List Served) × List Bool) (u : Σ i, Option (M i)) : K.face.Mode ⊕ _ := let k := (σ.2.1 u.1).count .link
    if (budget u.1).Allows (σ.2.1 u.1) u.2 then u.2.elim (.inr (some (.inr (σ.1 (find u.1 (k + 1))).2), none)) fun v => .inl ⟨find u.1 k, some (mode _ ((find u.1 k).2.symm ▸ v))⟩ else .inr (none, none)
  { State := _, first := none, pass, top _ _ := none
    start _ p _ := .done (fun i => p (find i 0), p, fun _ => [], [])
    fresh σ := (σ.1, fun _ => [], [])
    next σ u := (σ.1, Function.update σ.2.1 u.1 (σ.2.1 u.1 ++ [if (budget u.1).Allows (σ.2.1 u.1) u.2 then if u.2.isSome then .batch else .link else .refused]), σ.2.2 ++ [(pass σ u).isLeft])
    place σ := placed σ.2.2 }
def relayed : Program ((Ride.Linked Unit R).all fun i => Option (M i)) (Option (List Bool × List ℕ)) (Option (List R)) := before (relay K M budget site find mode) K.program
theorem Sites.program_relayed (S : Sites R Tail) : S.program = relayed S.toKits (fun i => (S.node i).T.Mode) (fun i => (S.node i).budget) S.site S.find S.mode := rfl
end FlashProve.Compiler.Kits
namespace KL.Fleet
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits
variable {p : ℕ} [Big p] (F : Fleet p)
abbrev Bands (X : Type) : Type := ∀ i, (F.C i).Band X
namespace Bands
variable {F} {X : Type} (B : F.Bands X)
/-- The fleet with the tables of these members, and any first places. -/
abbrev fleet (y : Fin F.m → X) (first : ∀ i, (F.C i).Mode) : Fleet p := { F with C i := (B i).member (y i), first }
abbrev secrets (y : Fin F.m → X) : F.Secrets := fun i => (B i).secret (y i)
abbrev blanks (i : Fin F.m) : X := (B i).blank
/-- The simulator's own fleet. -/
abbrev standing := (B.fleet B.blanks F.first).sites (B.secrets B.blanks)
abbrev carry (e) := (B.fleet B.blanks F.first).carry (B.secrets B.blanks) e
variable (admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop)
def others (e) : (B.standing.life e).Other X := let i := (F.split e).1; (B i).others F.size (F.L i) (F.K i) (F.first i) (admits i) (2 ^ 26) (F.budget i).batches ((F.split e).2.1 != 0)
variable (y : Fin F.m → X) (first : ∀ i, (F.C i).Mode) (blank : F.Secrets)
/-- Copies at all members; services of the members y. -/
def sites : Sites ℕ (Slot p F.size) :=
  { toKits := (B.standing.over (B.others admits)).toKits, m := F.m, site e := (F.split e).1, number e := (F.split e).2, find := F.find
    node i := (((B i).member (y i)).node (F.L i) (first i) (blank i) (2 ^ 26) (F.budget i)).narrow (· = B.secrets y i) (admits i), write i μ := ((B i).member (y i)).written F.size (μ ∘ F.base i), mode e := (B.carry e).1 }
theorem others_fixed (e) : (B.others admits e).fixed = (B.standing.life e).own.fixed := Troupe.Band.others_fixed ..
theorem program_eq : @Eq (Star.Program F.face _ _) (B.sites admits y first blank).program B.standing.program :=
  let G := B.standing.over (B.others admits); let P := relayed G.toKits (fun i => (F.C i).Mode) F.budget (fun e => (F.split e).1) F.find fun e => (B.carry e).1
  have a : @Eq (Star.Program F.face _ _) (B.sites admits y first blank).program P := Sites.program_relayed _
  have b : @Eq (Star.Program F.face _ _) G.program P := Sites.program_relayed _
  have c : G.program = B.standing.program := Sites.over_program _ _ (B.others_fixed admits)
  a.trans (b.symm.trans c)
theorem simulator_eq : @Eq (ServiceSimulator F.face _ _) (B.sites admits y first blank).simulator B.standing.simulator ∧
    ∀ T, @Eq (ServiceSimulator F.face _ _) ((B.sites admits y first blank).simulatorFrom T) (B.standing.simulatorFrom T) :=
  ⟨congrArg (fun P : Star.Program F.face _ _ => P.simulator.extend (Star.same _).remembering) (B.program_eq admits y first blank),
    fun T => congrArg (fun P : Star.Program F.face _ _ => (P.simulatorFrom T).extend (Star.same _).remembering) (B.program_eq admits y first blank)⟩
def Ready : Prop := ∀ y, (B.fleet y F.first).Ready
def Tied (y : Fin F.m → X) : Prop := (B.fleet y F.first).Tied (B.secrets y)
variable {B} (ready : B.Ready)
include ready
theorem Ready.at (y first) : (B.fleet y first).Ready := ⟨(ready y).1, (ready y).2, (ready y).3⟩
theorem Ready.steady (i) : (B i).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ ((B i).atLink (F.L i) (F.K i)).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) :=
  ⟨fun z => ((ready fun _ => z).steady i).1.1, fun z => ((ready fun _ => z).steady i).1.2⟩
theorem masters_eq : (B.sites admits y first blank).masters = ((B.fleet y first).sites blank).masters := (Fleet.masters_eq _ (ready _)).trans (Fleet.masters_eq _ (ready.at y first)).symm
theorem service_eq : @Eq (Service F.face) ((B.sites admits y first blank).service (B.secrets y)) (((B.fleet y first).sites blank).service (B.secrets y)) := by
  unfold Sites.service; rw [masters_eq admits y first blank ready]; rfl
theorem word (e c z t s) : let A := (B.sites admits y first blank).life e; let i := (F.split e).1; let S := (F.C i).stamp c; let v := ((B i).member z).rows c ((B i).secret z) s
    A.word c z t s = S.word t v ∧ A.answer c z t s = S.answer t v := Troupe.Band.lives_word _ _ _ _ _ _ (ready.steady _).1 c z t s
omit ready in
theorem form (e c) : let A := (B.sites admits y first blank).life e; let P := A.part c; let C := F.C (F.split e).1
    ((P.anchor.2, P.sampleLabel, P.sampleFrame, P.answerLength, P.frame) = (C.stamp c).form c ∧ P.publicFiles = [] ∧ P.sealTree = 0) ∧ (A.pieces = C.S.index.pieces ∧ A.bare.blank = B.blanks (F.split e).1) ∧
    (P.label ∈ ["weights", "link", "safeguard", "link2"] ∧ ∀ m, (A.Q m).label = "batch") :=
  have u := Troupe.lives_form ((B _).member (B.blanks (F.split e).1)) F.size (F.L (F.split e).1) (F.K _) (F.first _) (B.secrets B.blanks _) (2 ^ 26) (F.budget (F.split e).1).batches ((F.split e).2.1 != 0) c
  ⟨u.1, ⟨u.2.1.1, (Troupe.Band.lives_marks ..).1⟩, u.2.2.1⟩
theorem tied {z} (k : B.Tied z) : (B.sites admits y first blank).Tied fun e => z (F.split e).1 := fun e c t g => by
  obtain ⟨a, b, d⟩ := (ready z).alike (F.split e).1 c; have r := k (F.split e).1 c
  have m : (B.sites admits y first blank).maker ((B.sites admits y first blank).of e c) = ((F.find (F.owner (F.base (F.split e).1 c)).1 0).1, c) := Prod.ext rfl a
  dsimp only at b d r ⊢; rw [m]
  generalize F.find _ 0 = o; obtain ⟨o, u⟩ := o; rw [← u] at b d r
  replace b : (F.C _).stamp c = (F.C _).stamp c := b
  simp only [word admits y first blank ready, (form admits y first blank _ c).2.1.1, b, r]
  cases c; exacts [⟨rfl, rfl⟩, by rw [d rfl]; exact ⟨rfl, rfl⟩]
def lived : (B.sites admits y first blank).Lives (B.secrets y) fun e => y (F.split e).1 where
  first e := (B.carry e).2.2
  fresh e := (B.carry e).2.2
  counts i k le := (congrArg (·.2.1) (F.split.apply_symm_apply _)).trans (min_eq_left le)
  only e := F.split.symm_apply_eq.2 (congrArg (Sigma.mk _) (Fin.ext (min_eq_left (Nat.le_of_lt_succ (F.split e).2.2))))
  each e := have u := Troupe.Band.lives_run (B := B _) (L := F.L _) (K := F.K _) F.size (F.first _) (admits _) (2 ^ 26) _ (((ready y).steady (F.split e).1).1.imp (·.one.base.1.passes) (·.one.base.1.passes)) (F.budget _) (y _) (first _) (blank _) (· = B.secrets y _) (admits _)
    ⟨u.1, fun m => ⟨fun l => (congrFun ((Troupe.Band.lives_marks ..).2.2 m) l).mpr, u.2.1 m⟩, fun h => (u.2.2 h).imp_right fun k μ r => (k _ r).imp (fun v z => v fun y => bne_iff_ne.1 y z) fun v z => v (bne_iff_ne.2 z) _⟩
variable {y} (k : B.Tied y) (k' : B.Tied B.blanks) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
  (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
include k k' size room in
theorem matched : (B.sites admits y first blank).Matched fun e => y (F.split e).1 := fun τ z => by
  let rows z i c s := ((B i).member z).rows c ((B i).secret z) s
  refine ⟨fun j s => let o := F.owner j; ((F.C o.1).stamp o.2).shift (B.standing.lists τ j).flatten (digestBytes (z j)) (rows (y o.1) o.1 o.2 s) (rows (B.blanks o.1) o.1 o.2 s), fun e c => ?_⟩
  obtain ⟨a, b, d⟩ := (ready y).alike (F.split e).1 c
  obtain ⟨⟨u, v, w⟩, -⟩ := Troupe.lives_word (C := (B _).member _) (L := F.L (F.split e).1) (K := F.K _) F.size (F.first _) (blank _) (2 ^ 26) 0 ((ready y).steady (F.split e).1).1.1 false c
  have few : #(B.standing.lists τ _).flatten.toFinset + 2 ≤ _ := (Nat.add_le_add_right (few_places (F := B.fleet B.blanks F.first) τ _) 2).trans (room (F.base (F.split e).1 c))
  have r : ∀ s, rows _ _ c s = rows _ _ c s := k (F.split e).1 c; have r' : ∀ s, rows _ _ c s = rows _ _ c s := k' (F.split e).1 c
  replace b : (F.C _).stamp c = (F.C _).stamp c := b
  rw [show (B.sites admits y first blank).lists τ = B.standing.lists τ from rfl, show (B.sites admits y first blank).of e c = F.base (F.split e).1 c from rfl]
  generalize B.standing.lists τ = lists at few ⊢
  dsimp only at a b d r r'
  simp only [a, ← b, ← r, ← r', (form admits y first blank _ c).2.1, word admits y first blank ready] at few ⊢
  refine ⟨fun g => ?_, fun s t => Stamp.kept _ t _ few u v (w.trans (size ..))⟩
  cases c; · simp only [rows, Troupe.rows, cond_false]
  erw [(F.find _ 0).2, d rfl]
variable {admits} (met : ∀ i, (B i).Met (admits i)) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
    (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
include k' size met work serves only
theorem good : ∃ o s r : _ → ℕ, Nonempty ((B.sites admits y first blank).Good (fun e => ⟨o e, s e, r e, 1 / 2 ^ 180, 1 / 2 ^ 381⟩) ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) := by
  let T := B.sites admits y first blank
  have life e : ∃ o s r, Nonempty ((T.life e).Good ⟨o, s, r, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) := by
    obtain ⟨-, q, w⟩ := (ready y).steady (F.split e).1; obtain ⟨u, v⟩ := ready.steady (F.split e).1
    show ∃ o s r, Nonempty (Life.Good ((B _).lives _ _ _ _ _ _ _ ((F.split e).2.1 != 0)) _ _ _ _ _)
    generalize ((F.split e).2.1 != 0) = link; cases link
    · exact ⟨_, _, _, u.lifeGood (link := false) (trees := 2 ^ 26) (met _) (by norm_num) (by norm_num) (work _) w.1 (serves _).1 (size _) (only _)⟩
    · exact ⟨_, _, _, v.lifeGood (link := true) (trees := 2 ^ 26) (met _) (by norm_num) (by norm_num) (work _) w.2 (serves _).1 (fun | false => size _ false | true => size _ true) fun | false => ((of_decide_eq_true q).2 false).2 | true => ((of_decide_eq_true q).2 true).2⟩
  choose o s r life using life
  have form := form (B := B) admits y first blank; have ok := ready B.blanks
  exact ⟨o, s, r, ⟨⟨fun e => (life e).some, fun j => (congrArg (F.base · _) (F.find _ 0).2).trans (ok.owns j), fun e u => Bool.noConfusion ((ok.alike _ false).1.symm.trans ((congrArg (F.owner · |>.2) u).trans (ok.alike _ true).1)),
    fun e c => by have := same (F := B.fleet _ _) (B.secrets B.blanks) ok e c; simp only [Prod.mk.injEq] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩, fun e c e' c' m => by
      have u e c : (((T.life e).part c).sampleLabel) = bif c then "sample2" else "sample" := congrArg (·.2.1) (form e c).1.1
      have v : ((T.life e).part c).label ∈ _ := (form e c).2.2.1
      dsimp only; erw [(form e' c).2.2.2 m, u, u]; generalize ((T.life e).part c).label = l at v ⊢; revert l
      cases c <;> cases c' <;> simp [Ride.Fit, innerLabels] <;> decide,
    Eq.mp (congrArg T.Tied (funext fun e => (form e false).2.1.2.symm)) (tied admits y first blank ready k')⟩⟩⟩
include k room
variable (valid : ∀ i, (B i).Valid (y i)) (few : ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16)
include valid few
/-- **One simulator for all tables**, from the start and after any short first step. -/
theorem hides [Lifetime] : let S := (B.fleet y first).sites blank; let x := B.secrets y; let leak := leakOfAll fun i => leakWithLinks (((B i).member (y i)).tells (x i))
    let limits := Limits.all (fun i move requests => Option.elim move (requests = []) (admits i · requests)) Lifetime.turns (2 ^ 64) (2 ^ 64)
    ZeroKnowledgeBy (I := F.face) B.standing.simulator (S.service x) leak limits ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 249) ∧
    After.Tabled (I := F.face) B.standing.simulatorFrom (S.service x) leak limits ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ 157) := by
  obtain ⟨o, s, r, ⟨good⟩⟩ := good (y := y) first blank ready k' size met work serves only
  have L := lived admits y first blank ready
  have v e : ((B.sites admits y first blank).life e).bare.Valid (y (F.split e).1) := (congrFun (Troupe.Band.lives_marks ..).2.1 _).mpr (valid _)
  have t := tied admits y first blank ready k; have m := matched admits first blank ready k k' size room
  dsimp only; rw [← service_eq admits y first blank ready]
  refine ⟨?_, fun _ => remembering_consistent _ _ _ _, fun short => ?_⟩
  · rw [← (B.simulator_eq admits y first blank).1]
    exact Sites.hides L (Kits.hides good few (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩) v t m _)
  · rw [← (B.simulator_eq admits y first blank).2]
    exact At.Sites.hides L (At.hides good few short (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩) v t m _)
end Bands
variable (W : ∀ i, Spun.Witnesses (F.C i).S) (t : ∀ i, List Bytes → (F.C i).Mode → (F.C i).Secrets → Texts → Leaves (ZMod p)) (v : ∀ i, (F.C i).Mode → (F.C i).Secrets → Texts → ℕ → ℕ) (first : ∀ i, (F.C i).Mode)
/-- The same programs, plans and masters with other tables. -/
abbrev taking : Fleet p := { F with C i := (F.C i).taking (W i) (t i) (v i), first }
/-- The other tables at x (true), and F's own at its stand-in (false). -/
abbrev duo (x blank : F.Secrets) : F.Bands Bool := fun i => ⟨(bif · then W i else (F.C i).W), (bif · then t i else (F.C i).tables), (bif · then v i else (F.C i).verdict), (bif · then x i else blank i), false, (· = true)⟩
variable {F W t v first} {x blank : F.Secrets} (ready : F.Ready) (ready' : (F.taking W t v first).Ready)
include ready ready'
theorem duo_ready : (F.duo W t v x blank).Ready := fun y => ⟨fun i => by
  show let C := (F.duo W t v x blank i).member (y i); (C.Steady _ _ _ _ _ ∧ (C.atLink (F.L i) (F.K i)).Steady _ _ _ _ _) ∧ _
  refine ⟨?_, (ready.1 i).2⟩; cases y i; exacts [(ready.1 i).1, (ready'.1 i).1], ready.2, ready.3⟩
attribute [local irreducible] After.Tabled ZeroKnowledgeBy in
theorem across [Lifetime] (blank') (k : (F.taking W t v first).Tied x) (k' : F.Tied blank) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
    (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
    {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} (met : ∀ i m l, (admits i m l → ((F.C i).taking (W i) (t i) (v i)).Met (x i) m l) ∧ (F.C i).Met (blank i) m []) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
    (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) (few : ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) :
    let S := (F.taking W t v first).sites blank'; let leak := leakOfAll fun i => leakWithLinks (((F.C i).taking (W i) (t i) (v i)).tells (x i))
    let limits := Limits.all (fun i move requests => Option.elim move (requests = []) (admits i · requests)) Lifetime.turns (2 ^ 64) (2 ^ 64)
    ZeroKnowledgeBy (I := F.face) (F.sites blank).simulator (S.service x) leak limits ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 249) ∧
    After.Tabled (I := F.face) (F.sites blank).simulatorFrom (S.service x) leak limits ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ 157) :=
  Bands.hides (B := F.duo W t v x blank) (y := fun _ => true) first blank' (duo_ready ready ready') k k' size room
    (fun i => by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(met i m l).1 a, (met i m []).2]) work serves only (fun _ => rfl) few
end KL.Fleet
