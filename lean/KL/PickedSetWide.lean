-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetWide.lean: KL/PickedWide for the kits' programs, with no first answer kept. -/
import KL.PickedSetAt
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Star
/-- After.Wide, for a program. -/
def After.Bare {I : Interface} {A B : Type} (most : ℕ) (P : Program I A B) (s : Service I) (leak : VerifiableInference.Batch I.Mode → PMF (A × B)) (limits : Limits I.Mode) (ε : ℝ≥0∞) : Prop :=
  ∀ [At.Given], At.size ≤ most → s.world.SimulatedAt (P.simulatorFrom At.table) leak limits (ε + 2 * At.law At.stuck)
theorem After.Bare.close {I : Interface} {A B : Type} {most} {P : Program I A B} {s leak limits ε} (k : After.Bare most P s leak limits ε) {l : QueryLog} (le : l.length ≤ most) : Given.Close l (P.simulatorFrom (l.lookup ·)) s leak limits (ε + 2 * Given.stuckAt l) := fun run => by
  let _ : At.Given := ⟨l⟩
  have := k le run; rwa [At.chance_eq, ← Given.stuck_law] at this
end FlashProve.Compiler
namespace FlashProve.Compiler.Kits.At.Sites
variable [Star.At.Given]
open VerifiableInference Ride Star Function Counted
open Star.At (table)
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {S : Sites Report Tail} {x : ∀ i, (S.node i).Secrets} {y : S.Secrets} (L : S.Lives x y)
  {b q p ε} (near : Below (S.toKits.service y).world (S.toKits.program.world (leakOfAll fun e => (S.life e).node.tells (y e))) (Limits.all (fun e => (S.life e).node.takes) b q p) ε)
include L near
theorem bare : (S.service x).world.SimulatedAt (S.program.simulatorFrom table) (leakOfAll fun i => (S.node i).leak (x i)) (Limits.all (fun i => (S.node i).takes) b q p) ε := by
  rw [show (leakOfAll fun i => (S.node i).leak (x i)) = fun b => PMF.pure (leakOfAll (fun i => (S.node i).tells (x i)) b) from funext fun b => congrFun (Node.leak_eq ..) _]
  have := ((real_below L).trans (Star.At.Wrap.near (w := S.turns) (c := plainly (S.toKits.service y)) (cost := 0) (admits' := fun m => (S.node m.1).takes m.2) (seen := fun σ _ => σ.2.2.count true) (fun σ m _ => ?_) (fun _ _ _ _ _ e => ?_) near.near
    (fun _ _ _ => trivial) (fun _ => rfl) ⟨nofun, fun σ ⟨i, m⟩ _ l u k => ?_⟩)).trans (feigned_below L)
  · rw [zero_add, add_zero] at this; exact fun run => Star.At.Program.lazy _ _ run ▸ this.near run
  · show List.count true (_ ++ [(S.turns.pass σ m).isLeft]) = _; cases (S.turns.pass σ m).isLeft <;> simp
  · obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact count_less m
  simp only [turns] at u; split at u; swap; · cases u
  obtain _ | m := m <;> cases u
  generalize S.find i _ = e; obtain ⟨e, rfl⟩ := e
  exact ((L.each e).2.1 m).1 l k
end FlashProve.Compiler.Kits.At.Sites
namespace KL.Fleet
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits
variable {p : ℕ} [Big p] {F : Fleet p}
theorem Bands.hidesBare {X : Type} {B : F.Bands X} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} {y : Fin F.m → X} (first : ∀ i, (F.C i).Mode) (blank : F.Secrets) (ready : B.Ready)
    (k : B.Tied y) (k' : B.Tied B.blanks) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
    (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
    (met : ∀ i, (B i).Met (admits i)) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
    (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
    (valid : ∀ i, (B i).Valid (y i)) (few : ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) [Lifetime] {q S} (fewer : q + S ≤ Lifetime.turns * 2 ^ 51) :
    After.Bare (I := F.face) S B.standing.program (((B.fleet y first).sites blank).service (B.secrets y)) (leakOfAll fun i => leakWithLinks (((B i).member (y i)).tells (B.secrets y i)))
      (Limits.all (fun i move requests => Option.elim move (requests = []) (admits i · requests)) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * (9 * Lifetime.turns) / 2 ^ 160) := by
  obtain ⟨o, s, r, ⟨good⟩⟩ := Bands.good (y := y) first blank ready k' size met work serves only
  have L := Bands.lived admits y first blank ready
  have v e : ((B.sites admits y first blank).life e).bare.Valid (y (F.split e).1) := (congrFun (Troupe.Band.lives_marks ..).2.1 _).mpr (valid _)
  have t := Bands.tied admits y first blank ready k; have m := Bands.matched admits first blank ready k k' size room
  rw [← Bands.service_eq admits y first blank ready]
  intro _ short
  rw [← B.program_eq admits y first blank]
  exact At.Sites.bare L (At.hidesTight fewer good few short (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩) v t m _)
variable {W : ∀ i, Spun.Witnesses (F.C i).S} {t : ∀ i, List Bytes → (F.C i).Mode → (F.C i).Secrets → Texts → Leaves (ZMod p)} {v : ∀ i, (F.C i).Mode → (F.C i).Secrets → Texts → ℕ → ℕ} {first : ∀ i, (F.C i).Mode}
  {x blank : F.Secrets} (ready : F.Ready) (ready' : (F.taking W t v first).Ready) [Lifetime] {q S : ℕ} (fewer : q + S ≤ Lifetime.turns * 2 ^ 51)
include ready ready' fewer
attribute [local irreducible] After.Bare
theorem acrossBare (blank') (k : (F.taking W t v first).Tied x) (k' : F.Tied blank) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
    (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
    {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} (met : ∀ i m l, (admits i m l → ((F.C i).taking (W i) (t i) (v i)).Met (x i) m l) ∧ (F.C i).Met (blank i) m []) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
    (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) (few : ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) :
    After.Bare (I := F.face) S (F.sites blank).program (((F.taking W t v first).sites blank').service x) (leakOfAll fun i => leakWithLinks (((F.C i).taking (W i) (t i) (v i)).tells (x i)))
      (Limits.all (fun i move requests => Option.elim move (requests = []) (admits i · requests)) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * (9 * Lifetime.turns) / 2 ^ 160) :=
  Bands.hidesBare (B := F.duo W t v x blank) (y := fun _ => true) first blank' (duo_ready ready ready') k k' size room
    (fun i => by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(met i m l).1 a, (met i m []).2]) work serves only (fun _ => rfl) few fewer
set_option maxHeartbeats 1600000 in
theorem namedBare {y} (framed : F.Framed y) (blank') (k : (F.taking W t v first).Tied x) (k' : F.Tied blank)
    (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size) (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
    {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} (met : ∀ i m l, (admits i m l → ((F.C i).taking (W i) (t i) (v i)).Met (x i) m l) ∧ (F.C i).Met (blank i) m []) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
    (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) (few : ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) :
    After.Bare (I := F.face) S ((F.named y).sites blank).program ((((F.taking W t v first).named y).sites blank').service x) (leakOfAll fun i => leakWithLinks (((F.C i).taking (W i) (t i) (v i)).tells (x i)))
      (Limits.all (fun i move requests => Option.elim move (requests = []) (admits i · requests)) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * (9 * Lifetime.turns) / 2 ^ 160) := by
  have e i := same_named (y := y) i
  let D i := (F.C i).taking (W i) (t i) (v i); let G := (F.taking W t v first).named y
  have r := Ready.named (F := F.taking W t v first) ready' framed; have z := Tied.named (F := F.taking W t v first) (y := y) k
  have n i : (G.C i).Met = (D i).Met ∧ (G.C i).tells = (D i).tells := Troupe.same_named (C := D i) (y i)
  have mt i m l : (admits i m l → (G.C i).Met (x i) m l) ∧ ((F.named y).C i).Met (blank i) m [] := by
    rw [(n i).1, show ((F.named y).C i).Met = (F.C i).Met from (Troupe.same_named (y i)).1]; exact met i m l
  have := acrossBare (F := F.named y) (W := fun i => (G.C i).W) (t := fun i => (G.C i).tables) (v := fun i => (G.C i).verdict) (first := G.first) (ready.named framed) r fewer blank' z k'.named (fun i c => (e i).2.1 c ▸ size i c)
    (fun j => by simp only [(e _).1, stamp_named]; exact room j) (admits := admits) mt (fun i r c => (e i).2.2 r c ▸ work i r c) serves (fun i c => (e i).2.1 c ▸ only i c) few
  rw [show (fun i => leakWithLinks ((D i).tells (x i))) = fun i => leakWithLinks ((G.C i).tells (x i)) by simp only [(n _).2]; rfl]
  exact this
end KL.Fleet
namespace KL.Final.Beside.Proof
open KL.Klv KL.Bridge KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
variable {J : Beside} {x : J.Secrets} (formed : J.Formed) {others : J.Others}
include formed
attribute [local irreducible] After.Bare in
set_option maxHeartbeats 1600000 in
theorem acrossBare [Lifetime] (bytes : J.Seal) (room : J.HasRoom) (s : J.StandIn) {tables : (J.runBy others).Tables} (k : Tied tables x) {q n} (fewer : q + n ≤ Lifetime.turns * 2 ^ 51) :
    After.Bare (I := (taggedFleet s.tables).face) n ((taggedFleetUnder s.tables bytes).sites s.secrets).program (taggedBesideUnder (J := J.runBy others) tables bytes x)
      (leakOfAll fun i => leakWithLinks ((staff tables i).tagged.best.tells (x i))) (taggedLimits (J := J.runBy others) tables x q) (J.copies * (9 * Lifetime.turns) / 2 ^ 160) := by
  let P i := staff s.tables i; let Q i := staff (J := J.runBy others) tables i; let F := taggedFleet s.tables
  have idle {f : PublicFiles} (m : f.Places) : f.Admitted m [] := by obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  have r : (F.taking (fun i => (Q i).tables) (fun i => (Q i).tagged.best.tables) (fun i => (F.C i).verdict) fun i => (Q i).someTagged).Ready := taggedReady (J := J.runBy others) tables formed
  have t : (F.taking (fun i => (Q i).tables) (fun i => (Q i).tagged.best.tables) (fun i => (F.C i).verdict) fun i => (Q i).someTagged).Tied x := fun i => fun | false, _ => (k i).1 | true, s => (k i).2 s
  have a : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size := fun | i, false => (le_max_left ..).trans (size i) | i, true => (le_max_right ..).trans (size i)
  have b j := (room.tails j).trans_eq (congrArg Stamp.reach (stamp _ (s.tables _) _)).symm
  have c i m l : ((Q i).tagged.Fits (x i) m l → (Q i).tagged.best.Met (x i) m l) ∧ (P i).tagged.best.Met (s.secrets i) m [] :=
    ⟨(·.met), ((Keyed.Proof.fits (formed i) (P i) ..).2 (Rooms.Proof.fitted (P i) ⟨m.1, m.2.1⟩ _ [] (s.quiet i _) (idle _))).met⟩
  have d i r c : effort ((((J.site i).provider.taking (s.tables i)).troupe.best.room r).online c) ≤ 2 ^ 53 := le_trans (by cases c <;> omega) (Rooms.Proof.work ((J.site i).provider.taking (s.tables i)) r)
  have f : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns := fun | i, false => room.spares i false | i, true => room.spares i true
  rw [taggedSites (J := J.runBy others) tables bytes x formed]
  exact Fleet.namedBare (taggedReady s.tables formed) r fewer (framedTagged s.tables bytes) _ t (tied s.tied) a b c d (fun i => (room.renews i).imp_left (·.2.2)) f room.few
end KL.Final.Beside.Proof
