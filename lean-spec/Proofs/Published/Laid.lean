-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalRootShown
import Proofs.Blind.Halls

/-! Seats beside roots that are made from given draws. The proofs follow KL/RootShownLaid, with the page's table of salts. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.ambiguousOpen false
set_option linter.auxLemma false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind.Rig
open KL HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
variable {R : Type} (a : Rig R)

/-- Anything that a prover with these programs may hold. -/
structure Hold where
  once : Witness a.D.A
  root : a.D.A.Weights
  W : a.D.B.Witnesses
  mix : a.D.B.Secrets
  Shared : List Bytes → a.Y → ℕ × Iop.Size × (ℕ → Bytes) → Bytes → Prop
  fits : ∃ V certs tails, Ridden.Fits (Secrets := Unit) { a.D with once _ := once, root _ := root, W _ := W, mix _ := mix } (fun _ => Shared) V certs tails
    (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48)

abbrev wide (blank z : a.Hold) : Rig R :=
  ⟨a.Hold, a.Y, { a.D with once := (·.once), root := (·.root), W := (·.W), mix := (·.mix) }, blank, z, a.any, a.draws, a.shape⟩

abbrev bond : Star.Bond := a.D.bondBy (a.blank, a.any)

section
variable (r : R) {n m : ℕ} (d : Tape p128 n m) (s : List Bytes) (root : Star.Side) (node : Bool → Star.Side)
def makes : RandomizedOracleAlgorithm (List Bytes) :=
  a.bond.own.bind fun o => (a.bond.make (a.secret, a.draws r, Final.Tied.retape a.shape d) o s (a.bond.order root node)).asExperimentStep
def ReadyAt : Prop := let B := a.bond; let side := B.order root node; let D : B.Data := (a.secret, a.draws r, Final.Tied.retape a.shape d)
  (∀ τ, B.Fits τ s side D) ∧ ∑' t, PMF.uniformOfFintype B.Tape t * (B.attempts D t s (side false).data (side true).data false).2.dropped ≤ 1 / 2 ^ 180
end

variable {a}
theorem Kin.wide {b : Rig R} (k : a.Kin b) : ∃ z : a.Hold, ∀ blank, (a.wide blank z).Sound ∧ @makes _ (a.wide blank z) = @makes _ b ∧ @ReadyAt _ (a.wide blank z) = @ReadyAt _ b := by
  obtain ⟨c, X, X', f, f', u, v, u', v', ⟨⟨S, certs, tails, each⟩, big, small, light⟩, rfl, rfl⟩ := k
  obtain ⟨V, k⟩ := each (f' v')
  refine ⟨⟨_, _, _, _, S (f' v'), V, certs, tails, k⟩, fun _ => ⟨⟨⟨(·.Shared), certs, tails, fun z => ?_⟩, big, small, light⟩, rfl, rfl⟩⟩
  obtain ⟨V, _, _, g⟩ := z.fits
  exact ⟨V, k.passes, g.meets, g.side, g.drops, g.sizes, g.shares⟩
end Proofs.Blind.Rig

namespace KL
open Finset Function HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Compiler.Joint Ride Kits Proofs.Blind
open RandomizedOracleAlgorithm (each)
open scoped Proofs.Blind.Kernel

def filesAt {n m k : ℕ} (memberOf : Fin k → Fin n) (rootOf : Fin k → Fin m) {R : Fin n → Type}
    (make : ∀ e, R (memberOf e) → ∀ {a b}, Tape p128 a b → List Bytes → Star.Side → (Bool → Star.Side) → RandomizedOracleAlgorithm (List Bytes))
    (side : ∀ i, R i → DeterministicOracleAlgorithm Star.Seen) {a b : Fin m → ℕ}
    (root : ∀ j, RandomizedOracleAlgorithm (Tape p128 (a j) (b j) × Star.Posted × Star.Side)) (r : ∀ i, R i) : RandomizedOracleAlgorithm ((Fin m → Star.Posted) × (Fin k → List Bytes)) :=
  (each fun i => (side i (r i)).asExperimentStep).bind fun sides => (each root).bind fun roots =>
  (each fun e => make e (r _) (roots (rootOf e)).1 (sides (memberOf e)).1 (roots (rootOf e)).2.2 (sides (memberOf e)).2).bind fun made => .done (fun j => (roots j).2.1, made)

namespace Final
variable {n m k : ℕ} (rootOf : Fin k → Fin m)
set_option maxHeartbeats 1600000 in
theorem rigs_laid [Lifetime] {N} {S : Kits.Sites ℕ (Slot p128 N)} {x y} (L : S.Lives x y) {bounds : _ → HidingBounds} (good : S.Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53))
    (memberOf : Fin k → Fin S.m) (most : S.n ≤ 2 ^ 16 ∧ m ≤ 32 ∧ k ≤ 32) (wide : m ≤ 32 * S.n) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (S.life e).batches ≤ 2 ^ 15)
    (valid : ∀ e, (S.life e).bare.Valid (y e)) (tied : S.Tied y) (matched : S.Matched y) {shows : Fin S.m → ℕ} (room : ∀ e, (S.life e).batches + shows (S.site e) ≤ (bounds e).serves)
    (rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10) (some : ∀ e, shows (memberOf e) ≠ 0) (shape : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2)
    {side : Sides S} (sided : SidedBy side L.first y) {a : ∀ e, Rig (S.node (memberOf e)).T.Randomness} (sound : ∀ e, (a e).Sound) (node : Fin S.m → Star.Node ℕ)
    {R : Fin m → Type} {F : ∀ j, Ridden p128 Unit (R j)} (fits : ∀ j, ∃ Shared certs tails, (F j).Each Shared certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48)) {draw : ∀ j, RandomizedOracleAlgorithm ((F j).A.Drawn (F j).plans × Salts)} (drawing : ∀ j, Star.Drawing (draw j))
    (ready : ∀ e h, ∀ r ∈ (lawOf (S.node (memberOf e)).honest.sample).support, ∀ b ∈ ((((F (rootOf e)).stock ()).from () (draw _)).run h).support,
      let u := (side _ r).evaluate h; (a e).ReadyAt r b.1 u.1 b.2.2 u.2)
    (facts : ∀ e, let B := (a e).bond; (∀ c, (B.copy c).2 = B.order (F (rootOf e)).rider.part.copy.2 (S.node (memberOf e)).shape c) ∧
      ∀ y, B.Begins y → ¬ First S.toKits y ∧ ∀ j, ¬ Star.Begins (F j).rider.part y)
    (atCopies : ∀ u g, S.number u = 0 → ∑ e with memberOf e = S.site u ∧ (a e).D.front = g, (a e).D.H.opens ≤ shows (S.site u) * (bounds u).opens) (q) (le : q ≤ Lifetime.turns * 2 ^ 50) :
    let root j := ((F j).stock ()).from () (draw j); let U : Compiler.Star ℕ := ⟨S.m, m, k, node, fun j => (F j).stock (), fun e => (a e).bond, memberOf, rootOf⟩
    Star.Below (service S (filesAt memberOf rootOf (fun e => (a e).makes) side root) x).world ((laying S (faking U (2 ^ 25) root)).world (leakOfAll fun i => (S.node i).tells (x i))) (.all (fun i => (S.node i).takes) Lifetime.turns q (2 ^ 64))
      (S.n * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) := by
  choose _ _ _ each using fun e => (sound e).each
  choose _ _ _ fits using fits
  let T : Compiler.Star ℕ := ⟨S.m, m, k, S.node, fun j => (F j).stock (), fun e => (a e).bond, memberOf, rootOf⟩
  let U := onSites S T memberOf; let own : U.Secrets := ⟨x, fun _ => (), fun e r d => ((a e).secret, (a e).draws r, Tied.retape (a e).shape d)⟩
  have few e τ c : ((U.bond e).lists τ c).flatten.toFinset.card ≤ (a e).D.H.opens := Ridden.few_lists (each e) ((a e).blank, (a e).any) τ c
  let roots : Compiler.Joint.Good U (First S.toKits) _ _ _ _ _ _ := ⟨fun j => (Ridden.stockGood (fits j) ()).open (fun _ => rfl) _, fun e => Ridden.bondGoodBy (each e) (sound e).big _ (sound e).small (sound e).light,
    fun e => (facts e).1, fun τ j => card_lists _ _ _ fun e => few e _ _, fun e => (facts e).2, First.form⟩
  have ready : ReadyOn side own (fun j => ((F j).stock ()).from () (draw j)) (1 / 2 ^ 180) := ready
  have := Lifetime.least
  have := ring_laid (z := own) node L good roots (aside_from roots _ drawing) (fun j => Star.Stock.from_few (roots.stock j) _ (drawing j)) sided ready some (fun e g zero => ⟨shape e g zero, fun τ => (card_lists _ _ _ fun e => few e _ g).trans (atCopies e g zero)⟩)
    (b := Lifetime.turns) (q := q) (p := 2 ^ 64) fun lists more inner few cheap => above_hides good most.1 small valid tied matched (fun e => le_trans (add_le_add le_rfl (by split; exacts [le_rfl, Nat.zero_le _])) (room e)) rare inner few cheap
      (c := 71) (by change q + (m * (2 ^ 43 + (2 ^ 53 + 2 ^ 48 + 2)) + k * _) ≤ _ ∧ _ ∨ q + (m * (2 ^ 43 + (2 ^ 53 + 2 ^ 48 + 2)) + k * _) ≤ _ ∧ _; omega) _
  refine fun run E => (this run E).trans (add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul_right (bondError_le (n := S.n) most.2.1 most.2.2 most.1 (show S.n * _ + m * _ ≤ _ by omega) (by norm_num [Kits.turn]) (le.trans (Nat.mul_le_mul_left _ (by norm_num)))) 2)).trans ?_))
  have sum {n a b : ℝ≥0∞} (u : a + 2 * (Lifetime.turns / 2 ^ 159) ≤ Lifetime.turns / b) (v : (1 / 2 ^ 249 + 2 * (Lifetime.turns / 2 ^ 160) : ℝ≥0∞) ≤ Lifetime.turns / 2 ^ 157) : n * a + 1 / 2 ^ 249 + 2 * (n * Lifetime.turns / 2 ^ 159 + Lifetime.turns / 2 ^ 160) ≤ n * Lifetime.turns / b + Lifetime.turns / 2 ^ 157 :=
    le_of_eq_of_le (by rw [mul_div_assoc n]; ring) (add_le_add ((mul_le_mul_right u n).trans_eq (mul_div_assoc ..).symm) v)
  refine sum ?_ ?_ <;> over_turns
end Final

namespace Fleet.Bands
variable {F : Fleet p128} {X : Type} {B : F.Bands X} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} {y : Fin F.m → X} (first : ∀ i, (F.C i).Mode) (blank : F.Secrets) (ready : B.Ready)
  (k : B.Tied y) (k' : B.Tied B.blanks) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
  (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
  (met : ∀ i, (B i).Met (admits i)) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
  (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
  {places shows : Fin F.m → ℕ} (wide : ∀ i, let H := (F.C i).H; H.opens ≤ places i ∧ places i * ((F.budget i).batches + shows i) ≤ H.opens * H.serves)
include ready k k' size room met work serves only wide
set_option maxHeartbeats 800000 in
theorem rigged [Lifetime] (valid : ∀ i, (B i).Valid (y i)) {m n : ℕ} (most : (F.m ≤ 16 ∧ ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) ∧ m ≤ 32 ∧ n ≤ 32) (memberOf : Fin n → Fin F.m) (rootOf : Fin n → Fin m) (used : Fin m → Fin n)
    (some : ∀ i, shows i ≤ 64 ∧ ∀ e, memberOf e = i → shows i ≠ 0) {a : ∀ e, Rig ((F.C (memberOf e)).S.Both (F.C _).H × Salts)} (sound : ∀ e, (a e).Sound) (node : Fin F.m → Star.Node ℕ)
    {R : Fin m → Type} {G : ∀ j, Ridden p128 Unit (R j)} (fits : ∀ j, ∃ Shared certs tails, (G j).Each Shared certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48))
    {draw : ∀ j, RandomizedOracleAlgorithm ((G j).A.Drawn (G j).plans × Salts)} (drawing : ∀ j, Star.Drawing (draw j))
    (fine : ∀ e h r (u : Star.Seen), ∀ b ∈ ((((G (rootOf e)).stock ()).from () (draw _)).run h).support, let i := memberOf e
      (∀ c, ∃ w, Spun.Shares (F.C i).S (F.C i).H ((B i).W (y i)) c ((B i).secret (y i)) u.1 r.1 w (u.2 c).data.1 ∧ KL.Shows (u.2 c) w) → (a e).ReadyAt r b.1 u.1 b.2.2 u.2)
    (facts : ∀ e, let A := (a e).bond; (∀ c, (A.copy c).2 = A.order (G (rootOf e)).rider.part.copy.2 (F.C (memberOf e)).copyShape c) ∧
      ∀ y, A.Begins y → ¬ First B.standing.toKits y ∧ ∀ j, ¬ Star.Begins (G j).rider.part y)
    (atCopies : ∀ i g, ∑ e with memberOf e = i ∧ (a e).D.front = g, (a e).D.H.opens ≤ shows i * places i) (q) (le : q ≤ Lifetime.turns * 2 ^ 50) :
    let T := (B.fleet y first).narrowed blank (B.secrets y) admits; let root j := ((G j).stock ()).from () (draw j)
    Star.Below (I := F.face.also ((Fin m → Star.Posted) × (Fin n → List Bytes)))
      (service T (filesAt (R := fun i => (F.C i).S.Both (F.C i).H × Salts) memberOf rootOf (fun e => @Rig.makes _ (a e)) ((B.fleet y first).sides blank (B.secrets y)) root) (B.secrets y)).world
      (Star.Program.world (I := F.face.also _) (laying B.standing (faking ⟨F.m, m, n, node, fun j => (G j).stock (), fun e => (a e).bond, memberOf, rootOf⟩ (2 ^ 25) root)) (leakOfAll fun i => (T.node i).tells (B.secrets y i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) := by
  intro T root
  obtain ⟨_, ⟨good⟩⟩ := eased (y := y) first blank ready k' size met work serves only wide
  let S := B.sites admits y first blank; let L := Bands.lived admits y first blank ready
  have shape i : (S.node i).shape = (F.C i).copyShape := by funext c; cases c <;> rfl
  have rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10 := ((F.split.sum_comp fun u => if u.2.1 = 0 then shows u.1 else 0).trans (Fintype.sum_sigma _)).trans_le
    ((Finset.sum_le_card_nsmul _ _ 64 fun i _ => by rw [Fin.sum_univ_succ]; simpa using (some i).1).trans (by rw [Finset.card_fin]; exact Nat.mul_le_mul_right 64 most.1.1))
  have some' : m ≤ 32 * S.n := (Nat.eq_zero_or_pos m).elim (·.trans_le (Nat.zero_le _)) fun u => most.2.1.trans (Nat.le_mul_of_pos_right _ (S.find (memberOf (used ⟨0, u⟩)) 0).1.pos)
  have := Final.rigs_laid rootOf L good memberOf ⟨most.1.2, most.2⟩ some' (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩) (fun e => (congrFun (Troupe.Band.lives_marks ..).2.1 _).mpr (valid _))
    (Bands.tied admits y first blank ready k) (Bands.matched admits first blank ready k k' size room) (shows := shows) (fun e => add_le_add (L.each e).1.le le_rfl) rare (fun e => (some _).2 e rfl)
    (fun e g zero => ((B _).lives_sides F.size (F.L _) (F.K _) (F.first _) (admits _) (2 ^ 26) ((ready y).steady _).1.1.one.base.1.passes (F.budget _) ((F.split e).2.1 != 0) (bne_eq_false_iff_eq.2 zero) (y _) (first _) (blank _)).1 g)
    (Bands.sided first blank ready y first blank) (a := a) sound node fits drawing (fun e h r u b v => fine e h r _ b v (Bands.shown first blank ready y first blank _ h r u))
    (fun e => by rw [shape]; exact facts e) (fun u g _ => atCopies _ g) q le
  rw [← service_also first blank ready, ← laying_also B admits y first blank]
  exact this
end Fleet.Bands

namespace Fleet
variable {F : Fleet p128} (f : ∀ i, (F.C i).Filling)
set_option maxHeartbeats 2000000 in
theorem laid [Lifetime] {plans} (same : plans = fun i => (F.C i).plans) {blank blank' x : F.Secrets} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop}
    (ready : F.Ready) (ready' : (replanned f plans).Ready) (stands : F.Tied blank) (k : (replanned f plans).Tied x)
    (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
    (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
    (idle : ∀ i m, (F.C i).Met (blank i) m []) (met : ∀ i m l, admits i m l → ((replanned f plans).C i).Met (x i) m l)
    (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53) (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15)
    (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
    {places shows : Fin F.m → ℕ} (wide : ∀ i, let H := (F.C i).H; H.opens ≤ places i ∧ places i * ((F.budget i).batches + shows i) ≤ H.opens * H.serves)
    {m n : ℕ} (most : (F.m ≤ 16 ∧ ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) ∧ m ≤ 32 ∧ n ≤ 32) (memberOf : Fin n → Fin F.m) (rootOf : Fin n → Fin m) (used : Fin m → Fin n)
    (some : ∀ i, shows i ≤ 64 ∧ ∀ e, memberOf e = i → shows i ≠ 0) {a : ∀ e, Rig ((F.C (memberOf e)).S.Both (F.C _).H × Salts)} (sound : ∀ e, (a e).Sound) {make} (makes : (fun e => @Rig.makes _ (a e)) = make) (node : Fin F.m → Star.Node ℕ)
    {R : Fin m → Type} {G : ∀ j, Ridden p128 Unit (R j)} (fits : ∀ j, ∃ Shared certs tails, (G j).Each Shared certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48)) {draw : ∀ j, RandomizedOracleAlgorithm ((G j).A.Drawn (G j).plans × Salts)} (drawing : ∀ j, Star.Drawing (draw j))
    (fine : ∀ e h r (u : Star.Seen), ∀ b ∈ ((((G (rootOf e)).stock ()).from () (draw _)).run h).support, let i := memberOf e
      (∀ c, ∃ w, Spun.Shares (F.C i).S (F.C i).H (f i).W c (x i) u.1 r.1 w (u.2 c).data.1 ∧ KL.Shows (u.2 c) w) → (a e).ReadyAt r b.1 u.1 b.2.2 u.2)
    (facts : ∀ e, let A := (a e).bond; (∀ c, (A.copy c).2 = A.order (G (rootOf e)).rider.part.copy.2 (F.C (memberOf e)).copyShape c) ∧
      ∀ y, A.Begins y → ¬ First (F.sites blank).toKits y ∧ ∀ j, ¬ Star.Begins (G j).rider.part y)
    (atCopies : ∀ i g, ∑ e with memberOf e = i ∧ (a e).D.front = g, (a e).D.H.opens ≤ shows i * places i) (q) (le : q ≤ Lifetime.turns * 2 ^ 50) :
    let T := (replanned f plans).narrowed blank' x admits; let root j := ((G j).stock ()).from () (draw j)
    Star.Below (I := F.face.also ((Fin m → Star.Posted) × (Fin n → List Bytes)))
      (service T (filesAt (R := fun i => (F.C i).S.Both (F.C i).H × Salts) memberOf rootOf make ((replanned f plans).sides blank' x) root) x).world
      (Star.Program.world (I := F.face.also _) (laying (F.sites blank) (faking ⟨F.m, m, n, node, fun j => (G j).stock (), fun e => (a e).bond, memberOf, rootOf⟩ (2 ^ 25) root)) (leakOfAll fun i => (T.node i).tells (x i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) := by
  subst same makes
  intro T root
  let B := F.duo (fun i => (f i).W) (fun i => (f i).tables) (fun i => (f i).verdict) x blank
  let y : Fin F.m → Bool := fun _ => true
  let first := F.first
  have ready : B.Ready := Fleet.duo_ready (F := F) (first := first) ready ready'
  have met i : (B i).Met (admits i) := by rintro _ m l (⟨rfl, u⟩ | ⟨rfl, rfl⟩); exacts [met i m l u, idle i m]
  have k : B.Tied y := k
  have k' : B.Tied B.blanks := stands
  have key := Bands.rigged (B := B) (y := y) (admits := admits) first blank' ready k k' size room met work serves only wide (fun _ => rfl) most memberOf rootOf used some sound node fits drawing fine
    (same% facts) atCopies q le
  exact same% key
end Fleet
end KL
