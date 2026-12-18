-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftRootLay
import Proofs.Published.Hall

/-! A hall under published roots, where the hash function has given answers. The proofs follow Proofs/Published. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.ambiguousOpen false
set_option linter.auxLemma false
noncomputable section
open scoped ENNReal Classical
namespace KL
section
open Finset Function HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Compiler.Joint Ride Kits Proofs.Blind
open RandomizedOracleAlgorithm (each)
open scoped Proofs.Blind.Kernel
namespace Final
variable {n m k : ℕ} (rootOf : Fin k → Fin m)
set_option maxHeartbeats 1600000 in
theorem rigs_laidAt [Star.At.Given] [Lifetime] {N} {S : Kits.Sites ℕ (Slot p128 N)} {x y} (L : S.Lives x y) {bounds : _ → HidingBounds} (good : S.Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53))
    (memberOf : Fin k → Fin S.m) (most : S.n ≤ 2 ^ 16 ∧ m ≤ 32 ∧ k ≤ 32) (wide : m ≤ 32 * S.n) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (S.life e).batches ≤ 2 ^ 15)
    (valid : ∀ e, (S.life e).bare.Valid (y e)) (tied : S.Tied y) (matched : S.Matched y) {shows : Fin S.m → ℕ} (room : ∀ e, (S.life e).batches + shows (S.site e) ≤ (bounds e).serves)
    (rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10) (some : ∀ e, shows (memberOf e) ≠ 0) (shape : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2)
    {side : Sides S} (sided : SidedBy side L.first y) {a : ∀ e, Rig (S.node (memberOf e)).T.Randomness} (sound : ∀ e, (a e).Sound) (node : Fin S.m → Star.Node ℕ)
    {R : Fin m → Type} {F : ∀ j, Ridden p128 Unit (R j)} (fits : ∀ j, ∃ Shared certs tails, (F j).Each Shared certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48)) {draw : ∀ j, RandomizedOracleAlgorithm ((F j).A.Drawn (F j).plans × Salts)} (drawing : ∀ j, Star.Drawing (draw j))
    (ready : ∀ e h, ∀ r ∈ (lawOf (S.node (memberOf e)).honest.sample).support, ∀ b ∈ ((((F (rootOf e)).stock ()).from () (draw _)).run h).support,
      let u := (side _ r).evaluate h; (a e).ReadyAt r b.1 u.1 b.2.2 u.2)
    (facts : ∀ e, let B := (a e).bond; (∀ c, (B.copy c).2 = B.order (F (rootOf e)).rider.part.copy.2 (S.node (memberOf e)).shape c) ∧
      ∀ y, B.Begins y → ¬ First S.toKits y ∧ ∀ j, ¬ Star.Begins (F j).rider.part y)
    (atCopies : ∀ u g, S.number u = 0 → ∑ e with memberOf e = S.site u ∧ (a e).D.front = g, (a e).D.H.opens ≤ shows (S.site u) * (bounds u).opens) (q) (le : q + Star.At.size ≤ Lifetime.turns * 2 ^ 50) :
    let root j := ((F j).stock ()).from () (draw j); let U : Compiler.Star ℕ := ⟨S.m, m, k, node, fun j => (F j).stock (), fun e => (a e).bond, memberOf, rootOf⟩
    Star.At.Below (service S (filesAt memberOf rootOf (fun e => (a e).makes) side root) x).world ((laying S (faking U (2 ^ 25) root)).world (leakOfAll fun i => (S.node i).tells (x i))) (.all (fun i => (S.node i).takes) Lifetime.turns q (2 ^ 64))
      (S.n * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * Star.At.law Star.At.stuck) := by
  choose _ _ _ each using fun e => (sound e).each
  choose _ _ _ fits using fits
  let T : Compiler.Star ℕ := ⟨S.m, m, k, S.node, fun j => (F j).stock (), fun e => (a e).bond, memberOf, rootOf⟩
  let U := onSites S T memberOf; let own : U.Secrets := ⟨x, fun _ => (), fun e r d => ((a e).secret, (a e).draws r, Tied.retape (a e).shape d)⟩
  have few e τ c : ((U.bond e).lists τ c).flatten.toFinset.card ≤ (a e).D.H.opens := Ridden.few_lists (each e) ((a e).blank, (a e).any) τ c
  let roots : Compiler.Joint.Good U (First S.toKits) _ _ _ _ _ _ := ⟨fun j => (Ridden.stockGood (fits j) ()).open (fun _ => rfl) _, fun e => Ridden.bondGoodBy (each e) (sound e).big _ (sound e).small (sound e).light,
    fun e => (facts e).1, fun τ j => card_lists _ _ _ fun e => few e _ _, fun e => (facts e).2, First.form⟩
  have ready : ReadyOn side own (fun j => ((F j).stock ()).from () (draw j)) (1 / 2 ^ 180) := ready
  have := Lifetime.least
  have := Joint.At.ring_laid (z := own) node L good roots (aside_from roots _ drawing) (fun j => Star.Stock.from_few (roots.stock j) _ (drawing j)) sided ready some (fun e g zero => ⟨shape e g zero, fun τ => (card_lists _ _ _ fun e => few e _ g).trans (atCopies e g zero)⟩)
    (b := Lifetime.turns) (q := q) (p := 2 ^ 64) fun lists more inner few cheap => Joint.At.above_hides good most.1 small valid tied matched (fun e => le_trans (add_le_add le_rfl (by split; exacts [le_rfl, Nat.zero_le _])) (room e)) rare inner few cheap
      (c := 71) (by change q + (m * (2 ^ 43 + (2 ^ 53 + 2 ^ 48 + 2)) + k * _) + _ ≤ _ ∧ _ ∨ q + (m * (2 ^ 43 + (2 ^ 53 + 2 ^ 48 + 2)) + k * _) + _ ≤ _ ∧ _; omega) _
  refine fun run E => (this run E).trans (add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul_right (Joint.At.bondError_le most.2.1 most.2.2 (show S.n * _ + m * _ ≤ _ by omega) (by norm_num [Kits.turn]) (le.trans (Nat.mul_le_mul_left _ (by norm_num)))) 2)).trans ?_))
  have sum {n a b s : ℝ≥0∞} (u : a ≤ Lifetime.turns / b) (v : (2 * (Lifetime.turns / 2 ^ 161) : ℝ≥0∞) ≤ Lifetime.turns / 2 ^ 160) : n * a + 2 * s + 2 * (Lifetime.turns / 2 ^ 161 + s) ≤ n * Lifetime.turns / b + Lifetime.turns / 2 ^ 160 + 4 * s :=
    le_of_eq_of_le (by ring) (add_le_add (add_le_add ((mul_le_mul_right u n).trans_eq (mul_div_assoc ..).symm) v) le_rfl)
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
theorem riggedAt [Star.At.Given] [Lifetime] (valid : ∀ i, (B i).Valid (y i)) {m n : ℕ} (most : (F.m ≤ 16 ∧ ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) ∧ m ≤ 32 ∧ n ≤ 32) (memberOf : Fin n → Fin F.m) (rootOf : Fin n → Fin m) (used : Fin m → Fin n)
    (some : ∀ i, shows i ≤ 64 ∧ ∀ e, memberOf e = i → shows i ≠ 0) {a : ∀ e, Rig ((F.C (memberOf e)).S.Both (F.C _).H × Salts)} (sound : ∀ e, (a e).Sound) (node : Fin F.m → Star.Node ℕ)
    {R : Fin m → Type} {G : ∀ j, Ridden p128 Unit (R j)} (fits : ∀ j, ∃ Shared certs tails, (G j).Each Shared certs tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48))
    {draw : ∀ j, RandomizedOracleAlgorithm ((G j).A.Drawn (G j).plans × Salts)} (drawing : ∀ j, Star.Drawing (draw j))
    (fine : ∀ e h r (u : Star.Seen), ∀ b ∈ ((((G (rootOf e)).stock ()).from () (draw _)).run h).support, let i := memberOf e
      (∀ c, ∃ w, Spun.Shares (F.C i).S (F.C i).H ((B i).W (y i)) c ((B i).secret (y i)) u.1 r.1 w (u.2 c).data.1 ∧ KL.Shows (u.2 c) w) → (a e).ReadyAt r b.1 u.1 b.2.2 u.2)
    (facts : ∀ e, let A := (a e).bond; (∀ c, (A.copy c).2 = A.order (G (rootOf e)).rider.part.copy.2 (F.C (memberOf e)).copyShape c) ∧
      ∀ y, A.Begins y → ¬ First B.standing.toKits y ∧ ∀ j, ¬ Star.Begins (G j).rider.part y)
    (atCopies : ∀ i g, ∑ e with memberOf e = i ∧ (a e).D.front = g, (a e).D.H.opens ≤ shows i * places i) (q) (le : q + Star.At.size ≤ Lifetime.turns * 2 ^ 50) :
    let T := (B.fleet y first).narrowed blank (B.secrets y) admits; let root j := ((G j).stock ()).from () (draw j)
    Star.At.Below (I := F.face.also ((Fin m → Star.Posted) × (Fin n → List Bytes)))
      (service T (filesAt (R := fun i => (F.C i).S.Both (F.C i).H × Salts) memberOf rootOf (fun e => @Rig.makes _ (a e)) ((B.fleet y first).sides blank (B.secrets y)) root) (B.secrets y)).world
      (Star.Program.world (I := F.face.also _) (laying B.standing (faking ⟨F.m, m, n, node, fun j => (G j).stock (), fun e => (a e).bond, memberOf, rootOf⟩ (2 ^ 25) root)) (leakOfAll fun i => (T.node i).tells (B.secrets y i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * Star.At.law Star.At.stuck) := by
  intro T root
  obtain ⟨_, ⟨good⟩⟩ := eased (y := y) first blank ready k' size met work serves only wide
  let S := B.sites admits y first blank; let L := Bands.lived admits y first blank ready
  have shape i : (S.node i).shape = (F.C i).copyShape := by funext c; cases c <;> rfl
  have rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10 := ((F.split.sum_comp fun u => if u.2.1 = 0 then shows u.1 else 0).trans (Fintype.sum_sigma _)).trans_le
    ((Finset.sum_le_card_nsmul _ _ 64 fun i _ => by rw [Fin.sum_univ_succ]; simpa using (some i).1).trans (by rw [Finset.card_fin]; exact Nat.mul_le_mul_right 64 most.1.1))
  have some' : m ≤ 32 * S.n := (Nat.eq_zero_or_pos m).elim (·.trans_le (Nat.zero_le _)) fun u => most.2.1.trans (Nat.le_mul_of_pos_right _ (S.find (memberOf (used ⟨0, u⟩)) 0).1.pos)
  have := Final.rigs_laidAt rootOf L good memberOf ⟨most.1.2, most.2⟩ some' (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩) (fun e => (congrFun (Troupe.Band.lives_marks ..).2.1 _).mpr (valid _))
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
theorem laidAt [Star.At.Given] [Lifetime] {plans} (same : plans = fun i => (F.C i).plans) {blank blank' x : F.Secrets} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop}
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
    (atCopies : ∀ i g, ∑ e with memberOf e = i ∧ (a e).D.front = g, (a e).D.H.opens ≤ shows i * places i) (q) (le : q + Star.At.size ≤ Lifetime.turns * 2 ^ 50) :
    let T := (replanned f plans).narrowed blank' x admits; let root j := ((G j).stock ()).from () (draw j)
    Star.At.Below (I := F.face.also ((Fin m → Star.Posted) × (Fin n → List Bytes)))
      (service T (filesAt (R := fun i => (F.C i).S.Both (F.C i).H × Salts) memberOf rootOf make ((replanned f plans).sides blank' x) root) x).world
      (Star.Program.world (I := F.face.also _) (laying (F.sites blank) (faking ⟨F.m, m, n, node, fun j => (G j).stock (), fun e => (a e).bond, memberOf, rootOf⟩ (2 ^ 25) root)) (leakOfAll fun i => (T.node i).tells (x i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * Star.At.law Star.At.stuck) := by
  subst same makes
  intro T root
  let B := F.duo (fun i => (f i).W) (fun i => (f i).tables) (fun i => (f i).verdict) x blank
  let y : Fin F.m → Bool := fun _ => true
  let first := F.first
  have ready : B.Ready := Fleet.duo_ready (F := F) (first := first) ready ready'
  have met i : (B i).Met (admits i) := by rintro _ m l (⟨rfl, u⟩ | ⟨rfl, rfl⟩); exacts [met i m l u, idle i m]
  have k : B.Tied y := k
  have k' : B.Tied B.blanks := stands
  have key := Bands.riggedAt (B := B) (y := y) (admits := admits) first blank' ready k k' size room met work serves only wide (fun _ => rfl) most memberOf rootOf used some sound node fits drawing fine
    (same% facts) atCopies q le
  exact same% key
end Fleet
end

namespace Final.HallBy
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped Proofs.Blind.Kernel
attribute [local irreducible] FlashProve.Compiler.withSalts
open _root_.KL.Final.JoinedBy Compiler.Joint
variable {G : FloorBy} {J : HallBy G} {P : Fin J.m → Issue}
set_option maxHeartbeats 6000000 in
theorem under_at [Star.At.Given] [Lifetime] {O : J.Other} {standIn : J.Secrets} {x : (J.redo O).Secrets} {asked : ℕ} (fewer : asked + Star.At.size ≤ Lifetime.turns * 2 ^ 50) (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn)
    (k : Tied x) (told : ∀ e, (J.joined e).told = (P (J.rootOf e)).tie.told) (told' : ∀ e, (O.tie e).joined.told = (P (J.rootOf e)).tie.told) (rows : ∀ j, x.rows j = (P j).rows) :
    Star.At.Below (I := J.seated) (seatsUnder (J := J.redo O) x P).world (Star.Program.world (I := J.seated) (programUnder standIn P) (tells (J := J.redo O) x))
      ⟨HallBy.takes (J := J.redo O) x, Lifetime.turns, asked, 2 ^ 64⟩ (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * Star.At.law Star.At.stuck) := by
  choose places shows wide most fit using room.members
  have f i := (J.seat i).factsStamped (J.tables i) (standIn.own i) (J.marks i) (J.formed i) (room.renews i)
  have f' i := (J.seat i).factsStamped (O.tables i) (x.own i) (J.marks i) (J.formed i) (room.renews i)
  obtain ⟨size, work, only, -, tails⟩ := measures room
  let any e : _ × (J.tie e).site.member.base.kernel.Both ((J.tie e).site.member.footing (J.tie e).tables).planned := ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0)
  have m : J.m ≤ 32 := ((Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective _ (Function.LeftInverse.injective J.makes)).trans (Fintype.card_fin _).le)).trans room.few.1.2
  let some := standIn.redo O
  choose z held using fun e => (Chair.TieBy.kin _ _ (O.kin e) (standIn.tied e) (x.tied e)).wide
  have shape e : (J.tie e).site.member.base.copyShape = (J.fleet.C (J.memberOf e)).copyShape := ((J.tie e).shape _ (standIn.held _)).symm.trans (by funext c; cases c <;> rfl)
  have opened i g : ∑ e with J.memberOf e = i ∧ (J.joined e).free.front = g, (J.joined e).free.H.opens ≤ shows i * places i := by
    simp only [fun e => (freeFacts (J.joined e)).1, fun e => (freeFacts (J.joined e)).2.2.2.2.2.1]; exact fit i g
  have key := Fleet.laidAt (F := J.fleet) (fun i => let C := (J.seat i).stampedTroupe (O.tables i) (J.marks i); ⟨C.W, C.tables, C.verdict⟩)
    (plans := fun i => ((J.seat i).stampedTroupe (O.tables i) (J.marks i)).plans) (funext fun i => (J.seat i).samePlans (O.tables i) (J.tables i) _)
    (blank := standIn.held) (blank' := same% some.held) (x := same% x.held) (admits := fun i => (J.seat i).FitsTagged (O.tables i) (x.own i))
    ready (ready (J := J.redo O)) (tied stands) (tied (J := J.redo O) k) size tails
    (fun i => (f i).2.1 (quiet i)) (fun i => (f' i).1)
    work
    (fun i => ⟨(f i).2.2.2.1.1, (room.few.2.2 i).1⟩) only wide
    ⟨⟨room.few.1.1, room.few.2.1⟩, m, room.few.1.2⟩ J.memberOf J.rootOf J.maker most
    (a := fun e => ((J.tie e).rig (standIn.tied e)).wide (anyHold standIn e) (z e)) (fun e => (held e _).1) (funext fun e => (held e _).2.1) J.node (G := fun j => (P j).prover)
    (fun j => ⟨_, _, _, fun _ => (P j).tie.each _⟩) (fun j => (P j).drawing)
    (fun e h r u b made k => (congrArg (fun Q => @Q r _ _ b.1 u.1 b.2.2 u.2) (held e _).2.2).mpr (readyAt (J := J.redo O) told' rows e h r u b made k))
    (fun e => ⟨fun c => (shapes _ _ (told e) (any e) c).trans (congrArg (Star.Bond.order _ _ · c) (shape e)), fun y b => ⟨(apart room e y b).1, fun j => apartFrom (P j) e y b⟩⟩)
    opened asked fewer
  rw [seatsUnder_eq x P some, HallBy.tells, ← tells_eq x some]
  exact same% key
end Final.HallBy
end KL
