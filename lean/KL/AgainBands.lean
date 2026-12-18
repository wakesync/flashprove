-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainBands.lean: services on common trees, with roots, bonds, further seals and further tries, hide in one view. After GlueBands. -/
import KL.AgainFleet
import KL.AgainRing
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL.Fleet.Bands
open Finset Function HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits FlashProve.Compiler.Joint
variable {F : Fleet p128} {tree : Fin F.k → Fin F.k} (tries : Fin F.m → Bool → ℕ) {X : Type} {B : F.Bands X} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} {y : Fin F.m → X} (first : ∀ i, (F.C i).Mode) (blank : F.Secrets) (ready : B.Ready) (trees : F.Trees tree)
include ready trees
theorem sidedOn (z first' blank') : SidedBy (S := B.treed tree tries admits y first blank) ((B.fleet z first').sides blank' (B.secrets z)) (fun e => (B.carry e).2.2) fun e => z (F.split e).1 := fun h w m i => by
  let L := livedOn tree tries admits y first blank ready
  have zero := L.counts i 0 (Nat.zero_le _); obtain ⟨d, m⟩ := mem_begun m
  let S := B.treed tree tries admits y first blank
  suffices k : ∀ e : {e // S.site e = i}, S.number e = 0 → let r := S.write i w.1 (e.2 ▸ L.first e (w.2 e).1); r ∈ (lawOf (S.node i).honest.sample).support ∧
    ((B.fleet z first').sides blank' (B.secrets z) i r).evaluate h = (Joint.sides (S.life e).lengths (w.2 e).2).evaluate h from k _ zero
  clear zero; rintro ⟨e, rfl⟩ zero
  have yes : (F.C (F.split e).1).S.passes := ((ready y).steady (F.split e).1).1.1.one.base.1.passes
  have own : L.first e (w.2 e).1 ∈ ((S.node (S.site e)).honest.sample.run h).support := (congrArg (fun μ : PMF _ => _ ∈ μ.support) ((L.each e).2.2 h).1.1).mpr ((PMF.mem_support_map_iff ..).2 ⟨_, (m e).1, rfl⟩)
  have free {α} [Fintype α] [Nonempty α] a b c := run_quiet h (fun _ _ => false) _ (withSalts_noQuery (program := CodeToy.uniform α) (fun _ => trivial) a b c)
  have quiet : (S.node (S.site e)).honest.sample.run h = lawOf (S.node (S.site e)).honest.sample := free (α := (F.C (F.split e).1).S.Both (F.C _).H) (2 ^ 26) (2 ^ 35) 32
  have drawn := Troupe.written_drawn (C := F.C _) (N := F.size) (first := F.first _) (blank := blank _) (V := fun _ => True) (trees := 2 ^ 26) h (w.1 ∘ fun c => tree (F.base (F.split e).1 c)) (L.first e (w.2 e).1) yes (by norm_num) (fun c => by
    have ok := ready B.blanks
    have := Star.mem_each (Eq.mp (congrArg (fun a : RandomizedOracleAlgorithm _ => w.1 ∈ (a.run h).support) (Fleet.masters_eq (F := B.fleet B.blanks F.first) (B.secrets B.blanks) ok)) d) (tree (F.base (F.split e).1 c))
    have a : (F.owner (F.base (F.split e).1 c)).2 = c := (ok.alike _ c).1; have b : (F.C (F.split e).1).stamp c = (F.C (F.owner (F.base (F.split e).1 c)).1).stamp c := (ok.alike _ c).2.1
    replace this : w.1 (tree (F.base (F.split e).1 c)) ∈ ((master (Slot p128 F.size) (F.stampOf (tree (F.base (F.split e).1 c))).n).run h).support := this
    rw [← show (F.stampOf (F.base (F.split e).1 c)).n = _ from (congrArg Stamp.n (trees.same _).2.2.1 :), stampOf] at this
    simp only [a, ← b] at this; cases c <;> exact this) own
  refine ⟨(congrArg (fun μ : PMF _ => _ ∈ μ.support) quiet).mp (show S.write _ w.1 (L.first e (w.2 e).1) ∈ ((S.node (S.site e)).honest.sample.run h).support from drawn), ?_⟩
  exact (((B _).lives_sides F.size (F.L _) (F.K _) (F.first _) (admits _) (2 ^ 26) yes (F.budget _) ((F.split e).2.1 != 0) (bne_eq_false_iff_eq.2 zero) (z _) (first' _) (blank' _)).2 h (w.1 ∘ fun c => tree (F.base _ c)) (w.2 e).1).trans
    (congrArg (fun k => (Joint.sides (S.life e).lengths k).evaluate h) (m e).2.symm)
variable (k : B.Tied y) (k' : B.Tied B.blanks) (g : B.OnTrees tree y) (g' : B.OnTrees tree B.blanks) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
  (room : ∀ j, ∑ i, ∑ c with tree (F.base i c) = j, ((tries i false + 1) * (F.C i).points false c + (F.budget i).links * ((tries i true + 1) * (F.C i).points true c)) ≤ (F.stampOf j).skip ∧ 2 * #(univ.filter (tree · = j)) + (F.stampOf j).skip ≤ (F.stampOf j).tail)
  (met : ∀ i, (B i).Met (admits i)) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
  (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
  (pads : ∀ i, let room (C : Troupe p128 (F.I i)) m := m = 0 ∨ ∀ c, (C.S.toPair.side c).Tries (C.S.plansOf C.H c).viewOnce m; room (F.C i) (tries i false) ∧ room ((F.C i).atLink (F.L i) (F.K i)) (tries i true))
  {places shows : Fin F.m → ℕ} (wide : ∀ i, let H := (F.C i).H; H.opens ≤ places i ∧ places i * ((F.budget i).batches + shows i) ≤ H.opens * H.serves)
include k k' g g' size room met work serves only pads wide
set_option maxHeartbeats 800000 in
theorem ringedOn [Lifetime] (valid : ∀ i, (B i).Valid (y i)) {m n : ℕ} (most : (F.m ≤ 16 ∧ ∑ i, (tries i false + 1 + (F.budget i).links * (tries i true + 1)) ≤ 2 ^ 16) ∧ m ≤ 32 ∧ n ≤ 32) (memberOf : Fin n → Fin F.m) (rootOf : Fin n → Fin m) (maker : Fin m → Fin n) (cut : Fin n → List ℕ)
    (some : ∀ i, shows i ≤ 64 ∧ ∀ e, memberOf e = i → shows i ≠ 0) {E : Bool → ∀ e, Ridden p128 Unit ((F.C (memberOf e)).S.Both (F.C _).H × Salts)} (pair : ∀ e, ∃ D : Ridden p128 Bool _, ∀ b, D.only b = E b e)
    (straps : ∀ e, ∃ certs tails, ∀ b, let i := memberOf e; let z := bif b then y i else (B i).blank
      Final.Strap (E b e) (E b (maker (rootOf e))) (cut e) (fun s r => Spun.Shares (F.C i).S (F.C i).H ((B i).W z) (E false e).front ((B i).secret z) s r.1) certs tails)
    (facts : ∀ e, let D := E false e; (D.B.guess D.H ≤ 1 / 2 ^ 381 ∧ D.B.toils false 32) ∧ ∀ u, let A := D.bond u; (∀ c, (A.copy c).2 = A.order (E false (maker (rootOf e))).rider.part.copy.2 (F.C (memberOf e)).copyShape c) ∧
      ∀ y, A.Begins y → ¬ First B.standing.toKits y ∧ ∀ j, ¬ Star.Begins (E false (maker j)).rider.part y)
    (atRoots : ∀ j, let D := E false (maker j); ∑ e with rootOf e = j, (E false e).H.opens ≤ D.plans.opens * D.plans.serves)
    (atCopies : ∀ i g, ∑ e with memberOf e = i ∧ (E false e).front = g, (E false e).H.opens ≤ shows i * places i) (q) (le : q ≤ Lifetime.turns * 2 ^ 50) :
    let T := (Bands.fleet (F := F.onTrees tree) B y first).narrowed blank (B.secrets y) admits
    let files (a : _ → RandomizedOracleAlgorithm (∀ i, Fin (tries i false) → List ProofFiles)) E side (r : ∀ i, (F.C i).S.Both (F.C i).H × Salts) := (a r).bind fun a => (Final.strapFiles (R := fun i => (F.C i).S.Both (F.C i).H × Salts) memberOf rootOf maker cut E side r).bind fun b => .done (b, a)
    Star.Below (I := F.face.also (((Fin m → Star.Posted) × (Fin n → List Bytes)) × ∀ i, Fin (tries i false) → List ProofFiles))
      (service T (files ((B.fleet y first).further (tries · false) blank (B.secrets y)) (E true) ((B.fleet y first).sides blank (B.secrets y))) (B.secrets y)).world
      (Star.Program.world (I := F.face.also _) (program (Bands.standing (F := F.onTrees tree) B) (fun e => (B.carry e).2.2)
        (files ((B.fleet B.blanks F.first).further (tries · false) (B.secrets B.blanks) (B.secrets B.blanks)) (E false) ((B.fleet B.blanks F.first).sides (B.secrets B.blanks) (B.secrets B.blanks)))) (leakOfAll fun i => (T.node i).tells (B.secrets y i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) ((∑ i, (tries i false + 1 + (F.budget i).links * (tries i true + 1)) : ℕ) * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) := by
  intro T files
  obtain ⟨_, ⟨good⟩⟩ := goodOn tries (y := y) first blank ready trees k' g' size met work serves only pads fun i => ⟨(wide i).1, (wide i).2, Nat.le_add_right ..⟩
  let S := B.sites admits y first blank; let L := livedOn tree tries admits y first blank ready; let D := B.plan tree tries admits y first blank
  let side (b : Bool) i (r : (F.C i).S.Both (F.C i).H × Salts) := bif b then (B.fleet y first).sides blank (B.secrets y) i r else (B.fleet B.blanks F.first).sides (B.secrets B.blanks) (B.secrets B.blanks) i r
  let tried (b : Bool) (r : ∀ i, (F.C i).S.Both (F.C i).H × Salts) := bif b then (B.fleet y first).further (tries · false) blank (B.secrets y) r else (B.fleet B.blanks F.first).further (tries · false) (B.secrets B.blanks) (B.secrets B.blanks) r
  have shape i : (S.node i).shape = (F.C i).copyShape := by funext c; cases c <;> rfl
  have rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10 := ((F.split.sum_comp fun u => if u.2.1 = 0 then shows u.1 else 0).trans (Fintype.sum_sigma _)).trans_le
    ((Finset.sum_le_card_nsmul _ _ 64 fun i _ => by rw [Fin.sum_univ_succ]; simpa using (some i).1).trans (by rw [Finset.card_fin]; exact Nat.mul_le_mul_right 64 most.1.1))
  have blanks : (fun e => B.blanks (F.split e).1) = S.blank := funext fun e => (form admits y first blank e false).2.1.2.symm
  have seen b h w : (tried b (draws (B.treed tree tries admits y first blank) L.first w)).run h = ((D.further (bif b then fun e => y (F.split e).1 else S.blank) w).run h).map fun files i t => files (F.find i 0).1 (Fin.cast (B.plan_tries tree tries admits y first blank i).symm t) := by
    cases b; swap; · exact Bands.shows tree tries admits y first blank ready y first blank h w
    exact (Bands.shows tree tries admits y first blank ready B.blanks F.first (B.secrets B.blanks) h w).trans (congrArg (fun x => PMF.map _ ((D.further x w).run h)) blanks)
  have near := Final.straps_tried rootOf maker cut (P := D) (fun i => L.counts i 0 (Nat.zero_le _)) good memberOf ⟨(B.plan_ties tree tries admits y first blank).trans_le most.1.2, most.2⟩ (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩)
    (fun e => (congrFun (Troupe.Band.lives_marks ..).2.1 _).mpr (valid _)) (tiedOn tries admits y first blank ready trees k g) (matchedOn tries admits first blank ready trees k k' g g' size room) (shows := shows) (fun e => add_le_add (L.each e).1.le le_rfl) rare (fun e => (some _).2 e rfl)
    (fun e g zero => ((B _).lives_sides F.size (F.L _) (F.K _) (F.first _) (admits _) (2 ^ 26) ((ready y).steady _).1.1.one.base.1.passes (F.budget _) ((F.split e).2.1 != 0) (bne_eq_false_iff_eq.2 zero) (y _) (first _) (blank _)).1 g)
    (side := side) ⟨sidedOn tries first blank ready trees y first blank, Eq.mp (congrArg (SidedBy (S := B.treed tree tries admits y first blank) _ L.first) blanks) (sidedOn tries first blank ready trees B.blanks F.first _)⟩ (E := E) pair straps
    (fun | true, e, h, r, u => shown first blank ready y first blank _ h r u _ | false, e, h, r, u => shown first blank ready B.blanks F.first _ _ h r u _)
    (fun e => by rw [shape]; exact facts e) atRoots (fun u g _ => atCopies _ g) q le (fun a => (a.2, fun i t => a.1 (F.find i 0).1 (Fin.cast (B.plan_tries tree tries admits y first blank i).symm t)))
    (more := fun b => files (tried b) (E b) (side b) ∘ draws (B.treed tree tries admits y first blank) L.first) fun b h w =>
      (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (seen b h w)).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun _ => Ride.run_map ..))))
  rw [show D.ties = _ from B.plan_ties ..] at near
  rw [← service_on tries first blank ready, ← program_on tree tries B admits y first blank]
  exact Again.sites_on D _ L near
end KL.Fleet.Bands
