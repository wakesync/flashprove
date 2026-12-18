-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueBands.lean: services on common masters, with roots and bonds, hide behind the program of any other tables. After KL/JointFleet. -/
import KL.GlueRing
import KL.GlueFleet
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Finset Function HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits FlashProve.Compiler.Joint
/-- Joint.program, by what it reads. -/
def relayedAlso {R Tail X} [Fintype Tail] [Nonempty Tail] (K : Kits R Tail) {m : ℕ} (M Z : Fin m → Type) (budget : Fin m → LinkBudget) (site : Fin K.n → Fin m) (find : ∀ i, ℕ → {e // site e = i}) (mode : ∀ e, M (site e) → (K.life e).T.Mode)
    (write : ∀ i, (Fin K.k → Master Tail) → Z i → Z i) (first : ∀ e, (K.life e).types.Randomness → Z (site e)) (more : (∀ i, Z i) → RandomizedOracleAlgorithm X) :
    Star.Program (((Ride.Linked Unit R).all fun i => Option (M i)).also X) (Option (List Bool × List ℕ)) (Option (List R)) :=
  before ({ relay K M budget site find mode with start := fun _ p _ => .done ((fun i => p.1 (find i 0), p.2), p.1, fun _ => [], []) } : Star.Wrap (K.face.also X) (Σ i, Option (M i)) ((Fin m → Commitment × List ProofFiles) × X)) (copies (more ∘ fun w i => write i w.1 ((find i 0).2 ▸ first _ (w.2 (find i 0)).1)))
theorem relayed_also {R Tail X} [Fintype Tail] [Nonempty Tail] (S : Sites R Tail) (first) (more : _ → RandomizedOracleAlgorithm X) :
    program S first more = relayedAlso S.toKits (fun i => (S.node i).T.Mode) (fun i => (S.node i).T.Randomness) (fun i => (S.node i).budget) S.site S.find S.mode S.write first more := rfl
/-- The first copies of a fleet's services. -/
def Fleet.sides {p} [Big p] (F : Fleet p) (blank x : F.Secrets) (i) (r : (F.C i).S.Both (F.C i).H × Salts) : DeterministicOracleAlgorithm Star.Seen := ((F.C i).node (F.L i) (F.first i) (blank i) (2 ^ 26) (F.budget i)).sides (x i) r
def Troupe.copyShape {p I} [Big p] (C : Troupe p I) (c : Bool) : TreeShape := Iop.Size.tree (bif c then ⟨(C.S.guard.codeAt true).n, 16 * C.S.guard.rows⟩ else ⟨(C.S.codeAt true).n, 16 * C.S.rows⟩) (.salted 2 false, false)
theorem Troupe.Band.lives_sides {p I X} [Big p] {C : Troupe p I} (B : C.Band X) (N L K first admits trees) (yes : C.S.passes) (budget : LinkBudget) (link) (no : link = false) (y first' blank) :
    let A := (B.member y).node L first' blank trees budget; let Z := B.lives N L K first admits trees budget.batches link
    let f := (B.member B.blank).carried N L K first (B.secret B.blank) trees budget.batches link; (∀ g, A.shape g = (Z.part g).copy.2) ∧ ∀ h μ r,
    (A.sides (B.secret y) (C.written N μ (f.2.2 r))).evaluate h = (Joint.sides Z.lengths ((Z.made y μ r).evaluate h)).evaluate h := by
  subst no
  have := Troupe.lives_sides (C := B.member y) (L := L) (K := K) N first' blank trees yes budget false rfl
  exact ⟨this.1, this.2 (B.secret y)⟩
namespace Fleet.Bands
variable {F : Fleet p128} {X : Type} {B : F.Bands X} {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} {y : Fin F.m → X} (first : ∀ i, (F.C i).Mode) (blank : F.Secrets) (ready : B.Ready)
variable (B admits y) in
theorem program_also {Y} (more : (∀ i, (F.C i).S.Both (F.C i).H × Salts) → RandomizedOracleAlgorithm Y) :
    @Eq (Star.Program (F.face.also Y) _ _) (program (B.sites admits y first blank) (fun e => (B.carry e).2.2) more) (program B.standing (fun e => (B.carry e).2.2) more) :=
  let G := B.standing.over (B.others admits)
  let P := relayedAlso G.toKits (fun i => (F.C i).Mode) (fun i => (F.C i).S.Both (F.C i).H × Salts) F.budget (fun e => (F.split e).1) F.find (fun e => (B.carry e).1) (fun i μ => (F.C i).written F.size (μ ∘ F.base i)) (fun e => (B.carry e).2.2) more
  have u : @Eq (Star.Program (F.face.also Y) _ _) (program (B.sites admits y first blank) (fun e => (B.carry e).2.2) more) P := relayed_also ..
  have v : @Eq (Star.Program (F.face.also Y) _ _) (program G (fun e => (B.carry e).2.2) more) P := relayed_also ..
  have c : program G (fun e => (B.carry e).2.2) more = program B.standing (fun e => (B.carry e).2.2) more := over_program _ (B.others_fixed admits) ..
  u.trans (v.symm.trans c)
include ready
theorem service_also {Y} (more : (∀ i, (F.C i).S.Both (F.C i).H × Salts) → RandomizedOracleAlgorithm Y) :
    @Eq (Service (F.face.also Y)) (service (B.sites admits y first blank) more (B.secrets y)) (service ((B.fleet y first).narrowed blank (B.secrets y) admits) more (B.secrets y)) := by
  unfold Joint.service Sites.service; rw [masters_eq admits y first blank ready]; rfl
theorem shown (z first' blank' i h) (r : (F.C i).S.Both (F.C i).H × Salts) (u : r ∈ (lawOf ((B.sites admits y first blank).node i).honest.sample).support) (c) : let a := ((B.fleet z first').sides blank' (B.secrets z) i r).evaluate h
    ∃ w, Spun.Shares (F.C i).S (F.C i).H ((B i).W (z i)) c ((B i).secret (z i)) a.1 r.1 w (a.2 c).data.1 ∧ KL.Shows (a.2 c) w :=
  have u : r ∈ (lawOf (withSalts (CodeToy.uniform ((F.C i).S.Both (F.C i).H)) (2 ^ 26) (2 ^ 35) 32)).support := u
  Troupe.Steady.shown (C := (B i).member (z i)) ((ready.steady i).1 _) (L := F.L i) (first := first' i) (blank := blank' i) (trees := 2 ^ 26) (budget := F.budget i) _ h r u c
theorem sided (z first' blank') : SidedBy (S := B.sites admits y first blank) ((B.fleet z first').sides blank' (B.secrets z)) (fun e => (B.carry e).2.2) fun e => z (F.split e).1 := fun h w m i => by
  let L := lived admits y first blank ready
  have zero := L.counts i 0 (Nat.zero_le _); obtain ⟨d, m⟩ := mem_begun m
  let S := B.sites admits y first blank
  suffices k : ∀ e : {e // S.site e = i}, S.number e = 0 → let r := S.write i w.1 (e.2 ▸ L.first e (w.2 e).1); r ∈ (lawOf (S.node i).honest.sample).support ∧
    ((B.fleet z first').sides blank' (B.secrets z) i r).evaluate h = (Joint.sides (S.life e).lengths (w.2 e).2).evaluate h from k _ zero
  clear zero; rintro ⟨e, rfl⟩ zero
  have yes : (F.C (F.split e).1).S.passes := ((ready y).steady (F.split e).1).1.1.one.base.1.passes
  have own : L.first e (w.2 e).1 ∈ ((S.node (S.site e)).honest.sample.run h).support := (congrArg (fun μ : PMF _ => _ ∈ μ.support) ((L.each e).2.2 h).1.1).mpr ((PMF.mem_support_map_iff ..).2 ⟨_, (m e).1, rfl⟩)
  have free {α} [Fintype α] [Nonempty α] a b c := run_quiet h (fun _ _ => false) _ (withSalts_noQuery (program := CodeToy.uniform α) (fun _ => trivial) a b c)
  have quiet : (S.node (S.site e)).honest.sample.run h = lawOf (S.node (S.site e)).honest.sample := free (α := (F.C (F.split e).1).S.Both (F.C _).H) (2 ^ 26) (2 ^ 35) 32
  have drawn := Troupe.written_drawn (C := F.C _) (N := F.size) (first := F.first _) (blank := blank _) (V := fun _ => True) (trees := 2 ^ 26) h (w.1 ∘ F.base (F.split e).1) (L.first e (w.2 e).1) yes (by norm_num) (fun c => by
    have ok := ready B.blanks
    have := Star.mem_each (Eq.mp (congrArg (fun a : RandomizedOracleAlgorithm _ => w.1 ∈ (a.run h).support) (Fleet.masters_eq (F := B.fleet B.blanks F.first) (B.secrets B.blanks) ok)) d) (F.base (F.split e).1 c)
    have a : (F.owner (F.base (F.split e).1 c)).2 = c := (ok.alike _ c).1; have b : (F.C (F.split e).1).stamp c = (F.C (F.owner (F.base (F.split e).1 c)).1).stamp c := (ok.alike _ c).2.1
    replace this : w.1 (F.base (F.split e).1 c) ∈ ((master (Slot p128 F.size) ((F.C (F.owner (F.base (F.split e).1 c)).1).stamp (F.owner (F.base (F.split e).1 c)).2).n).run h).support := this
    simp only [a, ← b] at this; cases c <;> exact this) own
  refine ⟨(congrArg (fun μ : PMF _ => _ ∈ μ.support) quiet).mp (show S.write _ w.1 (L.first e (w.2 e).1) ∈ ((S.node (S.site e)).honest.sample.run h).support from drawn), ?_⟩
  exact (((B _).lives_sides F.size (F.L _) (F.K _) (F.first _) (admits _) (2 ^ 26) yes (F.budget _) ((F.split e).2.1 != 0) (bne_eq_false_iff_eq.2 zero) (z _) (first' _) (blank' _)).2 h (w.1 ∘ F.base _) (w.2 e).1).trans
    (congrArg (fun k => (Joint.sides (S.life e).lengths k).evaluate h) (m e).2.symm)
variable (k : B.Tied y) (k' : B.Tied B.blanks) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
  (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
  (met : ∀ i, (B i).Met (admits i)) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
  (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
  {places shows : Fin F.m → ℕ} (wide : ∀ i, let H := (F.C i).H; H.opens ≤ places i ∧ places i * ((F.budget i).batches + shows i) ≤ H.opens * H.serves)
include k' size met work serves only wide
theorem eased : ∃ spare : _ → ℕ, Nonempty ((B.sites admits y first blank).Good (fun e => ⟨places (F.split e).1, (F.budget (F.split e).1).batches + shows (F.split e).1, spare e, 1 / 2 ^ 180, 1 / 2 ^ 381⟩) ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) := by
  obtain ⟨_, _, _, ⟨good⟩⟩ := good (y := y) first blank ready k' size met work serves only
  have life e : ∃ r, Nonempty (((B.sites admits y first blank).life e).Good ⟨places (F.split e).1, (F.budget (F.split e).1).batches + shows (F.split e).1, r, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) := by
    obtain ⟨-, q, w⟩ := (ready y).steady (F.split e).1; obtain ⟨u, v⟩ := ready.steady (F.split e).1
    show ∃ r, Nonempty (Life.Good ((B _).lives _ _ _ _ _ _ _ ((F.split e).2.1 != 0)) _ _ _ _ _)
    generalize ((F.split e).2.1 != 0) = link; cases link
    · exact ⟨_, (u.lifeGood (link := false) (trees := 2 ^ 26) (met _) (by norm_num) (by norm_num) (work _) w.1 (serves _).1 (size _) (only _)).map (·.eased (wide _).1 (wide _).2 (Nat.le_add_right ..))⟩
    · exact ⟨_, (v.lifeGood (link := true) (trees := 2 ^ 26) (met _) (by norm_num) (by norm_num) (work _) w.2 (serves _).1 (fun | false => size _ false | true => size _ true) fun | false => ((of_decide_eq_true q).2 false).2 | true => ((of_decide_eq_true q).2 true).2).map
        (·.eased (wide _).1 (wide _).2 (Nat.le_add_right ..))⟩
  choose r life using life
  exact ⟨r, ⟨{ good with life e := (life e).some }⟩⟩
include k room
set_option maxHeartbeats 400000 in
theorem ringed [Lifetime] (valid : ∀ i, (B i).Valid (y i)) {m n : ℕ} (most : (F.m ≤ 16 ∧ ∑ i, ((F.budget i).links + 1) ≤ 2 ^ 16) ∧ m ≤ 32 ∧ n ≤ 32) (memberOf : Fin n → Fin F.m) (rootOf : Fin n → Fin m) (maker : Fin m → Fin n) (cut : Fin n → List ℕ)
    (some : ∀ i, shows i ≤ 64 ∧ ∀ e, memberOf e = i → shows i ≠ 0) {E : Bool → ∀ e, Ridden p128 Unit ((F.C (memberOf e)).S.Both (F.C _).H × Salts)} (pair : ∀ e, ∃ D : Ridden p128 Bool _, ∀ b, D.only b = E b e)
    (straps : ∀ e, ∃ certs tails, ∀ b, let i := memberOf e; let z := bif b then y i else (B i).blank
      Final.Strap (E b e) (E b (maker (rootOf e))) (cut e) (fun s r => Spun.Shares (F.C i).S (F.C i).H ((B i).W z) (E false e).front ((B i).secret z) s r.1) certs tails)
    (facts : ∀ e, let D := E false e; (D.B.guess D.H ≤ 1 / 2 ^ 381 ∧ D.B.toils false 32) ∧ ∀ u, let A := D.bond u; (∀ c, (A.copy c).2 = A.order (E false (maker (rootOf e))).rider.part.copy.2 (F.C (memberOf e)).copyShape c) ∧
      ∀ y, A.Begins y → ¬ First B.standing.toKits y ∧ ∀ j, ¬ Star.Begins (E false (maker j)).rider.part y)
    (atRoots : ∀ j, let D := E false (maker j); ∑ e with rootOf e = j, (E false e).H.opens ≤ D.plans.opens * D.plans.serves)
    (atCopies : ∀ i g, ∑ e with memberOf e = i ∧ (E false e).front = g, (E false e).H.opens ≤ shows i * places i) (q) (le : q ≤ Lifetime.turns * 2 ^ 56) {bar : ℕ} (low : bar ≤ Lifetime.turns * 2 ^ 50 := by have := Lifetime.least; omega) :
    let T := (B.fleet y first).narrowed blank (B.secrets y) admits; let files := Final.strapFiles (R := fun i => (F.C i).S.Both (F.C i).H × Salts) memberOf rootOf maker cut
    Star.Below (I := F.face.also ((Fin m → Star.Posted) × (Fin n → List Bytes))) (service T (files (E true) ((B.fleet y first).sides blank (B.secrets y))) (B.secrets y)).world
      (Star.Program.world (I := F.face.also _) (program B.standing (fun e => (B.carry e).2.2) (files (E false) ((B.fleet B.blanks F.first).sides (B.secrets B.blanks) (B.secrets B.blanks)))) (leakOfAll fun i => (T.node i).tells (B.secrets y i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) ((∑ i, ((F.budget i).links + 1) : ℕ) * Lifetime.turns / 2 ^ (if q ≤ bar then 156 else 154) + Lifetime.turns / 2 ^ 157) := by
  intro T files
  obtain ⟨_, ⟨good⟩⟩ := eased (y := y) first blank ready k' size met work serves only wide
  let S := B.sites admits y first blank; let L := lived admits y first blank ready
  let side (b : Bool) i (r : (F.C i).S.Both (F.C i).H × Salts) := bif b then (B.fleet y first).sides blank (B.secrets y) i r else (B.fleet B.blanks F.first).sides (B.secrets B.blanks) (B.secrets B.blanks) i r
  have shape i : (S.node i).shape = (F.C i).copyShape := by funext c; cases c <;> rfl
  have rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10 := ((F.split.sum_comp fun u => if u.2.1 = 0 then shows u.1 else 0).trans (Fintype.sum_sigma _)).trans_le
    ((Finset.sum_le_card_nsmul _ _ 64 fun i _ => by rw [Fin.sum_univ_succ]; simpa using (some i).1).trans (by rw [Finset.card_fin]; exact Nat.mul_le_mul_right 64 most.1.1))
  have blanks : (fun e => B.blanks (F.split e).1) = S.blank := funext fun e => (form admits y first blank e false).2.1.2.symm
  have := Final.straps_below rootOf maker cut L good memberOf ⟨most.1.2, most.2⟩ (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩) (fun e => (congrFun (Troupe.Band.lives_marks ..).2.1 _).mpr (valid _))
    (tied admits y first blank ready k) (matched admits first blank ready k k' size room) (shows := shows) (fun e => add_le_add (L.each e).1.le le_rfl) rare (fun e => (some _).2 e rfl)
    (fun e g zero => ((B _).lives_sides F.size (F.L _) (F.K _) (F.first _) (admits _) (2 ^ 26) ((ready y).steady _).1.1.one.base.1.passes (F.budget _) ((F.split e).2.1 != 0) (bne_eq_false_iff_eq.2 zero) (y _) (first _) (blank _)).1 g)
    (side := side) ⟨sided first blank ready y first blank, Eq.mp (congrArg (SidedBy (S := S) _ L.first) blanks) (sided first blank ready B.blanks F.first _)⟩ (E := E) pair straps
    (fun | true, e, h, r, u => shown first blank ready y first blank _ h r u _ | false, e, h, r, u => shown first blank ready B.blanks F.first _ _ h r u _)
    (fun e => by rw [shape]; exact facts e) atRoots (fun u g _ => atCopies _ g) q le low
  rw [← service_also first blank ready, ← program_also B admits y first blank]
  exact this
end Fleet.Bands
end KL
