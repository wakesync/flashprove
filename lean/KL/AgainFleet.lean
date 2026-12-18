-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainFleet.lean: services on common trees, with further seals and further tries, hide behind the program of any other tables. After GlueBands. -/
import KL.AgainLife
import KL.AgainTop
import KL.GlueBands
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Again
open VerifiableInference Ride Star Kits Joint
variable {Report Tail X Y : Type} [Fintype Tail] [Nonempty Tail] {S : Sites Report Tail} (D : Plan S.toKits) (write : ∀ i, (Fin S.k → Master Tail) → (S.node i).T.Randomness → (S.node i).T.Randomness)
abbrev Plan.sites : Sites Report Tail := { S with toKits := D.kits, write }
/-- Joint.sites_below, for copies on trees. -/
theorem sites_on {x y} (L : (D.sites write).Lives x y) {more more' : _ → RandomizedOracleAlgorithm X} {b q p ε} (near : Below (Joint.extended (K := D.kits) (real (K := S.toKits) y) y (more ∘ draws (D.sites write) L.first))
    (Joint.extended (K := D.kits) (feigned (K := S.toKits) y) S.toKits.blank (more' ∘ draws (D.sites write) L.first)) (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    Below (service (D.sites write) more x).world ((program (D.sites write) L.first more').world (leakOfAll fun i => (S.node i).tells (x i))) (Limits.all (fun i => (S.node i).takes) b q p) ε :=
  sites_below (S := D.sites write) L (more := more) (more' := more') (by
    delta Kits.real Kits.feigned at near ⊢; delta Star.plainly Kits.feigning Star.Program.layer Kits.service Kits.program Kits.together Kits.programs Service.world at near ⊢; dsimp only at near ⊢; exact near)
/-- Joint.service, by what it reads. -/
def served {k m} (masters : RandomizedOracleAlgorithm (Fin k → Master Tail)) (node : Fin m → Node Report) (write : ∀ i, (Fin k → Master Tail) → (node i).T.Randomness → (node i).T.Randomness)
    (more : (∀ i, (node i).T.Randomness) → RandomizedOracleAlgorithm X) (x : ∀ i, (node i).Secrets) : Service ((nodes node).also X) :=
  (Kits.together (I := Ride.Linked Unit Report) masters (fun i => (node i).service (x i)) fun i μ => outset (node i) (x i) (write i μ)).also fun σ => more fun i => (σ.1 i).2.2.1
theorem served_eq (S : Sites Report Tail) (more : _ → RandomizedOracleAlgorithm X) (x) : service S more x = served S.masters S.node S.write more x := rfl
def Retry.eased {A : Life Report Tail} {graft bounds m} (R : Retry A graft bounds m) {wide serves} (room : wide * serves ≤ bounds.opens * bounds.serves) : Retry A graft { bounds with opens := wide, serves } m :=
  { R with beside x t s z places u v := R.beside x t s z places u fun c => (v c).trans room }
end FlashProve.Compiler.Again
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits FlashProve.Compiler.Joint
open RandomizedOracleAlgorithm (each)
variable {p : ℕ} [Big p]
theorem Stamp.keptAll (S : Stamp p) {N} (t : Slot p N) (w v : List ℕ → ZMod p) {places : List ℕ} {Z : Finset (ZMod p)} (few : #places.toFinset ≤ S.skip ∧ #Z + S.skip ≤ S.tail) (a : S.tail < S.len) (b : 0 < S.rows) (c : S.tail * S.rows ≤ N) :
    let t' := Slot.shift S.tail S.skip S.len S.rows (places.toFinset.image (S.points [·])) Z w v t
    (∀ place ∈ places, S.word t w place = S.word t' v place) ∧ ∀ z, samplePoints p z [0] ∈ Z → samplePoints p z [1] ∈ Z → S.answer t w z = S.answer t' v z := by
  replace few := And.intro ((card_image_le (s := places.toFinset) (f := (S.points [·]))).trans few.1) few.2
  unfold Stamp.word Stamp.answer KL.column
  refine ⟨fun place m => writeLeaf_congr fun l _ => ite_congr rfl (fun within => ?_) fun _ => rfl, fun z u v => writeLeaf_congr fun l m => ite_congr rfl (fun within => ?_) fun _ => rfl⟩
  · obtain ⟨_, -, r, hr, ⟨⟩⟩ := In.two within
    exact (CodesKit.pastF_zero ..).symm.trans ((Slot.kept t (.inr few) a c (by omega) (.inl ⟨rfl, mem_image_of_mem _ (List.mem_toFinset.2 m)⟩)).trans (CodesKit.pastF_zero ..))
  obtain ⟨i, hi, _, _, rfl⟩ := In.two m
  refine Slot.kept t (.inr few) a c (by omega) (.inr ⟨rfl, ?_⟩)
  interval_cases i <;> assumption
theorem Stamp.word_eq {S S' : Stamp p} (e : { S with frame := [] } = { S' with frame := [] }) {N} (t : Slot p N) (w) : S.word t w = S'.word t w := (congrArg (Stamp.word · t w) e :)
namespace Troupe
variable {I : Type} (C : Troupe p I)
def retried (a b : C.S.Both C.H × Salts) : C.S.Both C.H × Salts := ((graft a.1.1 b.1.1, graft a.1.2 b.1.2), Again.grafted a.2 b.2)
theorem written_again (N μ a b) : C.written N μ (C.retried a b) = C.retried (C.written N μ a) b := by
  have k {slots size} (t a b : Tape p slots size) : renew t (graft a b) = graft (renew t a) b := funext fun ⟨s, _⟩ => by rcases s with _ | _ | s <;> simp [renew, graft]
  refine Prod.ext (Prod.ext (k ..) (k ..)) (funext fun i => ?_)
  simp only [written, retried, Again.grafted, Master.into]; split_ifs <;> first | rfl | omega
namespace Band
variable {C} {X : Type} (B : C.Band X) (N : ℕ) (L : PairLinks) (K : I → PairLinks) (first : C.Mode) (admits : C.Mode → List ClientRequest → Prop) (trees batches : ℕ)
def graftAt : ∀ link, let A := B.lives N L K first admits trees batches link; A.T.Randomness → A.T.Randomness → A.T.Randomness
  | false | true => fun x y => (graft x.1 y.1, graft x.2 y.2)
theorem lives_again (yes : C.S.passes ∧ (Spun.atLink C.S).passes) (budget : LinkBudget) (link) (no : link = false) (y first' blank h μ) : let A := (B.member y).node L first' blank trees budget; let Z := B.lives N L K first admits trees budget.batches link
    let f := (B.member B.blank).carried N L K first (B.secret B.blank) trees budget.batches link; ∀ r₀ : Z.types.Randomness,
    ((outset A (B.secret y) (C.retried (C.written N μ (f.2.2 r₀)))).bind fun y => .done y.2.1).run h =
      (Z.honest.sample.bind fun r => (Z.made y μ (B.graftAt N L K first admits trees budget.batches link r₀.1 r.1, Again.grafted r₀.2 r.2)).asExperimentStep.bind fun y => .done y.files).run h := by
  subst no; intro A Z f r₀
  have u := (lives_run (B := B) (L := L) (K := K) N first admits trees false yes budget y first' blank (fun _ => True) fun _ _ => True).2.2 h
  refine ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans (Eq.trans ?_ (Ride.run_bind ..).symm)
  refine (congrArg (PMF.bind · _) u.1.1).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun r => ?_)))
  refine Eq.trans (Eq.trans (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)) (Star.step_map h (A.honest.release A.honest.first (B.secret y) (C.retried (C.written N μ r₀) r)) Prod.snd)) (Eq.trans ?_ (Star.step_map ..).symm)
  have := ((u.2 μ (C.retried r₀ r)).1 nofun).1
  exact congrArg PMF.pure ((congrArg (fun ρ => ((A.honest.release A.honest.first (B.secret y) ρ).evaluate h).2) (C.written_again N μ r₀ r).symm).trans (congrArg Prod.snd this))
end Band
end Troupe
namespace Fleet
variable (F : Fleet p) (tree : Fin F.k → Fin F.k)
/-- Each copy stands on the tree of its seal. -/
abbrev onTrees : Fleet p := { F with base i c := tree (F.base i c) }
def further (tries : Fin F.m → ℕ) (blank x : F.Secrets) (kept : ∀ i, (F.C i).S.Both (F.C i).H × Salts) : RandomizedOracleAlgorithm (∀ i, Fin (tries i) → List ProofFiles) := each fun i => each fun _ =>
  (outset ((F.C i).node (F.L i) (F.first i) (blank i) (2 ^ 26) (F.budget i)) (x i) ((F.C i).retried (kept i))).bind fun y => .done y.2.1
def stampOf (j : Fin F.k) : Stamp p := (F.C (F.owner j).1).stamp (F.owner j).2
/-- Seals on one tree differ in their frames alone. -/
structure Trees : Prop where
  same : ∀ j, tree (tree j) = tree j ∧ (F.owner j).2 = (F.owner (tree j)).2 ∧ { F.stampOf j with frame := [] } = { F.stampOf (tree j) with frame := [] } ∧ ((F.owner j).2 → (F.C (F.owner j).1).S.index.pieces = (F.C (F.owner (tree j)).1).S.index.pieces)
  frames : ∀ i j, tree i = tree j → (F.stampOf i).frame = (F.stampOf j).frame → i = j
namespace Bands
variable {F} (tries : Fin F.m → Bool → ℕ) {X : Type} (B : F.Bands X) (admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop) (y : Fin F.m → X) (first : ∀ i, (F.C i).Mode) (blank : F.Secrets)
def plan : Again.Plan (B.sites admits y first blank).toKits :=
  ⟨tree, fun e => tries (F.split e).1 ((F.split e).2.1 != 0), fun e => let i := (F.split e).1; (B i).graftAt F.size (F.L i) (F.K i) (F.first i) (admits i) (2 ^ 26) (F.budget i).batches ((F.split e).2.1 != 0)⟩
abbrev treed := (B.plan tree tries admits y first blank).sites fun i μ => ((B i).member (y i)).written F.size (μ ∘ fun c => tree (F.base i c))
def OnTrees (z : Fin F.m → X) : Prop := ∀ j s, let o := F.owner j; let o' := (F.owner (tree j)).1; ((B o.1).member (z o.1)).rows o.2 ((B o.1).secret (z o.1)) s = ((B o').member (z o')).rows o.2 ((B o').secret (z o')) s
theorem plan_tries (i) : (B.plan tree tries admits y first blank).tries (F.find i 0).1 = tries i false := by
  have : F.split (F.find i 0) = ⟨i, 0⟩ := (F.split.apply_symm_apply _).trans (congrArg (Sigma.mk i) (Fin.ext (Nat.zero_min _)))
  exact congrArg (fun u : Σ i, Fin ((F.budget i).links + 1) => tries u.1 (u.2.1 != 0)) this
theorem plan_ties : (B.plan tree tries admits y first blank).ties = ∑ i, (tries i false + 1 + (F.budget i).links * (tries i true + 1)) := by
  refine ((F.split.sum_comp fun u => tries u.1 (u.2.1 != 0) + 1).trans (Fintype.sum_sigma _)).trans (sum_congr rfl fun i _ => ?_)
  rw [Fin.sum_univ_succ]; simp [show ∀ a : ℕ, (a + 1 != 0) = true from fun _ => rfl]
theorem program_on {Y} (more : (∀ i, (F.C i).S.Both (F.C i).H × Salts) → RandomizedOracleAlgorithm Y) :
    @Eq (Star.Program (F.face.also Y) _ _) (program (B.treed tree tries admits y first blank) (fun e => (B.carry e).2.2) more) (program (Bands.standing (F := F.onTrees tree) B) (fun e => (B.carry e).2.2) more) :=
  let G := (Bands.standing (F := F.onTrees tree) B).over (Bands.others (F := F.onTrees tree) B admits)
  let P := relayedAlso G.toKits (fun i => (F.C i).Mode) (fun i => (F.C i).S.Both (F.C i).H × Salts) F.budget (fun e => (F.split e).1) F.find (fun e => (B.carry e).1) (fun i μ => (F.C i).written F.size (μ ∘ fun c => tree (F.base i c))) (fun e => (B.carry e).2.2) more
  have u : @Eq (Star.Program (F.face.also Y) _ _) (program (B.treed tree tries admits y first blank) (fun e => (B.carry e).2.2) more) P := relayed_also ..
  have v : @Eq (Star.Program (F.face.also Y) _ _) (program G (fun e => (B.carry e).2.2) more) P := relayed_also ..
  u.trans (v.symm.trans (over_program _ (Bands.others_fixed (F := F.onTrees tree) B admits) ..))
variable {B} (ready : B.Ready)
include ready
def livedOn : (B.treed tree tries admits y first blank).Lives (B.secrets y) fun e => y (F.split e).1 :=
  { lived admits y first blank ready with
    each e := have u := Troupe.Band.lives_run (B := B _) (L := F.L _) (K := F.K _) F.size (F.first _) (admits _) (2 ^ 26) _ (((ready y).steady (F.split e).1).1.imp (·.one.base.1.passes) (·.one.base.1.passes)) (F.budget _) (y _) (first _) (blank _) (· = B.secrets y _) (admits _)
      ⟨u.1, fun m => ⟨fun l => (congrFun ((Troupe.Band.lives_marks ..).2.2 m) l).mpr, u.2.1 m⟩, fun h => (u.2.2 h).imp_right fun k μ r => (k _ r).imp (fun v z => v fun y => bne_iff_ne.1 y z) fun v z => v (bne_iff_ne.2 z) _⟩ }
set_option maxHeartbeats 800000 in
theorem shows (z first' blank' h w) : let D := B.plan tree tries admits y first blank
    ((B.fleet z first').further (tries · false) blank' (B.secrets z) (draws (B.treed tree tries admits y first blank) (fun e => (B.carry e).2.2) w)).run h =
      ((D.further (fun e => z (F.split e).1) w).run h).map fun files i t => files (F.find i 0).1 (Fin.cast (B.plan_tries tree tries admits y first blank i).symm t) := by
  intro D
  have zero i := (lived admits y first blank ready).counts i 0 (Nat.zero_le _)
  have sub := Kits.each_sub (h := h) (fun e => each fun _ : Fin (D.tries e) => ((B.sites admits y first blank).life e).honest.sample.bind fun r =>
    (((B.sites admits y first blank).life e).made (z (F.split e).1) (w.1 ∘ D.kits.of e) (D.join (w.2 e).1 r)).asExperimentStep.bind fun y => .done y.files) (fun i => (F.find i 0).1) fun i j e => (F.find i 0).2.symm.trans ((congrArg (fun e => (F.split e).1) e).trans (F.find j 0).2)
  refine (Star.each_map (h := h) (fun i (a : Fin (D.tries (F.find i 0).1) → List ProofFiles) t => a (Fin.cast (B.plan_tries tree tries admits y first blank i).symm t)) fun i => ?_).trans (by rw [← sub, PMF.map_comp]; rfl)
  have c := B.plan_tries tree tries admits y first blank i; have n := zero i
  suffices k : ∀ e : {e // (F.split e).1 = i}, (F.split e).2.1 = 0 → ∀ {a b} (c : b = a), (each fun _ : Fin a => (outset (((B i).member (z i)).node (F.L i) (first' i) (blank' i) (2 ^ 26) (F.budget i)) ((B i).secret (z i))
      ((F.C i).retried ((F.C i).written F.size (w.1 ∘ fun c => tree (F.base i c)) (e.2 ▸ (B.carry e.1).2.2 (w.2 e.1).1)))).bind fun y => .done y.2.1).run h = ((each fun _ : Fin b => ((B.sites admits y first blank).life e.1).honest.sample.bind fun r =>
      (((B.sites admits y first blank).life e.1).made (z (F.split e.1).1) (w.1 ∘ D.kits.of e.1) (D.join (w.2 e.1).1 r)).asExperimentStep.bind fun y => .done y.files).run h).map fun a t => a (Fin.cast c.symm t) from k _ n c
  rintro ⟨e, rfl⟩ no _ _ rfl
  exact Star.each_map (fun _ => id) fun _ => ((B _).lives_again F.size (F.L _) (F.K _) (F.first _) (admits _) (2 ^ 26) (((ready y).steady (F.split e).1).1.imp (·.one.base.1.passes) (·.one.base.1.passes)) (F.budget _) _ (bne_eq_false_iff_eq.2 no) (z _) (first' _) (blank' _) h _ (w.2 e).1).trans (PMF.map_id _).symm
variable {tree} (trees : F.Trees tree)
include trees
theorem tiedOn {z} (k : B.Tied z) (g : B.OnTrees tree z) : (B.plan tree tries admits y first blank).Tied fun e => z (F.split e).1 := ⟨tied admits y first blank ready k, fun j t f => by
  obtain ⟨-, a, b, d⟩ := trees.same j
  let S := B.sites admits y first blank; let rows i c s := ((B i).member (z i)).rows c ((B i).secret (z i)) s
  have one j : let u := S.maker j; (S.life u.1).word u.2 (z (F.split u.1).1) t ((S.life u.1).pieces.map f) = (F.stampOf j).word t (rows (F.owner j).1 (F.owner j).2 ((F.C (F.owner j).1).S.index.pieces.map f)) :=
    have at' (i c) (e : {e // (F.split e).1 = i}) : (S.life e.1).word c (z (F.split e.1).1) t ((S.life e.1).pieces.map f) = ((F.C i).stamp c).word t (rows i c ((F.C i).S.index.pieces.map f)) := by
      obtain ⟨e, rfl⟩ := e; exact (congrArg (fun l : List Bytes => (S.life e).word c _ t (l.map f)) (form admits y first blank e c).2.1.1).trans (word admits y first blank ready e c _ t _).1
    at' _ _ (F.find (F.owner j).1 0)
  refine (one j).trans (Eq.trans ?_ (one (tree j)).symm)
  refine (Stamp.word_eq b ..).trans (congrArg _ ((g j _).trans ?_))
  rw [← a]; generalize (F.owner j).2 = c at d ⊢; cases c; exacts [by simp only [rows, Troupe.rows, cond_false], by rw [d rfl]]⟩
omit ready trees in
theorem few_lists (τ j) : #((B.plan tree tries admits y first blank).lists τ j).flatten.toFinset ≤ ∑ i, ∑ c with tree (F.base i c) = j, ((tries i false + 1) * (F.C i).points false c + (F.budget i).links * ((tries i true + 1) * (F.C i).points true c)) := by
  let D := B.plan tree tries admits y first blank; let S := B.sites admits y first blank
  refine (card_le_card (t := (univ.filter fun q : D.Tie => tree (F.base (F.split q.1.1).1 q.2) = j).biUnion fun q => ((S.life q.1.1).asked q.2 (τ q)).flatten.toFinset) fun y m => ?_).trans
    (card_biUnion_le.trans ((sum_le_sum (g := fun q : D.Tie => (F.C (F.split q.1.1).1).points ((F.split q.1.1).2.1 != 0) q.2) fun q _ => (Troupe.lives_form ((B _).member (B.blanks _)) F.size (F.L _) (F.K _) (F.first _) (B.secrets B.blanks _) (2 ^ 26) (F.budget _).batches _ q.2).2.2.2 _).trans_eq ?_))
  · obtain ⟨l, u, v⟩ := List.mem_flatten.1 (List.mem_toFinset.1 m); obtain ⟨q, -, w⟩ := List.mem_flatMap.1 u
    split at w; swap; · cases w
    exact mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_univ _, ‹_›⟩, List.mem_toFinset.2 (List.mem_flatten.2 ⟨l, w, v⟩)⟩
  rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_sigma]; simp only [sum_const, card_fin, smul_eq_mul]
  refine (F.split.sum_comp fun u => (tries u.1 (u.2.1 != 0) + 1) * ∑ c, if tree (F.base u.1 c) = j then (F.C u.1).points (u.2.1 != 0) c else 0).trans ((Fintype.sum_sigma _).trans (sum_congr rfl fun i _ => ?_))
  rw [Fin.sum_univ_succ, sum_filter]; simp [show ∀ a : ℕ, (a + 1 != 0) = true from fun _ => rfl]; split_ifs <;> ring
variable {y} (k : B.Tied y) (k' : B.Tied B.blanks) (g : B.OnTrees tree y) (g' : B.OnTrees tree B.blanks) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
  (room : ∀ j, ∑ i, ∑ c with tree (F.base i c) = j, ((tries i false + 1) * (F.C i).points false c + (F.budget i).links * ((tries i true + 1) * (F.C i).points true c)) ≤ (F.stampOf j).skip ∧ 2 * #(univ.filter (tree · = j)) + (F.stampOf j).skip ≤ (F.stampOf j).tail)
include k k' g g' size room in
theorem matchedOn : (B.plan tree tries admits y first blank).Matched fun e => y (F.split e).1 := fun τ z => by
  let rows z i c s := ((B i).member z).rows c ((B i).secret z) s; let D := B.plan tree tries admits y first blank
  let Z j := (univ.filter (tree · = j)).biUnion fun j' => ({samplePoints p (digestBytes (z j')) [0], samplePoints p (digestBytes (z j')) [1]} : Finset _)
  refine ⟨fun j s => let o := F.owner j; let S := F.stampOf j; Slot.shift S.tail S.skip S.len S.rows ((D.lists τ j).flatten.toFinset.image (S.points [·])) (Z j) (rows (y o.1) o.1 o.2 s) (rows (B.blanks o.1) o.1 o.2 s), fun e c => ?_⟩
  obtain ⟨a, b, d⟩ := (ready y).alike (F.split e).1 c; obtain ⟨-, a', b', d'⟩ := trees.same (F.base (F.split e).1 c)
  obtain ⟨⟨u, v, w⟩, -⟩ := Troupe.lives_word (C := (B _).member _) (L := F.L (F.split e).1) (K := F.K _) F.size (F.first _) (blank _) (2 ^ 26) 0 ((ready y).steady (F.split e).1).1.1 false c
  have few := And.intro ((few_lists tries admits y first blank τ _).trans (room (tree (F.base (F.split e).1 c))).1) (le_trans (Nat.add_le_add_right (show #(Z _) ≤ _ from card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun _ _ => card_le_two).trans_eq (mul_comm ..))) _) (room (tree (F.base (F.split e).1 c))).2)
  have along {z} (k : B.Tied z) (g : B.OnTrees tree z) (s) : let o := (F.owner (tree (F.base (F.split e).1 c))).1; rows (z (F.split e).1) (F.split e).1 c s = rows (z o) o c s := by
    have := g (F.base (F.split e).1 c) s; dsimp only at this; rw [show (F.owner (F.base (F.split e).1 c)).2 = c from a] at this; exact (k (F.split e).1 c s).trans this
  have r := along k g; have r' := along k' g'
  have mem : samplePoints p (digestBytes (z (F.base (F.split e).1 c))) [0] ∈ Z (tree (F.base (F.split e).1 c)) ∧ samplePoints p (digestBytes (z (F.base (F.split e).1 c))) [1] ∈ Z (tree (F.base (F.split e).1 c)) :=
    ⟨mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, rfl⟩, by simp⟩, mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, rfl⟩, by simp⟩⟩
  replace b : (F.C _).stamp c = F.stampOf (F.base (F.split e).1 c) := b.trans (by rw [stampOf]; exact congrArg _ a.symm)
  rw [← b] at b'; simp only [Stamp.mk.injEq] at b'; obtain ⟨-, b₁, b₂, b₃, -, b₄, b₅⟩ := b'
  rw [show D.tree = tree from rfl, show (B.sites admits y first blank).of e c = F.base (F.split e).1 c from rfl]
  change #(D.lists τ _).flatten.toFinset ≤ _ ∧ _ at few
  generalize D.lists τ = lists at few ⊢; generalize Z = Z at few mem ⊢
  dsimp only at a a' d d' r r'
  simp only [← a', a, ← b₁, ← b₂, ← b₃, ← b₄, ← b₅, ← r, ← r', (form admits y first blank _ c).2.1, word admits y first blank ready] at few ⊢
  refine ⟨fun g => ?_, fun s t => (Stamp.keptAll _ t _ _ few u.1 v (w.trans (size ..))).imp_right (· _ mem.1 mem.2)⟩
  cases c; · simp only [rows, Troupe.rows, cond_false]
  erw [(F.find _ 0).2, d rfl, d' a]
variable {admits} (met : ∀ i, (B i).Met (admits i)) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
    (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns)
    (pads : ∀ i, let room (C : Troupe p (F.I i)) m := m = 0 ∨ ∀ c, (C.S.toPair.side c).Tries (C.S.plansOf C.H c).viewOnce m; room (F.C i) (tries i false) ∧ room ((F.C i).atLink (F.L i) (F.K i)) (tries i true))
include k' g' size met work serves only pads
theorem goodOn {places rounds : Fin F.m → ℕ} (wide : ∀ i, let H := (F.C i).H; H.opens ≤ places i ∧ places i * rounds i ≤ H.opens * H.serves ∧ (F.budget i).batches ≤ rounds i) :
    ∃ r : _ → ℕ, Nonempty ((B.plan tree tries admits y first blank).Good (fun e => ⟨places (F.split e).1, rounds (F.split e).1, r e, 1 / 2 ^ 180, 1 / 2 ^ 381⟩) ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) := by
  obtain ⟨_, _, _, ⟨good⟩⟩ := good (y := y) first blank ready k' size met work serves only
  let D := B.plan tree tries admits y first blank; let S := B.sites admits y first blank
  have life e : ∃ r, Nonempty ((S.life e).Good ⟨places (F.split e).1, rounds (F.split e).1, r, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) ∧ Nonempty (Again.Retry (S.life e) (D.graft e) ⟨places (F.split e).1, rounds (F.split e).1, r, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ (D.tries e)) := by
    obtain ⟨-, q, w⟩ := (ready y).steady (F.split e).1; obtain ⟨u, v⟩ := ready.steady (F.split e).1
    show ∃ r, Nonempty (Life.Good ((B _).lives _ _ _ _ _ _ _ ((F.split e).2.1 != 0)) _ _ _ _ _) ∧ Nonempty (Again.Retry ((B _).lives _ _ _ _ _ _ _ ((F.split e).2.1 != 0)) ((B _).graftAt _ _ _ _ _ _ _ ((F.split e).2.1 != 0)) _ (tries _ ((F.split e).2.1 != 0)))
    generalize ((F.split e).2.1 != 0) = link; cases link
    · exact ⟨_, (u.lifeGood (link := false) (trees := 2 ^ 26) (met _) (by norm_num) (by norm_num) (work _) w.1 (serves _).1 (size _) (only _)).map (·.eased (wide _).1 (wide _).2.1 (wide _).2.2),
        (u.retry (link := false) (trees := 2 ^ 26) (met _) (by norm_num) le_rfl (work _) w.1 (serves _).1 (size _) (only _) (pads _).1).map (·.eased (wide _).2.1)⟩
    · exact ⟨_, (v.lifeGood (link := true) (trees := 2 ^ 26) (met _) (by norm_num) (by norm_num) (work _) w.2 (serves _).1 (fun | false => size _ false | true => size _ true) fun | false => ((of_decide_eq_true q).2 false).2 | true => ((of_decide_eq_true q).2 true).2).map (·.eased (wide _).1 (wide _).2.1 (wide _).2.2),
        (v.retry (link := true) (trees := 2 ^ 26) (met _) (by norm_num) le_rfl (work _) w.2 (serves _).1 (fun | false => size _ false | true => size _ true) (fun | false => ((of_decide_eq_true q).2 false).2 | true => ((of_decide_eq_true q).2 true).2) (pads _).2).map (·.eased (wide _).2.1)⟩
  choose r life retry using life
  have shape j : (S.first j).anchor.2 = ((F.stampOf j).form (F.owner j).2).1 ∧ (S.first j).sampleFrame = (F.stampOf j).frame := by
    have := (form (B := B) admits y first blank (F.find (F.owner j).1 0).1 (F.owner j).2).1.1; rw [(F.find _ 0).2] at this
    exact ⟨congrArg (·.1) this, congrArg (·.2.2.1) this⟩
  exact ⟨r, ⟨⟨{ good with life e := (life e).some }, fun e => (retry e).some, fun j => ⟨(trees.same j).1, (shape j).1.trans (Eq.trans (congrArg (fun S : Stamp p => (S.form false).1) (trees.same j).2.2.1 :) (shape _).1.symm)⟩,
    fun i j e f => trees.frames i j e ((shape i).2.symm.trans (f.trans (shape j).2)), Eq.mp (congrArg D.Tied (funext fun e => (form admits y first blank e false).2.1.2.symm)) (tiedOn tries admits y first blank ready trees k' g')⟩⟩⟩
include k g room
omit trees k k' g g' size room met work serves only pads in
theorem service_on {Y} (more : (∀ i, (F.C i).S.Both (F.C i).H × Salts) → RandomizedOracleAlgorithm Y) : @Eq (Service (F.face.also Y)) (service (B.treed tree tries admits y first blank) more (B.secrets y))
    (service ((Bands.fleet (F := F.onTrees tree) B y first).narrowed blank (B.secrets y) admits) more (B.secrets y)) :=
  let node i := (((B i).member (y i)).node (F.L i) (first i) (blank i) (2 ^ 26) (F.budget i)).narrow (· = B.secrets y i) (admits i)
  let P (a : RandomizedOracleAlgorithm (Fin F.k → Master (Slot p F.size))) : Service (F.face.also Y) := Again.served a node (fun i μ => ((B i).member (y i)).written F.size (μ ∘ fun c => tree (F.base i c))) more (B.secrets y)
  have u : @Eq (Service (F.face.also Y)) (service (B.treed tree tries admits y first blank) more (B.secrets y)) (P (B.sites admits y first blank).masters) := Again.served_eq ..
  have v : @Eq (Service (F.face.also Y)) (service ((Bands.fleet (F := F.onTrees tree) B y first).narrowed blank (B.secrets y) admits) more (B.secrets y)) (P ((B.fleet y first).sites blank).masters) := Again.served_eq ..
  u.trans ((congrArg P (masters_eq admits y first blank ready)).trans v.symm)
end Bands
end Fleet
end KL
