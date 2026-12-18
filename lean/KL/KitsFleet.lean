-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsFleet.lean: services of several programs on common masters hide in one view, and begin as each does alone. -/
import KL.KitsTroupe
import KL.KitsTop
import KL.StarServe
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
set_option linter.auxLemma false
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Star
open RandomizedOracleAlgorithm (each)
theorem into_each {h} : ∀ {n} {α : Fin n → Type} {f : ∀ i, RandomizedOracleAlgorithm (α i)} {a : ∀ i, α i}, (∀ i, a i ∈ ((f i).run h).support) → a ∈ ((each f).run h).support
  | 0, _, _, _, _ => (PMF.mem_support_pure_iff ..).2 (funext finZeroElim)
  | _ + 1, _, _, a, m => into_bind (m 0) (into_bind (into_each fun i => m i.succ) ((PMF.mem_support_pure_iff ..).2 (Fin.cons_self_tail a).symm))
theorem published_eq {I : Interface} {W : World RandomizedOracleAlgorithm I} {sched h w} : ∀ (A : Adversary I) n v σ, w ∈ ((W.steps sched A n v σ).run h).support → w.published = v.published
  | .stop, _, _, _, m | .nextBatch _, 0, _, _, m => by cases (PMF.mem_support_pure_iff ..).1 m; rfl
  | .query _ next, n, _, _, m | .sample _ next, n, _, _, m | .askPart _ _ next, n, _, _, m => let ⟨_, _, m⟩ := mem_bind m; (published_eq (next _) n _ _ m :)
  | .nextBatch next, n + 1, v, _, m => by
    rw [World.steps] at m; split at m
    · cases (PMF.mem_support_pure_iff ..).1 m; rfl
    · exact let ⟨_, _, m⟩ := mem_bind m; (published_eq (next _) n _ _ m :)
theorem holds_after {n I} {M : Fin n → Type} {N} {draw : RandomizedOracleAlgorithm N} {s : ∀ i, Service (Interface.moded I (M i))} {a limits P} {Q : _ → Prop} (k : HoldsInEveryRun (Service.all s) limits P)
    (start : ∀ h, ∀ ν ∈ (draw.run h).support, ∀ y : ∀ i, _, (∀ i, y i ∈ ((a i ν).run h).support) → (∀ i, y i ∈ ((s i).start.run h).support) ∧ Q fun i => ((y i).1, (y i).2.1)) :
    HoldsInEveryRun (together draw s a) limits fun h v => P h v ∧ Q v.published := fun run h v m => by
  obtain ⟨_, u, m⟩ := mem_bind m; obtain ⟨ν, d, u'⟩ := mem_bind u; obtain ⟨y, u₀, rfl⟩ := mem_map_run u'
  obtain ⟨b, c⟩ := start h ν d y (mem_each u₀)
  exact ⟨k run h v (into_bind (into_bind (into_each b) ((PMF.mem_support_pure_iff ..).2 rfl)) (Eq.mp (congrArg (fun x : RandomizedOracleAlgorithm _ => v ∈ (x.run h).support) (steps_start (Service.all s).world ..)) m)), published_eq _ _ _ _ m ▸ c⟩
variable {R Tail : Type}
theorem commit_same {P P' : Committed ℕ Unit} (a : (P.anchor.2, P.sampleLabel, P.sampleFrame, P.answerLength, P.frame) = (P'.anchor.2, P'.sampleLabel, P'.sampleFrame, P'.answerLength, P'.frame))
    (b : P.publicFiles = [] ∧ P.sealTree = 0) (c : P'.publicFiles = [] ∧ P'.sealTree = 0) {w w'} (e : w = w') (μ : Master Tail) (l l' σ σ' h) :
    ((filled P).salted.commit l () (w, μ.onto σ)).evaluate h = ((filled P').salted.commit l' () (w', μ.onto σ')).evaluate h := by
  simp only [Prod.mk.injEq] at a
  unfold Committed.commit Committed.sealLeaf Committed.point Committed.sealShape Committed.commitment Committed.fileHashes
  simp only [a, b, c, e, evaluate_bind, Master.onto, if_true]
abbrev Life.narrow (A : Life R Tail) (V : A.Secrets → Prop) (admits : A.T.Mode → List ClientRequest → Prop) : Life R Tail := { A with bare := { A.bare with Valid := V }, admits }
abbrev Sites.narrow (S : Sites R Tail) (V : ∀ i, (S.node i).Secrets → Prop) (admits : ∀ i, (S.node i).T.Mode → List ClientRequest → Prop) (V' : ∀ e, (S.life e).Secrets → Prop) (admits' : ∀ e, (S.life e).T.Mode → List ClientRequest → Prop) : Sites R Tail :=
  { S with node i := (S.node i).narrow (V i) (admits i), life e := (S.life e).narrow (V' e) (admits' e) }
theorem Sites.narrow_program [Fintype Tail] [Nonempty Tail] (S : Sites R Tail) (V a V' a') : (S.narrow V a V' a').program = S.program := by
  delta Sites.program Kits.program; delta Life.program; delta Node.program Life.draft; delta Node.turn Node.bitCheck; delta Node.turn.match_1 Node.bitCheck.match_1 Node.bitCheck.match_3 Life.program.match_1; rfl
end FlashProve.Compiler.Kits
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits
open _root_.KL.Guarded (sides)
variable {p : ℕ} [Big p]
/-- All that fixes a master beside its rows. -/
structure Stamp (p : ℕ) where
  (n len rows tail : ℕ)
  frame : Bytes
  points : List ℕ → ZMod p
  skip : ℕ
namespace Stamp
variable (S : Stamp p) {N} (t : Slot p N) (w : List ℕ → ZMod p)
def word := column S.rows (encoded S.n S.len S.rows S.points (joined S.tail S.len S.rows (t.leaf S.tail S.rows) w))
def code : Code := { n := S.n, len := S.len, e := 0, slack := 0, skip := S.skip }
def answer (z : Bytes) := writeLeaf [1, S.rows - 1] (answersF S.code S.rows (samplePoints p z) (joined S.tail S.len S.rows (t.leaf S.tail S.rows) w))
def form (c : Bool) := (Iop.Size.tree ⟨S.n, 16 * S.rows⟩ (.salted 1 false, false), bif c then "sample2" else "sample", S.frame, 32 * S.rows, S.frame)
def reach : ℕ := S.code.reach S.tail
def shift (places : List ℕ) (z : Bytes) (w v : List ℕ → ZMod p) : Equiv.Perm (Slot p N) := Slot.shift S.tail S.skip S.len S.rows (places.toFinset.image (S.points [·])) {samplePoints p z [0], samplePoints p z [1]} w v
theorem kept {places z v} (few : #(List.toFinset places) + 2 ≤ S.reach) (a : S.tail < S.len ∧ (S.skip = 0 ∨ S.skip + 2 ≤ S.tail)) (b : 0 < S.rows) (c : S.tail * S.rows ≤ N) :
    (∀ place ∈ places, S.word t w place = S.word (S.shift places z w v t) v place) ∧ S.answer t w z = S.answer (S.shift places z w v t) v z := by
  have one := card_image_le (s := places.toFinset) (f := (S.points [·]))
  have two := card_le_two (a := samplePoints p z [0]) (b := samplePoints p z [1])
  have both := card_union_le (places.toFinset.image (S.points [·])) {samplePoints p z [0], samplePoints p z [1]}
  replace few : S.skip = 0 ∧ #(places.toFinset.image (S.points [·]) ∪ {samplePoints p z [0], samplePoints p z [1]}) ≤ S.tail ∨
      #(places.toFinset.image (S.points [·])) ≤ S.skip ∧ #({samplePoints p z [0], samplePoints p z [1]} : Finset _) + S.skip ≤ S.tail := by
    simp only [reach, Code.reach, code] at few; split at few <;> omega
  unfold word answer KL.column shift
  refine ⟨fun place m => writeLeaf_congr fun l _ => ite_congr rfl (fun within => ?_) fun _ => rfl, writeLeaf_congr fun l m => ite_congr rfl (fun _ => ?_) fun _ => rfl⟩
  · obtain ⟨_, -, r, hr, ⟨⟩⟩ := In.two within
    exact (CodesKit.pastF_zero ..).symm.trans ((Slot.kept t few a.1 c (by omega) (.inl ⟨rfl, mem_image_of_mem _ (List.mem_toFinset.2 m)⟩)).trans (CodesKit.pastF_zero ..))
  obtain ⟨i, hi, _, _, rfl⟩ := In.two m
  refine Slot.kept t few a.1 c (by omega) (.inr ⟨rfl, ?_⟩)
  interval_cases i <;> simp
end Stamp
namespace Troupe
variable {I : Type} (C : Troupe p I) (N : ℕ) (L : PairLinks) (K : I → PairLinks) (first : C.Mode) (blank : C.Secrets) (trees batches : ℕ)
def stamp (c : Bool) : Stamp p := let R := bif c then C.S.safe else C.S.model; ⟨R.code.n, R.code.len, R.rows, R.tail, R.frame, domLeaf R.toGround, R.code.skip⟩
def rows (c : Bool) (x : C.Secrets) (s : List Bytes) := bif c then (C.W.load s x).2.1 else x.1.1
def points (link c : Bool) : ℕ := asked (bif link then (C.S.toPair.side c).link false else (C.S.toPair.side c).offline false).moves KL.given
def lives : Bool → Life ℕ (Slot p N)
  | false => C.life N first blank (fun _ => True) (fun _ _ => True) trees batches false
  | true => (C.atLink L K).life N first blank (fun _ => True) (fun _ _ => True) trees batches true
def carried : ∀ link, let A := C.lives N L K first blank trees batches link; (C.Mode ≃ A.T.Mode) × (C.Secrets → A.Secrets) × (A.types.Randomness → C.S.Both C.H × Salts)
  | false | true => (.refl _, id, id)
theorem lives_form (link c) : let A := C.lives N L K first blank trees batches link; let P := A.part c
    ((P.anchor.2, P.sampleLabel, P.sampleFrame, P.answerLength, P.frame) = (C.stamp c).form c ∧ P.publicFiles = [] ∧ P.sealTree = 0) ∧ (A.pieces = C.S.index.pieces ∧ A.bare.blank = (C.carried N L K first blank trees batches link).2.1 blank) ∧
    (P.label ∈ ["weights", "link", "safeguard", "link2"] ∧ ∀ m, (A.Q m).label = "batch") ∧ ∀ τ, #(A.asked c τ).flatten.toFinset ≤ C.points link c := by
  have k (R : System p) τ := (card_le_card fun _ m => (R.mem_askedOnce.1 (List.mem_toFinset.1 m)).1).trans (R.openedOnce_le τ)
  cases link <;> cases c <;> exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨by simp [lives, life, forget, Iop.Scheme.dress], fun _ => rfl⟩, k _⟩
variable {C L K} {w b n g ε}
theorem lives_run (yes : C.S.passes ∧ (Spun.atLink C.S).passes) (budget : LinkBudget) (x link V a V' a') : let A := (C.node L first blank trees budget).narrow V a; let B := (C.lives N L K first blank trees budget.batches link).narrow V' a'
    let f := C.carried N L K first blank trees budget.batches link; B.batches = budget.batches ∧ (∀ m l, A.told x ⟨m, l⟩ = B.told (f.2.1 x) ⟨f.1 m, l⟩) ∧ ∀ h,
    (A.honest.sample.run h = (B.honest.sample.run h).map f.2.2 ∧ A.later.draw.run h = (B.honest.sample.run h).map f.2.2) ∧ ∀ μ r, let kept := (B.made (f.2.1 x) μ r).evaluate h
    (¬link → let ρ := C.written N μ (f.2.2 r); (A.honest.release A.honest.first x ρ).evaluate h = (kept.2.1.commitment, kept.files) ∧ ∀ m l, (once A x none ρ m l).run h = (B.once (f.2.1 x) (r, kept) (f.1 m) l).run h) ∧
    (link → ∀ k ρ, let ρ := C.written N μ ρ; ((renewal A x ρ k (f.2.2 r)).evaluate h).2 = kept.files ∧ ∀ m l, (once A x (some (k, f.2.2 r)) ρ m l).run h = (B.once (f.2.1 x) (r, kept) (f.1 m) l).run h) := by
  cases link <;> refine ⟨rfl, fun _ _ => rfl, fun h => ⟨⟨(PMF.map_id _).symm, (PMF.map_id _).symm⟩, fun μ r => ?_⟩⟩
  exacts [⟨fun _ => first_life (V := V) (admits := a) (batches := budget.batches) L budget h x μ r yes.1, nofun⟩, ⟨fun n => absurd rfl n, fun _ => later_life (V := V) (admits := a) (batches := budget.batches) L K budget h x μ r yes.2⟩]
theorem lives_word (k : C.Steady w b n g ε) (link c) : let A := C.lives N L K first blank trees batches link; let S := C.stamp c
    ((S.tail < S.len ∧ (S.skip = 0 ∨ S.skip + 2 ≤ S.tail)) ∧ 0 < S.rows ∧ S.tail * S.rows ≤ (C.S.plansOf C.H c).size) ∧ ∀ x t s, let y := (C.carried N L K first blank trees batches link).2.1 x
    A.word c y t s = S.word t (C.rows c x s) ∧ A.answer c y t s = S.answer t (C.rows c x s) := by
  have yes := sides k.one.base.1.passes; have plans := k.one.sides
  have one {R : System p} {H : Plans} (a : R.accepts) (b : H.accepts R.toPrograms) : (R.tail < R.code.len ∧ (R.code.skip = 0 ∨ R.code.skip + 2 ≤ R.tail)) ∧ 0 < R.rows ∧ R.tail * R.rows ≤ H.size :=
    ⟨⟨(of_decide_eq_true a).2.1, H.pad_room b⟩, (of_decide_eq_true a).2.2.1, (of_decide_eq_true b).2.2.1⟩
  cases c
  · refine ⟨one yes.1 plans.1, fun x t s => ?_⟩
    unfold Stamp.word Stamp.answer; erw [← System.tail_eq yes.1 plans.1 t]; cases link <;> exact ⟨rfl, rfl⟩
  · refine ⟨one yes.2 plans.2, fun x t s => ?_⟩
    unfold Stamp.word Stamp.answer; erw [← System.tail_eq yes.2 plans.2 t]; cases link <;> exact ⟨rfl, rfl⟩
end Troupe
/-- Services with links, and the masters that their words stand on. -/
structure Fleet (p : ℕ) [Big p] where
  (m k size : ℕ)
  I : Fin m → Type
  C : ∀ i, Troupe p (I i)
  L : Fin m → PairLinks
  K : ∀ i, I i → PairLinks
  first : ∀ i, (C i).Mode
  budget : Fin m → LinkBudget
  base : Fin m → Bool → Fin k
  owner : Fin k → Fin m × Bool
namespace Fleet
variable (F : Fleet p)
abbrev Secrets : Type := ∀ i, (F.C i).Secrets
abbrev split := (finSigmaFinEquiv (n := fun i => (F.budget i).links + 1)).symm
def find (i : Fin F.m) (k : ℕ) : {e // (F.split e).1 = i} := ⟨F.split.symm ⟨i, min k (F.budget i).links, Nat.lt_succ_of_le (min_le_right ..)⟩, congrArg Sigma.fst (Equiv.apply_symm_apply ..)⟩
variable (blank : F.Secrets)
abbrev carry (e) := let i := (F.split e).1; (F.C i).carried F.size (F.L i) (F.K i) (F.first i) (blank i) (2 ^ 26) (F.budget i).batches ((F.split e).2.1 != 0)
def sites : Sites ℕ (Slot p F.size) :=
  { n := _, k := F.k, m := F.m, site e := (F.split e).1, number e := (F.split e).2, find := F.find, of e := F.base (F.split e).1, maker j := (F.find (F.owner j).1 0, (F.owner j).2)
    life e := let i := (F.split e).1; (F.C i).lives F.size (F.L i) (F.K i) (F.first i) (blank i) (2 ^ 26) (F.budget i).batches ((F.split e).2.1 != 0)
    node i := (F.C i).node (F.L i) (F.first i) (blank i) (2 ^ 26) (F.budget i), write i μ := (F.C i).written F.size (μ ∘ F.base i), mode e := (F.carry blank e).1 }
def Tied (x : F.Secrets) : Prop := ∀ i c s, let o := (F.owner (F.base i c)).1; (F.C i).rows c (x i) s = (F.C o).rows c (x o) s
structure Ready : Prop where
  steady : ∀ i, let C := F.C i; (C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.atLink (F.L i) (F.K i)).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) ∧
    (F.L i).passes C.S.toPair C.H ∧ C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48
  owns : ∀ j, F.base (F.owner j).1 (F.owner j).2 = j
  alike : ∀ i c, let o := F.owner (F.base i c); o.2 = c ∧ (F.C i).stamp c = (F.C o.1).stamp c ∧ (c → (F.C i).S.index.pieces = (F.C o.1).S.index.pieces)
variable {F} (ready : F.Ready)
include ready
theorem tied {x} (k : F.Tied x) : (F.sites blank).Tied fun e => (F.carry blank e).2.1 (x _) := fun e c t g => by
  obtain ⟨a, b, d⟩ := ready.alike (F.split e).1 c; have r := k (F.split e).1 c
  simp only [sites, a]
  generalize F.find _ 0 = o; obtain ⟨o, u⟩ := o; rw [← u] at b d r
  simp only [(Troupe.lives_word _ _ _ _ _ (ready.steady _).1.1 _ c).2, (Troupe.lives_form _ _ _ _ _ _ _ _ _ c).2.1.1, b, r]
  cases c; exacts [⟨rfl, rfl⟩, by rw [d rfl]; exact ⟨rfl, rfl⟩]
theorem same (e c) : let P := ((F.sites blank).life e).part c; let P' := (F.sites blank).first (F.base (F.split e).1 c)
    (P.anchor.2, P.sampleLabel, P.sampleFrame, P.answerLength, P.frame) = (P'.anchor.2, P'.sampleLabel, P'.sampleFrame, P'.answerLength, P'.frame) := by
  obtain ⟨a, b, -⟩ := ready.alike (F.split e).1 c
  refine (Troupe.lives_form ..).1.1.trans (Eq.trans ?_ (Troupe.lives_form ..).1.1.symm)
  simp only [sites, a, b]; rw [(F.find _ 0).2]
def lived (x : F.Secrets) (V a V' a') (fit : ∀ e m l, a _ m l → a' e ((F.carry blank e).1 m) l) : ((F.sites blank).narrow V a V' a').Lives x fun e => (F.carry blank e).2.1 (x _) where
  first e := (F.carry blank e).2.2
  fresh e := (F.carry blank e).2.2
  counts i k le := (congrArg (·.2.1) (F.split.apply_symm_apply _)).trans (min_eq_left le)
  only e := F.split.symm_apply_eq.2 (congrArg (Sigma.mk _) (Fin.ext (min_eq_left (Nat.le_of_lt_succ (F.split e).2.2))))
  each e := have u := Troupe.lives_run (K := F.K _) F.size (F.first _) (blank _) (2 ^ 26) ((ready.steady (F.split e).1).1.imp (·.one.base.1.passes) (·.one.base.1.passes)) (F.budget _) (x _) _ (V _) (a _) (V' e) (a' e)
    ⟨u.1, fun m => ⟨fit e m, u.2.1 m⟩, fun h => (u.2.2 h).imp_right fun k μ r => (k _ r).imp (fun v z => v fun y => bne_iff_ne.1 y z) fun v z => v (bne_iff_ne.2 z) _⟩
theorem masters_eq : (F.sites blank).masters = .each fun j => master _ ((F.C (F.owner j).1).stamp (F.owner j).2).n := congrArg _ (funext fun j => congrArg _ <|
  (congrArg (·.1.leaves) (Troupe.lives_form ..).1.1).trans (by simp only [sites]; rw [(F.find _ 0).2]; rfl))
/-- Each begins as it may alone, and words on one master have one ID. -/
theorem begins {x} (k : F.Tied x) (h) : let S := F.sites blank; ∀ μ ∈ (S.masters.run h).support, ∀ y : ∀ i, _, (∀ i, y i ∈ ((outset (S.node i) (x i) (S.write i μ)).run h).support) →
    (∀ i, y i ∈ (((S.node i).service (x i)).start.run h).support) ∧ ∃ id : Fin F.k → Commitment, ∀ i, (y i).1 = id (F.base i false) ∧ (y i).2.1.map (·.safeguardCommitment) = [id (F.base i true)] := by
  intro S μ d y m
  refine ⟨fun i => ?_, fun j => let u := S.maker j; let A := S.life u.1; let s := (drawString A.pieces).evaluate h
    ((filled (A.part u.2)).salted.commit A.pieces () ((A.prover u.2 ((F.carry blank _).2.1 (x _)) (μ j).1 A.any.1.1 s).salted ((μ j).onto default)).randomness).evaluate h, fun i => ?_⟩ <;>
    obtain ⟨r, u, v⟩ := mem_bind (m i) <;> obtain ⟨z, w, v⟩ := mem_map_run v <;> rw [v]
  · refine into_bind (into_bind (into_bind (Troupe.written_drawn h (μ ∘ F.base i) r (ready.steady i).1.1.one.base.1.passes (by norm_num) (fun c => ?_) u) (into_bind w ((PMF.mem_support_pure_iff ..).2 rfl))) ((PMF.mem_support_pure_iff ..).2 rfl)) ((PMF.mem_support_pure_iff ..).2 rfl)
    have := Star.mem_each (masters_eq blank ready ▸ d) (F.base i c)
    simp only [(ready.alike i c).1, ← (ready.alike i c).2.1] at this; cases c <;> exact this
  let L := lived blank ready x (fun _ _ => True) (fun _ _ _ => True) (fun _ _ => True) (fun _ _ _ => True) fun _ _ _ => id
  obtain ⟨e, rfl, zero⟩ : ∃ e, (F.split e).1 = i ∧ S.number e = 0 := ⟨_, (F.find i 0).2, L.counts i 0 (Nat.zero_le _)⟩
  have each := (L.each e).2.2 h
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (each.1.1 ▸ u)
  rw [run_step, PMF.mem_support_pure_iff] at w
  have str l : (drawString l).evaluate h = l.map fun x => (Compiler.hash (tagged 11 x)).evaluate h := evaluate_mapM ..
  rw [w]; erw [((each.2 μ r).1 zero).1]
  simp only [Life.made, Life.Kept.files, evaluate_bind, evaluate_pure, List.map_singleton, List.cons.injEq, and_true]
  constructor <;> refine (Committed.release_commitment ..).trans (commit_same (same blank ready e _) (Troupe.lives_form ..).1.2 (Troupe.lives_form ..).1.2 ?_ ..) <;> rw [str, str] <;> exact Prod.ext (tied blank ready k e ..).1 (tied blank ready k e ..).2
variable {blank} {x : F.Secrets} (k : F.Tied x) (k' : F.Tied blank) (size : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size)
  (room : ∀ j, ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) + 2 ≤ ((F.C (F.owner j).1).stamp (F.owner j).2).reach)
include k k' size room
omit ready k k' size room in
theorem few_places (τ j) : #((F.sites blank).lists τ j).flatten.toFinset ≤ ∑ i, ∑ c with F.base i c = j, ((F.C i).points false c + (F.budget i).links * (F.C i).points true c) := by
  refine (card_le_card (t := univ.biUnion fun e => (univ.filter (F.base (F.split e).1 · = j)).biUnion fun c => (((F.sites blank).life e).asked c (τ e c)).flatten.toFinset) fun y m => ?_).trans
    (card_biUnion_le.trans ((sum_le_sum fun e _ => card_biUnion_le.trans (sum_le_sum fun c _ => (Troupe.lives_form ..).2.2.2 _)).trans_eq ?_))
  · obtain ⟨l, u, v⟩ := List.mem_flatten.1 (List.mem_toFinset.1 m); obtain ⟨e, -, w⟩ := List.mem_flatMap.1 u
    split at w; swap; · cases w
    exact mem_biUnion.2 ⟨e.1, mem_univ _, mem_biUnion.2 ⟨e.2, mem_filter.2 ⟨mem_univ _, ‹_›⟩, List.mem_toFinset.2 (List.mem_flatten.2 ⟨l, w, v⟩)⟩⟩
  refine (F.split.sum_comp fun u => ∑ c with F.base u.1 c = j, (F.C u.1).points (u.2.1 != 0) c).trans ((Fintype.sum_sigma _).trans (sum_congr rfl fun i _ => ?_))
  refine (sum_comm (t := univ.filter (F.base i · = j))).trans (sum_congr rfl fun c _ => ?_)
  rw [Fin.sum_univ_succ]; simp [show ∀ a : ℕ, (a + 1 != 0) = true from fun _ => rfl]
theorem matched : (F.sites blank).Matched fun e => (F.carry blank e).2.1 (x _) := fun τ z => by
  refine ⟨fun j s => let o := F.owner j; ((F.C o.1).stamp o.2).shift ((F.sites blank).lists τ j).flatten (digestBytes (z j)) ((F.C o.1).rows o.2 (x _) s) ((F.C o.1).rows o.2 (blank _) s), fun e c => ?_⟩
  obtain ⟨a, b, d⟩ := ready.alike (F.split e).1 c; obtain ⟨⟨u, v, w⟩, word⟩ := Troupe.lives_word (L := F.L _) (K := F.K _) F.size (F.first _) (blank _) (2 ^ 26) (F.budget _).batches (ready.steady (F.split e).1).1.1 ((F.split e).2.1 != 0) c
  have few := (Nat.add_le_add_right (few_places τ _) 2).trans (room (F.base (F.split e).1 c)); have r := k (F.split e).1 c; have r' := k' (F.split e).1 c
  generalize (F.sites blank).lists τ = lists at few ⊢
  dsimp only at r r'
  simp only [sites, a, ← b, ← r, ← r', (Troupe.lives_form _ _ _ _ _ _ _ _ _ c).2.1] at few ⊢
  refine ⟨fun g => ?_, fun s t => ?_⟩
  · cases c; exacts [by simp only [Troupe.rows, cond_false], by rw [(F.find _ 0).2, d rfl]]
  rw [(word ..).1, (word ..).1, (word ..).2, (word ..).2]
  exact Stamp.kept _ t _ few u v (w.trans (size ..))
theorem hides [Lifetime] {admits : ∀ i, (F.C i).Mode → List ClientRequest → Prop} (met : ∀ i m l, (admits i m l → (F.C i).Met (x i) m l) ∧ (F.C i).Met (blank i) m []) (work : ∀ i r c, effort (((F.C i).room r).online c) ≤ 2 ^ 53)
    (serves : ∀ i, (F.budget i).batches ≤ (F.C i).H.serves ∧ (F.budget i).batches ≤ 2 ^ 15) (only : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns) (few : (F.sites blank).n ≤ 2 ^ 16) :
    let S := F.sites blank; ZeroKnowledgeBy S.simulator (S.service x) (leakOfAll fun i => (S.node i).leak (x i)) (Limits.all (fun i => ((S.node i).narrow (· = x i) (admits i)).takes) Lifetime.turns (2 ^ 64) (2 ^ 64)) (S.n * Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 249) ∧
    S.program.Asks (2 ^ 68) (2 ^ 55) := by
  intro S
  let y e := (F.carry blank e).2.1 (x _); let a' e m := admits _ ((F.carry blank e).1.symm m)
  have life e : ∃ o s r, Nonempty (((S.life e).narrow (· = y e) (a' e)).Good ⟨o, s, r, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53)) := by
    obtain ⟨⟨u, v⟩, q, w⟩ := ready.steady (F.split e).1
    have met z m l : z = x _ ∧ admits (F.split e).1 m l ∨ z = blank _ ∧ l = [] → (F.C _).Met z m l := by rintro (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(met ..).1 a, (met _ _ []).2]
    simp only [S, sites, y, a', carry]; generalize ((F.split e).2.1 != 0) = link; cases link
    · exact ⟨_, _, _, u.lifeGood (link := false) (trees := 2 ^ 26) met (by norm_num) (by norm_num) (work _) w.1 (serves _).1 (size _) (only _)⟩
    · exact ⟨_, _, _, v.lifeGood (link := true) (trees := 2 ^ 26) met (by norm_num) (by norm_num) (work _) w.2 (serves _).1 (fun | false => size _ false | true => size _ true) fun | false => ((of_decide_eq_true q).2 false).2 | true => ((of_decide_eq_true q).2 true).2⟩
  choose o s r life using life
  have form e c := Troupe.lives_form (F.C (F.split e).1) F.size (F.L (F.split e).1) (F.K _) (F.first _) (blank _) (2 ^ 26) (F.budget (F.split e).1).batches ((F.split e).2.1 != 0) c
  let T := S.narrow (fun i => (· = x i)) admits (fun e => (· = y e)) a'
  have L := lived blank ready x (fun i => (· = x i)) admits (fun e => (· = y e)) a' fun e m l u => by simpa [a'] using u
  have good : T.Good _ _ _ _ _ := ⟨fun e => (life e).some, fun j => (congrArg (F.base · _) (F.find _ 0).2).trans (ready.owns j), fun e u => Bool.noConfusion ((ready.alike _ false).1.symm.trans ((congrArg (F.owner · |>.2) u).trans (ready.alike _ true).1)),
    fun e c => by have := same blank ready e c; simp only [Prod.mk.injEq] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩, fun e c e' c' m => by
      have u e c : (((S.life e).part c).sampleLabel) = bif c then "sample2" else "sample" := congrArg (·.2.1) (form e c).1.1
      have v : ((T.life e).part c).label ∈ _ := (form e c).2.2.1.1
      dsimp only; erw [(form e' c).2.2.1.2 m, u, u]; generalize ((T.life e).part c).label = l at v ⊢; revert l
      cases c <;> cases c' <;> simp [Ride.Fit, innerLabels] <;> decide,
    Eq.mp (congrArg S.Tied (funext fun e => (form e false).2.1.2.symm)) (tied blank ready k')⟩
  rw [Sites.simulator, ← S.narrow_program (fun i => (· = x i)) admits (fun e => (· = y e)) a']
  exact ⟨Sites.hides L (Kits.hides good few (fun e => ⟨le_rfl, le_rfl, (L.each e).1.trans_le (serves _).2⟩) (fun _ => rfl) (tied blank ready k) (matched ready k k' size room) _),
    (Sites.program_asks good).imp (qb_mono _ · ((Nat.mul_le_mul_right _ few).trans (by norm_num))) fun u σ => (u σ).imp_left fun v _ _ _ => qb_mono _ (v _ _ _) (by norm_num [Kits.turn])⟩
end Fleet
end KL
