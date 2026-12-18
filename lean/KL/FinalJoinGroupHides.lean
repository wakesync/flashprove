-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinGroupHides.lean: statement 5 for branches under roots. After KL/YardRootsAcross, FinalJoinRootsGood and FinalJoinRootsHides. -/
import KL.FinalJoinGroup
import KL.FinalJoinRootsHides
import KL.YardsCount
set_option linter.auxLemma false
noncomputable section
namespace FlashProve.Compiler.Yards.Roots
open Function VerifiableInference Ride
theorem alike {Report n} {V Tail : Fin n → Type} {Y : ∀ j, Yard (V j) Report (Tail j)} {R : Roots Y} (s : R.Secrets) {Own : ∀ j, (Y j).Site → Type} (c : ∀ j, Service (Y j).face) (ground : ∀ j, (c j).State → (Y j).Ground (Own j)) (other : ∀ j, (c j).State → (Y j).face.Mode → List ClientRequest → RandomizedOracleAlgorithm ((Y j).face.BatchFile × (ℕ → (Y j).face.Package) × (c j).State)) {admits b q p} (run : Run R.face (Limits.all admits b q p)) (h)
    (Inv : ∀ j, (c j).State → Prop) (start : ∀ j, ∀ x ∈ ((c j).start.run h).support, Inv j x.2.2) (batch : ∀ j σ m l, admits j m l → Inv j σ → RandomizedOracleAlgorithm.run h (other j σ m l) = ((c j).batch σ m l).run h ∧ ∀ y ∈ (((c j).batch σ m l).run h).support, Inv j y.2.2)
    (part : ∀ j σ i a, Inv j σ → ∀ y ∈ (((c j).part σ i a).run h).support, Inv j y.2) :
    ((tied s (fun j => { c j with batch := other j }) ground).world.experiment run.scheduler run.adversary run.batchCount).run h = ((tied s c ground).world.experiment run.scheduler run.adversary run.batchCount).run h := by
  refine Keys.alike (tied s c ground) run h (tied s (fun j => { c j with batch := other j }) ground).batch (fun σ => ∀ j, Inv j (σ.1.1 j)) (fun _ m j => ?_) (fun σ m l ok z => have u := batch m.1 (σ.1.1 _) m.2 l ok (z _)
    ⟨(Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) u.1).trans (Ride.run_bind ..).symm))).trans (Ride.run_bind ..).symm), fun _ v j => ?_⟩) fun σ i _ z _ u j => ?_
  · obtain ⟨_, u, m⟩ := mem_bind m; obtain ⟨_, -, rfl⟩ := mem_map_run m; obtain ⟨y, u', rfl⟩ := mem_map_run u; exact start j _ (Star.mem_each u' j)
  · obtain ⟨_, y, v⟩ := mem_bind v; obtain ⟨_, -, rfl⟩ := mem_map_run v; obtain ⟨c, y', rfl⟩ := mem_map_run y; exact Star.keep (z j) fun _ => u.2 c y'
  obtain ⟨_, v, rfl⟩ := mem_map_run u
  simp only [Service.all] at v; cases e : σ.1.2[i]? <;> rw [e] at v; · obtain rfl := Proof.mem_done v; exact z j
  obtain ⟨y, w, rfl⟩ := mem_map_run v; exact Star.keep (z j) fun k => part _ _ _ _ k y w
def atop {Report n} {V Tail : Fin n → Type} {Y : ∀ j, Yard (V j) Report (Tail j)} {R : Roots Y} (s : R.Secrets) (any : ∀ j, (Y j).Print) (c : ∀ j, Star.Program (Y j).face (Option (List Bool × List ℕ)) (Option (List Report))) (U : ∀ j, (c j).State → Fin (Y j).size → (Y j).Print) :
    Star.Program R.face (Option (List Bool × List ℕ)) (Option (List Report)) := let A := Star.Program.all (I := lane Report) c
  { State := ((Fin R.k → List Bytes) × (Fin n → ℕ)) × A.State
    laid σ := A.laid σ.2
    start := A.start.bind fun a => (roots s).bind fun made => (RandomizedOracleAlgorithm.each fun e => tie s made e (Yard.wide (any _) (U _ (a.2.2.1 _)) (R.slot e))).bind fun F => .done (default, fun j => (made j).2.1, (F, fun _ => 0), a.2.2)
    batch σ move requests told := (A.batch σ.2 move requests told).bind fun z => .done ((z.1, due σ.1.1 σ.1.2 move.1 z.1), z.2.1, (σ.1.1, update σ.1.2 move.1 (σ.1.2 move.1 + (Yard.Roots.joins z.1).toNat)), z.2.2)
    part σ t a told := (A.part σ.2 t a told).bind fun z => .done (z.1, σ.1, z.2) }
end FlashProve.Compiler.Yards.Roots
namespace KL.Camp
open Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference FlashProve.Compiler.Keys
open scoped ENNReal Classical
variable {p k : ℕ} [Big p] {B : Fin k → Camp p} {admits : ∀ j, (B j).Admits} {w b n start : ℕ} {g ε : ℝ≥0∞} {O : ∀ j, (B j).Other} {x : ∀ j, (O j).Root × ∀ g, (O j).Safe g}
section
variable {B : Camp p} (O : B.Other) (x : O.Root × ∀ g, O.Safe g) (admits : B.Admits)
abbrev Other.Soil : Type := (O.duo x admits).Ground fun _ => List (ProofFiles × List Bytes × List ℕ)
abbrev Other.Turn : Type := O.Soil x admits → (O.duo x admits).face.Mode → List ClientRequest → RandomizedOracleAlgorithm ((O.duo x admits).face.BatchFile × (ℕ → (O.duo x admits).face.Package) × O.Soil x admits)
def Other.plain : O.Turn x admits := ((O.duo x admits).service (true, fun _ => true)).batch
def Other.honest (a : B.Admits) : O.Turn x admits := (((taking O).real a).service x).batch
def Other.shadow : O.Turn x admits := (((taking O).shade admits).service x).batch
abbrev Other.by (turn : O.Turn x admits) : Service (O.duo x admits).face := let c := (O.duo x admits).service (true, fun _ => true); ⟨O.Soil x admits, c.start, turn, c.part⟩
variable {O x admits}
theorem Other.step (r : ∀ i, ((taking O).C i).Steady w b n g ε) (firm : (taking O).Firm w start ε) (lends : (taking O).Lends) (met : ∀ i m l, admits i m l → ((taking O).C i).Met (O.mix i (x.1, x.2 _)) m l) (h) :
    let c := O.by x admits (O.plain x admits); ∃ Inv : O.Soil x admits → Prop, (∀ y ∈ (c.start.run h).support, Inv y.2.2) ∧ (∀ σ m l, (O.duo x admits).takes m l → Inv σ → (O.honest x admits (fun _ _ _ => True) σ m l).run h = (O.plain x admits σ m l).run h ∧ ∀ y ∈ ((O.plain x admits σ m l).run h).support, Inv y.2.2) ∧
      ∀ σ i a, Inv σ → ∀ y ∈ ((c.part σ i a).run h).support, Inv y.2 := by
  have u : O.plain x admits = O.shadow x admits := by delta Other.plain Other.shadow Yard.service Yard.Ground.turn Yard.Ground.turn.match_1 Yard.Ground.turn.match_3 Yard.Ground.turn.match_6 Yard.Ground.turn._sparseCasesOn_3; rfl
  have v : O.honest x admits (fun _ _ _ => True) = O.honest x admits admits := by delta Other.honest Yard.service Yard.Ground.turn Yard.Ground.turn.match_1 Yard.Ground.turn.match_3 Yard.Ground.turn.match_6 Yard.Ground.turn._sparseCasesOn_3; rfl
  have k := lends.step r firm met h
  intro c
  refine ⟨_, fun _ m => ?_, fun σ m l ok z => by rw [u, v]; exact k σ m l ((O.tells_eq x admits).2 ▸ ok) z, fun σ _ _ z _ u => by obtain rfl := Proof.mem_done u; exact z⟩
  obtain ⟨_, v, rfl⟩ := mem_map_run m; obtain ⟨_, -, rfl⟩ := mem_map_run v; exact fun _ => nofun
end
theorem Other.real_all {R : Yards.Roots (V := fun _ => ℕ) fun j => (O j).duo (x j) (admits j)} (s : R.Secrets) : Yards.Roots.service (Y := fun j => (taking (O j)).real fun _ _ _ => True) (R := { R with }) { s with } x =
    Yards.Roots.tied s (fun j => (O j).by (x j) (admits j) ((O j).honest (x j) (admits j) fun _ _ _ => True)) fun _ => id := by
  delta Yards.Roots.service Yards.Roots.tied Yards.Roots.after Yards.Roots.tie Yards.Roots.roots Lode.side Other.by Other.honest Service.all Yard.service; rfl
attribute [local irreducible] ZeroKnowledgeBy in
/-- As Other.simulatedRooted. -/
theorem Other.simulatedAll (r : ∀ j i, ((taking (O j)).C i).Steady w b n g ε) (firm : ∀ j, (taking (O j)).Firm w start ε) (lends : ∀ j, (taking (O j)).Lends) (met : ∀ j i m l, admits j i m l → ((taking (O j)).C i).Met ((O j).mix i ((x j).1, (x j).2 _)) m l) {t q a e}
    {R : Yards.Roots (V := fun _ => ℕ) fun j => (O j).duo (x j) (admits j)} (s : R.Secrets) (P : Star.Program R.face (Option (List Bool × List ℕ)) (Option (List ℕ))) (told) : let Y j := (O j).duo (x j) (admits j); let limits := Limits.all (fun j => (Y j).takes) t q a
    Star.Below (Yards.Roots.service s fun _ => (true, fun _ => true)).world (P.world told) limits e → ∀ S, S = Yards.Roots.service (Y := fun j => (taking (O j)).real fun _ _ _ => True) (R := { R with }) { s with } x →
      ZeroKnowledgeBy (I := R.face) (ServiceSimulator.extend (I := R.face) P.simulator (Star.same _).remembering) S (fun b => PMF.pure (told b)) limits e := by
  intro Y limits k S is
  obtain rfl := (is.trans (Other.real_all s)).symm
  refine Star.remembered fun run => Star.Program.lazy _ _ run ▸ Star.Below.near (fun run E => le_of_eq_of_le (congrArg (MeasureTheory.lintegral _) (funext fun h => congrArg (eventProbability · E) ?_)) (k run E)) run
  choose Inv u v w using fun j => Other.step (r j) (firm j) (lends j) (met j) h
  exact Yards.Roots.alike s (fun j => (O j).by (x j) (admits j) ((O j).plain (x j) (admits j))) (fun _ => id) (fun j => (O j).honest (x j) (admits j) fun _ _ _ => True) run h Inv u v w
theorem Other.early_any {B : Camp p} {O : B.Other} {x admits} (a : B.Admits) (any) : Yard.earlyProgram (O.duo x admits).blank any = Yard.earlyProgram (B.shade a).blank any := by
  have mk {S l s s' b b' t t'} (u : s = s') (v : b = b') (w : t = t') : (⟨S, l, s, b, t⟩ : Star.Program (B.shade a).face (Option (List Bool × List ℕ)) (Option (List ℕ))) = ⟨S, l, s', b', t'⟩ := by rw [u, v, w]
  refine mk ?_ ?_ ?_
  · have one link μ : (O.duo x admits).model.make B.trees (O.duo x admits).leaves link false μ = (B.shade a).model.make B.trees (B.shade a).leaves link (B.shade a).model.blank μ := by cases link <;> rfl
    have two : (O.duo x admits).prints false = (B.shade a).prints (B.shade a).model.blank := congrArg (RandomizedOracleAlgorithm.bind _) (funext fun μ => congrArg (RandomizedOracleAlgorithm.bind · _) (congrArg RandomizedOracleAlgorithm.each (funext fun e => one _ μ)))
    exact congrArg (RandomizedOracleAlgorithm.bind · _) two
  · delta Keys.fitting; delta Drafter.fit; delta Drafter.fit.match_1 Yard.Ground.turnWith Yard.Ground.turnWith.match_1 Yard.Ground.turnWith.match_3 Yard.Ground.turnWith.match_6 Yard.besides Yard.Ground.joining Yard.Ground.linking Yard.Ground.serving Yard.Ground.refusing Yard.Ground.passing Yard.wide
    try delta Yard.Ground.turnWith._sparseCasesOn_3
    try delta Yard.Ground.turn._sparseCasesOn_3
    rfl
  · delta Yard.program; delta Keys.opening; delta Keys.opening.match_1 Yard.program.match_1; rfl
theorem Other.program_all (a : ∀ j, (B j).Admits) {R : Yards.Roots (V := fun _ => ℕ) fun j => (O j).duo (x j) (admits j)} (s : R.Secrets) (any) : Yards.Roots.program s any = Yards.Roots.program (Y := fun j => (B j).shade (a j)) (R := { R with }) { s with } any := by
  have by' {c c'} (e : c = c') {U U'} (u : HEq U U') : Yards.Roots.atop s any c U = Yards.Roots.atop s any c' U' := by subst e; cases u; rfl
  refine (by' (funext fun j => (O j).early_any (x := x j) (admits := admits j) (a j) (any j)) (U := fun _ => Prod.snd) (U' := fun _ => Prod.snd) HEq.rfl).trans ?_
  delta Yards.Roots.program Yards.Roots.atop Yards.Roots.tie Yards.Roots.roots Yards.Roots.due Lode.side Yard.wide; rfl
end KL.Camp
namespace KL.Final.Branching.Proof
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function Joining.Proof Ride Counted
open scoped ENNReal Classical
section
variable {R : Branching} (others : R.Others) (standIn : R.Secrets) (x : (R.runBy others).Secrets) (tag : Fin R.n → Bytes)
abbrev onDuo := R.upon (fun j => duo (others j) (standIn j) (x j) (tag j)) fun _ => rfl
def goodUpon {opens serves shows most} (room : R.HasRoom opens serves shows most) : (onDuo others standIn x tag).Good (fun j => shows j * opens j) (fun j => let D := (R.tie (R.maker j)).wide; D.plans.opens * D.plans.serves) (1 / 2 ^ 180) (1 / 2 ^ 381)
    ⟨2 * 2 ^ 25 + 1, 4 * 2 ^ 25 + 2, 2 ^ 25, 1, 2 ^ 53 + 2 ^ 48, 0⟩ (2 ^ 25) (2 ^ 53 + 2 ^ 48) :=
  have few e τ c : (((onDuo others standIn x tag).bond e).lists τ c).flatten.toFinset.card ≤ (R.tie e).places := le_of_le_of_eq (Ridden.few_lists (R.tie e).each (R.blank e, fun _ _ => 0, fun _ _ => 0) τ c) (R.tie e).facts.2.2.2.2.2.1
  { stock j := Ridden.stockGood (R.tie _).each _
    bond e := Ridden.bondGood (R.tie e).each (R.blank e, fun _ _ => 0, fun _ _ => 0) (R.tie e).facts.2.1 (R.tie e).facts.2.2.1
    shapes e := ⟨(R.tie e).shapes _ (R.same e) (R.blank _) (R.blank e, fun _ _ => 0, fun _ _ => 0) false, (R.tie e).shapes _ (R.same e) (R.blank _) (R.blank e, fun _ _ => 0, fun _ _ => 0) true⟩
    few τ := ⟨fun j n => (card_lists _ _ _ fun e => few e _ _).trans (room.copies j n), fun j => (card_lists _ _ _ fun e => few e _ _).trans ((room.roots j).trans_eq (R.tie _).facts.2.2.2.2.2.2.symm)⟩
    named e := ⟨rfl, fun j i m => by
      obtain ⟨r, d, u⟩ := Joining.Roots.Proof.begins (others j) (standIn j) (x j) (tag j) i m
      have a : Unrelated (R.tie e).root.papers.describe _ := room.apart e j i.1 r
      rw [u, show ((onDuo others standIn x tag).bond e).configuration = _ from (R.tie e).facts.2.2.2.2.1]
      exact ⟨fun p => (List.prefix_or_prefix_of_prefix p (List.prefix_append ..)).elim a.1 a.2, fun p => a.2 ((List.prefix_append ..).trans p)⟩⟩
    labels j l m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      obtain rfl | rfl := m; exacts [show Ride.Fit "safeguard" ∧ "safeguard" ≠ "batch" by simp [Ride.Fit]; decide, show Ride.Fit "sample2" ∧ "sample2" ≠ "batch" by simp [Ride.Fit]; decide] }
theorem readyUpon {opens serves shows most} (formed : R.Formed) (room : R.HasRoom opens serves shows most) (quiet : ∀ j, (R.branch j).Quiet (standIn j)) {y : R.Secrets} (hands : R.Hands y) (b : Bool) (is : ∀ j, (y j).1.1 (R.branch j).first = bif b then (x j).1.1 (R.branch j).first else (standIn j).1.1 (R.branch j).first) :
    Yards.Roots.Ready (R := onDuo others standIn x tag) (hands.at (room := fun _ => rfl) fun _ => id) (fun _ => b) (1 / 2 ^ 180) := fun e h μ a m c u => by
  let j := R.branchOf e; let J := R.branch j; let Y := duo (others j) (standIn j) (x j) (tag j); replace is := is j
  have k := (duoGood (others j) (standIn j) (x j) (tag j) (formed.1 j) (room.branch j).1 (quiet j)).model.holds m
  have made := Ridden.made (R.tie (R.maker (R.rootOf e))).each _ _ h c u
  let S := ((J.sets J.first).setup 0).kernel; let H := (J.site J.first).provider.planned 0; let w := (hands.hand e).1.2.1
  refine Ridden.ready (w := (given, ⟨(S.model.codeAt true).n, 16 * S.model.rows⟩, column S.model.rows (S.model.wordOf (S.model.tailOf _ a.1.1 1) w.1))) (node := fun _ => (Y.model.side a).evaluate h) (R.tie e).each (R.blank e, fun _ _ => 0, fun _ _ => 0) _ [] (a.1.1, fun _ _ => 0) _ ((R.tie e).carried _ (R.same e) _ _ (hands.rows e) _ made) ⟨⟨?_, ?_⟩, fun place lt => ?_⟩
  · rfl
  · show S.model.CpIndex w (S.model.tailOf _ a.1.1 1) ((Y.model.side a).evaluate h).data.1
    rw [show w = _ from (hands.own e).trans is, show ((Y.model.side a).evaluate h).data = a.2.data 1 by simp only [Lode.side, Star.sideOf, evaluate_bind, evaluate_pure]]
    have := k.1; cases b <;> exact this
  · have t := k.2.2.2; have full := k.2.2.1
    have yes := (Guarded.sides (Final.Proof.checked ((J.sets J.first).accepted 0)).1.passes).1
    have long := (S.model.salted_word yes 2 (S.model.wordOf (S.model.tailOf _ a.1.1 1) w.1)).2.2.2.2.2 place lt
    have plain {n l r} : ¬TreeShape.InFours ⟨n, l, r, false⟩ := fun c => Bool.false_ne_true c.1
    have copy : (Y.model.committer false b a.1.1).copy [] 1 = fun i => ([], column S.model.rows (S.model.wordOf (S.model.tailOf _ a.1.1 1) w.1) i) := by
      simp only [show w = _ from (hands.own e).trans is]; cases b <;> rfl
    simp only [Lode.side, Star.sideOf, evaluate_bind, evaluate_pure, t, List.head?_cons, Option.map_some, Option.getD_some]
    erw [copy, show (Y.model.store false).part.copy.2 = Iop.Size.tree ⟨(S.model.codeAt true).n, 16 * S.model.rows⟩ (.salted 2 false, false) from rfl]
    simp only [TreeShape.build, Iop.Size.tree, plain, if_false, evaluate_bind, evaluate_pure, List.flatMap_singleton, TreeShape.salted, LeafRule.saltLength]
    rw [List.take_of_length_le (full _).le, List.append_assoc, List.drop_left' (full _)]; exact (List.take_left' long).symm
end
variable {R : Branching} (formed : R.Formed)
theorem fewer : R.m ≤ R.k := (Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective _ (LeftInverse.injective R.makes)).trans (Fintype.card_fin _).le)
theorem front_runBy (others : R.Others) : (R.runBy others).front = R.front := by
  have by' (w w' : ∀ j, Front ((R.branch j).taggedFace.also (Unit → Indexed Tag)) (R.branch j).Mode Unit Joining.File) (e : w = w') (F : _ → Front (R.taggedFace.also (Fin R.n → Indexed Tag)) R.Mode ((Fin R.m → Star.Posted) × (Fin R.n → Tag × Bytes)) (Joining.File × R.Files)) : F w = F w' := congrArg F e
  exact by' _ _ (funext fun j => Joining.Roots.Proof.front_by (others j)) fun w => ⟨∀ j, (w j).State, fun c p => ((p.1, fun j => ((p.2 j).tag, (p.2 j).sealed)), fun j => ((w j).fresh c ((), fun _ => p.2 j)).2),
    fun σ m => do let y ← (w m.1).call (σ _) m.2; pure (⟨m.1, y.1⟩, update σ _ y.2), fun σ m f => do let y ← (w m.1).file (σ _) m.2 f.1; pure ((y.1, f.2), y.2.1, update σ _ y.2.2), R.front.part⟩
theorem makes (h) : R.making.evaluate h = R.indexes.made h := funext fun j => by
  simp only [making, evaluate_bind, evaluate_pure, evaluate_mapM, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show j.1 < (List.finRange R.n).length by simp), List.getElem_finRange, Option.map_some, Option.getD_some]
  exact congrFun (Joining.Proof.made h) ()
def back (m : R.Mode) : R.Mode := ⟨m.1, m.2.map (fun u => ⟨u.1, ((R.branch m.1).member _).standsFor u.2⟩) id⟩
variable (x : R.Secrets) in
theorem stays [Lifetime] (m l) (y : R.limits.admits m l) : plainTakes (x m.1) (route x m l).2 (l.map ((scores x).tag (route x m l))) ∧ back (route x m l) = m :=
  (Joining.Proof.keeps (x m.1) m.2 l y).imp_right (congrArg (Sigma.mk m.1))
include formed
theorem meekAt (few : R.k ≤ 32) {x : R.Secrets} (hands : R.Hands x) (tag) : Keys.Meek (provers hands tag) (2 ^ 59) (3 * 2 ^ 58) := by
  have m := fewer (R := R)
  suffices k : ∃ a ≤ 2 ^ 59, ∃ b ≤ 3 * 2 ^ 58, Keys.Meek (provers hands tag) a b from let ⟨_, a, _, b, k⟩ := k
    ⟨⟨k.1.1, ManyProofsKit.qb_mono a k.1.2⟩, fun σ => ⟨fun m l => ⟨((k.2 σ).1 m l).1, ManyProofsKit.qb_mono b ((k.2 σ).1 m l).2⟩, (k.2 σ).2⟩⟩
  refine ⟨_, ?_, _, ?_, Yards.Roots.meek _ (start := 2 ^ 53 + 2 ^ 48 + 2) (cost := 2 * (2 ^ 53 + 2 ^ 48) + 7) (fun j => Joining.Proof.meekAt (tag j) (formed.1 j) (x j)) (fun j y => ⟨fun _ _ l => l.stock ((Ridden.formed (R.tie _).each).1 (R.blank _)) _, ?_⟩)
    fun e => ⟨(Ridden.formed (R.tie e).each).2 (R.blank e, fun _ _ => 0, fun _ _ => 0), fun _ _ _ _ => Ridden.few_made (R.tie e).each ((R.tie e).facts.2.2.2.1.trans (Nat.le_add_right ..)) (R.blank e, fun _ _ => 0, fun _ _ => 0) _ _ _ _⟩⟩
  · show R.m * _ ≤ _; omega
  · show _ + R.k * _ ≤ _; omega
  have g := Ridden.stockGood (R.tie (R.maker j)).each (R.blank _)
  exact Nat.zero_add (2 ^ 53 + 2 ^ 48 + 2) ▸ ManyProofsKit.qb_bind (withSalts_noQuery g.draw _ _ _) fun d => qb_done (FewAlg.queryBound (g.asks _ d.1 d.2).2) _
theorem frontAsks : R.front.Asks (2 ^ 42) (2 ^ 53 + 2 ^ 49) := fun σ => have f j := Joining.Proof.frontAsks (fun i => (formed.1 j i).1) (σ j)
  ⟨fun m => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ ((f m.1).1 m.2), fun m y => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ ((f m.1).2 m.2 y.1)⟩
attribute [local irreducible] ZeroKnowledgeBy in
theorem wrapped [Lifetime] (few : R.n ≤ 16 ∧ R.k ≤ 32) {x : R.Secrets} (hands : R.Hands x) {sim : (Fin R.n → Bytes) → ServiceSimulator R.taggedFace _ _} {ε}
    (zk : ∀ tag, ZeroKnowledgeBy (sim tag) (provers hands tag) (leakOfAll fun j => taggedLeak (x j)) ⟨fun m => taggedTakes (x m.1) m.2, Lifetime.turns, 2 ^ 64 + Lifetime.turns * (2 ^ 42 + (2 ^ 53 + 2 ^ 49)) + 2 ^ 48, 2 ^ 64⟩ ε) :
    ZeroKnowledgeBy (routedSimulator (I := R.interfaceAsRun) (ServiceSimulator.grading (I := R.interfaceAsRun) (R.front.simulator (R.indexes.simulator id sim) :) Member.classes)) (unruled hands) (leak x) R.limits (ε + 1 / 2 ^ 143) := by
  have := Lifetime.most; have meek := meekAt formed few.2 hands
  have near := Indexes.hides (N := R.indexes) ⟨List.mem_finRange, fun j => (goodIndexes fun i => (formed.1 j i).1).formed (), fun i j => formed.2 i j false false⟩ (by simp [indexes]; omega) (pack := id) makes (T := provers hands) (t := fun model => provers hands (R.indexes.tags model)) (fun _ => rfl) (fun _ => (meek _).both.1) (fun _ => (meek _).both.2)
    (limits := ⟨fun m => taggedTakes (x m.1) m.2, Lifetime.turns, 2 ^ 64 + Lifetime.turns * (2 ^ 42 + (2 ^ 53 + 2 ^ 49)), 2 ^ 64⟩) (by show 2 ^ 59 + (_ + Lifetime.turns * _ + Lifetime.turns * _) ≤ _; omega) zk
  have all {α β : Type} {P : α → Prop} {Q : β → Prop} (f : α → β) (k : ∀ a, P a → Q (f a)) : ∀ c : DeterministicOracleAlgorithm α, c.asExperimentStep.Always P → (c.bind fun a => pure (f a)).asExperimentStep.Always Q := fun c => by
    induction c with
    | done => exact k _
    | query _ _ ih => exact fun u d => ih d (u d)
  have added := Front.hides (w := R.front) (limits := ⟨fun m => taggedTakes (x m.1) m.2, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (admits := fun m => plainTakes (x m.1) m.2) (told := leakOfAll fun j => plainLeak (x j)) (frontAsks formed)
    (fun σ m => by refine all _ ?_ _ (called (x m.1) (fun i => (formed.1 _ i).1) (σ _) m.2); exact fun _ => id) near
  let inner : Limits R.Mode := ⟨fun m => plainTakes (x m.1) m.2, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩; let graded : Limits R.Mode := { inner with admits m l := inner.admits m (l.map ((scores x).tag m)) }
  rw [show leak x = routedLeak (I := R.interfaceAsRun) (route x) ((scores x).leak (leakOfAll fun j => plainLeak (x j))) from funext fun b => by rw [leak, Joining.Proof.leak_eq]; exact PMF.map_comp ..]
  exact Routing.hides (I := R.interfaceAsRun) (route := route x) (back := back) (limits := graded) (admits := R.limits.admits) (stays x)
    (Grading.zeroKnowledge (I := R.interfaceAsRun) (scores x) (limits := inner) (grading := graded) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)
theorem asks (few : R.n ≤ 16 ∧ R.k ≤ 32) {x : R.Secrets} (hands : R.Hands x) : (unruled hands).AsksAtMost (2 ^ 46 + 2 ^ 59) (2 ^ 42 + (3 * 2 ^ 58 + (2 ^ 53 + 2 ^ 49))) 0 := by
  have left {α β γ : Type} (f : α → DeterministicOracleAlgorithm β) (g : α → γ) : ∀ (c : DeterministicOracleAlgorithm α) n, (c.bind f).asExperimentStep.QueryBound n → (c.bind fun a => pure (g a)).asExperimentStep.QueryBound n := fun c => by
    induction c with
    | done => exact fun _ _ => trivial
    | query _ _ ih => rintro (_ | n) b; exacts [b, fun d => ih d n (b d)]
  have one j : (R.branch j).making.asExperimentStep.QueryBound (2 ^ 42) := left _ _ _ _ (Rooms.cheap (formed.1 j (R.branch j).first).1).1
  have many : ∀ l : List (Fin R.n), (l.mapM fun j => (R.branch j).making).asExperimentStep.QueryBound (l.length * 2 ^ 42) := fun l => by
    induction l with
    | nil => trivial
    | cons j l ih => rw [List.mapM_cons]; exact ManyProofsKit.qb_mono (by simp [Nat.succ_mul, add_comm]) (Ride.qb_bind (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ ih) _ _ (one j))
  have first : R.making.asExperimentStep.QueryBound (2 ^ 46) := ManyProofsKit.qb_mono (by simp; omega) (Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (many _))
  have all {I : Interface} {N M P F} (w : Front (I.also N) M P F) (first : RandomizedOracleAlgorithm N) (s : N → Service I) {a b c d e} (f : w.Asks c d) (u : first.QueryBound e)
      (each : ∀ n, (s n).start.QueryBound a ∧ ∀ σ, (∀ m l, ((s n).batch σ m l).QueryBound b) ∧ ∀ i y, ((s n).part σ i y).QueryBound 0) : (Service.fronted w (.after first s)).AsksAtMost (e + a) (c + (b + d)) 0 :=
    ⟨fun _ => True, qb_done (ManyProofsKit.qb_bind u fun _ => qb_done (each _).1 _) _, Front.always _, fun σ _ => ⟨fun m l => ⟨ManyProofsKit.qb_bind ((f _).1 _) fun _ => ManyProofsKit.qb_bind (qb_done (((each _).2 _).1 ..) _) fun _ => qb_done ((f _).2 ..) _, Front.always _⟩,
      fun _ _ => ⟨qb_done (qb_done (((each _).2 _).2 ..) _) _, Front.always _⟩⟩⟩
  have a := all R.front _ (fun model => provers hands (R.indexes.tags model)) (frontAsks formed) first fun _ => (meekAt formed few.2 hands _).both.2
  exact Rooms.Proof.routed_asks (I := R.interfaceAsRun) (Guarded.asks_change a _) le_rfl le_rfl
variable {opens serves shows most} (room : R.HasRoom opens serves shows most) {standIn : R.Secrets} (quiet : ∀ j, (R.branch j).Quiet (standIn j)) (stands : R.Hands standIn) {others : R.Others} {x : (R.runBy others).Secrets} (hands : (R.runBy others).Hands x)
include room quiet hands
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesAt [Lifetime] {q} (le : q ≤ Lifetime.turns * (9 * 2 ^ 50)) (p tag) : ZeroKnowledgeBy (I := R.taggedFace) (simulatorAt stands tag) (provers (G := R.runBy others) hands tag) (leakOfAll fun j => taggedLeak (J := (R.branch j).runBy (others j)) (x j))
    ⟨fun m => taggedTakes (J := (R.branch m.1).runBy (others m.1)) (x m.1) m.2, Lifetime.turns, q, p⟩ (∑ j, 3 * Compiler.Yard.error ((R.branch j).firsts none + (R.branch j).links none) (R.branch j).copies (serves j) / 2 + ((R.n * most + 2) * Lifetime.turns : ℕ) / 2 ^ 158) := by
  let K j := (R.branch j).runBy (others j); have f j : (K j).Formed := formed.1 j; let Y j := duo (others j) (standIn j) (x j) (tag j); let y j : (Y j).Secrets := (true, fun _ => true)
  let own : R.Hands x := ⟨hands.hand, hands.own, hands.rows⟩
  have k := Yards.Roots.hides (Y := Y) (x := y) (most := most) (shows := shows) (fun j => duoGood (others j) (standIn j) (x j) (tag j) (formed.1 j) (room.branch j).1 (quiet j)) (fun j => have r := room.branch j; ⟨⟨r.1.few.1, r.1.few.2.2⟩, r.2.1, r.2.2.1.ne', le_rfl, r.2.2.2.1, fun i => r.2.2.2.2 i.1⟩)
    (goodUpon others standIn x tag room) ⟨room.few.1, fewer.trans room.few.2.1, room.few.2⟩ (readyUpon others standIn x tag formed room quiet own true fun _ => rfl) (readyUpon others standIn x tag formed room quiet stands false fun _ => rfl) le p (spare standIn tag)
  have one : provers (G := R.runBy others) hands tag = Yards.Roots.service (Y := fun j => (Camp.taking (Joining.Proof.other (others j) (standIn j) (x j) (tag j))).real fun _ _ _ => True) (R := { onDuo others standIn x tag with }) { own.at (Y := Y) (room := fun _ => rfl) fun _ => id with } fun j => ((x j).1, fun g => (x j).2 g.1) := by delta provers Hands.at; simp only [taking_eq]; rfl
  have k' := Camp.Other.simulatedAll (B := fun j => Joining.campAt (standIn j) (tag j)) (O := fun j => Joining.Proof.other (others j) (standIn j) (x j) (tag j)) (x := fun j => ((x j).1, fun g => (x j).2 g.1)) (admits := fun j => fittingAt (J := K j) (x j) (tag j) (x j)) (fun j i => (steadyAt (f j) (x j) (tag j) i).1)
    (fun j => taking_eq (others j) (standIn j) (x j) (tag j) ▸ firmAt (f j) (x j) (tag j) le_rfl) (fun j => taking_eq (others j) (standIn j) (x j) (tag j) ▸ lendsAt (f j) (x j) (tag j)) (fun j i m l y => y.met) _ _ _ k (provers (G := R.runBy others) hands tag) one
  have two : Yards.Roots.program (R := onDuo others standIn x tag) (stands.at (room := fun _ => rfl) fun _ => id) (spare standIn tag) = Yards.Roots.program (Y := shades standIn tag) (stands.at (room := fun _ => rfl) fun _ => id) (spare standIn tag) := Camp.Other.program_all (fun _ _ _ _ => True) _ _
  erw [two] at k'
  have a : (fun m : R.taggedFace.Mode => taggedTakes (J := K m.1) (x m.1) m.2) = fun m => (Y m.1).takes m.2 := funext fun | ⟨_, .inl ⟨_, some _⟩⟩ | ⟨_, .inl ⟨_, none⟩⟩ | ⟨_, .inr _⟩ => rfl
  have b : (leakOfAll fun j => taggedLeak (J := K j) (x j)) = fun b => PMF.pure (Yards.Roots.tells y b) := funext fun | ⟨⟨_, .inl ⟨_, some _⟩⟩, _⟩ => PMF.pure_map .. | ⟨⟨_, .inl ⟨_, none⟩⟩, _⟩ | ⟨⟨_, .inr _⟩, _⟩ => rfl
  have by' {I : Interface} {A P ε q p} {X : ServiceSimulator I A P} {s l l' m m'} (c : l = l') (d : m = m') (z : ZeroKnowledgeBy X s l' ⟨m', Lifetime.turns, q, p⟩ ε) : ZeroKnowledgeBy X s l ⟨m, Lifetime.turns, q, p⟩ ε := by subst_vars; exact z
  exact by' (I := R.taggedFace) b a k'
attribute [local irreducible] ZeroKnowledgeBy in
theorem hides [Lifetime] : ZeroKnowledgeBy (I := R.interface) (simulator stands) (unruled (G := R.runBy others) hands) (leak (G := R.runBy others) x) R.limits (∑ j, 3 * Compiler.Yard.error ((R.branch j).firsts none + (R.branch j).links none) (R.branch j).copies (serves j) / 2 + ((R.n * most + 2) * Lifetime.turns : ℕ) / 2 ^ 158 + 1 / 2 ^ 143) := by
  have q : 2 ^ 64 + Lifetime.turns * (2 ^ 42 + (2 ^ 53 + 2 ^ 49)) + 2 ^ 48 ≤ Lifetime.turns * (9 * 2 ^ 50) := by have := Lifetime.least; omega
  have k tag : ZeroKnowledgeBy (I := (R.runBy others).taggedFace) (simulatorAt (G := R) stands tag) _ _ _ _ := hidesAt formed room quiet stands hands q (2 ^ 64) tag
  have w := wrapped (R := R.runBy others) formed ⟨room.few.1, room.few.2.1⟩ hands (sim := simulatorAt (G := R) stands) k
  rw [front_runBy] at w; exact w
end KL.Final.Branching.Proof
