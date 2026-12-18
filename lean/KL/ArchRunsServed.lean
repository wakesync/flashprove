-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRunsServed.lean: completeness and zero knowledge over runs, for one working copy of the model under the constraints of several runs. The provider is that of KL/KeyedOnceManySealed. -/
import KL.ArchRunsTogether
import KL.ArchRoomsRuns
import KL.KeyedOnceManySealed
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.OneCopy
open KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Architecture
open CommitAndProve (OracleAlgorithm PrCoins prob)
open CommitAndProve.Preprocessing (RoomKeys)
open Keyed.ManySafeguards (PublicParameters)
open Keyed.Proof.Sound Arch.Proof
variable [Lifetime] {pp : PublicParameters} (passes : Keyed.Once.ManySafeguards.Passes pp)
abbrev Room (pp : PublicParameters) : Type := Σ kit, (pp.kit kit).Room
abbrev room {pp : PublicParameters} (place : pp.Place) : Room pp := ⟨place.1, place.2.1⟩
include passes in
/-- Each kit passes the indexer's check for rooms. -/
theorem each (kit : pp.Kit) : OfRooms.Passes (pp.kit kit) := ⟨passes.each kit, passes.formed.2.1 kit⟩
variable (keeper : passes.each.Keeper) (placing : Placing room pp.relation.takes)
def below := Keyed.OneCopy.Once.named keeper.1 passes.formed pp.key ⟨pp.par.links, pp.par.requests⟩ pp.par.turns
def roomKeys : RoomKeys (below passes keeper).argument (room ·.1) := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (fun ρ => (⟨ρ.1, Rooms.home (passes.each ρ.1) ρ.2⟩, 0)) pp.key (.refl _) (.refl _)
/-- All kits as one argument, with a key for each room. -/
def whole := (below passes keeper).moved (placing.moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (roomKeys passes keeper)
def relation (pp : PublicParameters) : CommitAndProve.Preprocessing.Relation (Room pp) pp.Model pp.Safeguards Request Unit := Arch.relation (fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (fun ρ weights => Rooms.Valid (pp.kit ρ.1) ρ.2 (weights.1 _))
  (fun ρ weights safeguards => Rooms.IsVerdict (pp.kit ρ.1) ρ.2 (weights.1 _) (safeguards _)) (SomePlaces room pp.relation.takes)
abbrev counts (pp : PublicParameters) := FromKeyed.counts (fun _ : Unit => pp.par.requests) (fun _ => pp.par.links) pp.par.turns
abbrev steps := FromKeyed.argument (whole passes keeper placing).argument (fun _ => ()) (counts pp)
abbrev linkedSteps := (FromKeyed.links (fun _ => ()) (counts pp) (whole passes keeper placing).linking.byKey).argument fun _ => ()
/-- Up to 2^64 queries of the verifier. -/
def privacyError (queries : ℕ) : ℝ≥0∞ := if queries ≤ 2 ^ 64 then 1 / 2 ^ 128 + 1 / 2 ^ 144 else 1
variable (provider : ∀ kit, OfRooms.Proof.Provider (each passes kit)) (placings : ∀ kit, Placing (fun mode : (pp.kit kit).Mode => mode.1) (Rooms.alone (pp.kit kit))) (count : pp.Kit → Budget Unit (Option Unit))
  (Shares : (Σ _ : pp.Kit, Part) → (Σ _ : pp.Kit, Part) → Prop)
/-- **The runs**: each kit with its own indexer, keys and checks. -/
abbrev runs := plainFamily (fun kit => OfRooms.Proof.argument (provider kit) (placings kit)) (fun kit => OfRooms.Proof.extractor (provider kit) (placings kit)) (fun kit => Rooms.relation Rooms.alone (pp.kit kit)) count (fun _ c => Prod.fst c) Shares
abbrev linkedRuns := linkedFamily (fun kit => OfRooms.Proof.argument (provider kit) (placings kit)) (fun kit => OfRooms.Proof.linking (provider kit) (placings kit)) (fun kit => OfRooms.Proof.extractor (provider kit) (placings kit))
  (fun kit => Rooms.relation Rooms.alone (pp.kit kit)) count (fun _ c => Prod.fst c) Shares
variable (same : ∀ kit, ((pp.kit kit).room 0).modelKey = ((pp.kit 0).room 0).modelKey)
namespace Proof
omit [Lifetime] in
theorem vector {K K' : CommitKey} (e : K = K') {w : K.Weights} {w' : K'.Weights} (k : w ≍ w') : w.1 = w'.1 := by subst e; cases k; rfl
theorem secure : let W := whole passes keeper placing; let R := relation pp; let N (_ : Unit) := pp.par.requests; let most (_ : Unit) := pp.par.links; let ε a b := indexedError (a + b)
    IsArgument (FromKeyed.relation R) (steps passes keeper placing) (byGroup (fun _ => ()) pp.par.turns fun g => upTo (N g)) (FromKeyed.extractor (fun _ => ()) (counts pp) W.extractor) (FromKeyed.simulator _ N most _ W.simulator.byKey) 0 ε ε privacyError ∧
    IsArgument (FromKeyed.relation R).withLinks (linkedSteps passes keeper placing) (byGroup (fun _ => ()) pp.par.turns fun g => renewing (most g) (N g)) (FromKeyed.extractor (fun _ => ()) (counts pp) W.extractor) (FromKeyed.linkedSimulator _ N most _ W.simulator.byKey) 0 ε ε privacyError := by
  have k := Keyed.OneCopy.Once.secure keeper.1 passes.formed pp.key passes.rooms passes.kept keeper.2.2 passes.turns
  rw [← Keyed.ManySafeguards.Proof.relation_eq passes.toPasses] at k
  have faithful : (roomKeys passes keeper).Faithful := faithful_of fun f => ⟨_, CommitKeys.index_run (Keyed.Many.Once.Proof.runs f), fun name =>
    congrArg (fun made : Paths.Indexed Tag => ((pp.key name, made), pp.key name, made.tag, made.sealed)) (inKits (Keyed.OneCopy.Proof.beside keeper.1) _ _ rfl)⟩
  have m : (whole passes keeper placing).Secure (relation pp) _ _ _ _ _ _ _ := CommitAndProve.Preprocessing.Named.moved_secure faithful (carriesAlike placing (fun _ _ _ _ => holds_iff) fun _ _ => And.right) k
  have l := CommitAndProve.Preprocessing.Proof.ByKey.linked_iff.2 m.linked
  rw [← CommitAndProve.Preprocessing.Proof.ByKey.oneGroup (turns := pp.par.turns) (budget := CommitAndProve.Preprocessing.renewing pp.par.links pp.par.requests pp.par.turns) fun _ _ k => k.1] at l
  exact FromKeyed.isArgument _ _ _ _ (.of_linked l)
end Proof
variable {passes provider placings count Shares}
def secrets (data : (runs passes provider placings count Shares).Secrets) : ∀ part, FromKeyed.pair pp.Model pp.Safeguards part :=
  FromKeyed.both ⟨(data.1 · none), fun kit => Proof.vector (same kit) (data.2 kit 0)⟩ (data.1 · (some (0 : Fin 1)))
def keysAt (kit : pp.Kit) (keys : (steps passes keeper placing).Keys) : ((runs passes provider placings count Shares).argument kit).Keys :=
  let model : Unit × Option (Paths.Once ℕ) := ((), ((keys.1 none).2 kit).1); let block : Unit × Option (Paths.Once ℕ) := ((), ((keys.1 (some (0 : Fin 1))).2 kit).1)
  (FromKeyed.both model block, fun ρ => (((), ⟨ρ, (keys.2 ⟨kit, ρ⟩).1.2.2⟩), (model, block), ⟨ρ, (keys.2 ⟨kit, ρ⟩).2.2.2⟩))
/-- All runs show the first kit's commitment to the model, and their own to the constraints. -/
def publishedAt (kit : pp.Kit) (p : (steps passes keeper placing).Published) : Part → Keyed.Sealed × Bytes
  | none => ((p none).1 0, (p none).2 0)
  | some b => ((p (some b)).1 kit, (p (some b)).2 kit)
def placesAt {kit : pp.Kit} (ρ : (pp.kit kit).Room) (place : pp.Place) : (pp.kit kit).Mode := if e : place.1 = kit then e ▸ place.2 else Rooms.home (passes.each kit) ρ
variable (passes provider placings count Shares) in
def together : (runs passes provider placings count Shares).Together (Shown := Unit) (steps passes keeper placing) where
  ask x := (⟨x.1, x.2.1⟩, x.2.2)
  data := secrets same
  keys := keysAt keeper placing
  published := publishedAt keeper placing
  proof x π := (placesAt (passes := passes) x.2.1 π.1, π.2)
  shown _ _ := ()
  coins kit coins := fun | none => @id ((List ℕ → ZMod HashCore.F128.p128) × Salts) (coins none) | some b => coins (some b) kit
variable (passes provider placings count Shares) in
def linkedTogether : (linkedRuns passes provider placings count Shares).Together (Shown := Option Unit) (linkedSteps passes keeper placing) where
  ask x := (⟨x.1, x.2.1⟩, x.2.2)
  data := secrets (passes := passes) (provider := provider) (placings := placings) (count := count) (Shares := Shares) same
  keys kit keys := let own := keysAt (provider := provider) (placings := placings) (count := count) (Shares := Shares) keeper placing kit (keys.1, fun ρ => ((keys.2 ρ).1.2, (keys.2 ρ).2.2)); (own.1, fun ρ => (((own.1, ()), (own.2 ρ).1), (), (own.2 ρ).2))
  published := publishedAt (passes := passes) keeper placing
  proof x := Sum.map (fun link => (link.1 x.1, link.2 x.1)) fun π => (π.1.map fun link => (link.1 x.1, link.2 x.1), placesAt (passes := passes) x.2.1 π.2.1, π.2.2)
  shown _ := id
  coins kit coins := fun | none => @id ((List ℕ → ZMod HashCore.F128.p128) × Salts) (coins none) | some b => coins (some b) kit
namespace Proof
variable {keeper placing same}
omit [Lifetime] in
theorem passes_iff {f : Hash} {check : Check Unit} : CommitAndProve.Architecture.Passes f (decides check) ↔ Check.at (endRule.on f) check = some () := by
  rw [CommitAndProve.Architecture.Passes, PrCoins, run_decides, CommitAndProve.prob_pure, ← isSome_unit]; cases (Check.at (endRule.on f) check).isSome <;> simp
variable (keeper placing) in
def ownOf (made : pp.Key → Paths.Indexed Tag) (once : let Y := Keyed.OneCopy.Once.outers passes.each.sets; Y.CommitKey × Y.CommitKey) : (steps passes keeper placing).Keys :=
  let Y := Keyed.OneCopy.Once.outers passes.each.sets; let P := Keyed.OneCopy.Once.provider keeper.1 passes.formed; let I := Keyed.OneCopy.Sealed.index keeper.1 pp.key
  FromKeyed.keys _ (fun _ => ()) ((placing.moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows).keys (roomKeys passes keeper) ((Many.Once.ahead Y P pp.key I).keys (Many.Seals.Proof.keys Y.seals P pp.key I endRule made) once))
variable (keeper placing) in
def own (f : Hash) : (steps passes keeper placing).Keys := let Y := Keyed.OneCopy.Once.outers passes.each.sets
  ownOf keeper placing ((Keyed.OneCopy.Sealed.index keeper.1 pp.key).evaluate (endRule.on f)) ((Y.make.bind fun made => .done (Y.keysOf made)).evaluate (endRule.on f))
theorem index_own (f) : (steps passes keeper placing).index.run f = .pure (some (own keeper placing f)) :=
  (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) ((CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (CommitKeys.index_run (Keyed.Many.Once.Proof.runs f))).trans (PMF.pure_bind ..)))).trans (PMF.pure_bind ..))
theorem index_below {pp : Keyed.Rooms.PublicParameters} {P : OfRooms.Passes pp} (provider : OfRooms.Proof.Provider P) (placing : Placing (fun mode : pp.Mode => mode.1) (Rooms.alone pp)) (count) (f : Hash) :
    let K := (OfRooms.Proof.outer P).keys ((OfRooms.Proof.outer P).make.evaluate (endRule.on f)); let made ρ := (OfRooms.Proof.index P).evaluate (endRule.on f) (Rooms.home P.toPasses ρ, 0)
    (FromKeyed.argument (OfRooms.Proof.argument provider placing) (fun _ => ()) count).index.run f = .pure (some (FromKeyed.both ((), K.1) ((), K.2), fun ρ => (((), ⟨ρ, made ρ⟩), (((), K.1), (), K.2), ⟨ρ, (made ρ).tag, (made ρ).sealed⟩))) := by
  intro K made
  have a : (OfRooms.Proof.below provider).argument.index.run f = _ := CommitKeys.index_run (names := Indexed.Proof.keys _ _ _ _ _ _ endRule ((OfRooms.Proof.index P).evaluate (endRule.on f)))
    ((CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Indexed.Proof.run_reading ..)).trans (PMF.pure_bind ..)))
  rw [show (OfRooms.Proof.below provider).index.evaluate (endRule.on f) = K from through_evaluate_bind ..] at a
  exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) ((CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) a).trans (PMF.pure_bind ..)))).trans (PMF.pure_bind ..))
theorem index_each (f kit) : ((runs passes provider placings count Shares).argument kit).index.run f = .pure (some (keysAt keeper placing kit (own keeper placing f))) := by
  let Y := Keyed.OneCopy.Once.outers passes.each.sets
  have e : (Y.make.bind fun made => .done (Y.keysOf made)).evaluate (endRule.on f) = Y.keysOf fun kit => (Y.outer kit).make.evaluate (endRule.on f) := (through_evaluate_bind ..).trans (congrArg Y.keysOf Kits.Outers.Proof.make_eq)
  have r : (fun ρ : (pp.kit kit).Room => (OfRooms.Proof.index (each passes kit)).evaluate (endRule.on f) (Rooms.home (passes.each kit) ρ, 0)) = fun ρ => (Keyed.OneCopy.Sealed.index keeper.1 pp.key).evaluate (endRule.on f) (⟨kit, Rooms.home (passes.each kit) ρ⟩, 0) :=
    funext fun ρ => by
      let g (s : Setup) := (s.sealing.make (Final.Proof.facts s).2.1.some).evaluate (endRule.on f)
      have a : _ = g ((passes.each.sets kit).setup ρ) := Indexed.Rooms.Proof.at_index (rooms := passes.each.sets kit) (fun name : (pp.kit kit).Key => name.1.1) (endRule.on f) (Rooms.home (passes.each kit) ρ, 0)
      have b : _ = g ((passes.each.sets kit).setup ρ) := Keyed.Beside.at_index (J := Keyed.OneCopy.Proof.beside keeper.1) (fun name : pp.Key => ⟨(pp.key name).1.1, (pp.key name).1.2.1⟩) (endRule.on f) (⟨kit, Rooms.home (passes.each kit) ρ⟩, 0)
      exact a.trans b.symm
  let form (a b : Option (Paths.Once ℕ)) (made : (pp.kit kit).Room → Paths.Indexed Tag) : ((runs passes provider placings count Shares).argument kit).Keys :=
    (FromKeyed.both ((), a) ((), b), fun ρ => (((), ⟨ρ, made ρ⟩), (((), a), (), b), ⟨ρ, (made ρ).tag, (made ρ).sealed⟩))
  have u made once : keysAt (provider := provider) (placings := placings) (count := count) (Shares := Shares) keeper placing kit (ownOf keeper placing made once) = form (once.1 kit).1 (once.2 kit).1 fun ρ => made (⟨kit, Rooms.home (passes.each kit) ρ⟩, 0) := rfl
  have v : keysAt keeper placing kit (own keeper placing f) = _ := (u ..).trans (congrArg₂ (fun (once : Y.CommitKey × Y.CommitKey) => form (once.1 kit).1 (once.2 kit).1) e r.symm)
  rw [v]; exact index_below (provider kit) (placings kit) (count kit) f
omit [Lifetime] in
theorem bound {f : Hash} {α β} {c : OracleAlgorithm 256 α} {g : α → OracleAlgorithm 256 β} {y} (m : y ∈ ((c.bind g).run f).support) : ∃ x ∈ (c.run f).support, y ∈ ((g x).run f).support := by rw [CommitAndProve.run_bind] at m; exact (PMF.mem_support_bind_iff ..).1 m
omit [Lifetime] in
theorem first_of {f : Hash} {Key Rq} {Data : Part → Type} {A : Argument 256 Key Data Rq} {ck data made} (m : made ∈ ((A.commitAll ck data).run f).support) : ∃ a ∈ ((A.commitModel (ck none) (data none)).run f).support, made.1 none = a.1 := by
  obtain ⟨a, u, v⟩ := bound m; obtain ⟨_, -, w⟩ := bound v; cases (PMF.mem_support_pure_iff ..).1 w; exact ⟨a, u, rfl⟩
omit [Lifetime] in
theorem sealed_of {f : Hash} {K : Kits} {P : Many.Provider K} {Key} {key : Key → K.Place × ℕ} {model a} (u : a ∈ (((Many.argument P key).commitModel () model).run f).support) : ∃ made, a.1 = (Many.sealedModel made).1 := by
  replace u : a ∈ ((Keyed.ruled _).run f).support := u
  rw [Keyed.ruled, RandomizedOracleAlgorithm.run_toCommitAndProve, run_underRule] at u
  erw [Ride.run_bind, PMF.mem_support_bind_iff] at u; obtain ⟨_, -, v⟩ := u
  erw [Ride.run_bind, PMF.mem_support_bind_iff] at v; obtain ⟨made, -, w⟩ := v
  cases (PMF.mem_support_pure_iff ..).1 w; exact ⟨made, rfl⟩
/-- All kits get one head of the model. -/
theorem oneHead (same : ∀ kit, ((pp.kit kit).room 0).modelKey = ((pp.kit 0).room 0).modelKey) {f ck model a} (u : a ∈ (((steps passes keeper placing).commitModel ck model).run f).support) (kit) : a.1.1 kit = a.1.1 0 := by
  obtain ⟨_, u₁, m⟩ := bound u; obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  obtain ⟨_, u₂, m⟩ := bound u₁; obtain ⟨_, -, m'⟩ := bound m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m'
  obtain ⟨b, u₃, m⟩ := bound u₂; obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  obtain ⟨made, v⟩ := sealed_of u₃
  have e : Keyed.headLength (Indexed.Rooms.modes (passes.each.sets kit)).model = Keyed.headLength (Indexed.Rooms.modes (passes.each.sets 0)).model := by
    have k (kit) : Keyed.headLength (Indexed.Rooms.modes (passes.each.sets kit)).model = Keyed.headLength ((pp.kit kit).room 0).modelKey.model.committed := congrArg Keyed.headLength (modelReadsItsKey ((passes.each.sets kit).setup 0)).1.1
    rw [k, k]; exact congrArg (fun K : CommitKey => Keyed.headLength K.model.committed) (same kit)
  exact (congrFun v kit).trans ((congrArg (fun n => (cut n made).1) e).trans (congrFun v 0).symm)
theorem moved {f : Hash} {kit ρ x place} {s : Tag × Bytes} {down down'} (k : ∀ (mode : (pp.kit kit).Mode) (score : ℕ), CommitAndProve.Architecture.Passes f (down ((⟨kit, mode⟩, score), s)) → CommitAndProve.Architecture.Passes f (down' ((mode, score), s))) :
    CommitAndProve.Architecture.Passes f ((placing.moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows).check (roomKeys passes keeper) ⟨⟨kit, ρ⟩, s⟩ x place down) →
    CommitAndProve.Architecture.Passes f ((OfRooms.Proof.moves (placings kit)).check (OfRooms.Proof.roomKeys (provider kit)) ⟨ρ, s⟩ x (placesAt (passes := passes) ρ place) down') := by
  obtain ⟨kit', mode⟩ := place
  have never {a : Prop} (no : CommitAndProve.Architecture.Passes f (.pure false)) : a := absurd ((CommitAndProve.prob_pure ..).symm.trans no) (by simp)
  by_cases e : (⟨kit', mode.1⟩ : Room pp) = ⟨kit, ρ⟩; swap
  · exact fun yes => never ((congrArg _ (dif_neg fun fits => e fits.1)).mp yes)
  cases e
  by_cases allows : ((pp.kit kit).room mode.1).allows (Request.text x) = true; swap
  · exact fun yes => never ((congrArg _ (dif_neg fun fits => allows fits.2)).mp yes)
  rw [show placesAt (passes := passes) mode.1 ⟨kit, mode⟩ = mode from dif_pos rfl]
  exact fun yes => (congrArg _ (dif_pos ⟨rfl, allows⟩)).mpr (k mode _ ((congrArg _ (dif_pos ⟨rfl, allows⟩)).mp yes))
omit [Lifetime] in
theorem split {f : Hash} {a b : OracleAlgorithm 256 Bool} : CommitAndProve.Architecture.Passes f (a.bind fun a => b.bind fun b => .pure (a && b)) ↔ CommitAndProve.Architecture.Passes f a ∧ CommitAndProve.Architecture.Passes f b := by
  simp only [CommitAndProve.Architecture.Passes, PrCoins, prob, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_singleton_right, CommitAndProve.run_bind, PMF.mem_support_bind_iff, OracleAlgorithm.run, PMF.mem_support_pure_iff]
  refine ⟨fun k => ⟨fun u => let ⟨y, v⟩ := (b.run f).support_nonempty; k ⟨_, u, y, v, rfl⟩, fun v => let ⟨y, u⟩ := (a.run f).support_nonempty; k ⟨y, u, _, v, (Bool.and_false _).symm⟩⟩, fun k ⟨x, u, y, v, e⟩ => ?_⟩
  cases x; exact k.1 u; cases y; exact k.2 v; cases e
omit [Lifetime] in
theorem two_le {f : Hash} {a b : Part → OracleAlgorithm 256 Bool} {x y z w} (u : (a none).run f = .pure x) (v : (a (some 0)).run f = .pure y) (u' : (b none).run f = .pure z) (v' : (b (some 0)).run f = .pure w) (k : (z → x) ∧ (w → y)) :
    PrCoins f (allParts a) {false} ≤ PrCoins f (allParts b) {false} := by
  simp only [FromKeyed.allParts_one, PrCoins, CommitAndProve.run_bind, u, v, u', v', PMF.pure_bind, OracleAlgorithm.run, CommitAndProve.prob_pure]
  cases x <;> cases y <;> cases z <;> cases w <;> simp at k ⊢
omit [Lifetime] in
theorem guarded {h : Hash} {a b : DeterministicOracleAlgorithm Commitment} {c} (e : b.evaluate h = a.evaluate h) (yes : Check.at h (do guard ((← a) = c)) = some ()) : (do pure (decide ((← b) = c)) : DeterministicOracleAlgorithm Bool).evaluate h = true := by
  simp only [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, Option.ite_none_right_eq_some] at yes
  exact (through_evaluate_bind ..).trans (decide_eq_true (e.trans yes.1))
variable (same) (f : Hash) {data : (runs passes provider placings count Shares).Secrets} {made}
  (m : made ∈ (((steps passes keeper placing).commitAll (own keeper placing f).1 (secrets same data)).run f).support)
include same
theorem oneCommit (kit : pp.Kit) (w : pp.Model) (r : (List ℕ → ZMod HashCore.F128.p128) × Salts) : let M := Indexed.Rooms.modes (each passes kit).rooms; let K := Keyed.OneCopy.Sealed.tagged passes.each.sets
    (M.model.commit M.randomString (w.1 kit) r).evaluate (endRule.on f) = ((K.modes 0).model.commit (K.modes 0).randomString (K.weights w 0) r).evaluate (endRule.on f) := by
  have one (kit) := (evaluate_underRule ..).symm.trans (((modelReadsItsKey ((passes.each.sets kit).setup 0)).2.2.1 f (w.1 kit) r).trans (evaluate_underRule ..))
  have e {K K' : CommitKey} (e : K = K') (w : K.Weights) (w' : K'.Weights) (v : w.1 = w'.1) : (K.model.commit w r).evaluate (endRule.on f) = (K'.model.commit w' r).evaluate (endRule.on f) := by subst e; cases Subtype.ext v; rfl
  exact (one kit).trans ((e (same kit) _ _ (w.2 kit)).trans (one 0).symm)
theorem checks {K} (given : ∀ kit, ((runs passes provider placings count Shares).argument kit).index.run f = .pure (some (keysAt keeper placing kit K))) {p : (steps passes keeper placing).Published} : let B := steps passes keeper placing
    (∀ part, CommitAndProve.Architecture.Passes f (B.verifyCommit part (B.name part (K.1 part)) (p part).1 (p part).2)) → ∀ kit part, let A := (runs passes provider placings count Shares).argument kit
      CommitAndProve.Architecture.Passes f (A.verifyCommit part (A.name part ((keysAt keeper placing kit K).1 part)) (publishedAt keeper placing kit p part).1 (publishedAt keeper placing kit p part).2) := by
  intro B yes kit part
  obtain _ | b := part; swap
  · obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    exact passes_iff.2 (Kits.Outers.Proof.safeguards_iff.1 (passes_iff.1 (yes (some (0 : Fin 1)))) kit).2
  let X := runs passes provider placings count Shares
  have side kit : (X.argument kit).side (X.extractor kit) none = sideBy (commitFiles ((pp.kit kit).room 0) none) none := sideAt_eq ((passes.each.sets kit).setup 0) none fun f =>
    (keys_of (OfRooms.Proof.plays (provider kit) (placings kit)) (count kit) none f).trans (congrArg (fun x => {((), ((OfRooms.Proof.outer (each passes kit)).keys x).1)}) (congrArg Prod.snd (Keyed.Once.Proof.both_eq ..)))
  have alike : ((X.argument kit).side (X.extractor kit) none).Same ((X.argument 0).side (X.extractor 0) none) := same_of (side kit) (side 0) (same kit)
  have mem kit : (keysAt keeper placing kit K).1 none ∈ ((X.argument kit).side (X.extractor kit) none).keys f := ⟨_, by rw [given]; exact (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩
  have e := alike.verify ⟨_, mem kit⟩ ⟨_, mem 0⟩ (HEq.refl ((p none).1 0 : Keyed.Sealed)) (HEq.refl ((p none).2 0 : Bytes))
  exact (congrArg (prob · {false}) e).trans (passes_iff.2 (Kits.Outers.Proof.model_iff.1 (passes_iff.1 (yes none)) 0).2)
omit same in
theorem carried (data : (runs passes provider placings count Shares).Secrets) (same) (kit ρ x) : ((Rooms.relation Rooms.alone (pp.kit kit)).holds ρ (data.1 kit none) (data.1 kit (some (0 : Fin 1))) x → (FromKeyed.relation (relation pp)).holds ⟨kit, ρ⟩ (secrets same data) x) ∧
    ((Rooms.relation Rooms.alone (pp.kit kit)).takes ρ x → (relation pp).takes ⟨kit, ρ⟩ x) := ⟨id, fun ⟨a, mode, e, k⟩ => ⟨a, ⟨kit, mode⟩, congrArg (Sigma.mk kit) e, k⟩⟩
theorem opens (kit) {a b : Part → OracleAlgorithm 256 Bool} (w : pp.Model) (s : pp.Safeguards) (cm cm' : pp.Kit → Keyed.Sealed) (r : (List ℕ → ZMod HashCore.F128.p128) × Salts) (r' : (Keyed.OneCopy.Sealed.tagged passes.each.sets).SafeguardCoins) :
    let A := (OfRooms.Proof.below (provider kit)).argument; let B := (below passes keeper).argument
    (∃ k, a none = A.opensModel k (cm 0) (w.1 kit) r) → (∃ k, a (some 0) = A.opensSafeguards k (cm' kit) (s kit) (r' kit)) → (∃ k, b none = B.opensModel k cm w r) → (∃ k, b (some 0) = B.opensSafeguards k cm' s r') →
    PrCoins f (allParts a) {false} ≤ PrCoins f (allParts b) {false} := fun ⟨_, u⟩ ⟨_, v⟩ ⟨_, u'⟩ ⟨_, v'⟩ =>
  two_le ((congrArg _ u).trans (run_step ..)) ((congrArg _ v).trans (run_step ..)) ((congrArg _ u').trans (run_decides ..)) ((congrArg _ v').trans (run_decides ..))
    ⟨fun a => guarded (oneCommit (passes := passes) same f kit _ r) (isSome_unit.1 a), fun b => guarded rfl (Keyed.Proof.at_forM.1 (isSome_unit.1 b) kit (List.mem_finRange _))⟩
omit same in
theorem headed {kit : pp.Kit} {cm cm' : pp.Kit → Keyed.Sealed} (head : cm kit = cm 0) (mode : (pp.kit kit).Mode) (score : ℕ) (s : Tag × Bytes) (x π) : let L := (OfRooms.Proof.below (provider kit)).linking; let B := below passes keeper
    (CommitAndProve.Architecture.Passes f (B.argument.verify ((⟨kit, mode⟩, score), s) cm cm' x π) → CommitAndProve.Architecture.Passes f ((OfRooms.Proof.below (provider kit)).argument.verify ((mode, score), s) (cm 0) (cm' kit) x π)) ∧
    ∀ link : pp.Kit → Bytes × Bytes, CommitAndProve.Architecture.Passes f (B.linking.verifyOn ((⟨kit, mode⟩, score), s) cm cm' link x π) → CommitAndProve.Architecture.Passes f (L.verifyOn ((mode, score), s) (cm 0) (cm' kit) (link kit) x π) := by
  rw [← head]; exact ⟨id, fun _ => id⟩
omit same in
theorem asked {kit : pp.Kit} {cm cm' : pp.Kit → Keyed.Sealed} (head : cm kit = cm 0) (ρ : (pp.kit kit).Room) (s : Tag × Bytes) (x place π) : let W := whole passes keeper placing
    (CommitAndProve.Architecture.Passes f (W.argument.verify ⟨⟨kit, ρ⟩, s⟩ cm cm' x (place, π)) → CommitAndProve.Architecture.Passes f ((OfRooms.Proof.argument (provider kit) (placings kit)).verify ⟨ρ, s⟩ (cm 0) (cm' kit) x (placesAt (passes := passes) ρ place, π))) ∧
    ∀ link : pp.Kit → Bytes × Bytes, CommitAndProve.Architecture.Passes f (W.linking.verifyOn ⟨⟨kit, ρ⟩, s⟩ cm cm' link x (place, π)) →
      CommitAndProve.Architecture.Passes f ((OfRooms.Proof.linking (provider kit) (placings kit)).verifyOn ⟨ρ, s⟩ (cm 0) (cm' kit) (link kit) x (placesAt (passes := passes) ρ place, π)) :=
  ⟨moved (down := fun key => (below passes keeper).argument.verify key cm cm' x.below π) (down' := fun key => (OfRooms.Proof.below (provider kit)).argument.verify key (cm 0) (cm' kit) x.below π) fun mode score => (headed f head mode score s _ π).1,
    fun link => moved (down := fun key => (below passes keeper).linking.verifyOn key cm cm' link x.below π) (down' := fun key => (OfRooms.Proof.below (provider kit)).linking.verifyOn key (cm 0) (cm' kit) (link kit) x.below π) fun mode score => (headed f head mode score s _ π).2 link⟩
theorem fits : (together passes keeper placing provider placings count Shares same).Fits (FromKeyed.relation (relation pp)) := by
  refine ⟨fun data x a b => ⟨(carried data same ..).1 a, (carried data same ..).2 b, rfl⟩, fun f => ?_⟩
  have given := index_each (passes := passes) (provider := provider) (placings := placings) (count := count) (Shares := Shares) (keeper := keeper) (placing := placing) f; have all := index_own (passes := passes) (keeper := keeper) (placing := placing) f
  unfold own at given all; dsimp only at given all; revert given all
  generalize (Keyed.OneCopy.Sealed.index keeper.1 pp.key).evaluate (endRule.on f) = index; generalize DeterministicOracleAlgorithm.evaluate (endRule.on f) (DeterministicOracleAlgorithm.bind _ _) = once
  intro given all
  refine ⟨_, all, given, fun data made m => ⟨fun kit => ?_, fun yes => ⟨fun kit => ⟨fun _ => (HEq.refl (((made.1 none).1 0, (made.1 none).2.1 0) : Keyed.Sealed × Bytes) :), checks same f given yes kit⟩, ?_⟩⟩⟩
  · let x := secrets (passes := passes) (provider := provider) (placings := placings) (count := count) (Shares := Shares) same data
    exact opens (passes := passes) (keeper := keeper) (provider := provider) same f kit (x none) (x (some (0 : Fin 1))) (made.1 none).1 (made.1 (some (0 : Fin 1))).1 (made.1 none).2.2 (made.1 (some (0 : Fin 1))).2.2 ⟨((), (once.1 kit).1), rfl⟩ ⟨((), (once.2 kit).1), rfl⟩ ⟨((), once.1), rfl⟩ ⟨((), once.2), rfl⟩
  have head kit : (made.1 none).1 kit = (made.1 none).1 0 := by obtain ⟨a, u, e⟩ := first_of m; rw [e]; exact oneHead same u kit
  rintro ⟨kit, ρ, x⟩ ⟨place, π⟩
  exact (asked (cm' := (made.1 (some (0 : Fin 1))).1) f (head kit) ρ ((ownOf (passes := passes) keeper placing index once).2 ⟨kit, ρ⟩).2.2.2 x place π).1
theorem linkedFits : (linkedTogether passes keeper placing provider placings count Shares same).Fits (FromKeyed.relation (relation pp)).withLinks := by
  refine ⟨fun data x a b => ⟨fun r u => (carried (passes := passes) (provider := provider) (placings := placings) (count := count) (Shares := Shares) data same ..).1 (a r u), fun r u => (carried (passes := passes) (provider := provider) (placings := placings) (count := count) (Shares := Shares) data same ..).2 (b r u), rfl⟩, fun f => ?_⟩
  have given := index_each (passes := passes) (provider := provider) (placings := placings) (count := count) (Shares := Shares) (keeper := keeper) (placing := placing) f; have all := index_own (passes := passes) (keeper := keeper) (placing := placing) f
  unfold own at given all; dsimp only at given all; revert given all
  generalize (Keyed.OneCopy.Sealed.index keeper.1 pp.key).evaluate (endRule.on f) = index; generalize DeterministicOracleAlgorithm.evaluate (endRule.on f) (DeterministicOracleAlgorithm.bind _ _) = once
  intro given all
  refine ⟨_, (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) all).trans (PMF.pure_bind ..)), fun kit => (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (given kit)).trans (PMF.pure_bind ..)), fun data made m => ?_⟩
  intro p
  have head kit : (p none).1 kit = (p none).1 0 := by
    obtain ⟨_, u, e⟩ := first_of m; obtain ⟨a, v, w⟩ := bound u; obtain rfl := (PMF.mem_support_pure_iff ..).1 w
    exact (congrArg (·.1 kit) e).trans ((oneHead same v kit).trans (congrArg (·.1 0) e).symm)
  refine ⟨fun kit => ?_, fun yes => ⟨fun kit => ⟨fun _ => (HEq.refl (((made.1 none).1 0, (made.1 none).2.1 0) : Keyed.Sealed × Bytes) :), checks same f given yes kit⟩, ?_⟩⟩
  · let x := secrets (passes := passes) (provider := provider) (placings := placings) (count := count) (Shares := Shares) same data
    exact opens (passes := passes) (keeper := keeper) (provider := provider) same f kit (x none) (x (some (0 : Fin 1))) (made.1 none).1 (made.1 (some (0 : Fin 1))).1 (made.1 none).2.2 (made.1 (some (0 : Fin 1))).2.2 ⟨((), (once.1 kit).1), rfl⟩ ⟨((), (once.2 kit).1), rfl⟩ ⟨((), once.1), rfl⟩ ⟨((), once.2), rfl⟩
  have linked kit (K : Kits.Outers.Held (Keyed.OneCopy.Sealed.tagged passes.each.sets) × Kits.Outers.Held (Keyed.OneCopy.Sealed.tagged passes.each.sets)) (link proof) (yes : CommitAndProve.Architecture.Passes f (decides (Kits.Outers.checkLinks K (p none).1 (p (some (0 : Fin 1))).1 link proof))) :
      CommitAndProve.Architecture.Passes f (decides (Keyed.Once.checkLinks ((Keyed.OneCopy.Sealed.tagged passes.each.sets).part kit) (K.1 kit, K.2 kit) ((p none).1 0) ((p (some (0 : Fin 1))).1 kit) (link kit) (proof kit))) :=
    passes_iff.2 (head kit ▸ Kits.Outers.Proof.links_iff.1 (passes_iff.1 yes) kit)
  have never {a : Prop} (no : CommitAndProve.Architecture.Passes f (.pure false)) : a := absurd ((CommitAndProve.prob_pure ..).symm.trans no) (by simp)
  rintro ⟨kit, ρ, _ | x⟩ (link | ⟨_ | link, place, π⟩)
  · exact linked kit (fun kit => (once.1 kit).1, fun kit => (once.2 kit).1) link.1 link.2
  · exact never
  · exact never
  · exact never
  · exact (asked (cm' := (p (some (0 : Fin 1))).1) f (head kit) ρ ((ownOf (passes := passes) keeper placing index once).2 ⟨kit, ρ⟩).2.2.2 x place π).1
  · intro yes
    have k := split.1 yes
    exact split.2 ⟨linked kit (fun kit => (once.1 kit).1, fun kit => (once.2 kit).1) link.1 link.2 k.1, (asked (cm' := (p (some (0 : Fin 1))).1) f (head kit) ρ ((ownOf (passes := passes) keeper placing index once).2 ⟨kit, ρ⟩).2.2.2 x place π).2 link.1 k.2⟩
end Proof
variable (passes provider placings count Shares)
/-- **One commitment to the model, one count.** The runs begin when the environment likes. The provider serves N requests under all keys together; with links, N before the first link and after each, so many links and so many turns. One link renews the model's copy and those of all constraints. -/
theorem servedOverRuns : let W := whole passes keeper placing; let N := pp.par.requests; let links := pp.par.links; let turns := pp.par.turns
    let T := together passes keeper placing provider placings count Shares same; let T' := linkedTogether passes keeper placing provider placings count Shares same
    Runs.Serves (fun served _ => served.length < N) T.provider (T.simulator (FromKeyed.simulator (fun _ => ()) (fun _ => N) (fun _ => links) turns W.simulator.byKey)) 0 privacyError ∧
    Runs.Serves (fun served x => served.length < turns ∧ renewing links N (served.map fun y => ((), y.2.2)) ((), x.2.2)) T'.provider (T'.simulator (FromKeyed.linkedSimulator (fun _ => ()) (fun _ => N) (fun _ => links) turns W.simulator.byKey)) 0 privacyError := by
  intro W N links turns T T'
  obtain ⟨a, b⟩ := Proof.secure passes keeper placing
  have few : N ≤ turns := passes.turns.1
  refine ⟨(congrArg (Runs.Serves · _ _ _ _) (funext₂ fun served x => propext ?_)).mp (T.serves (Proof.fits same) a.completeness a.zeroKnowledge),
    (congrArg (Runs.Serves · _ _ _ _) (funext₂ fun served x => propext ?_)).mp (T'.serves (Proof.linkedFits same) b.completeness b.zeroKnowledge)⟩
  · simp only [byGroup, upTo, decide_true, List.filter_true, List.length_map]; exact and_iff_right_of_imp (lt_of_lt_of_le · few)
  · simp only [byGroup, decide_true, List.filter_true, List.length_map]
    refine and_congr_right fun _ => ?_
    obtain ⟨_, _, _ | _⟩ := x <;> simp only [renewing, T', linkedTogether, List.countP_map, ← List.map_reverse, List.takeWhile_map, List.length_map, Function.comp_def] <;> rfl
end KL.Arch.OneCopy
