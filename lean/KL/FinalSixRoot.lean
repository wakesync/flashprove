-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSixRoot.lean: statement 6 on requests with bits under a root, for one setup and for rooms. The key is the root with the commitment to the safeguard. After KL/FinalRootWholeOnce. -/
import KL.FinalSixGrove
import KL.BitsRide
import KL.FinalRootWholeOnce
noncomputable section
open scoped ENNReal Classical
namespace KL.Paths.Outer
open FlashProve FlashProve.Compiler VerifiableInference
theorem holdsRooted {Mode V E U : Type} {T : ServiceTypes} {G Q Z : Type} {Tape : T.Mode → Type} {protocol : Z → T.Mode → Protocol T.Weights G V} {modes' : Z → Modes (Mode × Tag) T.Weights G V} {X : ∀ x, Sealing (modes' x)} {N : Z → Indexing Mode Tag} {z : Z → Stamp Mode}
    {named : T.Mode ≃ Mode × Tag} {first : RandomizedOracleAlgorithm Z} {x₀ : Q} {right' : T.Mode → List Token → List Token → V → Prop} {a a' t q n} {Good : Hash → Prop} {Opens : Z → Hash → Commitment → Commitment → Prop}
    {W S : Z → Type} {modes : ∀ x, Modes (Mode × Tag) (W x) (S x) V} {Y : ∀ x, Outer (modes x)} {relation right slots} {honest : ∀ x, Compiler.Honest (protocol x) Q Tape ℕ} {later : ∀ x, LinkStrategies (protocol x) Q Tape}
    {s : Z → Service (((proofsOnly T.Mode (List ProofFiles) ℕ).withLinks (List ProofFiles)).also E)} {budget back part back'} {note : Z → U} {Begun : Z → Hash → Commitment → List ProofFiles × E → Prop}
    (same : ∀ x m, (⟨protocol x m, (later x).links m⟩ : LinkedProtocol _ _ _) = (modes' x).linked (named m)) (words : ∀ x m, (honest x).relation x₀ m = relation (named m).1 ∧ right' m = right (named m).1 ∧ (protocol x m).slots = slots (named m).1)
    (good : ∀ x h mode, (X x).Honest h ((N x).at ((N x).run.evaluate h) mode) mode) (bridge : ∀ h, ∀ x ∈ (first.run h).support, (Y x).Bridges (X x) (z x) h) (keeps : ∀ m tag l, a m l → a' (named.symm (m, tag)) l)
    (parts : ∀ x, (((X x).stamped (N x) named ℕ (z x)).withLinks (List ProofFiles)).part = part)
    (k : ∀ x, HoldsInEveryRun (s x) (Limits.withLinks ⟨a', t, q, n⟩) fun h u => ((Good h → ServesLinked (honest x) (later x) x₀ right' h budget (Opens x h) u.without) ∧ Keyed.Lies u.without) ∧ Begun x h u.commitment u.published) :
    HoldsInEveryRun ((Service.after first s).recast (Recast.rootedBehind (fun x => ((X x).stamped (N x) named ℕ (z x)).withLinks (List ProofFiles)) back part back' note E)) (Limits.withLinks ⟨a, t, q, n⟩) fun h v => Good h → ∃ x ∈ (first.run h).support,
      (∃ c p e, Begun x h c (p, e) ∧ v.published.1 = let R := (X x).stamped (N x) named ℕ (z x); ((R.shows p ((R.start c p).evaluate h), e, note x), c)) ∧ v.published.1.2 = v.commitment ∧
      (Y x).Serves relation right slots h budget (fun _ _ => True) { v with published := v.published.1.1.1 } := fun run h v seen g => by
  obtain ⟨x, m, u, ⟨⟨⟨y, l⟩, b⟩, w⟩, rfl⟩ := Recast.holdsRooted (R := fun x => ((X x).stamped (N x) named ℕ (z x)).withLinks _) (G := fun x h y => ∀ m ∈ y, Sealing.Tagged (N x) named h m) (limits := Limits.withLinks ⟨a', t, q, n⟩) (admits := (Limits.withLinks ⟨a, t, q, n⟩).admits)
    (fun | _, _, none, _, y => y | _, _, some _, _, y => keeps _ _ _ y) parts (fun | _, _, _, _, none => nofun | _, _, _, _, some _ => by rintro _ ⟨⟩; exact tagged_mode ..) k run h v seen
  obtain ⟨one, a, -, c⟩ := serves (u := u.without) (bridge h x m) (let ⟨_, _, _, b, _⟩ := y g; b) l (Sealing.serves (same x) (good x h) (words x) w (y g))
  exact ⟨x, m, ⟨_, _, _, b, rfl⟩, rfl, one, a, trivial, c⟩
end KL.Paths.Outer
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Bits
open OnRequest (Request Verifier)
/-- With a proof go the commitment to the weights and the twin. -/
abbrev rootAndSafeguard {X Proof : Type} (asked : List Token × List Token) : Dress (StampedFiles × Stamps) (List ProofFiles) (Commitment × Commitment) X Proof ((Commitment × Bond.Given × Tag × Bytes) × Proof) :=
  ⟨(·.1.1.1), fun y => (y.2.1.root, (bothOf default y.2.1.1.1).2), fun y _ proof => (y.2.1.tie asked, proof)⟩
def onFirstCopy [Lifetime] (budget : LinkBudget) (queries proofs : ℕ) : ℝ≥0∞ := if queries ≤ 2 ^ 64 ∧ proofs ≤ min budget.batches (2 ^ 15) then Lifetime.square / 2 ^ 170 + Lifetime.turns / 2 ^ 166 else 1
section
variable {setup : Setup} {provider : Provider setup} (tie : Tied provider false) {X Z : Type} (P : Placing setup.Places X Z) (budget : LinkBudget)
/-- For all secrets a routine, the root's rows and the twin's tables. -/
abbrev Tied.HoldingsForAll : Type := ∀ secrets : setup.Index, OwnRoots provider tie.only secrets.2 secrets.1
variable {tie} (holdings : tie.HoldingsForAll)
namespace Tied.HoldingsForAll
abbrev beside (safeguard : setup.Safeguard) : tie.Holdings := fun weights => ⟨safeguard, holdings (weights, safeguard)⟩
/-- The service of 4 and 5 with its root. -/
def asAsked (secrets : setup.Index) : Service (turnsShowing setup.Places Tag (StampedFiles × Stamps)) := (Service.recast setup.addingUnderRoot (.after setup.outer.make.asExperimentStep fun made =>
  let bytes := setup.stamped setup.own made; let own := holdings.beside secrets.2; Whole.Alone.rooted ((own.partsUnder budget secrets.1 bytes).node budget) secrets (own.rootsUnder budget secrets.1 bytes)) :)
/-- **The argument.** -/
def argumentOn := setup.sealing.withBitsOnCopies someTag P (rootAndSafeguard tie.request) (testing (setup.requestVerifier.underRoot (twinToOnce setup tie.root)) P.request fun _ _ => True) budget.links
  fun secrets => (holdings.asAsked budget secrets).underRule endRule
end Tied.HoldingsForAll
variable (tie) (formed : setup.Formed)
def Tied.opens : SealedInTurns (setup.addingUnderRoot.simulator (setup.onceIndexes.simulator id (tie.ridingUnder budget))) id :=
  have g tags : SealedInTurns (tie.ridingUnder budget tags) id := Bits.riding _ _ _ (fun _ => provider.fewSlots) (by norm_num) _ budget
  (Sealed.ahead fun _ => g _).recast (R := setup.addingUnderRoot) (Bits.Proof.leaves (fun k => (Once.Proof.blindStamped (Keyed.Proof.blindUnder formed _) _).withLinks _ k.2.1) (fun k => (Bits.Proof.spareStamped _ _ _ _).withLinks _ k.2.1)
    fun | some (.inl _), _ | some (.inr _), _ | none, _ => rfl)
def Tied.simulatorOn := setup.sealing.simulatorWithBitsOnCopies someTag P (rootAndSafeguard tie.request) budget.links (tie.opens budget formed)
/-- The weights whose tensors are the rows under the root. -/
def weightsUnder (setup : Setup) (root : Bond.Root) (told : Commitment) (log : QueryLog) : Option setup.Weights :=
  (rowsOfRoot root told log).bind fun rows => if found : ∃ weights, OfTheRoot setup root rows weights then some found.choose else none
end
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} {staff : rooms.Staff} (tie : rooms.Tied (staff.plans 0) false) (room : rooms.Room) {X Z : Type} (P : Placing rooms.Places X Z) (budget : LinkBudget)
abbrev HoldingsForAll : Type := ∀ secrets : rooms.Index, {own : Holding tie secrets.1 // own.safeguard = secrets.2}
variable {tie}
def Holding.asAsked {weights} (own : Holding tie weights) : Service (turnsShowing rooms.Places Tag (StampedFiles × Stamps)) := (Service.recast rooms.addingUnderRoot (.after rooms.outer.make.asExperimentStep fun made =>
  let bytes := rooms.stamped rooms.own made; Whole.Alone.rooted ((own.partsUnder budget bytes).node budget) (weights, own.safeguard) (own.rootsUnder budget bytes)) :)
def HoldingsForAll.argumentOn (holdings : HoldingsForAll tie) := rooms.sealing.withBitsOnCopies someTag P (rootAndSafeguard tie.request)
  (testing (rooms.requestVerifier.underRoot (twinToOnce (rooms.setup room) tie.root)) P.request fun x places => places.1 = (P.key x).1) budget.links fun secrets => ((holdings secrets).1.asAsked budget).underRule endRule
variable (tie) (formed : rooms.Formed)
def opensUnderRoot : SealedInTurns (rooms.addingUnderRoot.simulator ((rooms.setup 0).onceIndexes.simulator id (ridingUnder budget tie))) id :=
  have g tags : SealedInTurns (ridingUnder budget tie tags) id := Bits.riding _ _ _ (by exact fun m => staff.fewSlots m.1) (by norm_num) _ budget
  (Sealed.ahead fun _ => g _).recast (R := rooms.addingUnderRoot) (Bits.Proof.leaves (fun k => (Final.Once.Proof.blindStamped (Final.Keyed.Proof.blindRoomsUnder formed _) _).withLinks _ k.2.1) (fun k => (Bits.Proof.spareStamped _ _ _ _).withLinks _ k.2.1)
    fun | some (.inl _), _ | some (.inr _), _ | none, _ => rfl)
def simulatorUnderRootOn := rooms.sealing.simulatorWithBitsOnCopies someTag P (rootAndSafeguard tie.request) budget.links (opensUnderRoot tie budget formed)
def weightsUnder (rooms : Rooms kinds) (room : rooms.Room) (root : Bond.Root) (told : Commitment) (log : QueryLog) : Option rooms.Weights :=
  (rowsOfRoot root told log).bind fun rows => if found : ∃ weights : rooms.Weights, OfTheRoot (rooms.setup room) root rows (weights.at room) then some found.choose else none
end Rooms

/-! ## Proofs -/

namespace Six
theorem begins {E : Type} (A : Star.Node ℕ) (x) (more : _ → RandomizedOracleAlgorithm E) (h) : (Whole.Alone.rooted A x more).Begins h fun c p =>
    ∃ r ∈ (A.honest.sample.run h).support, (A.honest.release A.honest.first x r).evaluate h = (c, p.1) ∧ p.2 ∈ ((more r).run h).support := fun a m => by
  obtain ⟨_, u, v⟩ := Ride.mem_bind m; obtain ⟨e, w, rfl⟩ := Ride.mem_map_run v
  obtain ⟨_, a, rfl⟩ := Ride.mem_map_run u; obtain ⟨_, b, rfl⟩ := Ride.mem_map_run a; obtain ⟨r, s, c⟩ := Ride.mem_bind b; obtain ⟨z, d, rfl⟩ := Ride.mem_map_run c
  rw [Ride.run_step, PMF.mem_support_pure_iff] at d; exact ⟨r, s, d ▸ rfl, w⟩
/-- The first files are one, with one root, and the twin passes on them. -/
def Twinned {setup : Setup} {base} (t : Bound setup base false) (made : Stamps) (h : Hash) (c : Commitment) (p : List ProofFiles × List Ride.Made) : Prop := ∀ hash, endRule.on hash = h → ∃ f m, p = ([f], [m]) ∧
  (t.wideAt fun g => (Guarded.stack setup.kernel g).bound ++ setup.kernel.tagsOf made g).Passes h (Star.filed false c f (m.1, m.2.getD 0 [], m.2.getD 1 []) (m.2.drop 2)) ∧ f.weights.head? = some 0
theorem underRoot {Mode W S X} {modes : Modes (Mode × Tag) W S ℕ} {Y : Outer modes} {allows} {request : X → Request} {test : X → Mode → Prop} {h x asked} {hold : Commitment → Commitment → Bond.Given × Tag × Bytes → Bond.Test} {y : Commitment × StampedFiles × Stamps} {π : Y.Proof × Bytes}
    (yes : test x π.1.1.1) (own : y.2.1.2 = y.1) (twinned : (hold y.2.1.root (y.2.1.tie asked).1 (y.2.1.tie asked).2).evaluate h = true) (k : Check.at (endRule.on h) (Y.verifyRequest allows (bothOf y.1 y.2.1.1.1) (request x) π.1 π.2) = some ()) :
    (testing (((Y.verifier allows).underRule endRule).underRoot hold) request test (y.2.1.root, (bothOf default y.2.1.1.1).2) x (y.2.1.tie asked, π)).run h = PMF.pure true :=
  (runs ..).trans (congrArg _ (Bool.and_eq_true_iff.2 ⟨@decide_eq_true _ (_) yes, (Verifier.underRoot_eq ..).trans (Bool.and_eq_true_iff.2 ⟨twinned, (evaluate_underRule ..).trans ((Outer.verifier_iff ..).2 (by rw [← own] at k; exact k))⟩)⟩))
attribute [local irreducible] PrivacyFor ZeroKnowledgeBy in
/-- Privacy under a root, on the first copy and in order and quota. -/
theorem hidesRooted [Lifetime] {Mode W S Ix X Z Pf Shown IVK} {modes : Modes (Mode × Tag) W S ℕ} {K : Sealing modes} {P : Placing Mode X Z} {D : Dress Shown _ IVK X _ Pf} {V R E S s admits leak ε} {i : Ix} {budget : LinkBudget} (g : SealedInTurns S id) (links : budget.links ≤ 2 ^ 15)
    (fine : ∀ b, ∀ told ∈ (leak b : PMF ((List Bool × List ℕ) × List ℕ)).support, told.1.2.Pairwise (· ≤ ·)) (good : ∀ v x z, E v = some (x, z) → P.Told admits leak i x z) (even : (s i).Even () (fun _ => (0 : Fin 1)) Option.isNone fun _ => budget)
    (zk : ZeroKnowledgeBy S (s i) (leakWithLinks leak) (Limits.withLinks ⟨admits i, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) ε) (small : ε ≤ Lifetime.square / 2 ^ 170) :
    let A := K.withBitsOnCopies someTag P D V budget.links s; let S := K.simulatorWithBitsOnCopies someTag P D budget.links g
    ((P.copy = fun _ => 0) → PrivacyFor R A S (onFirstCopy budget) i E) ∧ ((∀ v x z, E v = some (x, z) → InTurns (fun _ => (0 : Fin 1)) P.copy (fun _ => budget) v.sessions x) → PrivacyFor R A S (withOpeningsOnCopies (Lifetime.square / 2 ^ 170) budget.links) i E) := by
  have most := Lifetime.most; have := Lifetime.least
  refine ⟨fun first => Sealing.hidesOnCopies fine good g even (by omega) zk (.inl first) fun q N => ?_, fun keeps => Sealing.hidesOnCopies fine good g even (by omega) zk (.inr keeps) fun q N => ?_⟩
  · unfold onFirstCopy; split_ifs with y; swap; · exact .inl rfl
    exact .inr ⟨⟨by omega, y.1⟩, .inl (y.2.trans (min_le_left ..)), add_le_add small (price most)⟩
  unfold withOpeningsOnCopies; split_ifs with y; exacts [.inr ⟨y.symm, .inr keeps, add_le_add small (price most)⟩, .inl rfl]
section
open Final.Proof Final.Keyed.Proof
variable {setup : Setup} {provider : Provider setup} {tie : Tied provider false} (holdings : tie.HoldingsForAll) (formed : setup.FormedOnce) {budget : LinkBudget} (renews : provider.Renews budget) (i : setup.Index)
theorem evenRooted : ((holdings.asAsked budget i).underRule endRule).Even () (fun _ => (0 : Fin 1)) Option.isNone fun _ => budget := by
  unfold Tied.HoldingsForAll.asAsked
  refine Service.EvenFrom.underRule (Service.EvenFrom.recast (who := fun _ => 0) (renews := Option.isNone) (Service.EvenFrom.after (fun _ => Service.EvenFrom.also ?_ _) _) setup.addingUnderRoot fun _ m => by cases m <;> exact ⟨rfl, rfl⟩) _
  exact evenNode _ _
include formed renews
set_option maxHeartbeats 800000 in
theorem servesRooted (turns) : HoldsInEveryRun ((holdings.asAsked budget i).underRule endRule) (Limits.withLinks ⟨provider.tables.admits, turns, 0, turns⟩) fun h v => ∃ _ : Unit,
    (v.published.1.2 = v.commitment ∧ (twinToOnce setup tie.root v.published.1.root (v.published.1.tie tie.request).1 (v.published.1.tie tie.request).2).evaluate h = true) ∧
    setup.outer.Serves (setup.kernel.relation i.1) (setup.kernel.IsRight · i.1.1 i.2.1) (fun _ => setup.schedules.slots) (endRule.on h) budget (fun _ _ => True) { v with published := v.published.1.1.1 } := by
  obtain ⟨⟨-, links, -, light, -⟩, -⟩ := links_plain (S := setup.kernel) (planned provider) renews.1 rfl rfl rfl renews.2.2.2 0 0
  let S : Spun HashCore.F128.p128 := setup.kernel; let H := provider.planned; let L := provider.plans.links setup.schedules.pair; let first := (provider.somePlaces, someTag); let bytes := setup.stamped setup.own
  let N z := setup.names (bytes z); let n z := (bytes z).batch.length; let own := holdings.beside i.2; let W₀ := provider.tables
  have each z := let ⟨c', p, o⟩ := Spun.readyTagged (N z) (n z) (checked setup.accepted).1 (plannedAll provider).1 (ownMeets provider (holdings i).routine) formed.1 (plansFree provider)
    (Spun.Own.servesInRuns (S := S.under (N z) (n z)) first provider.trees c'.passes p.plans (PairLinks.passes_named _ _ links) (Spun.settled c') o p.meets.totals ⟨fun s => (c'.forces s).2.2, c'.blind⟩ p.sizes.2
      (fun b => Pair.toils_named (S := S.atLink.toPair) (N z).bound (N z).guardBound (light b)) budget turns 0 turns).both (Keyed.lies Spun.onCopies budget _)
  have start z h : (Whole.Alone.rooted ((own.partsUnder budget i.1 (bytes z)).node budget) i (own.rootsUnder budget i.1 (bytes z))).Begins h (Twinned tie.bound z h) := fun a m hash e => by
    subst e; obtain ⟨r, s, u, v⟩ := begins _ _ _ _ a m
    obtain ⟨c, f, m, a, b, k⟩ := Final.Twinned.heldUnder (budget := budget) own i.1 (setup.kernel.tagsOf z) (h := hash) (r := r) (by exact s) (by exact v)
    obtain ⟨rfl, e⟩ := Prod.mk.inj (a.symm.trans u); exact ⟨f, m, Prod.ext e.symm b, k⟩
  have k := Outer.holdsRooted (T := Spun.dressedTypes (S.tagged 0) H) (honest := fun z => S.dressedTagged H W₀ first provider.trees (N z) (n z)) (later := fun z => S.laterTagged H W₀ L first provider.trees (N z) (n z)) (x₀ := i) (Good := SearchesFind)
    (right' := (S.IsRight ·.1 i.1.1 i.2.1)) (Opens := fun z => (S.under (N z) (n z)).Opens H ((W₀.named _).tagged _) i) (X := fun z => setup.sealingUnder (bytes z)) (N := fun z => setup.indexingUnder (bytes z)) (z := setup.outer.stamp) (a := W₀.admits) (a' := (W₀.admits ·.1))
    (named := .refl _) (Y := fun _ => setup.outer) (relation := S.relation i.1) (right := (S.IsRight · i.1.1 i.2.1)) (slots := fun _ => S.slots) (first := setup.outer.make.asExperimentStep) (note := (stampsOf · false)) (Begun := Twinned tie.bound)
    (back := Option.map (·.1)) (back' := fun _ => rfl) (part := setup.addingUnderRoot.part) (s := fun z => Whole.Alone.rooted ((own.partsUnder budget i.1 (bytes z)).node budget) i (own.rootsUnder budget i.1 (bytes z)))
    (fun z => Spun.linkedTagged S H W₀ L first provider.trees (N z) (n z)) (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun z => (Spun.honestAt (N z) (n z) formed.1 _ · _)) (Once.Proof.bridged formed) (fun _ _ _ => id)
    (fun _ => funext fun | none | some (.inl _) | some (.inr _) => rfl) fun z => holds_also (each z) (start z)
  refine fun run hash view seen => Compiler.Proof.underRule_of_found (property := fun h (v : ServiceView (turnsShowing setup.Places Tag (StampedFiles × Stamps))) => ∀ hash, endRule.on hash = h → ∃ _ : Unit,
    (v.published.1.2 = v.commitment ∧ (twinToOnce setup tie.root v.published.1.root (v.published.1.tie tie.request).1 (v.published.1.tie tie.request).2).evaluate hash = true) ∧
    setup.outer.Serves (S.relation i.1) (S.IsRight · i.1.1 i.2.1) (fun _ => S.slots) h budget (fun _ _ => True) { v with published := v.published.1.1.1 }) (fun run h v seen finds hash is => ?_) (fun _ _ _ => id) run hash view seen hash rfl
  obtain ⟨made, m, ⟨c, p, e, begun, shown⟩, same, serves⟩ := k run h v seen finds
  subst is; obtain ⟨f, r, ⟨⟩, yes, zero⟩ := begun hash rfl
  obtain rfl : made = setup.outer.make.evaluate (endRule.on hash) := (PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ m)
  refine ⟨(), ⟨same, ?_⟩, serves⟩
  rw [shown.trans (congrArg (fun k => ((List.map (newly (Prod.snd k)) [f], _), c)) (Outer.started ..))]
  exact Final.Twinned.twinOnce tie.bound formed yes zero setup rfl tie.accepted ()
attribute [local irreducible] ZeroKnowledgeBy in
theorem hiddenRooted [Lifetime] (apart : ApartOnce setup tie.root) (room : provider.HasRoom tie.only budget.batches) : ∃ e, e + 1 / 2 ^ 250 ≤ Lifetime.square / 2 ^ 170 ∧
    ZeroKnowledgeBy (I := turnsShowing setup.Places Tag (StampedFiles × Stamps)) (setup.addingUnderRoot.simulator (setup.onceIndexes.simulator id (tie.ridingUnder budget))) (holdings.asAsked budget i)
      (leakWithLinks (setup.kernel.tells provider.tables i)) (Limits.withLinks ⟨provider.tables.admits, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) e := by
  let own := holdings.beside i.2
  obtain ⟨e, small, k⟩ := Final.Twinned.ridesUnder own formed apart renews i.1 room (2 ^ 64)
  have := Lifetime.most; have c := checked setup.accepted
  let s (bytes : Seal) : Service ((Ride.Linked (setup.Places × Tag) ℕ).also (List Ride.Made)) := Whole.Alone.rooted ((own.partsUnder budget i.1 bytes).node budget) i (own.rootsUnder budget i.1 bytes)
  have seam := Indexes.hides (Final.Twinned.goodIndexes formed apart) (by show 2 ≤ _; norm_num) (pack := id) (Final.Twinned.makesIndexes setup) (T := fun tags => s (setup.own.stamped (setup.onlyIndexed tags))) (t := fun made => s (setup.stamped setup.own made))
    (fun made => congrArg (fun tags => s (setup.own.stamped tags)) (Final.Twinned.onlyTags setup made).symm) (fun t => (k t).1.1) (fun t => (k t).1.2)
    (limits := Limits.withLinks ⟨(provider.tables.admits ·.1), Lifetime.turns, 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49), 2 ^ 64⟩) (by show 2 ^ 61 + (_ + _ + _ + Lifetime.turns * (2 ^ 53 + 2 ^ 48)) ≤ _; omega) fun t => (k t).2
  have zk := Recast.hides (R := setup.addingUnderRoot) (limits := Limits.withLinks ⟨(provider.tables.admits ·.1), Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (admits := (Limits.withLinks ⟨provider.tables.admits, 0, 0, 0⟩).admits) (fun | _, none, _, y => y | _, some _, _, y => y)
    (told := leakWithLinks (setup.kernel.tells (holdings i).routine.tables i)) (fun | _, ⟨none, _⟩ => rfl | _, ⟨some _, _⟩ => rfl)
    (Recast.Asks.rootedBehind fun made => (Sealing.stamped_asks (Spun.addsAt _ _ c.1 formed.1 _ _ c.2.1) ((PublicFiles.cheap formed setup.accepted).2 made)).withLinks _) seam
  erw [← ownTells provider (holdings i).routine]; exact ⟨_, small, zk⟩
end
section
open Rooms.Proof Rooms.Keyed.Proof Final.Keyed.Proof
variable {kinds} {rooms : Rooms kinds} {staff : rooms.Staff} {tie : rooms.Tied (staff.plans 0) false} {w} (own : Rooms.Holding tie w) (formed : rooms.FormedOnce) {budget : LinkBudget} {room : rooms.Room}
theorem evenRootedRooms : ((own.asAsked budget).underRule endRule).Even () (fun _ => (0 : Fin 1)) Option.isNone fun _ => budget := by
  unfold Rooms.Holding.asAsked
  refine Service.EvenFrom.underRule (Service.EvenFrom.recast (who := fun _ => 0) (renews := Option.isNone) (Service.EvenFrom.after (fun _ => Service.EvenFrom.also ?_ _) _) rooms.addingUnderRoot fun _ m => by cases m <;> exact ⟨rfl, rfl⟩) _
  exact evenNode _ _
include formed
set_option maxHeartbeats 800000 in
theorem servesRootedRooms (taken : TakesRoot (rooms.setup room) tie.root) (turns) : let T := adopting own.routine; let x := (w, own.safeguard)
    HoldsInEveryRun ((own.asAsked budget).underRule endRule) (Limits.withLinks ⟨T.troupe.Fits x, turns, 0, turns⟩) fun h v => ∃ _ : Unit,
    (v.published.1.2 = v.commitment ∧ (twinToOnce (rooms.setup room) tie.root v.published.1.root (v.published.1.tie tie.request).1 (v.published.1.tie tie.request).2).evaluate h = true) ∧
    rooms.outer.Serves (T.troupe.relation w) (T.troupe.right x) (fun m => (staff.troupe.room m.1).slots) (endRule.on h) budget (fun _ _ => True) { v with published := v.published.1.1.1 } := by
  intro T x
  let bytes := rooms.stamped rooms.own; let N z := rooms.namesTagged (bytes z); let C := T.tagged; let t := (staff.joined tie).bound
  let s z : Service ((Ride.Linked staff.tagged.Mode ℕ).also (List Ride.Made)) := Whole.Alone.rooted ((own.partsUnder budget (bytes z)).node budget) x (own.rootsUnder budget (bytes z))
  have start z h : (s z).Begins h (Twinned t z h) := fun a m hash e => by
    subst e; obtain ⟨r, s, u, v⟩ := begins _ _ _ _ a m
    obtain ⟨c, f, m, a, b, k⟩ := Rooms.Twinned.heldUnder (budget := budget) own ((rooms.setup 0).kernel.tagsOf z) (h := hash) (r := r) (by exact s) (by exact v)
    obtain ⟨rfl, e⟩ := Prod.mk.inj (a.symm.trans u); exact ⟨f, m, Prod.ext e.symm b, k⟩
  have moved z : s z = _ := (Rooms.Twinned.movedUnder own (bytes z)).1
  have k := Outer.holdsRooted (T := C.dressedTypes) (G := rooms.Safeguard) (protocol := fun z => (C.best.named (N z)).firstAt) (Tape := fun _ => C.S.Reel C.H × Salts) (Q := C.Secrets) (honest := fun z => Cards.Rooms.sideUnder C T.someTagged T.blank (N z))
    (later := fun z => Cards.Rooms.renewalsUnder C T.links T.someTagged T.blank (N z)) (x₀ := x) (Good := SearchesFind) (right' := C.best.right x) (Opens := fun z => (C.best.named (N z)).Opens T.someTagged x) (X := fun z => rooms.sealingUnder (bytes z))
    (N := fun z => rooms.indexingUnder (bytes z)) (z := rooms.outer.stamp) (named := rooms.named) (a' := C.Fits x) (a := T.troupe.Fits x) (relation := T.troupe.relation w) (right := T.troupe.right x) (slots := fun m => (T.troupe.room m.1).slots) (Y := fun _ => rooms.outer)
    (first := rooms.outer.make.asExperimentStep) (note := (stampsOf · false)) (Begun := Twinned t) (back := rooms.addingUnderRoot.back) (back' := fun _ => rfl) (part := rooms.addingUnderRoot.part) (s := s)
    (fun z => linkedUnder (bytes z) T _ _) (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun z => honestAll (bytes z) formed.1) (Rooms.Once.Proof.bridged formed) (fun _ _ _ => (fits formed.1 T ..).2) (fun _ => funext fun | none | some (.inl _) | some (.inr _) => rfl) fun z => by
      have b := start z; rw [moved] at b ⊢
      exact holds_also ((Rooms.Once.Proof.bare formed.1 T (bytes z) budget x turns 0 turns).1.both (Rooms.Once.Proof.lies T (bytes z) budget x _)) b
  refine fun run hash view seen => Compiler.Proof.underRule_of_found (property := fun h (v : ServiceView (turnsShowing rooms.Places Tag (StampedFiles × Stamps))) => ∀ hash, endRule.on hash = h → ∃ _ : Unit,
    (v.published.1.2 = v.commitment ∧ (twinToOnce (rooms.setup room) tie.root v.published.1.root (v.published.1.tie tie.request).1 (v.published.1.tie tie.request).2).evaluate hash = true) ∧
    rooms.outer.Serves (T.troupe.relation w) (T.troupe.right x) (fun m => (staff.troupe.room m.1).slots) h budget (fun _ _ => True) { v with published := v.published.1.1.1 }) (fun run h v seen finds hash is => ?_) (fun _ _ _ => id) run hash view seen hash rfl
  obtain ⟨made, m, ⟨c, p, e, begun, shown⟩, same, serves⟩ := k run h v seen finds
  subst is; obtain ⟨f, r, ⟨⟩, yes, zero⟩ := begun hash rfl
  obtain rfl : made = rooms.outer.make.evaluate (endRule.on hash) := (PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ m)
  refine ⟨(), ⟨same, ?_⟩, serves⟩
  rw [shown.trans (congrArg (fun k => ((List.map (newly (Prod.snd k)) [f], _), c)) (Outer.started ..))]
  exact Final.Twinned.twinOnce t (formed.2 0).1 yes zero (rooms.setup room) (on_eq nofun) taken ()
attribute [local irreducible] ZeroKnowledgeBy in
theorem hiddenRootedRooms [Lifetime] (apart : ApartOnce (rooms.setup 0) tie.root) (renews : staff.Renews budget) (leaves : staff.Leaves tie.only budget) : let T := adopting own.routine; let x := (w, own.safeguard); ∃ e, e + 1 / 2 ^ 250 ≤ Lifetime.square / 2 ^ 170 ∧
    ZeroKnowledgeBy (I := turnsShowing rooms.Places Tag (StampedFiles × Stamps)) (rooms.addingUnderRoot.simulator ((rooms.setup 0).onceIndexes.simulator id (Rooms.ridingUnder budget tie))) (own.asAsked budget)
      (leakWithLinks (T.troupe.best.tells x)) (Limits.withLinks ⟨T.troupe.Fits x, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) e := by
  intro S x
  obtain ⟨e, small, k⟩ := Rooms.Twinned.ridesUnder formed apart renews leaves own (2 ^ 64)
  have := Lifetime.most
  let s (bytes : rooms.Seal) : Service ((Ride.Linked staff.tagged.Mode ℕ).also (List Ride.Made)) := Whole.Alone.rooted ((own.partsUnder budget bytes).node budget) x (own.rootsUnder budget bytes)
  have seam := Indexes.hides (Final.Twinned.goodIndexes (formed.2 0).1 apart) (by show 2 ≤ _; norm_num) (pack := id) (first := rooms.outer.make) (Final.Twinned.makesIndexes (rooms.setup 0)) (T := fun tags => s (rooms.own.stamped ((rooms.setup 0).onlyIndexed tags))) (t := fun made => s (rooms.stamped rooms.own made))
    (fun made => congrArg (fun tags => s (rooms.own.stamped tags)) (Final.Twinned.onlyTags (rooms.setup 0) made).symm) (fun t => (k t).1.1) (fun t => (k t).1.2)
    (limits := Limits.withLinks ⟨S.tagged.Fits x, Lifetime.turns, 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49), 2 ^ 64⟩) (by show 2 ^ 61 + (_ + _ + _ + Lifetime.turns * (2 ^ 53 + 2 ^ 48)) ≤ _; omega) fun t => (k t).2
  exact ⟨_, small, Recast.hides (R := rooms.addingUnderRoot) (limits := Limits.withLinks ⟨S.tagged.Fits x, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (admits := (Limits.withLinks ⟨S.troupe.Fits x, 0, 0, 0⟩).admits)
    (fun | _, none, _, y => y | _, some m, l, y => (fits formed.1 S x m.1 m.2 _ l).2 y) (told := leakWithLinks (S.troupe.best.tells x)) (fun | _, ⟨none, _⟩ => rfl | _, ⟨some m, l⟩ => congrArg (PMF.map _) (Troupe.tells_tagged (C := S.troupe) x m.1 m.2 _ l))
    (Recast.Asks.rootedBehind fun made => (Sealing.stamped_asks (addsAll _ formed.1) ((Rooms.cheap formed).2 made)).withLinks _) seam⟩
end
end Six

/-! ## The statements -/

attribute [local irreducible] HasCompletenessError HasIndexBindingWith PrivacyFor ZeroKnowledgeBy HoldsInEveryRun PublicFiles.outer Rooms.outer
section
variable [Lifetime] {setup : Setup} (formed : setup.FormedOnce) {provider : Provider setup} {tie : Tied provider false} (shaped : TwinFormed setup tie.root) (apart : ApartOnce setup tie.root) (all : ListsAll setup tie.root) (holdings : tie.HoldingsForAll)
  (budget : LinkBudget) (renews : provider.Renews budget) (serves : 0 < budget.batches) (room : provider.HasRoom tie.only budget.batches)
include formed shaped apart all renews serves room
theorem Six.arguesRooted {X} (request : X → Request) (copy) : let P := Placing.alone (fun _ => provider.somePlaces) request copy
    let R : IndexedRelation setup.Index X Unit Unit := ⟨fun i x _ => setup.Holds i.1 i.2 (request x), fun _ => ()⟩; let A := holdings.argumentOn P budget; let S := tie.simulatorOn P budget formed.1
    let E := bothExtracted (weightsUnder setup tie.root) setup.safeguardExtractor fun _ => (); let ε a b := withTwinOnce keyedErrorForMany (a + b) 1
    ((copy = fun _ => 0) → IsZKCPArgWith R A E S 0 ε (onFirstCopy budget)) ∧ IsZKCPArgUnderQuota R A E S copy budget 0 ε (withOpeningsOnCopies (Lifetime.square / 2 ^ 170) budget.links) := by
  intro P R A S E ε
  have seated i x (k : R.rel i x ()) : Six.Seated P i x () := ⟨k, rfl, provider.takesAnyOne _ _ k.2.1.1⟩
  have a : HasCompletenessError R A 0 := Sealing.completeOnCopies (Y := fun _ : Unit => setup.outer) (G := fun h _ y => y.2.1.2 = y.1 ∧ (twinToOnce setup tie.root y.2.1.root (y.2.1.tie tie.request).1 (y.2.1.tie tie.request).2).evaluate h = true)
    (fun i x _ ok => (seated i x ok).fits provider) (fun h _ y g x π _ _ k => by exact Six.underRoot (Y := setup.outer) (allows := fun _ => setup.allows) (test := fun _ _ => True) (hold := twinToOnce setup tie.root) (y := y) trivial g.1 g.2 k) serves ⟨Nat.lt_succ_self _, le_rfl⟩ (Six.servesRooted holdings formed renews · _)
  have sound := Six.soundRead (OnRequests.soundnessUnderRoot setup formed tie.root shaped).1 (fun rows => if found : ∃ weights, OfTheRoot setup tie.root rows weights then some found.choose else none) (H' := fun _ => setup.Holds) fun _ y s r ⟨w, a, v⟩ =>
    have found : ∃ weights, OfTheRoot setup tie.root y weights := ⟨w, a⟩; have e := Twinned.tensorsOfRoot all a found.choose_spec
    ⟨_, dif_pos found, v.1, Twinned.sameValid e ▸ v.2.1, Six.sameVerdict e ▸ v.2.2⟩
  have b : HasIndexBindingWith R A E ε := Six.binds sound (fun _ _ => True) rfl fun _ _ _ _ k _ => k
  have c i (Z : ViewEnv 256 _ X Unit _) (valid : Z.IsValid R i) : ((copy = fun _ => 0) → PrivacyFor R A S (onFirstCopy budget) i Z) ∧
      ((∀ v x z, Z v = some (x, z) → InTurns (fun _ => (0 : Fin 1)) copy (fun _ => budget) v.sessions x) → PrivacyFor R A S (withOpeningsOnCopies (Lifetime.square / 2 ^ 170) budget.links) i Z) := by
    obtain ⟨_, small, zk⟩ := Six.hiddenRooted holdings formed renews i apart room
    exact Six.hidesRooted (K := setup.sealing) (P := P) (D := rootAndSafeguard tie.request) (R := R) (s := fun i => (holdings.asAsked budget i).underRule endRule) (admits := fun _ => provider.tables.admits) (tie.opens budget formed.1) renews.2.2.1
      (Six.tellsInOrder _ i) (fun v x z e => (seated i x (valid v x z e)).told provider) (Six.evenRooted holdings i) (zk.underRule endRule_rare) small
  exact ⟨fun first => ⟨a, b, fun i Z valid => (c i Z valid).1 first⟩, Six.quota a b fun i Z valid => (c i Z valid).2⟩
/-- **6 under a root**, on the first copy and on renewed ones. The relation is that of 6. A proof names the commitment to the weights and brings the twin. -/
theorem OnRequests.isCommitAndProveArgument_underARoot : let error committerQueries proverQueries := withTwinOnce keyedErrorForMany (committerQueries + proverQueries) 1
    (let P := Placing.alone (fun _ => provider.somePlaces) id fun _ => 0;
      IsZKCPArgWith setup.requestRelation (holdings.argumentOn P budget) (bothExtracted (weightsUnder setup tie.root) setup.safeguardExtractor fun _ => ()) (tie.simulatorOn P budget formed.1) 0 error (onFirstCopy budget)) ∧
    let P := Placing.alone (fun _ => provider.somePlaces) Prod.fst Prod.snd
    IsZKCPArgUnderQuota (Single.namingCopy setup.requestRelation) (holdings.argumentOn P budget) (bothExtracted (weightsUnder setup tie.root) setup.safeguardExtractor fun _ => ()) (tie.simulatorOn P budget formed.1) (·.2) budget 0 error
      (withOpeningsOnCopies (Lifetime.square / 2 ^ 170) budget.links) :=
  ⟨(Six.arguesRooted formed shaped apart all holdings budget renews serves room id _).1 rfl, (Six.arguesRooted formed shaped apart all holdings budget renews serves room Prod.fst Prod.snd).2⟩
end
namespace Rooms
variable [Lifetime] {kinds : ℕ → Bool} {rooms : Rooms kinds} {staff : rooms.Staff} {tie : rooms.Tied (staff.plans 0) false} {room : rooms.Room} {seat : List Token × List Token → rooms.Places} (formed : rooms.FormedOnce) (apart : ApartOnce (rooms.setup 0) tie.root)
  (shaped : TwinFormed (rooms.setup room) tie.root) (taken : TakesRoot (rooms.setup room) tie.root) (all : ListsAll (rooms.setup room) tie.root) (seats : staff.Seats seat) {budget : LinkBudget} (renews : staff.Renews budget) (serves : 0 < budget.batches)
  (leaves : staff.Leaves tie.only budget) (holdings : HoldingsForAll tie)
include formed apart shaped taken all seats renews serves leaves
theorem OnRequests.Proof.rooted {X} (request : X → Request) (copy) : let P := Placing.alone (seatOf seat <| request ·) request copy
    let R := rooms.requestRelation P.key request; let A := holdings.argumentOn room P budget; let S := simulatorUnderRootOn tie P budget formed.1
    let E := bothExtracted (rooms.weightsUnder room tie.root) rooms.safeguardExtractor fun _ => (); let ε a b := withTwinOnce keyedErrorForMany (a + b) 1
    ((copy = fun _ => 0) → IsZKCPArgWith R A E S 0 ε (onFirstCopy budget)) ∧ IsZKCPArgUnderQuota R A E S copy budget 0 ε (withOpeningsOnCopies (Lifetime.square / 2 ^ 170) budget.links) := by
  intro P R A S E ε
  let T i := Rooms.Proof.adopting (holdings i).1.routine; let own (i : rooms.Index) : rooms.Index := (i.1, (holdings i).1.safeguard)
  have good i x z (k : R.rel i x z) : Six.InRoom P (T i) (own i) x z := by
    replace k : rooms.Holds (P.key x) i.1 (holdings i).1.safeguard (request x) := (holdings i).2.symm ▸ k
    obtain ⟨j, fit⟩ := k.2.1.1; obtain ⟨total, fit, takes⟩ := seats ((request x).prompt, (request x).reply) j fit
    exact ⟨k, fit, rfl, Rooms.Proof.fitted _ _ _ _ (absurd · total) takes⟩
  have a : HasCompletenessError R A 0 := Sealing.completeOnCopies (Y := fun _ : Unit => rooms.outer) (G := fun h _ y => y.2.1.2 = y.1 ∧ (twinToOnce (rooms.setup room) tie.root y.2.1.root (y.2.1.tie tie.request).1 (y.2.1.tie tie.request).2).evaluate h = true)
    (relation := fun i => (T i).troupe.relation i.1) (right := fun i => (T i).troupe.right (own i)) (admits := fun i => (T i).troupe.Fits (own i)) (allows := fun m => (rooms.setup m.1).allows)
    (fun i x z ok => have k := Six.InRoom.fits (T := fun _ => T i) (good i x z ok); ⟨k.1, k.2.1, k.2.2.1, k.2.2.2⟩)
    (fun h _ y g x π _ e k => by exact Six.underRoot (Y := rooms.outer) (allows := fun m => (rooms.setup m.1).allows) (test := fun x places => places.1 = (P.key x).1) (hold := twinToOnce (rooms.setup room) tie.root) (y := y) (congrArg (·.1) e) g.1 g.2 k) serves ⟨Nat.lt_succ_self _, le_rfl⟩ fun i => Six.servesRootedRooms (holdings i).1 formed taken _
  have sound := Six.soundRead (OnRequests.soundnessUnderRoot rooms formed room tie.root shaped).1 (fun rows => if found : ∃ weights : rooms.Weights, OfTheRoot (rooms.setup room) tie.root rows (weights.at room) then some found.choose else none) (H' := rooms.Holds)
    fun key y s r ⟨w, a, v⟩ => have found : ∃ weights : rooms.Weights, OfTheRoot (rooms.setup room) tie.root y (weights.at room) := ⟨w, a⟩; ⟨_, dif_pos found, (congrFun₂ (Six.sameHoldsIn all a found.choose_spec key) ..).mp v⟩
  have b : HasIndexBindingWith R A E ε := Six.binds sound (fun x places => places.1 = (P.key x).1) rfl fun w s x key k e => (congrFun₃ (Six.sameRoom e) ..).mp k
  have c i (Z : ViewEnv 256 _ X Unit _) (valid : Z.IsValid R i) : ((copy = fun _ => 0) → PrivacyFor R A S (onFirstCopy budget) i Z) ∧
      ((∀ v x z, Z v = some (x, z) → InTurns (fun _ => (0 : Fin 1)) copy (fun _ => budget) v.sessions x) → PrivacyFor R A S (withOpeningsOnCopies (Lifetime.square / 2 ^ 170) budget.links) i Z) := by
    obtain ⟨_, small, zk⟩ := Six.hiddenRootedRooms (holdings i).1 formed apart renews leaves
    exact Six.hidesRooted (K := rooms.sealing) (P := P) (D := rootAndSafeguard tie.request) (R := R) (i := i) (s := fun i => ((holdings i).1.asAsked budget).underRule endRule) (admits := fun i => (T i).troupe.Fits (own i)) (opensUnderRoot tie budget formed.1) renews.2.1
      (Six.troupeInOrder (T i).troupe.best (own i)) (fun v x z e => (good i x z (valid v x z e)).told) (Six.evenRootedRooms _) (zk.underRule endRule_rare) small
  exact ⟨fun first => ⟨a, b, fun i Z valid => (c i Z valid).1 first⟩, Six.quota a b fun i Z valid => (c i Z valid).2⟩
/-- **For rooms.** One check of the twin, on the files of any one room, serves all rooms. -/
theorem OnRequests.isCommitAndProveArgument_underARoot : let error committerQueries proverQueries := withTwinOnce keyedErrorForMany (committerQueries + proverQueries) 1
    (let P := Placing.alone (seatOf seat) id fun _ => 0;
      IsZKCPArgWith (rooms.requestRelation P.key id) (holdings.argumentOn room P budget) (bothExtracted (rooms.weightsUnder room tie.root) rooms.safeguardExtractor fun _ => ()) (simulatorUnderRootOn tie P budget formed.1) 0 error (onFirstCopy budget)) ∧
    let P := Placing.alone (fun x : Request × ℕ => seatOf seat x.1) Prod.fst Prod.snd
    IsZKCPArgUnderQuota (rooms.requestRelation P.key Prod.fst) (holdings.argumentOn room P budget) (bothExtracted (rooms.weightsUnder room tie.root) rooms.safeguardExtractor fun _ => ()) (simulatorUnderRootOn tie P budget formed.1) (·.2) budget 0 error
      (withOpeningsOnCopies (Lifetime.square / 2 ^ 170) budget.links) :=
  ⟨(Proof.rooted formed apart shaped taken all seats renews serves leaves holdings id _).1 rfl, (Proof.rooted formed apart shaped taken all seats renews serves leaves holdings Prod.fst Prod.snd).2⟩
end Rooms
end KL.Final
