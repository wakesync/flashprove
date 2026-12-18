-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootWholeOnce.lean: statement 6 under a root and under keys for batches and one-time files, for a setup and for rooms. -/
import KL.FinalRootWholeRooms
import KL.FinalRootOnce
import KL.FinalOnceCopies
import KL.OnceRooted
import KL.OnceRides
import KL.FinalStarOnce
noncomputable section
open FlashProve FlashProve.Compiler VerifiableInference in
theorem KL.rootsPinned {T : ServiceTypes} {G V X Q ι : Type} {Tape} {P : T.Mode → Protocol T.Weights G V} (h : Honest P X Tape Q) (j : LinkStrategies P X Tape) (x : X) (R : ι → Ride.Rider (P h.first).Name X T.Randomness) (l budget) :
    let h' : Honest P X Tape Q := { h with committers m _ := h.committers m x, strategy m _ := h.strategy m x, blank := x }; let j' : LinkStrategies P X Tape := { j with provers m _ := j.provers m x, strategy m _ := j.strategy m x }
    Ride.serviceWithLinks h R l j budget x = Ride.serviceWithLinks h' R l j' budget x ∧ Ride.roots h R l x = Ride.roots h' R l x := ⟨rfl, rfl⟩
open KL FlashProve FlashProve.Compiler in
set_option maxHeartbeats 1000000 in
theorem KL.Troupe.adoptedRootsUnder {p I ι} [Big p] (C : Troupe p I) (N : Names C.Mode) (x : (C.named N).Secrets) (L : PairLinks) (first : (C.named N).Mode) (trees) (W W₀ : Spun.Witnesses C.S) (t) (blank blank' : (C.named N).Secrets)
    (R : ι → Ride.Rider ℕ (C.named N).Secrets ((C.named N).S.Both (C.named N).H × Salts)) (l budget) :
    let D (W : Spun.Witnesses C.S) := (C.named N).taking (W.named _) (C.taking W t C.verdict).best.tables C.verdict; let W' := W.adopt W₀ x; let h := (D W).dressed first blank (fun _ => True) trees; let h' := (D W').dressed first blank' (fun _ => True) trees
    Ride.serviceWithLinks h R l ((D W).later L first blank (fun _ => True) trees) budget x = Ride.serviceWithLinks h' R l ((D W').later L first blank' (fun _ => True) trees) budget x ∧ Ride.roots h R l x = Ride.roots h' R l x := by
  let T := List Bytes → (C.named N).Mode → (C.named N).Secrets → Texts → Leaves (ZMod p); let n (W : Spun.Witnesses C.S) : Spun.Witnesses (C.named N).S := W.named _
  let f (V) (u : T) : (C.named N).Acts := ((C.named N).taking V u C.verdict).acts x L first trees; let g (V) : T := ((C.named N).taking V t C.verdict).best.tables
  have k : f ((n W).adopt (n W₀) x) (g ((n W).adopt (n W₀) x)) = f (n W) (g (n W)) := (C.named N).acts_adopt x L first trees (n W) (n W₀) t C.verdict
  have best (D : Troupe p I) (y) : (D.named y).best = D.best.named y := by unfold Troupe.best Troupe.Serve; rfl
  have c W : g (n W) = (C.taking W t C.verdict).best.tables := eq_of_heq (congr_arg_heq Troupe.tables (best (C.taking W t C.verdict) N) :)
  rw [show (n W).adopt (n W₀) x = n (W.adopt W₀ x) from Spun.adopt_named .., c, c] at k
  have a W u blank : let D := (C.named N).taking (n W) u C.verdict; let h := D.dressed first blank (fun _ => True) trees; let h' := (C.named N).acting x first trees (f (n W) u)
    Ride.serviceWithLinks h R l (D.later L first blank (fun _ => True) trees) budget x = Ride.serviceWithLinks h' R l ((C.named N).actingLater x L first trees (f (n W) u)) budget x ∧ Ride.roots h R l x = Ride.roots h' R l x :=
    rootsPinned (((C.named N).taking (n W) u C.verdict).dressed first blank (fun _ => True) trees) (((C.named N).taking (n W) u C.verdict).later L first blank (fun _ => True) trees) x R l budget
  obtain ⟨u, v⟩ := a W (C.taking W t C.verdict).best.tables blank; obtain ⟨u', v'⟩ := a _ (C.taking (W.adopt W₀ x) t C.verdict).best.tables blank'
  rw [k] at u' v'
  exact ⟨u.trans u'.symm, v.trans v'.symm⟩
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference VerifiableInference.WithLinks CommitAndProve Counted
open scoped ENNReal Classical
/-- The first files of a service with one root, with tag and seal of the index of the weights' one-time program. -/
abbrev StampedFiles : Type := (List ProofFiles × List Ride.Made × Tag × Bytes) × Commitment
namespace StampedFiles
variable (files : StampedFiles)
def plain : FirstFiles := ((files.1.1, files.1.2.1), files.2)
def root : Commitment := files.plain.root
def tie (request : List Token × List Token) : Commitment × Bond.Given × Tag × Bytes := let own := files.plain.tie request; (own.1, own.2, files.1.2.2)
end StampedFiles
section
variable (setup : Setup) (root : Bond.Root)
def checksTwinOnce {Proof : Type} (told : Commitment) (proof : (Commitment × Bond.Given × Tag × Bytes) × Proof) : Test := twinToOnce setup root told proof.1.1 proof.1.2
/-- Two indexes with one frame are one, and the root's first bytes neither begin those of a safeguard with an index nor begin with them, before the tag. -/
def ApartOnce : Prop := let S : Guarded p128 := setup.kernel; (S.hasIndex false → S.hasIndex true → setup.onceFrame false = setup.onceFrame true → (S.stack false).OneIndex (S.stack true)) ∧
  (S.hasIndex true → Unrelated ((root.half false).bound ++ (root.half false).frame) setup.schedules.guard.bound)
def Setup.onceIndexes : Indexes p128 Bool := ⟨[false, true], Guarded.stack setup.kernel, setup.onceFrame⟩
/-- The tags of the programs that have an index. -/
def Setup.onlyIndexed (tags : Bool → Bytes) (guard : Bool) : Bytes := if Guarded.hasIndex setup.kernel guard then tags guard else []
end
section
variable {X : Type} (text : X → List Token × List Token) (copy : X → ℕ) (join : List Token × List Token → ℕ → X) (budget : LinkBudget)
section
variable {setup : Setup} {provider : Provider setup} {tie : Tied provider false} (holdings : tie.Holdings)
abbrev Setup.stampingBy (setup : Setup) (made : Stamps) := let bytes := setup.stamped setup.own made; (setup.sealingUnder bytes).stamped (setup.indexingUnder bytes) (.refl _) ℕ (setup.outer.stamp made)
def Tied.Holdings.partsUnder (weights : setup.Weights) (bytes : Seal) : Star.Parts (setup.Places × Tag) setup.kernel.Secrets (setup.kernel.Both provider.planned × Salts) ℕ := (provider.nodeUnder budget bytes (holdings weights).2.routine.tables).parts
def Tied.Holdings.rootsUnder (weights : setup.Weights) (bytes : Seal) : setup.kernel.Both provider.planned × Salts → RandomizedOracleAlgorithm (List Ride.Made) :=
  Ride.roots (provider.nodeUnder budget bytes (holdings weights).2.routine.tables).honest ((holdings weights).2.riding · |>.rider) (provider.kinds tie.only).attach (weights, (holdings weights).1)
def Setup.addingUnderRoot (setup : Setup) := Recast.rootedBehind (fun made => (setup.stampingBy made).withLinks (List ProofFiles)) (Option.map (·.1)) (fun | some (.inl file) => fun ask => (file.2.1, ask.2) | _ => id) (fun _ => rfl) (stampsOf · false) (List Ride.Made)
variable (tie) in
def Tied.ridingUnder (tags : Bool → Bytes) : ServiceSimulator ((Ride.Linked (setup.Places × Tag) ℕ).also (List Ride.Made)) (Option (List Bool × List ℕ)) (Option (List ℕ)) := let bytes := setup.own.stamped (setup.onlyIndexed tags)
  Ride.simulatorWithLinks (provider.taggedUnder bytes provider.tables provider.trees) (provider.riding tie.only · |>.rider) (provider.kinds tie.only).attach (provider.renewingUnder bytes provider.tables provider.trees) budget
end
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} {staff : rooms.Staff} {tie : rooms.Tied (staff.plans 0) false} (room : rooms.Room) (seat : List Token × List Token → rooms.Places)
abbrev stampingBy (rooms : Rooms kinds) (made : Stamps) := let bytes := rooms.stamped rooms.own made; (rooms.sealingUnder bytes).stamped (rooms.indexingUnder bytes) rooms.named ℕ (rooms.outer.stamp made)
section
variable {weights} (own : Holding tie weights)
def Holding.partsUnder (bytes : rooms.Seal) : Star.Parts staff.tagged.Mode staff.tagged.Secrets (staff.tagged.S.Both staff.tagged.H × Salts) ℕ := (own.routine.nodeUnder budget bytes).parts
def Holding.rootsUnder (bytes : rooms.Seal) : staff.tagged.S.Both staff.tagged.H × Salts → RandomizedOracleAlgorithm (List Ride.Made) := Ride.roots (own.routine.nodeUnder budget bytes).honest own.rider (staff.ties tie.only).attach (weights, own.safeguard)
end
def addingUnderRoot (rooms : Rooms kinds) := Recast.rootedBehind (fun made => (rooms.stampingBy made).withLinks (List ProofFiles)) (Option.map fun m => (rooms.named m).1) (fun | some (.inl file) => fun ask => (file.2.1, ask.2) | _ => id) (fun _ => rfl) (stampsOf · false) (List Ride.Made)
variable (tie)
def ridingUnder (tags : Bool → Bytes) : ServiceSimulator ((Ride.Linked staff.tagged.Mode ℕ).also (List Ride.Made)) (Option (List Bool × List ℕ)) (Option (List ℕ)) := let names := rooms.namesTagged (rooms.own.stamped ((rooms.setup 0).onlyIndexed tags))
  Ride.simulatorWithLinks (Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank names) (staff.riding tie.only · |>.rider) (staff.ties tie.only).attach (Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank names) budget
end Rooms
end

/-! ## Proofs -/

namespace Twinned
open _root_.KL.Final.Proof Ride
attribute [local irreducible] Outer.check
def Meek {I : Interface} (s : Service I) : Prop := Timid s ∧ s.start.QueryBound (2 ^ 61) ∧ ∀ σ, (∀ m l, (s.batch σ m l).QueryBound (2 ^ 53 + 2 ^ 48)) ∧ ∀ i y, (s.part σ i y).QueryBound 0
theorem meekOf {I : Interface} {s : Service I} (k : Timid s ∧ s.start.QueryBound (2 ^ 53 + 2 ^ 48 + 2 ^ 56) ∧ ∀ σ, (∀ m l, (s.batch σ m l).QueryBound (2 ^ 53 + 2 ^ 48)) ∧ ∀ i y, (s.part σ i y).QueryBound 0) : Meek s := ⟨k.1, ManyProofsKit.qb_mono (by norm_num) k.2.1, k.2.2⟩
abbrev askedOnce [Lifetime] : ℕ := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 54
theorem onceError_le [Lifetime] {budget : LinkBudget} {opens serves spare q : ℕ} {z : ProverSizes} (few : budget.batches + 1 ≤ serves) (links : budget.links ≤ 2 ^ 15) (more : q ≤ askedOnce)
    (sizes : z.states ≤ 2 ^ 26 + 2 ∧ z.oracles ≤ 2 ^ 24 ∧ z.slots ≤ 2 ^ 24 ∧ z.start ≤ 2 ^ 48 ∧ z.batch ≤ 2 ^ 51) :
    errorWithLinks budget ⟨opens, serves, spare, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ z (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48) 1 Lifetime.turns q + 1 / 2 ^ 143 + 1 / 2 ^ 250 ≤ Lifetime.square / 2 ^ 170 := by
  have none k (le : k ≤ serves) : overload 1 serves k = 0 := by
    rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
    exact fun choice ⟨_, above⟩ => absurd (above.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans le))) (lt_irrefl _)
  have sum {a b c d : ℝ≥0∞} (u : a ≤ 7 * Lifetime.square / 2 ^ 173) (v : b ≤ 1 / 2 ^ 150) (w : c ≤ 1 / 2 ^ 150) (y : 7 * Lifetime.square / 2 ^ 173 + (1 / 2 ^ 150 + 1 / 2 ^ 150) + 1 / 2 ^ 143 + 1 / 2 ^ 250 ≤ d) : a + (b + c) + 1 / 2 ^ 143 + 1 / 2 ^ 250 ≤ d := le_trans (by gcongr) y
  refine sum ?_ ?_ ?_ ?_
  all_goals
  try simp only [widerBounds, widerSizes, hidingErrorWithLinks, Compiler.hidingError, none _ ((min_le_right _ _).trans few), none 1 (le_add_self.trans few), mul_zero, add_zero]
  try grw [links]
  try grw [sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2.1, sizes.2.2.2.2]
  try grw [more]
  over_turns
theorem longer {a b : Bytes} (k : Unrelated a b) (c) : Unrelated a (b ++ c) := ⟨fun u => (List.prefix_or_prefix_of_prefix u (List.prefix_append ..)).elim k.1 k.2, fun u => k.2 ((List.prefix_append ..).trans u)⟩
theorem farUnder {root : Bond.Root} {other : Setup} {request} (k : root.beside other.schedules false request) (bytes : Seal) (same : bytes.batch = other.schedules.describe) (m) : Unrelated root.papers.describe ((other.kernel.under (other.names bytes) bytes.batch.length).describe m) := by
  obtain ⟨-, ⟨-, b⟩, -⟩ := of_decide_eq_true k; replace b := of_decide_eq_true b
  have front (s : PublicFiles) (m) : ((s.names bytes).describe m).take bytes.batch.length = bytes.batch := by obtain ⟨_, _, _ | _⟩ := s; exacts [List.take_length, List.take_left' rfl]
  have e : (other.kernel.under (other.names bytes) bytes.batch.length).describe m = other.schedules.describe ++ m.2.1 ++ ((other.names bytes).describe m.1).drop bytes.batch.length :=
    congrArg (· ++ m.2.1 ++ _) ((front other m.1).trans same)
  rw [e]; exact longer (longer b _) _
theorem rootFar {setup : Setup} {root : Bond.Root} {request} (k : root.beside setup.schedules false request) (apart : ApartOnce setup root) (tags) :
    (root.half false).frame ≠ setup.schedules.guard.frame ∧ Unrelated ((root.half false).bound ++ (root.half false).frame) (setup.schedules.guard.bound ++ setup.onlyIndexed tags true ++ setup.schedules.guard.frame) := by
  obtain ⟨-, -, a, b, -⟩ := of_decide_eq_true k; replace b := of_decide_eq_true b.1
  refine ⟨a, ?_⟩
  unfold Setup.onlyIndexed; split
  · exact longer (longer (apart.2 ‹_›) _) _
  · rw [List.append_nil]; exact b
/-- **The form and klo's check of the twin give it.** -/
theorem _root_.KL.Final.Once.apartByTheChecks {setup : Setup} {root : Bond.Root} {request} (formed : setup.FormedOnce) (k : root.beside setup.schedules false request) : ApartOnce setup root := by
  obtain ⟨-, -, -, ⟨-, b⟩, -⟩ := of_decide_eq_true k
  refine ⟨fun u v e => absurd e (formed.2.2.1 fun | false => u | true => v), fun has => ?_⟩
  have c := b (by revert has; obtain ⟨⟨_, _, _ | _⟩, _, _⟩ := setup <;> exact id)
  replace c := of_decide_eq_true c; exact c
theorem goodIndexes {setup : Setup} {root} (formed : setup.FormedOnce) (apart : ApartOnce setup root) : setup.onceIndexes.Good :=
  ⟨fun g => by cases g <;> simp [Setup.onceIndexes], formed.2.1.1, fun | false, false, _, _, _ | true, true, _, _, _ => ⟨rfl, rfl, rfl⟩ | false, true, a, b, e => apart.1 a b e | true, false, a, b, e => let k := apart.1 b a e.symm; ⟨k.1.symm, k.2.1.symm, k.2.2.symm⟩⟩
theorem makesIndexes (setup : Setup) (h) : setup.outer.make.evaluate h = setup.onceIndexes.made h := funext fun g => by
  show (Guarded.makeOnce ..).evaluate h g = _
  cases g <;> simp only [Guarded.makeOnce, Guarded.makeOne, evaluate_bind, evaluate_pure, cond_true, cond_false, apply_ite (DeterministicOracleAlgorithm.evaluate h)] <;> rfl
theorem onlyTags (setup : Setup) (made : Stamps) : setup.onlyIndexed (setup.onceIndexes.tags made) = setup.kernel.tagsOf made := funext fun g => by
  unfold Setup.onlyIndexed Guarded.tagsOf; split; exacts [if_pos ‹_›, rfl]
/-- The twin passes under the key, on the files as the start shows them. -/
theorem twinOnce {setup : Setup} {base} (t : Bound setup base false) (formed : setup.FormedOnce) {h c} {f : ProofFiles} {m : Ride.Made} : let made := setup.outer.make.evaluate (endRule.on h)
    (t.wideAt fun g => (Guarded.stack setup.kernel g).bound ++ setup.kernel.tagsOf made g).Passes (endRule.on h) (Star.filed false c f (m.1, m.2.getD 0 [], m.2.getD 1 []) (m.2.drop 2)) → f.weights.head? = some 0 →
    ∀ other : Setup, t.root.on setup.schedules false = t.root.on other.schedules false → TakesRoot other t.root → ∀ {Pf} (π : Pf),
    let files : StampedFiles := (([newly ((setup.outer.paste made (c, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate (endRule.on h)) f], [m], stampsOf made false), c)
    (checksTwinOnce other t.root files.root (files.tie t.request, π)).evaluate h = true := by
  intro made yes zero other same taken _ π files
  have := t.takesOnce formed yes zero other same taken
  simp only [Star.filed, List.getD_eq_getElem?_getD, List.getElem?_drop] at this
  simp only [files, checksTwinOnce, StampedFiles.root, StampedFiles.tie, StampedFiles.plain, FirstFiles.tie, FirstFiles.root, FirstFiles.made, List.headD_cons, List.getD_eq_getElem?_getD]
  exact this
theorem oneRider {T : ServiceTypes} {G V X : Type} {Tape} {P : T.Mode → Protocol T.Weights G V} {honest : Honest P X Tape ℕ} {ι} {R : ι → Rider (P honest.first).Name X T.Randomness} {i l x r h e} (one : l = [i]) (free : (R i).draw.QueryBound 0 ∧ (R i).tape.QueryBound 0)
    (m : e ∈ ((Ride.roots honest R l x r).run h).support) : ∃ o : (R i).Own, (o.1.2.Full 32 ∧ o.2.Full 40) ∧ e = [((R i).make x r o ((drawString (P honest.first).randomString).evaluate h) ((R i).shared ((released honest x r).evaluate h))).evaluate h] := by
  subst one; obtain ⟨owns, a, b⟩ := Ride.mem_bind m
  rw [Ride.run_step, PMF.mem_support_pure_iff] at b; subst b
  simp only [List.mapM_cons, List.mapM_nil, bind, pure, through_run_bind, RandomizedOracleAlgorithm.run, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at a
  clear m; obtain ⟨_, ⟨o, m, rfl⟩, _, rfl, rfl⟩ := a
  have none : ((R i).draw.bind fun d => (R i).tape.bind fun t => .done (d, t)).QueryBound 0 := QueryBound.bind' (n := 0) (fun _ => QueryBound.bind' (n := 0) (fun _ => by exact trivial) _ free.2) _ free.1
  refine ⟨o, ⟨?_, KL.salts_full (withSalts_noQuery none ..) m⟩, by simp only [Ride.makeAll, List.mapM_cons, List.mapM_nil, evaluate_bind, evaluate_pure]⟩
  obtain ⟨y, a, b⟩ := (PMF.mem_support_bind_iff ..).1 ((through_run_bind ..).symm ▸ m :)
  obtain ⟨_, -, b⟩ := (PMF.mem_support_bind_iff ..).1 ((through_run_bind ..).symm ▸ b :)
  cases (PMF.mem_support_pure_iff ..).1 b; exact KL.salts_full none a
variable {setup : Setup} {provider : Provider setup} {tie : Tied provider false} (holdings : tie.Holdings) (formed : setup.FormedOnce) (apart : ApartOnce setup tie.root) {budget : LinkBudget} (renews : provider.Renews budget) (w : setup.Weights)
  {X : Type} {text : X → List Token × List Token} {copy : X → ℕ} {join : List Token × List Token → ℕ → X}
include formed apart renews
set_option maxHeartbeats 800000 in
theorem ridesUnder [Lifetime] (room : provider.HasRoom tie.only budget.batches) (parts := 0) : ∃ e, e + 1 / 2 ^ 143 + 1 / 2 ^ 250 ≤ Lifetime.square / 2 ^ 170 ∧ ∀ tags, let bytes := setup.own.stamped (setup.onlyIndexed tags); let x := (w, (holdings w).1)
    let s := Whole.Alone.rooted ((holdings.partsUnder budget w bytes).node budget) x (holdings.rootsUnder budget w bytes)
    Meek s ∧ ZeroKnowledgeBy (tie.ridingUnder budget tags) s (leakWithLinks fun b => setup.kernel.tells (holdings w).2.routine.tables x ⟨b.mode.1, b.members⟩)
      (Limits.withLinks ⟨(provider.tables.admits ·.1), Lifetime.turns, 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + 2 ^ 48, parts⟩) e := by
  obtain ⟨far, places, widest, room⟩ := room
  let S : Spun p128 := setup.kernel; let own := (holdings w).2; let one := (provider.somePlaces, someTag); let L := provider.plans.links setup.schedules.pair
  obtain ⟨-, -, guess, u, v, y, z⟩ := honest_plain (S := setup.kernel) (planned provider) rfl rfl rfl
  obtain ⟨⟨-, links, hopes, -, rare⟩, -⟩ := links_plain (S := setup.kernel) (planned provider) renews.1 rfl rfl rfl renews.2.2.2 0 0
  obtain ⟨-, -, wide, start⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 renews.1).2
  have most : tier setup.schedules.pair ≤ 2 ^ 51 := by unfold tier; split <;> norm_num
  have turn : S.toPair.batchEffort + S.atLink.toPair.sizes.start ≤ 2 ^ 53 + 2 ^ 48 := add_le_add (efforts provider).2 start
  choose V fits using fun i => (provider.tie tie.only i).bound.fits.2.2
  have near := riding_eq ▸ beside tie.only far widest.2
  refine ⟨_, onceError_le (opens := places) (serves := budget.batches + 2) (spare := provider.planned.spare) (z := sup S.toPair.sizes S.atLink.toPair.sizes) (q := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + 2 ^ 48) (Nat.add_le_add_left one_le_two _) renews.2.2.1 (by unfold askedOnce; omega)
    ⟨max_le (show 4 * S.widest + 2 ≤ _ by have : S.widest ≤ _ := u; omega) (show 4 * S.atLink.widest + 2 ≤ _ by have : S.atLink.widest ≤ _ := wide; omega), max_le u wide, max_le v v, max_le y start, max_le (z.trans most) (z.trans most)⟩, fun tags => ?_⟩
  intro bytes x s
  let T := S.under (setup.names bytes) bytes.batch.length; let up (W : S.Witnesses) : T.Witnesses := (W.named _).tagged _
  obtain ⟨c, k, o⟩ := Spun.readyTagged (setup.names bytes) bytes.batch.length (checked setup.accepted).1 (plannedAll provider).1 (ownMeets provider own.routine) formed.1 (Keyed.Proof.plansFree provider)
  refine ⟨?_, ?_⟩
  · let B := T.band (fun _ => up own.routine.tables) (up own.routine.tables, x) (· = (up own.routine.tables, x))
    obtain ⟨good⟩ := Spun.Band.nodeGood (B := B) (budget := budget) (admits := (provider.tables.admits ·.1)) one c.passes (Spun.settled c) k.plans ⟨by rintro _ rfl; exact o, o.less nofun, _, k.meets.totals⟩ k.sizes.1 k.hopes k.overflow guess
      ⟨widest.1, (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans room⟩ (PairLinks.passes_named _ _ links) (Spun.hopes_named hopes _) rare turn renews.2.1
    have shaped := Spun.Band.shaped good
    have few r : (holdings.rootsUnder budget w bytes r).QueryBound (T.toPair.sizes.start + T.index.counts.sum + 1 * (3 * 2 ^ 53 + 11)) := roots_asks (honest := T.dressed provider.planned (up own.routine.tables) one provider.trees) (R := (own.riding · |>.rider)) (l := (provider.kinds tie.only).attach) (x := x) (r := r) (fun _ => ⟨fun _ => trivial, fun _ => trivial⟩)
      (Spun.few_start _ _ c.passes ..) (T.few_string c.passes) fun i => Ridden.few_make (D := own.riding i) ((fits i).pull _) (provider.tie tie.only i).bound.facts.2.2.2.1 _ _
    have all := meekRides good shaped (up own.routine.tables, x) (more := holdings.rootsUnder budget w bytes) (fun h ok lets r => lets.rides (honest := T.dressed provider.planned (up own.routine.tables) one provider.trees) (R := (own.riding · |>.rider)) (x := x) (r := r) (by exact (shaped.2 one (up own.routine.tables, x) r).1.1)
      (fun | ⟨false, _⟩ => tie.bound.shy (fun _ => ⟨_, own.hand ⟨false, .head _⟩⟩) x r | ⟨true, k⟩ => nomatch k) _) few
    have e : T.toPair.sizes.start + T.index.counts.sum ≤ 2 ^ 53 := by have : T.toPair.batchEffort ≤ _ := (efforts provider).2; unfold Pair.batchEffort at this; exact le_trans (by show _ ≤ T.toPair.sizes.start + _ + _ + _ + T.index.counts.sum + 9; omega) this
    exact ⟨all.1, ManyProofsKit.qb_mono (by omega) all.2.1, all.2.2⟩
  have := Spun.rideLinkedBeside (S := T) one one (D := fun i => (provider.tie tie.only i).bound.wide) (g := fun _ z => (up z.1.1, z.1.2)) (hand := fun i => ⟨_, own.hand i⟩) (fun i => (fits i).more (Nat.le_add_right _ (2 ^ 48))) (fun _ => ⟨rfl, fun _ => rfl⟩)
    c.passes (Spun.settled c) k o guess ⟨widest.1, room⟩ ⟨near.1, fun i => ⟨(fun | ⟨false, _⟩ => farUnder tie.beside bytes rfl | ⟨true, k⟩ => nomatch k : ∀ i : {g // g ∈ provider.kinds tie.only}, ∀ m, Unrelated ((provider.tie tie.only i).bound.wide.B.describe (provider.tie tie.only i).bound.wide.mode) (T.describe m)) i, (near.2 i).2⟩,
      (fun | ⟨false, _⟩ => rootFar tie.beside apart tags | ⟨true, k⟩ => nomatch k), (fun | ⟨false, k⟩ => near.4 ⟨false, k⟩ | ⟨true, k⟩ => nomatch k)⟩
    (List.nodup_attach.2 ((by decide : [false, true].Nodup).filter _)) Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 48 + 2 ^ 49) + 2 ^ 48) parts (PairLinks.passes_named _ _ links) (Spun.hopes_named hopes _) rare turn renews.2.1
  unfold Tied.ridingUnder; rw [riding_eq]
  exact this
omit formed apart renews in
set_option maxHeartbeats 800000 in
theorem heldUnder (tags) {h r e} : let bytes := setup.own.stamped tags; let A := provider.nodeUnder budget bytes (holdings w).2.routine.tables
    r ∈ (A.honest.sample.run (endRule.on h)).support → e ∈ ((holdings.rootsUnder budget w bytes r).run (endRule.on h)).support → ∃ c f, ∃ m : Ride.Made, (A.honest.release A.honest.first (w, (holdings w).1) r).evaluate (endRule.on h) = (c, [f]) ∧ e = [m] ∧
      (tie.bound.wideAt fun g => (Guarded.stack setup.kernel g).bound ++ tags g).Passes (endRule.on h) (Star.filed false c f (m.1, m.2.getD 0 [], m.2.getD 1 []) (m.2.drop 2)) ∧ f.weights.head? = some 0 := by
  intro bytes A a c
  let own := (holdings w).2; let x := (w, (holdings w).1)
  unfold Tied.Holdings.rootsUnder at c
  obtain ⟨o, full, rfl⟩ := oneRider (honest := A.honest) (R := (own.riding · |>.rider)) (i := ⟨false, .head _⟩) (x := x) (r := r) rfl ⟨fun _ => trivial, fun _ => trivial⟩ c
  let both := (released A.honest x r).evaluate (endRule.on h); let T := setup.kernel.under (setup.names bytes) bytes.batch.length
  have e : both = _ := release_at (P := T.firstAt provider.planned (provider.somePlaces, someTag)) rfl _ _
  have yes := tie.bound.ridesAt (fun g => (Guarded.stack setup.kernel g).bound ++ tags g) setup.kernel.describe (ready provider).2.plans provider.meets.totals (x := ⟨_, own.hand ⟨false, .head _⟩⟩) own.routine.meets.1 h r o
    ⟨salts_full (x := CodeToy.uniform _) (fun _ => trivial) a, full⟩ (both := both) ((congrArg Prod.fst e).trans (by computes))
  exact ⟨both.1.commitment, shownBy both, _, evaluate_bind .., rfl, yes, (congrArg (·.1.weightsFile.head?) e).trans (Committed.release_mark (Name := ℕ) _ _ fun _ _ _ => rfl)⟩
end Twinned
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} {staff : rooms.Staff} {tie : rooms.Tied (staff.plans 0) false} {room : rooms.Room} {seat : List Token × List Token → rooms.Places} (formed : rooms.FormedOnce) (apart : ApartOnce (rooms.setup 0) tie.root)
  (shaped : TwinFormed (rooms.setup room) tie.root) (taken : TakesRoot (rooms.setup room) tie.root) (all : ListsAll (rooms.setup room) tie.root) (seats : staff.Seats seat) {budget : LinkBudget} (renews : staff.Renews budget) (leaves : staff.Leaves tie.only budget)
namespace Twinned
open _root_.KL.Final.Rooms.Proof Ride
attribute [local irreducible] Outer.check
variable {weights} (own : Holding tie weights) {X : Type} {text : X → List Token × List Token} {copy : X → ℕ} {join : List Token × List Token → ℕ → X}
theorem movedUnder (bytes) : let S := adopting own.routine; let x := (weights, own.safeguard); let N := rooms.namesTagged bytes; let h := Cards.Rooms.sideUnder S.tagged S.someTagged S.blank N
    Whole.Alone.rooted ((own.partsUnder budget bytes).node budget) x (own.rootsUnder budget bytes) = serviceWithLinks h own.rider (staff.ties tie.only).attach (Cards.Rooms.renewalsUnder S.tagged S.links S.someTagged S.blank N) budget x ∧
    own.rootsUnder budget bytes = Ride.roots h own.rider (staff.ties tie.only).attach x :=
  staff.tagged.adoptedRootsUnder (rooms.namesTagged bytes) (weights, own.safeguard) staff.links staff.someTagged (2 ^ 26) own.routine.tables staff.tables (fun s m => own.routine.fill s ⟨m.1, m.2.1⟩) (weights, own.safeguard) (adopting own.routine).blank own.rider (staff.ties tie.only).attach budget
set_option maxHeartbeats 800000 in
theorem heldUnder (tags) {h r e} : let bytes := rooms.own.stamped tags; let A := own.routine.nodeUnder budget bytes
    r ∈ (A.honest.sample.run (endRule.on h)).support → e ∈ ((own.rootsUnder budget bytes r).run (endRule.on h)).support → ∃ c f, ∃ m : Ride.Made, (A.honest.release A.honest.first (weights, own.safeguard) r).evaluate (endRule.on h) = (c, [f]) ∧ e = [m] ∧
      ((staff.joined tie).bound.wideAt fun g => (Guarded.stack (rooms.setup 0).kernel g).bound ++ tags g).Passes (endRule.on h) (Star.filed false c f (m.1, m.2.getD 0 [], m.2.getD 1 []) (m.2.drop 2)) ∧ f.weights.head? = some 0 := by
  intro bytes A a c
  let S := adopting own.routine; let x := (weights, own.safeguard); let N := rooms.namesTagged bytes; let P := Cards.Rooms.sideUnder S.tagged S.someTagged S.blank N
  rw [(movedUnder own bytes).2] at c
  obtain ⟨o, full, rfl⟩ := Final.Twinned.oneRider (honest := P) (R := own.rider) (i := ⟨false, .head _⟩) (x := x) (r := r) rfl ⟨fun _ => trivial, fun _ => trivial⟩ c
  let both := (released P x r).evaluate (endRule.on h); let C := S.tagged.best.named N
  have e : both = _ := release_at (P := C.firstAt S.someTagged) rfl _ _
  have yes := (S.joined tie).bound.ridesAt (fun g => (Guarded.stack (rooms.setup 0).kernel g).bound ++ tags g) (rooms.setup 0).kernel.describe S.footing.passes S.meets.totals (x := ⟨_, held own⟩) (S.meets.totals.owes _) h r o
    ⟨salts_full (x := CodeToy.uniform _) (fun _ => trivial) a, full⟩ (both := both) ((congrArg Prod.fst e).trans (by computes))
  have start := (staff.tagged.adoptedOnceUnder N x staff.links staff.someTagged (2 ^ 26) own.routine.tables staff.tables (fun s m => own.routine.fill s ⟨m.1, m.2.1⟩) x S.blank).2.1 staff.someTagged r
  exact ⟨both.1.commitment, shownBy both, _, (congrArg (DeterministicOracleAlgorithm.evaluate _) start).trans (evaluate_bind ..), rfl, yes, (congrArg (·.1.weightsFile.head?) e).trans (Committed.release_mark (Name := ℕ) _ _ fun _ _ _ => rfl)⟩
include formed
section
include apart renews leaves
set_option maxHeartbeats 800000 in
attribute [local irreducible] Final.Twinned.Meek in
theorem ridesUnder [Lifetime] (parts := 0) : ∃ e, e + 1 / 2 ^ 143 + 1 / 2 ^ 250 ≤ Lifetime.square / 2 ^ 170 ∧ ∀ tags, let bytes := rooms.own.stamped ((rooms.setup 0).onlyIndexed tags); let x := (weights, own.safeguard); let C := (adopting own.routine).tagged
    let s := Whole.Alone.rooted ((own.partsUnder budget bytes).node budget) x (own.rootsUnder budget bytes)
    Final.Twinned.Meek s ∧ ZeroKnowledgeBy (ridingUnder budget tie tags) s (leakWithLinks (C.best.tells x)) (Limits.withLinks ⟨C.Fits x, Lifetime.turns, 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + 2 ^ 48, parts⟩) e := by
  let S := adopting own.routine; let l := (staff.ties tie.only).attach
  obtain ⟨far, places, widest, room⟩ := leaves
  let b := (staff.joined tie).bound
  obtain ⟨V, fits⟩ := b.fits.2.2
  obtain ⟨-, q, p⟩ := steady S
  have beside : Spun.Beside S.troupe.best.S S.troupe.best.H (staff.riding tie.only) places (1 / 2 ^ 381) := Joined.nextTo (fun i => staff.joined (staff.tie tie.only i))
    (fun a b => far _ (Option.get_mem (List.mem_filter.1 a).2) _ (Option.get_mem (List.mem_filter.1 b).2)) fun i => widest.2 _ _ (Option.get_mem _)
  have ride : staff.riding tie.only = fun _ => b.wide.pull fun y => ⟨_, (staff.joined tie).hand y⟩ := funext fun | ⟨false, _⟩ => rfl | ⟨true, k⟩ => nomatch k
  rw [ride] at beside
  refine ⟨_, Final.Twinned.onceError_le (opens := places) (spare := S.tagged.best.H.spare) (z := ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩) (serves := budget.batches + 2) (q := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + 2 ^ 48)
    (Nat.add_le_add_left one_le_two _) renews.2.1 (by unfold Final.Twinned.askedOnce; omega) (by norm_num), fun tags => ?_⟩
  intro bytes x C s
  let N := rooms.namesTagged bytes; let D := C.best.named N; have k := Final.Keyed.Proof.steady formed.1 S; have k₀ := Final.Keyed.Proof.steady formed.1 staff
  have met m l (a : C.Fits x m l) : D.Met x m l := (congrFun₃ (Troupe.same_named (C := C.best) N).1 ..).mpr a.met
  have some := (Final.Proof.facts (rooms.setup 0)).2.1.some
  refine Eq.mpr (congrArg (fun s : Service ((Ride.Linked staff.tagged.Mode ℕ).also (List Ride.Made)) => Final.Twinned.Meek s ∧ ZeroKnowledgeBy (ridingUnder budget tie tags) s _ _ _) (movedUnder own bytes).1) ⟨?_, ?_⟩
  · obtain ⟨good⟩ := (k.1.named (C := C.best) N).nodeGood (C := D) (trees := 2 ^ 26) (budget := budget) (first := S.someTagged) (blank := S.blank) (V := (· = x)) (admits := C.Fits x) (k.2.namedLink (C := C.best) N) (PairLinks.passes_named _ _ q)
      (by rintro y m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [met _ _ a, (congrFun₃ (Troupe.same_named (C := C.best) N).1 ..).mpr (Final.Keyed.Proof.idle formed.1 S m).met]) (by norm_num) some (work S.asAsked) (Nat.add_comm ..).le p ⟨le_rfl, le_rfl⟩ renews.1
    have shaped := Troupe.shaped good
    have yes : D.S.passes := (k.1.named (C := C.best) N).one.base.1.passes
    have few r : (Ride.roots (Cards.Rooms.sideUnder C S.someTagged S.blank N) own.rider l x r).QueryBound (D.S.toPair.sizes.start + D.S.index.counts.sum + 1 * (3 * 2 ^ 53 + 11)) := roots_asks (honest := Cards.Rooms.sideUnder C S.someTagged S.blank N) (R := own.rider) (l := l) (x := x) (r := r)
      (fun _ => ⟨fun _ => trivial, fun _ => trivial⟩) (Spun.few_start (H := D.H) (W := D.W) some (2 ^ 26) yes some x r) (Spun.few_string D.S yes) fun _ => Ridden.few_make (D := b.wide.pull fun _ => ⟨_, own.hand⟩) (fits.pull _) b.facts.2.2.2.1 x r
    have u : D.S.index.counts.sum ≤ 2 ^ 53 := ((Nat.le_add_left ..).trans (Nat.le_add_right _ 9)).trans (work S.asAsked 0); have v : D.S.toPair.sizes.start ≤ 2 ^ 48 := p.1
    have most {a b : ℕ} (u : a ≤ 2 ^ 48) (v : b ≤ 2 ^ 53) : a + b + 1 * (3 * 2 ^ 53 + 11) ≤ 2 ^ 56 := by clear * - u v; omega
    have all := meekRides good shaped x (n := 2 ^ 56) (more := Ride.roots (Cards.Rooms.sideUnder C S.someTagged S.blank N) own.rider l x) (fun h ok lets r => lets.rides (honest := Cards.Rooms.sideUnder C S.someTagged S.blank N) (R := own.rider) (x := x) (r := r) (by exact (shaped.2 S.someTagged x r).1.1)
      (fun _ => b.shy (fun _ => ⟨_, own.hand⟩) x r) _) fun r => ManyProofsKit.qb_mono (most v u) (few r)
    have meek := Final.Twinned.meekOf all; exact meek
  have := Troupe.ridesBeside (C := D) (W₀ := staff.tables.named _) (t := staff.tagged.best.tables) (v := C.verdict) (D := fun _ => b.wide) (admits := C.Fits x) (serves := budget.batches + 2) (asks := 2 ^ 53 + 2 ^ 48) (f := fun _ z => (z.1.1.named _, z.1.2))
    (hand := fun _ => ⟨_, held own⟩) (hand₀ := fun _ y => ⟨_, (staff.joined tie).hand y⟩) (l := l) S.someTagged staff.someTagged S.blank staff.blank (2 ^ 26) ⟨k.1.named (C := C.best) N, k.2.namedLink (C := C.best) N⟩ ⟨k₀.1.named (C := staff.tagged.best) N, k₀.2.namedLink (C := staff.tagged.best) N⟩
    (fun _ => fits.more (Nat.le_add_right ..)) (fun _ => ⟨rfl, fun _ => rfl⟩) ⟨beside.1, fun i => ⟨fun m => (beside.2 i).1 m, (beside.2 i).2⟩, fun _ => Final.Twinned.rootFar (setup := rooms.setup 0) (tie.beside 0) apart tags, beside.4⟩
    (fun _ m => Final.Twinned.farUnder (other := rooms.setup m.1) (tie.beside m.1) (bytes.at m.1) rfl m.2) (by norm_num) some (work S.asAsked) (Nat.add_comm ..).le (PairLinks.passes_named _ _ q) met
    (fun m => (congrFun₃ (Troupe.same_named (C := staff.tagged.best) N).1 ..).mpr (Final.Keyed.Proof.idle formed.1 staff m).met) p ⟨widest.1, room⟩ budget renews.1 Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + 2 ^ 48) parts
    (List.nodup_attach.2 ((by decide : [false, true].Nodup).filter _))
  unfold ridingUnder; rw [ride]
  exact this
end
end Twinned
end Rooms
end KL.Final
