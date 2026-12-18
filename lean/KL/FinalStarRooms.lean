-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalStarRooms.lean: setups and kits of rooms under common roots, in one view. -/
import KL.FinalStar
import KL.FinalRoomsRide
import KL.StarTroupe
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
namespace Joined
variable {setup : Setup} {provider : Footing setup} {guard : Bool} (t : Joined provider guard)
def Matches (x : setup.Weights × setup.Safeguard) (y : Rows) : Prop := clip (t.root.half guard).shape y = y ∧ if guard then Bond.Equal t.root.pairs y x.2.1 else Bond.Equal t.root.pairs x.1.1 y
abbrev Rule : Type := {rows : setup.Weights × setup.Safeguard → Rows // ∀ x, t.Matches x (rows x)}
abbrev under (rule : t.Rule) : Joined provider guard := { t with rows := rule.1, equal := rule.2 }
/-- The honest side at any rows of the root. -/
def free : {guard : Bool} → (t : Joined provider guard) → Ridden p128 (t.Rule × setup.kernel.Secrets) (setup.kernel.Both provider.planned)
  | true, t | false, t => { t.ridden with once z := t.ridden.once z.2, root z := (t.under z.1).ridden.root z.2, W z := t.ridden.W z.2, mix z := (t.under z.1).ridden.mix z.2 }
def secret {x y} (k : t.Matches x y) : t.Rule × setup.kernel.Secrets := (⟨fun x' => if x' = x then y else t.rows x', fun x' => by dsimp only; split; exacts [‹x' = x› ▸ k, t.equal x']⟩, x)
def blank : t.Rule × setup.kernel.Secrets := (⟨t.rows, t.equal⟩, provider.tables.model.blank, provider.tables.blank)
/-- The root's texts, and the matrices that its proofs draw. -/
def told := (t.root.half guard, drawnKinds (t.root.on setup.schedules guard).kinds (Bridge.movesOf (t.root.half guard)))
end Joined
/-- The provider of a setup, or of rooms on one pair of commitments. -/
inductive Member
  | setup (setup : Setup) (provider : Provider setup) (budget : LinkBudget)
  | rooms {kinds} (rooms : Rooms kinds) (provider : rooms.Provider) (budget : LinkBudget)
namespace Member
/-- The setup whose one-time files it has. -/
def base : Member → Setup | setup s .. => s | rooms r .. => r.setup 0
def budget : Member → LinkBudget | setup _ _ b | rooms _ _ b => b
def plans : Member → Scrolls | setup _ P _ => P.plans | rooms _ P _ => P.plans 0
def Renews : Member → Prop | setup _ P b | rooms _ P b => P.Renews b
/-- No batch begins as these bytes do. -/
def Apart (bytes : Bytes) : Member → Prop | setup s .. => Unrelated bytes s.schedules.describe | rooms r .. => ∀ room, Unrelated bytes (r.files room).schedules.describe
def Places : Member → Type | setup s .. => s.Places | rooms r .. => r.Places
abbrev Secrets (M : Member) : Type := M.base.Weights × M.base.Safeguard
def admits [Lifetime] : (M : Member) → Option M.Places → List ClientRequest → Prop | setup _ P _ => P.limitsWithLinks.admits | rooms _ P _ => P.limits.admits
/-- Weights at which first rooms fit too. -/
def Quiet : (M : Member) → M.Secrets → Prop
  | setup .., _ => True
  | rooms r P _, x => ∀ room, P.first room → (r.files room).layout.lineup.hushed ((r.files room).layout.at .weight x.1.1 x.1.1)
/-- Where a batch is proved. -/
def route : (M : Member) → M.Secrets → Option M.Places → List ClientRequest → Option M.Places | setup .., _ => fun asked _ => asked | rooms _ P _, x => P.route x.2 x.1
/-- The leak, with the places where the batch was proved. -/
def leak : (M : Member) → M.Secrets → VerifiableInference.Batch (Option M.Places) → PMF ((Option M.Places × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ))
  | setup _ P _, x => fun batch => (P.leakWithLinks x.2 x.1 batch).map fun told => ((batch.mode, told.1), told.2)
  | rooms _ P _, x => P.leak x.2 x.1
def Tables : Member → Type | setup _ P _ | rooms _ P _ => P.Tables
def ownTables : (M : Member) → M.Tables | setup _ P _ => ⟨P.tables, P.meets, rfl, rfl⟩ | rooms _ P _ => ⟨(P.tables, P.fill), P.meets, fun w s i l h => (P.picks w s i l h).2⟩
def filling : (M : Member) → M.Tables → {W // let H := M.plans.plans M.base.schedules.pair; M.base.kernel.Meets H W ∧ H.passes M.base.kernel.toPair}
  | setup s P _, T => ⟨T.1, T.2.1, (honest_plain (S := s.kernel) (Proof.planned P) rfl rfl rfl).1.1⟩
  | rooms _ P _, T => ⟨T.1.1, T.2.1, P.footing.passes⟩
def footing (M : Member) (T : M.Tables) : Footing M.base := ⟨M.plans, (M.filling T).1, (M.filling T).2.1, (M.filling T).2.2⟩
def parts : (M : Member) → (T : M.Tables) → Star.Parts M.Places M.Secrets (M.base.kernel.Both (M.footing T).planned × Salts) ℕ
  | setup s P b, T => (s.kernel.node P.planned T.1 (P.plans.links s.schedules.pair) P.somePlaces b).parts
  | rooms _ P b, T => let P := P.taking T; (P.troupe.best.node P.links P.somePlaces P.blank (2 ^ 26) b).parts
def score : (M : Member) → M.Secrets → Option M.Places → ClientRequest → Option ℕ
  | setup s P _, x => (s.kernel.scores P.firstClass x.1).label
  | rooms _ P _, x => (Cards.Rooms.scores P.troupe P.firstClass x.1).label
def classes {Mode : Type} : Carrier Mode (Option ℕ) :=
  { write := fun _ score => withClass (score.getD 0), unwrite := fun _ member => { member with prompt := member.prompt.tail }, Clean := fun _ _ => True, unwrite_write := fun _ _ _ _ _ => rfl }
variable (M : Member) (T : M.Tables) (x : M.Secrets)
abbrev node : Star.Node ℕ := (M.parts T).node M.budget
def unruled : Service (Ride.Linked M.Places ℕ) := ((M.node T).service x).grading { classes with label := M.score x }
end Member
/-- **Members with their tables, roots, and bonds or twins**, each between one member and one root. A root is committed once, by the plans of one of its bonds. -/
structure Circle where
  (n m k : ℕ)
  member : Fin n → Member
  tables : ∀ i, (member i).Tables
  memberOf : Fin k → Fin n
  rootOf : Fin k → Fin m
  guard : Fin k → Bool
  tie : ∀ e, Joined ((member (memberOf e)).footing (tables _)) (guard e)
  maker : Fin m → Fin k
  makes : ∀ j, rootOf (maker j) = j
  same : ∀ e, guard e = guard (maker (rootOf e)) ∧ (tie e).told = (tie (maker (rootOf e))).told
namespace Circle
variable (J : Circle)
/-- Weights and safeguard of each member, and the rows of each root. -/
structure Secrets where
  own : ∀ i, (J.member i).Secrets
  rows : Fin J.m → Rows
  tied : ∀ e, (J.tie e).Matches (own (J.memberOf e)) (rows (J.rootOf e))
def star : Compiler.Star ℕ where
  n := J.n
  m := J.m
  k := J.k
  node i := (J.member i).node (J.tables i)
  stock j := (J.tie (J.maker j)).free.stock (J.tie (J.maker j)).blank
  bond e := (J.tie e).free.bond ((J.tie e).blank, fun _ _ => 0, fun _ _ => 0)
  nodeOf := J.memberOf
  stockOf := J.rootOf
abbrev Files : Type := (Fin J.m → Star.Posted) × (Fin J.k → List Bytes)
abbrev interfaceAsRun : Interface := ((Ride.Linked Unit ℕ).all fun i => Option (J.member i).Places).also J.Files
/-- A turn names its member, and a batch's file the places that proved it. -/
abbrev interface : Interface := naming J.interfaceAsRun
def limits [Lifetime] : Limits J.interface.Mode := .all (fun i => (J.member i).admits) Lifetime.turns (2 ^ 64) (2 ^ 64)
def Renews : Prop := ∀ i, (J.member i).Renews
/-- No bond begins as a batch does; the bonds count as one more batch on a member's copies; a root's copy has room for the places of all its bonds. -/
structure HasRoom : Prop where
  few : J.n ≤ 16 ∧ J.k ≤ 32
  apart : ∀ e i, (J.member i).Apart (J.tie e).root.papers.describe
  members : ∀ i, let opens := Scrolls.opens (J.member i).base.schedules.pair; ∃ places, (opens ≤ places ∧ ∀ g, ∑ e with J.memberOf e = i ∧ J.guard e = g, (J.tie e).places ≤ places) ∧
    places * ((J.member i).budget.batches + 1) ≤ opens * (J.member i).plans.serves (J.member i).base.schedules.pair
  roots : ∀ j, let t := J.tie (J.maker j); ∑ e with J.rootOf e = j, (J.tie e).places ≤ t.places * t.plansOf.serves
/-- The same beside other tables. -/
def taking (tables : ∀ i, (J.member i).Tables) : Circle := { J with tables, tie e := { J.tie e with } }
variable {J} (x : J.Secrets)
def Secrets.hands : J.star.Secrets := ⟨x.own, fun j => (J.tie (J.maker j)).secret (x.tied _), fun e r d => ((J.tie e).secret (x.tied e), r.1, Tied.retape [(J.tie e).told.1.tail - 1, (J.tie e).told.1.rows - 1] d)⟩
def route (asked : J.interface.Mode) (requests : List ClientRequest) : J.interface.Mode := ⟨asked.1, (J.member asked.1).route (x.own _) asked.2 requests⟩
def Secrets.Quiet : Prop := ∀ i, (J.member i).Quiet (x.own i)
def leak (batch : VerifiableInference.Batch J.interface.Mode) : PMF ((J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) :=
  ((J.member batch.mode.1).leak (x.own _) ⟨batch.mode.2, batch.members⟩).map fun told => ((⟨batch.mode.1, told.1.1⟩, told.1.2), told.2)
def Secrets.taking (tables) : (J.taking tables).Secrets := ⟨x.own, x.rows, x.tied⟩
end Circle
def Setup.copyShape (s : Setup) (c : Bool) : TreeShape := Iop.Size.tree (bif c then ⟨(s.kernel.guard.codeAt true).n, 16 * s.kernel.guard.rows⟩ else ⟨(s.kernel.codeAt true).n, 16 * s.kernel.rows⟩) (.salted 2 false, false)
namespace Joined
variable {setup setup' : Setup} {provider : Footing setup} {provider' : Footing setup'} {g g' : Bool} (t : Joined provider g)
theorem each : t.free.Each (fun z => setup.kernel.Shares provider.planned provider.tables g z.2) t.both.certs t.both.tails (1 / 2 ^ 180) (2 ^ 25) (2 ^ 53 + 2 ^ 48) := fun z => by
  obtain ⟨V, f⟩ := (fits (t.under z.1)).2.2
  cases g <;> exact ⟨V, (f.more (Nat.le_add_right ..)).only z.2⟩
theorem freeFacts : let D := t.free; D.front = g ∧ D.B.guess D.H ≤ 1 / 2 ^ 381 ∧ D.B.toils false 32 ∧ effort (D.B.online true) ≤ 2 ^ 53 ∧ D.B.describe D.mode = t.root.papers.describe ∧
    D.H.opens = t.places ∧ D.plans.opens * D.plans.serves = t.places * t.plansOf.serves := by
  have a := (fits t).2.1; have b := (sits t).form.2.1 false; have c := second t
  cases g <;> exact ⟨rfl, a, b, c, rfl, rfl, rfl⟩
theorem rootFacts {x y} (k : t.Matches x y) : let A := t.free.A; let h := t.told.1
    (A.code = h.code ∧ A.longer = h.longer ∧ A.rows = h.rows ∧ A.tail = h.tail ∧ domLeaf A.toGround = domLeaf setup'.kernel.toGround) ∧ (t.free.root (t.secret k)).1 = y ∧
    ∀ {a b} (d : Tape p128 a b), A.tailOf t.free.plans (Tied.retape [h.tail - 1, h.rows - 1] d) 1 = tapeLeaf d 1 [h.tail - 1, h.rows - 1] := by
  obtain ⟨_, f⟩ := each t (t.secret k)
  obtain ⟨tail, two, room, -⟩ := of_decide_eq_true f.side.2.1; have rows := (of_decide_eq_true f.side.1).2.2.1
  have e {a b} (d : Tape p128 a b) := Proof.retape_leaf (shape := [t.free.A.tail - 1, t.free.A.rows - 1]) d two (le_of_eq_of_le (by simp only [volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room)
  have dom : domLeaf t.kernel.toGround = domLeaf setup'.kernel.toGround := by obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup' <;> rfl
  cases g
  · exact ⟨⟨rfl, rfl, rfl, rfl, dom⟩, (clip_congr fun l m => (if_pos m).trans (congrFun (if_pos rfl) l)).trans k.1, e⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, dom⟩, if_pos rfl, e⟩
theorem carried (t' : Joined provider' g') (same : t.told = t'.told) {x x' y} (k : t.Matches x y) (k' : t'.Matches x' y) (d) {side} : let D := t.free; let D' := t'.free; let d' := Tied.retape [t.told.1.tail - 1, t.told.1.rows - 1] d
    Shows side (D'.name, ⟨(D'.A.codeAt true).n, 16 * D'.A.rows⟩, D'.word (t'.secret k') d) ∧ D'.A.CpIndex (D'.root (t'.secret k')) (D'.A.tailOf D'.plans d 1) side.data.1 →
    Shows side (D.name, ⟨(D.A.codeAt true).n, 16 * D.A.rows⟩, D.word (t.secret k) d') ∧ D.A.CpIndex (D.root (t.secret k)) (D.A.tailOf D.plans d' 1) side.data.1 := by
  obtain ⟨a, b, c⟩ := rootFacts (setup' := setup) t k; obtain ⟨a', b', -⟩ := rootFacts (setup' := setup) t' k'
  simp only [Shows, Ridden.word, System.CpIndex, c, b, b']
  simp only [System.wordOf, System.rowsOf, System.tailOf, Programs.codeAt, a, a', same, imp_self]
theorem shapes (t' : Joined provider' g') (same : t.told = t'.told) (some c) : ((t.free.bond some).copy c).2 = (t.free.bond some).order t'.free.rider.part.copy.2
    setup.copyShape c := by
  have a := (rootFacts (setup' := setup) t (t.equal t.blank.2)).1; have a' := (rootFacts (setup' := setup) t' (t'.equal t'.blank.2)).1
  rw [show t'.free.rider.part.copy.2 = Iop.Size.tree ⟨(t.free.A.codeAt true).n, 16 * t.free.A.rows⟩ (.salted 2 false, false) from
    congrArg (Iop.Size.tree · _) (show (⟨(t'.free.A.codeAt true).n, 16 * t'.free.A.rows⟩ : Iop.Size) = _ by simp only [Programs.codeAt, a, a', same])]
  cases g <;> cases c <;> rfl
end Joined
namespace Member
variable (M : Member) (T : M.Tables) (x : M.Secrets)
theorem begins {y} (b : (M.node T).Begins y) : (∃ u, y = chainInput Ride.zeros "batch" u ∧ ∀ a d, M.Apart a → a ++ d ≠ u) ∨ ∃ l ∈ ["link", "link2", "weights", "safeguard", "sample", "sample2"], ∃ d, y = chainInput Ride.zeros l d := by
  have far (s : Setup) (m a d d') (k : Unrelated a s.schedules.describe) : a ++ d ≠ s.kernel.describe m ++ d' := by
    obtain ⟨r, v⟩ : s.schedules.describe <+: s.kernel.describe m := by obtain ⟨⟨_, _, _ | _⟩, _⟩ := s; exacts [List.prefix_rfl, List.prefix_append ..]
    rw [← v, List.append_assoc]; exact k.ne _ _
  cases M
  case setup s P n => exact (Spun.begins (S := s.kernel) (H := P.planned) (W := T.1) (L := P.plans.links s.schedules.pair) (first := P.somePlaces) (budget := n) b).imp_left fun ⟨m, _, u⟩ => ⟨_, u, fun _ _ => far _ m _ _ _⟩
  case rooms P n => exact let P := P.taking T; (Troupe.begins (C := P.troupe.best) (L := P.links) (first := P.somePlaces) (blank := P.blank) (trees := 2 ^ 26) (budget := n) b).imp_left fun ⟨m, _, u⟩ => ⟨_, u, fun _ _ k => far _ m.2 _ _ _ (k m.1)⟩
theorem leak_eq : M.leak x = routedLeak (I := Ride.Linked M.Places ℕ) (M.route x) (Labels.leak { classes with label := M.score x } ((M.node T).leak x)) := by
  cases M
  case setup s P _ => exact funext fun b => congrArg (PMF.map _) (congrFun (Proof.leak_eq (P.taking T) ..) b).symm
  case rooms P _ => exact (Rooms.Proof.leak_eq (P.taking T) ..).symm
theorem someQuiet : ∃ x, M.Quiet x := by
  cases M
  case setup P _ => exact ⟨P.provers.blank, trivial⟩
  case rooms P _ => exact let ⟨w, k⟩ := Rooms.Proof.quiet P.toStaff; ⟨(w, P.tables.blank), k⟩
end Member
namespace Circle
open _root_.KL.Final.Joined
variable {J : Circle} (renews : J.Renews) (room : J.HasRoom) {standIn : J.Secrets} (quiet : standIn.Quiet) (x : J.Secrets)
include renews room quiet
omit renews room quiet
/-- The premises can be met by several services of one member on one root, each with commitments of its own, at any weights and safeguard. -/
theorem isNotEmpty {M : Member} {T guard} (t : Joined (M.footing T) guard) (renews : M.Renews) (apart : M.Apart t.root.papers.describe) {n} (few : n < 16 ∧ n < t.plansOf.serves)
    (room : let opens := Scrolls.opens M.base.schedules.pair; max opens t.places * (M.budget.batches + 1) ≤ opens * M.plans.serves M.base.schedules.pair) :
    let J : Circle := ⟨n + 1, 1, n + 1, fun _ => M, fun _ => T, id, 0, fun _ => guard, fun _ => t, 0, fun _ => Subsingleton.elim .., fun _ => ⟨rfl, rfl⟩⟩
    J.Renews ∧ J.HasRoom ∧ ∀ x : M.Secrets, ∃ secrets : J.Secrets, secrets.own = fun _ => x :=
  ⟨fun _ => renews, ⟨⟨few.1, few.1.trans (by norm_num)⟩, fun _ _ => apart,
    fun i => ⟨_, ⟨le_max_left .., fun _ => (Finset.sum_le_sum_of_subset (t := {i}) fun _ m => Finset.mem_singleton.2 (Finset.mem_filter.1 m).2.1).trans ((Finset.sum_singleton ..).trans_le (le_max_right ..))⟩, room⟩,
    fun _ => (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (by simpa [mul_comm] using Nat.mul_le_mul_left t.places few.2)⟩, fun x => ⟨⟨fun _ => x, fun _ => t.rows x, fun _ => t.equal x⟩, rfl⟩⟩
end Circle
end KL.Final
