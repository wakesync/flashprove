-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchKeyMet.lean: the premises of the games over runs, and equal commit files, behind the programs' yeses.
Limits. klr keys tests that equal blocks give equal commit files among the lines that it is given, short of a collision (KL/DeriveRun); here a planner's split is met on a list of inputs whose lines were compared, or taken on trust.
Collisions of BLAKE2b among the named files are ruled out by premise, on the whole family: so it is a list that is fixed ahead, not all admitted inputs. No program compares that a line and a kept file have one pin, spec and certificates. -/
import KL.ArchKeyFiles
import KL.FinalKeysOnceCheck
import KL.FinalKitsCommon
import KL.OnceSchemeEmpty
namespace KL.Klp.Rooms
open KL.Main KL.Klv KL.Bridge
theorem room_marks {proofs once batch plans first text tokens pin src T laid x F} (texts : papers src = .ok (T, true) ∧ laidBy (laidOf src) = laid) (told : ∀ y ∈ settings T laid text tokens, y.map (·.1) = F)
    (run : room proofs once batch plans first text tokens pin src = some x) : (x.copy = copyOf T laid F ∧ x.model.form.1.2.2.2 = T.model.frame) ∧ named T laid F = some x.ground ∧ (x.second = none ∨ x.second = namedSecond T laid F) := by
  simp only [room, KL.Main.pinned, texts.1, texts.2, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at run
  obtain ⟨-, y, z, g, n, run⟩ := run; rw [told y z] at n run
  generalize plans.map wide = Y at run; cases Y
  · cases run; exact ⟨⟨rfl, rfl⟩, n, .inl rfl⟩
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 run).2; exact ⟨⟨rfl, rfl⟩, n, .inr rfl⟩
end KL.Klp.Rooms
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch
open KL.Klv KL.Main KL.Hash KL.Ends KL.Final KL.Klp.Rooms FlashProve FlashProve.Compiler VerifiableInference
open KL.Bridge hiding Setup
open Quick.Run (L)
open Keyed.OneSetup (Planner PublicParameters Spec Par Pinned)
namespace Proof
section
variable {a b : Setup} {pin texts statement tokens pin' texts' statement' tokens'} (read : a.Read pin texts statement tokens) (read' : b.Read pin' texts' statement' tokens')
def sourced : Final.Proof.Sourced := let T := a.schedules
  ⟨a, texts, a.meaning, ⟨read.read.1, Final.Proof.first read, read.kind⟩, Final.Proof.unfed _, T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩
variable {all : Set Bytes} (apart : Set.InjOn hexDigest all) (m : ∀ x ∈ Tie.digested texts a.schedules a.layout, x ∈ all) (m' : ∀ x ∈ Tie.digested texts' b.schedules b.layout, x ∈ all)
include read read' apart m m'
/-- A log that holds what both hash, without a collision. -/
theorem known : ∃ K : HashCore.Game.Log, (∀ x y d, (x, d) ∈ K → (y, d) ∈ K → x = y) ∧ (∀ k, Tie.Known texts a.schedules a.layout k K) ∧ ∀ k, Tie.Known texts' b.schedules b.layout k K := by
  let l := Tie.digested texts a.schedules a.layout ++ Tie.digested texts' b.schedules b.layout
  refine ⟨l.map fun x => (x, HashCore.Game.fn blake2b x), fun x y d u v => ?_,
    Tie.known (Final.Proof.first read) (Final.Proof.tie a) read.named fun x u => List.mem_map_of_mem (List.mem_append_left _ u), Tie.known (Final.Proof.first read') (Final.Proof.tie b) read'.named fun x u => List.mem_map_of_mem (List.mem_append_right _ u)⟩
  obtain ⟨_, s, ⟨⟩⟩ := List.mem_map.1 u; obtain ⟨_, t, e⟩ := List.mem_map.1 v; obtain ⟨rfl, z⟩ := Prod.mk.inj e
  exact apart ((List.mem_append.1 s).elim (m _) (m' _)) ((List.mem_append.1 t).elim (m _) (m' _)) (by rw [← Tie.hex_blake, ← Tie.hex_blake, evaluate_hash', evaluate_hash', z])
/-- First bytes and frame fix a side's programs and the kinds of their matrices. -/
theorem oneHalf (g : Bool) : let H (s : Setup) := bif g then s.schedules.guard else s.schedules.model
    (H a).bound = (H b).bound → (H a).frame = (H b).frame → H a = H b ∧ drawnKinds a.schedules.kinds (Bridge.movesOf (H a)) = drawnKinds b.schedules.kinds (Bridge.movesOf (H b)) := by
  obtain ⟨K, inj, u, v⟩ := known read read' apart m m'
  have k := Final.Proof.oneHalf inj (i := sourced read) (j := sourced read') (g := g) (l := false) (u _) (v _)
  cases g <;> intro H x y <;> obtain ⟨p, q⟩ := k (congrArg₂ (· ++ ·) x y) <;> exact ⟨p, q.trans (congrArg (drawnKinds _ <| Bridge.movesOf ·) p)⟩
omit read read' in
theorem oneReading (frame : a.schedules.model.frame = b.schedules.model.frame) : reading a.schedules a.layout false = reading b.schedules b.layout false :=
  apart (m _ (List.mem_append_right _ (.head _))) (m' _ (List.mem_append_right _ (.head _))) (tied_eq (Final.Proof.tie a) (Final.Proof.tie b) false frame)
end
/-- Under one reading, weights in one format are in the other (the second premise isn't used). -/
theorem format {a b : PublicFiles} (read : reading a.schedules a.layout false = reading b.schedules b.layout false)
    (_ : (∀ branch, b.Unfixed branch) ∨ (copyOf a.schedules a.layout (a.further.map (·.1))).2 = (copyOf b.schedules b.layout (b.further.map (·.1))).2) (w) (f : a.meaning.Format w) : b.meaning.Format w := by
  obtain ⟨same, -⟩ := Cards.format_read read
  have plain : (pairMeaning b.schedules b.layout).Format w := (congrFun same w).mp (by obtain ⟨_, _ | _, _⟩ := a; exacts [f, f.1])
  obtain ⟨_, _ | _, _⟩ := b; exacts [plain, Says.Further.loose plain rfl]
/-- What a line of klr room says of the files, with plans or without. -/
theorem line {a : PublicFiles} {plans first x} (lined : a.Lined plans first x) : let T := a.schedules; let F := a.further.map (·.1)
    (x.copy = copyOf T a.layout F ∧ x.model.form.1.2.2.2 = T.model.frame) ∧ named T a.layout F = some x.ground ∧ (x.second = none ∨ x.second = namedSecond T a.layout F) ∧
      x.model.indexed = a.kernel.hasIndex false ∧ x.guard.indexed = a.kernel.hasIndex true := by
  obtain ⟨_, _, _, _, read, run⟩ := lined
  have one g : a.kernel.hasIndex g = (bif g then a.schedules.guard else a.schedules.model).part.near.isSome := by obtain ⟨_, _, _ | _⟩ := a <;> cases g <;> rfl
  have k := room_marks read.read (Final.Proof.settled read) run
  rw [one, one]
  exact ⟨k.1, k.2.1, k.2.2, room_indexed _ _ _ _ _ _ _ _ _ read.read run⟩
theorem oneGround {G G' : Klp.Rooms.Ground} {d} (u : (if Klp.Rooms.read (write G) = some G then some (L (blake false (write G))) else none) = some d) (v : (if Klp.Rooms.read (write G') = some G' then some (L (blake false (write G'))) else none) = some d)
    (apart : L (blake false (write G)) = L (blake false (write G')) → write G = write G') : G = G' :=
  have u := Option.ite_none_right_eq_some.1 u; have v := Option.ite_none_right_eq_some.1 v
  Option.some.inj (u.1.symm.trans ((congrArg Klp.Rooms.read (apart ((Option.some.inj u.2).trans (Option.some.inj v.2).symm))).trans v.1))
theorem key_ext {a b : PublicFiles} (g : Bool) : let H (s : PublicFiles) := bif g then s.schedules.guard else s.schedules.model
    H a = H b ∧ drawnKinds a.schedules.kinds (Bridge.movesOf (H a)) = drawnKinds b.schedules.kinds (Bridge.movesOf (H b)) → (g → a.schedules.index.spare = b.schedules.index.spare) →
    (g = false → a.meaning.Format = b.meaning.Format) ∧ (g → a.meaning.Shaped = b.meaning.Shaped) → CommitKey.of a.schedules a.meaning g = .of b.schedules b.meaning g := fun k =>
  Final.Proof.key_ext g (by rw [(Final.Proof.key_parts ..).1, (Final.Proof.key_parts ..).1]; exact k.1) (by rw [(Final.Proof.key_parts ..).2.1, (Final.Proof.key_parts ..).2.1]; exact k.2)
section
variable {J : Type} {f : J → Setup} {pin texts statement tokens : J → _} (read : ∀ i, (f i).Read (pin i) (texts i) (statement i) (tokens i))
include read
theorem alike {all : Set Bytes} (apart : Set.InjOn hexDigest all) (m : ∀ i, ∀ x ∈ Tie.digested (texts i) (f i).schedules (f i).layout, x ∈ all) :
    ∃ wide, Guarded.Alike (fun m : Final.Keyed.Proof.Seat f => (f m.1).kernel) (·.2) wide (fun _ => []) fun _ _ _ => True := by
  let chair (s : Final.Keyed.Proof.Seat f) : Final.Proof.Chair := ⟨sourced (read s.1), s.2⟩
  have k : Guarded.Alike (fun s => (chair s).1.kernel) (chair · |>.2) (Final.Proof.wide <| chair ·) (fun _ => []) fun _ _ _ => True := by
    refine ⟨(Final.Proof.chairs.1 <| chair ·), fun _ _ _ _ _ _ _ _ _ => id, fun s t σ b l H g _ _ => ?_, fun s t σ b H g _ _ => ?_, fun s t σ H g _ _ => ?_⟩ <;>
      obtain ⟨K, inj, u, v⟩ := known (read s.1) (read t.1) apart (m _) (m _) <;> have c := Final.Proof.fixedChairs inj
    · have := c.3 (chair s) (chair t) σ b l H g u v; cases b <;> exact this
    · have := c.4 (chair s) (chair t) σ b H g u v; cases b <;> exact this
    · exact c.5 (chair s) (chair t) σ H g u v
  exact ⟨_, k⟩
theorem kin (formed : ∀ i, (f i).FormedOnce ∧ (f i).Unlisted) (indexed : ∀ i j guard, (f i).kernel.hasIndex guard = (f j).kernel.hasIndex guard)
    (apart : Set.InjOn hexDigest {x | ∃ i, x ∈ Tie.digested (texts i) (f i).schedules (f i).layout ∨ x ∈ (f i).onceDigested}) : Final.Once.Proof.Kin f := by
  have long i : (f i).schedules.model.bound.length = 192 ∧ (f i).schedules.guard.bound.length = 192 ∧ (f i).schedules.describe.length = 128 := by
    have := Final.Proof.first (read i); simp only [firstTied, Bool.and_eq_true, decide_eq_true_eq, List.range, List.range.loop, List.map_cons, hashedFirst, List.cons.injEq] at this; exact ⟨this.2.1.1, this.2.1.2.1, this.2.1.2.2.1⟩
  have k i := PublicFiles.Indexed.of (f i).accepted (formed i).1.1 (formed i).2
  have once i j {g} := Once.frameFixesTheRows (setup := f i) (other := f j) (guard := g) ⟨(read i).named, (read j).named⟩ ⟨(formed i).1, (formed j).1⟩ (apart.mono fun _ u => u.elim (fun u => by exact ⟨i, .inr u⟩) fun u => by exact ⟨j, .inr u⟩)
  exact ⟨⟨fun i => (formed i).1.1, fun i j => (long i).2.2.trans (long j).2.2.symm, fun i j e => PublicFiles.sameIndex_of_frame (k i) (k j) ⟨(read i).named, (read j).named⟩ e (Tie.index_apart apart (fun _ u => ⟨i, .inl u⟩) fun _ u => ⟨j, .inl u⟩),
      alike read apart fun i _ u => ⟨i, .inl u⟩⟩, fun _ => 192, fun i => (formed i).1.2.1, indexed, fun i b _ => by cases b; exacts [(long i).1, (long i).2.1],
    fun i j b b' u v e => let k := (once i j u).2 b' v e; ⟨congrArg (·, Word.point) k.1, k.2⟩, fun i j b u => (once i j u).1⟩
end
end Proof
/-- **Rooms of one kit** have the same commit files on both sides, whatever their lengths and indexes. -/
theorem alikeFiles {a b : PublicFiles} (alike : a.toFiles.Alike b.toFiles) (settings : a.further.map (·.1) = b.further.map (·.1)) (part : Part) : commitFiles a part = commitFiles b part := by
  have k := (alike.secrets settings a.shared b.shared).2; have d := Papers.once_kinds alike.programs alike.matrices; have p := alike.programs
  cases part
  · exact Proof.key_ext false ⟨p.1, by simp only [cond_false, p.1]; exact d.1⟩ nofun ⟨fun _ => k.1, nofun⟩
  · exact Proof.key_ext true ⟨p.2.1, by simp only [cond_true, p.2.1]; exact d.2⟩ (fun _ => (congrArg (·.spare) p.2.2 :)) ⟨nofun, fun _ => k.2⟩
variable [Lifetime] {I : Type} {pp : I → PublicParameters} {passes : ∀ i, Passes (pp i)}
/-- **The files of all runs are of one family**: equal first bytes mean equal programs, and equal frames equal indexes. Any number of runs. -/
theorem Apart.kin (apart : Apart pp passes) : Final.Once.Proof.Kin fun i => (passes i).toPasses.setup :=
  Proof.kin (f := fun i => (passes i).toPasses.setup) (fun i => (passes i).read) (fun i => ⟨(passes i).formed, apart.unlisted i⟩) apart.indexed apart.noCollision
section
variable (apart : Apart pp passes) (i j : I)
include apart
/-- **Equal first bytes and frame give equal commit files of the model**, so for short bf16 beside long too. The premise on fixed parts holds of all files. -/
theorem modelFiles_ofBytes (bound : (pp i).files.schedules.model.bound = (pp j).files.schedules.model.bound) (frame : (pp i).files.schedules.model.frame = (pp j).files.schedules.model.frame)
    (marks : let rest i := let files := (pp i).files; (copyOf files.schedules files.layout (files.further.map (·.1))).2
      (∀ branch, (pp i).files.Unfixed branch ∧ (pp j).files.Unfixed branch) ∨ rest i = rest j) : Shares pp ⟨i, none⟩ ⟨j, none⟩ := by
  have half := Proof.oneHalf (a := (passes i).toPasses.setup) (b := (passes j).toPasses.setup) (passes i).read (passes j).read apart.noCollision (fun _ u => ⟨i, .inl u⟩) (fun _ u => ⟨j, .inl u⟩) false bound frame
  have read := Proof.oneReading (a := (passes i).toPasses.setup) (b := (passes j).toPasses.setup) apart.noCollision (fun _ u => ⟨i, .inl u⟩) (fun _ u => ⟨j, .inl u⟩) frame
  exact ⟨rfl, Proof.key_ext false half nofun ⟨fun _ => funext fun w => propext ⟨Proof.format read (marks.imp_left fun k b => (k b).2) w, Proof.format read.symm (marks.imp (fun k b => (k b).1) .symm) w⟩, nofun⟩⟩
variable {plans first line plans' first' line'} (lined : (passes i).toPasses.setup.Lined plans first line) (lined' : (passes j).toPasses.setup.Lined plans' first' line')
include lined lined'
/-- **The model.** Lines of klr room with the marks that klr copy compares give equal commit files, short of a collision. -/
theorem oneModelFiles (same : line.copy = line'.copy ∧ line.model.form = line'.model.form) : Shares pp ⟨i, none⟩ ⟨j, none⟩ := by
  have u := (Proof.line lined).1; have v := (Proof.line lined').1
  have copy := u.1.symm.trans (same.1.trans v.1)
  exact modelFiles_ofBytes apart i j (congrArg (·.1) copy) (u.2.symm.trans ((congrArg (·.1.2.2.2) same.2).trans v.2)) (.inr (congrArg (·.2) copy))
/-- The same without the ending; the premise on fixed parts holds of all files. No program makes this comparison alone. -/
theorem oneModelFiles_unfixed (same : line.copy.1 = line'.copy.1 ∧ line.model.form = line'.model.form) (free : ∀ branch, (pp i).files.Unfixed branch ∧ (pp j).files.Unfixed branch) : Shares pp ⟨i, none⟩ ⟨j, none⟩ := by
  have u := (Proof.line lined).1; have v := (Proof.line lined').1
  exact modelFiles_ofBytes apart i j ((congrArg (·.1) u.1).symm.trans (same.1.trans (congrArg (·.1) v.1))) (u.2.symm.trans ((congrArg (·.1.2.2.2) same.2).trans v.2)) (.inl free)
/-- **The block.** Lines with the same digest of the block's side, which klr beside compares on a shared commitment, give equal commit files, short of a collision. -/
theorem oneBlockFiles (same : line.second.isSome ∧ line.second = line'.second)
    (noCollision : let bytes i := let files := (pp i).files; write (second files.schedules files.layout (files.further.map (·.1))); L (blake false (bytes i)) = L (blake false (bytes j)) → bytes i = bytes j) (b b') :
    commitFiles (pp i).files (some b) = commitFiles (pp j).files (some b') := by
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 same.1; have e' := same.2.symm.trans e
  have u := ((Proof.line lined).2.2.1.resolve_left (by simp [e])).symm.trans e; have v := ((Proof.line lined').2.2.1.resolve_left (by simp [e'])).symm.trans e'
  obtain ⟨g, x, s⟩ := Final.Proof.shaped_eq (a := (passes i).toPasses.setup) (b := (passes j).toPasses.setup) (Proof.oneGround u v noCollision)
  exact Proof.key_ext true (Proof.oneHalf (a := (passes i).toPasses.setup) (b := (passes j).toPasses.setup) (passes i).read (passes j).read apart.noCollision (fun _ u => ⟨i, .inl u⟩) (fun _ u => ⟨j, .inl u⟩) true (congrArg Half.bound g) (congrArg Half.frame g))
    (fun _ => (congrArg Index.spare x :)) ⟨nofun, fun _ => s⟩
omit apart in
/-- **Both sides.** Lines with the same digest of the shared part, which klr roster compares, give equal commit files, short of a collision. -/
theorem oneRosterFiles (same : line.ground = line'.ground)
    (noCollision : let bytes i := let files := (pp i).files; write (ground files.schedules files.layout (files.further.map (·.1))); L (blake false (bytes i)) = L (blake false (bytes j)) → bytes i = bytes j) (part) :
    Shares pp ⟨i, part⟩ ⟨j, part⟩ :=
  have k := Final.Proof.alike_iff.2 (Proof.oneGround (Proof.line lined).2.1 (same ▸ (Proof.line lined').2.1) noCollision)
  ⟨rfl, alikeFiles k.1 k.2 part⟩
end
/-- **All runs together**: klv's seal on each, klr's comparison of which commit programs have an index on each pair of lines, and no collision. -/
theorem Apart.ofYeses (sealed : ∀ i, ∃ build, (passes i).toPasses.setup.SealedAllAs build) {plans first line : I → _} (lined : ∀ i, (passes i).toPasses.setup.Lined (plans i) (first i) (line i)) (indexed : ∀ i j, indexedAlike [line i, line j])
    (noCollision : Set.InjOn hexDigest {x | ∃ i, x ∈ Tie.digested (pp i).texts (pp i).files.schedules (pp i).files.layout ∨ x ∈ (passes i).toPasses.setup.onceDigested}) : Apart pp passes := by
  refine ⟨fun i => (sealed i).choose_spec.formed.2.1, fun i j g => ?_, noCollision⟩
  have k := of_decide_eq_true (indexed i j) _ (.head _) _ (.tail _ (.head _)); have u := (Proof.line (lined i)).2.2.2; have v := (Proof.line (lined j)).2.2.2
  cases g; exacts [u.1.symm.trans (k.1.trans v.1), u.2.symm.trans (k.2.trans v.2)]
omit [Lifetime] in
/-- One call on a list covers its pairs. -/
theorem indexedAlike_pairs {l : List Klp.Rooms.Line} (yes : indexedAlike l) : ∀ x ∈ l, ∀ y ∈ l, indexedAlike [x, y] := fun x a y b => by
  have k := of_decide_eq_true yes
  simp only [indexedAlike, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, and_self, true_and, decide_eq_true_eq]
  exact ⟨k x a y b, k y b x a⟩
/-- The yeses to one input: klv keep with a spec, klv seal, and a line of klr room. The plans pass klq, or klr room as those of a total room. -/
structure Yeses extends Pinned where
  spec : Spec
  parameters : String
  certificates : Run.Proofs
  (oneTimeNames batchNames : List Named)
  build : String
  (kept sealed out : ByteArray)
  roomPlans : Option Scrolls
  first : Bool
  line : Klp.Rooms.Line
  plans : Scrolls
  /-- The printed numbers. -/
  (serves links : ℕ)
  tied : (Dsl.tiedKey pin texts statement spec parameters).isSome
  keeps : Entry.keep pin texts certificates oneTimeNames batchNames (some statement) tokens build = some kept
  seals : Entry.sealingAll build (blake false kept) kept sealed = some out
  lined : room certificates oneTimeNames batchNames roomPlans first (some statement) tokens pin texts = some line
  planned : (∃ veil, ∃ report ∈ Klp.checks certificates oneTimeNames batchNames plans veil (some statement) tokens pin texts, report.yes ∧ serves = report.serves ∧ links = report.links) ∨
    (roomPlans.map Klp.Rooms.wide = some plans ∧ first = false) ∧ serves = line.serves ∧ links = line.links
namespace Proof
omit [Lifetime]
theorem atTier {T X proofs} (k : honest T X proofs (2 ^ 51)) : honest T X proofs (tier T.pair) := by
  unfold tier; split; swap; · exact k
  rename_i small
  simp only [honest, KL.Klv.efforts, KL.Klv.measured, Bool.and_eq_true, decide_eq_true_eq] at k ⊢
  obtain ⟨⟨a, b, c, -⟩, d, e, f, g, h, i, -⟩ := k
  exact ⟨⟨a, b, c, small.2, le_rfl⟩, d, e, f, g, h, i, small.1⟩
theorem planned_of {a : PublicFiles} {X} (kind : a.shared = !a.schedules.lists.isEmpty)
    (ok : Cards.Rooms.passing a.schedules a.certificates a.layout a.oneTimeNames a.batchNames X (2 ^ 51) (!a.schedules.lists.isEmpty) false (a.further.map (·.1))) : a.Planned X := by
  have one {b : Bool} (k : (honest a.schedules X a.certificates (2 ^ 51) && b) = true) : (honest a.schedules X a.certificates (tier a.schedules.pair) && b) = true :=
    Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 k).imp_left atTier)
  replace ok := (of_decide_eq_true ok).2
  rw [← kind] at ok; clear kind
  obtain ⟨_, _ | _, _ | _⟩ := a <;> simp only [Option.map_none, Option.map_some, Bool.false_eq_true, if_false, if_true, decide_eq_true_eq] at ok <;> exact one ok
theorem served (y : Yeses) {setup : Setup} (read : setup.Read y.pin y.texts (some y.statement) y.tokens) (beside : setup.Beside y.certificates y.oneTimeNames y.batchNames) : let S := setup.schedules.pair
    (setup.Planned y.plans ∧ honestLinks setup.schedules y.plans ∧ Klp.roomy setup.schedules setup.layout) ∧ y.serves = y.plans.serves S ∧ y.links = y.plans.spare S / Scrolls.reads S ∧ 0 < y.links := by
  obtain ⟨⟨pin, texts, statement, tokens⟩, _, _, _, _, _, _, _, _, _, roomPlans, first, line, plans, serves, links, _, _, _, run, planned⟩ := y
  dsimp only at read beside ⊢
  obtain ⟨rfl, rfl, rfl⟩ := beside
  obtain ⟨veil, report, runs, yes, rfl, rfl⟩ | ⟨⟨widened, rfl⟩, rfl, rfl⟩ := planned
  · have ok := (plansChecker_givesProvider setup read runs yes).1.1
    simp only [Option.mem_def, Klp.checks, KL.Main.pinned, if_pos read.pinned, read.read.1, read.read.2] at runs
    obtain ⟨F, -, rfl⟩ := Option.map_eq_some_iff.1 runs
    simp only [Klp.Report.yes, Klp.report, Task.spawn, Klp.served, Bool.and_eq_true, List.isEmpty_iff (l := ite ..), Option.all_eq_true] at yes
    obtain ⟨⟨⟨⟨-, links, some, room⟩, -⟩, -⟩, -⟩ := yes
    exact ⟨⟨ok, links, room⟩, rfl, rfl, of_decide_eq_true some⟩
  have told := Final.Proof.settled read
  simp only [Klp.Rooms.room, KL.Main.pinned, read.read.1, read.read.2, widened, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at run
  obtain ⟨-, F, z, _, -, ⟨links, -, some, room⟩, _, d, rfl⟩ := run; rw [told F z] at d
  refine ⟨⟨?_, links, room⟩, rfl, rfl, some⟩
  exact planned_of read.kind (Option.ite_none_right_eq_some.1 d).1
end Proof
/-- What the yeses give for one input. -/
theorem Yeses.gives (y : Yeses) : ∃ setup : Setup, (setup.KeptAs y.build y.kept ∧ 2 ^ 13 ≤ y.serves ∧ 1 ≤ y.links) ∧ setup.Lined y.roomPlans y.first y.line ∧ (Nonempty setup.Weights ∧ Nonempty setup.Safeguard) ∧ ∃ places : setup.Places, ∀ requests links,
    let pp : PublicParameters := ⟨⟨y.toPinned, setup, y.plans⟩, y.spec, y.parameters, requests, links⟩
    (1 ≤ requests ∧ requests ≤ min y.serves Lifetime.turns ∧ links ≤ min y.links (2 ^ 15) → Passes pp) ∧ ∀ weights safeguard,
      (∃ request, pp.relation.holds (places, 0) weights safeguard request ∧ pp.relation.takes (places, 0) request) ∧ ∃ request, pp.relation.takes (places, 0) request ∧ ¬pp.relation.holds (places, 0) weights safeguard request := by
  obtain ⟨setup, read, beside, kept⟩ := keep_givesSetup y.keeps
  obtain ⟨⟨ok, linked, roomy⟩, serves, links, some⟩ := Proof.served y read beside
  have k := nothingIsEmpty setup
  obtain ⟨_, tied⟩ := Option.isSome_iff_exists.1 y.tied
  obtain ⟨w⟩ : Nonempty setup.Weights := (tiedFiles_haveWeights setup read _ (tiedKey_ties setup read tied).1).1.elim (fun free => let ⟨w, _⟩ := (k.2.2.2.2.2 _ ok).2.1 0 k.2.2.1 free; ⟨w⟩) id
  obtain ⟨floor, guard, provider⟩ := Final.Proof.provides setup _ ok
  obtain ⟨P, -⟩ := provider w fun _ => []
  refine ⟨setup, ⟨kept, serves ▸ floor, some⟩, ⟨_, _, _, _, read, beside.1 ▸ beside.2.1 ▸ beside.2.2 ▸ y.lined⟩, ⟨⟨w⟩, guard⟩, P.somePlaces, fun requests n => ⟨fun ⟨a, b, c⟩ => ?_, fun w s => ?_⟩⟩
  · exact ⟨⟨⟨read, y.tied⟩, setup.accepted, ok, ⟨a, (le_min_iff.1 b).1.trans_eq serves, (le_min_iff.1 b).2⟩, linked, (Nat.mul_le_mul_right _ ((le_min_iff.1 c).1.trans_eq links)).trans (Nat.div_mul_le_self ..), (le_min_iff.1 c).2⟩,
      (Setup.SealedAllAs.formed ⟨_, _, _, kept, y.seals⟩).1⟩
  obtain ⟨right, words, reply, fit, wrong⟩ := Keyed.OneSetup.Proof.both setup w s (k.2.2.2.2.1 (of_decide_eq_true roomy) w).2
  obtain ⟨p, o, v, valid, is⟩ := right 0 (by decide)
  exact ⟨⟨⟨p, o, .some v⟩, ⟨valid, by rintro _ ⟨⟩; exact is⟩, P.takesAnyOne _ _ valid.1⟩, ⟨words, reply, none⟩, P.takesAnyOne _ _ fit, fun k => wrong k.1⟩
/-- **Not empty.** Behind these yeses to any number of inputs, the indexer's check passes for all numbers within the printed ones, rules and secrets exist, and each run has right and wrong requests.
Short of collisions the files are apart, and parts share where the lines agree: the model by the marks of klr copy, the block by those of klr beside, both in rooms of one roster, whatever their lengths. -/
theorem notEmpty (yes : I → Yeses) (indexed : ∀ i j, indexedAlike [(yes i).line, (yes j).line]) : ∃ setup : I → Setup, (∀ i, (setup i).KeptAs (yes i).build (yes i).kept ∧ 2 ^ 13 ≤ (yes i).serves ∧ 1 ≤ (yes i).links) ∧
    ∀ requests links : I → ℕ, (∀ i, 1 ≤ requests i ∧ requests i ≤ min (yes i).serves Lifetime.turns ∧ links i ≤ min (yes i).links (2 ^ 15)) →
      let pp i : PublicParameters := ⟨⟨(yes i).toPinned, setup i, (yes i).plans⟩, (yes i).spec, (yes i).parameters, requests i, links i⟩
      ∃ passes : ∀ i, Passes (pp i), Nonempty (∀ i, Rule (passes i)) ∧
        (∀ i, (Nonempty (setup i).Weights ∧ Nonempty (setup i).Safeguard) ∧ ∃ key, ∀ weights safeguard, (∃ request, (pp i).relation.holds key weights safeguard request ∧ (pp i).relation.takes key request) ∧
          ∃ request, (pp i).relation.takes key request ∧ ¬(pp i).relation.holds key weights safeguard request) ∧
        (Set.InjOn hexDigest {x | ∃ i, x ∈ Tie.digested (yes i).texts (setup i).schedules (setup i).layout ∨ x ∈ (setup i).onceDigested} → Apart pp passes ∧ ∀ i j, let x := (yes i).line; let y := (yes j).line
          let NoCollision (side : Papers → Bridge.Setup → Option Says.Further → Klp.Rooms.Ground) := let bytes i := write (side (setup i).schedules (setup i).layout ((setup i).further.map (·.1))); L (blake false (bytes i)) = L (blake false (bytes j)) → bytes i = bytes j
          (x.copy = y.copy ∧ x.model.form = y.model.form → Shares pp ⟨i, none⟩ ⟨j, none⟩) ∧ (x.second.isSome ∧ x.second = y.second → NoCollision second → ∀ b, Shares pp ⟨i, some b⟩ ⟨j, some b⟩) ∧
          (x.ground = y.ground → NoCollision ground → ∀ part, Shares pp ⟨i, part⟩ ⟨j, part⟩)) := by
  obtain ⟨rules⟩ := Keyed.OneSetup.rulesExist
  choose setup kept lined secrets places k using fun i => (yes i).gives
  refine ⟨setup, kept, fun requests links few => ?_⟩
  intro pp
  have passes i : Passes (pp i) := (k i (requests i) (links i)).1 (few i)
  refine ⟨passes, ⟨fun i => rules _ _⟩, fun i => ⟨secrets i, (places i, 0), (k i (requests i) (links i)).2⟩, fun noCollision => ?_⟩
  have apart := Apart.ofYeses (passes := passes) (fun i => ⟨_, _, _, _, (kept i).1, (yes i).seals⟩) lined indexed noCollision
  exact ⟨apart, fun i j => ⟨oneModelFiles apart i j (lined i) (lined j), fun same no b => ⟨rfl, oneBlockFiles apart i j (lined i) (lined j) same no b b⟩, oneRosterFiles (passes := passes) i j (lined i) (lined j)⟩⟩

/-! ## Blocks and split planners -/

omit [Lifetime] in
/-- **What a commit key may read**: the canonical text of the model and these fields of the protocol parameters; for the constraints these and the canonical text of the block without judges and a flag that reads them. -/
def block (fields : List String) (spec : Spec) (par : Par) (part : Part) : Option (Option String) × Option String × Option (List (String × Dsl.Value)) :=
  (part.map fun _ => (Dsl.readSpec spec >>= (·.inner.guardText)).toOption, (Dsl.readSpec spec >>= (·.modelAlone.text)).toOption, (Dsl.readProtocol par.text).toOption.map (·.filter (·.1 ∈ fields)))
/-- The parameters of the commitment. Keys with their lengths, batching and what is shown aren't among them. -/
def commitFields : List String := ["commitment"]
omit [Lifetime] in
theorem block_part {fields spec par part spec' par' part'} (same : block fields spec par part = block fields spec' par' part') : part = part' := by
  have k := congrArg (·.1.isSome) same
  obtain _ | a := part <;> obtain _ | b := part' <;> first | rfl | exact congrArg some (Subsingleton.elim a b) | cases k
/-- **Under a split planner equal blocks give equal commit files.** -/
theorem Split.files {planner : Planner} {B} {block : Spec → Par → Part → B} (split : Split planner block) {spec par spec' par'} (passes : Passes ⟨planner spec par, spec, par⟩) (passes' : Passes ⟨planner spec' par', spec', par'⟩) {part part'}
    (same : block spec par part = block spec' par' part') : commitFiles (planner spec par).files part = commitFiles (planner spec' par').files part' :=
  let ⟨_, k⟩ := split; (k _ _ passes part).trans ((congrArg _ same).trans (k _ _ passes' part').symm)
theorem Split.shares {planner : Planner} {fields} (split : Split planner (block fields)) {spec : I → Spec} {par : I → Par} (passes : ∀ i, Passes ⟨planner (spec i) (par i), spec i, par i⟩) {a b : Σ _ : I, Part}
    (same : block fields (spec a.1) (par a.1) a.2 = block fields (spec b.1) (par b.1) b.2) : Shares (fun i => ⟨planner (spec i) (par i), spec i, par i⟩) a b :=
  ⟨block_part same, split.files (passes _) (passes _) same⟩
/-- **A split planner serves these inputs** if each has a spec and parameters of its own and equal blocks have equal commit files. It refuses all other inputs. -/
theorem split_ofFiles [Nonempty I] {B} {block : Spec → Par → Part → B} (own : Function.Injective fun i => ((pp i).spec, (pp i).par))
    (same : ∀ i j part part', block (pp i).spec (pp i).par part = block (pp j).spec (pp j).par part' → commitFiles (pp i).files part = commitFiles (pp j).files part') :
    ∃ planner : Planner, Split planner block ∧ ∀ i, planner (pp i).spec (pp i).par = (pp i).toPlanned := by
  let any := pp (Classical.arbitrary I)
  let planner : Planner := fun spec par => if listed : ∃ i, ((pp i).spec, (pp i).par) = (spec, par) then (pp listed.choose).toPlanned else { any.toPlanned with pin := (pinOf any.texts).push 0 }
  have at' i : planner (pp i).spec (pp i).par = (pp i).toPlanned := have e : ∃ j, ((pp j).spec, (pp j).par) = ((pp i).spec, (pp i).par) := ⟨i, rfl⟩
    (dif_pos e).trans (congrArg (pp · |>.toPlanned) (own e.choose_spec))
  refine ⟨planner, ⟨fun b => if some : ∃ x : I × Part, block (pp x.1).spec (pp x.1).par x.2 = b then commitFiles (pp some.choose.1).files some.choose.2 else commitFiles any.files none, fun spec par passes part => ?_⟩, at'⟩
  by_cases listed : ∃ i, ((pp i).spec, (pp i).par) = (spec, par)
  · obtain ⟨i, ⟨⟩⟩ := listed
    have e : ∃ x : I × Part, block (pp x.1).spec (pp x.1).par x.2 = block (pp i).spec (pp i).par part := ⟨(i, part), rfl⟩
    rw [at' i]; dsimp only; rw [dif_pos e]; exact (same _ _ _ _ e.choose_spec).symm
  have k := passes.read.pinned
  simp only [planner, dif_neg listed] at k
  exact absurd (congrArg ByteArray.size (Quick.Run.L_inj k)) (by rw [ByteArray.size_push]; omega)
/-- **The split behind the lines**, if those of inputs with equal blocks pass klr's comparisons. That all such pairs were compared is the caller's word. -/
theorem split_ofLines [Nonempty I] (apart : Apart pp passes) {fields} (own : Function.Injective fun i => ((pp i).spec, (pp i).par)) {plans first line : I → _} (lined : ∀ i, (passes i).toPasses.setup.Lined (plans i) (first i) (line i))
    (compared : ∀ i j, let Same part := block fields (pp i).spec (pp i).par part = block fields (pp j).spec (pp j).par part
      (Same none → (line i).copy = (line j).copy ∧ (line i).model.form = (line j).model.form) ∧ (Same (some 0) → (line i).second.isSome ∧ (line i).second = (line j).second))
    (noCollision : let bytes i := let files := (pp i).files; write (second files.schedules files.layout (files.further.map (·.1))); ∀ i j, L (blake false (bytes i)) = L (blake false (bytes j)) → bytes i = bytes j) :
    ∃ planner : Planner, Split planner (block fields) ∧ ∀ i, planner (pp i).spec (pp i).par = (pp i).toPlanned := by
  refine split_ofFiles own fun i j part part' same => ?_
  obtain rfl := block_part same
  obtain _ | b := part
  exacts [(oneModelFiles apart i j (lined i) (lined j) ((compared i j).1 same)).2, oneBlockFiles apart i j (lined i) (lined j) ((compared i j).2 same) (noCollision i j) b b]
end KL.Arch
