-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DeriveRooted.lean: Derive for several specs on commitments of their own under one root, with a twin for each. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DeriveShared
import KL.ResealRoot
namespace KL.Derive
open KL.Klv KL.Main KL.Final KL.Klp.Rooms FlashProve FlashProve.Compiler
open KL.Bridge hiding Setup Files
open Keyed.OneSetup (Spec Par)
open Keyed.OwnRoot (PublicParameters)
open Quick.Run (L)
/-- The program that compares a commitment with the root, the root's commit program, and the plans. -/
structure Twin where
  texts : Sources
  certificates : Run.Proofs
  plans : Scrolls
/-- Twins, and who shares which commitment. -/
structure Rooting (last : ℕ) extends Guards last where
  masters : ℕ
  master : Fin (last + 1) → Bool → Fin masters
  owner : Fin masters → Fin (last + 1) × Bool
  twins : ℕ → Twin
/-- **A further generator**: any function. -/
abbrev RootGenerator : Type := ∀ specs : List Spec, Keyed.OwnCounts.Par → Rooting (lastOf specs)
def Twin.root (t : Twin) : Option Bond.Root := match papers t.texts with | .ok (B, true) => some (Bond.rootOf B (laidOf t.texts).1 t.certificates) | _ => none
def Kit.stand (x : Kit) (i : Fin (x.last + 1)) : Option Bond.Stand := let p := x.programs i; Bond.standing p.statement p.tokens p.pinned.pin p.texts (Klp.Rooms.wide p.plans)
/-- Its plans, beside those of the weights' programs. -/
def Twin.beside (t : Twin) (x : Kit) : Scrolls := { t.plans with model := (x.programs 0).plans.model, link := (x.programs 0).plans.link }
/-- The tests of klo plans and klo keep. -/
def Twin.check (t : Twin) (x : Kit) : Except String (Bond.Root × Bond.Twin) := do
  let p := x.programs 0
  let root ← some? t.root "the twin's texts can't be read"
  let line ← some? (Bond.lined false p.statement p.tokens t.certificates p.pinned.pin (pinOf t.texts) p.texts t.texts (t.beside x)) "the twin or its plans fail"
  need ((¬root.alone ∨ root.whole (x.files 0).layout) ∧ root.papers.guard.part.near = none) "the root leaves tensors out, or has an index"
  return (root, line)
section
variable {last : ℕ} (R : Rooting last) (kits : Fin (last + 1) → Kit) (made : Fin (last + 1) → Bond.Root × Bond.Twin)
def Rooting.all : Final.Twins (last + 1) := ⟨1, last + 1, id, fun _ => 0, fun _ => 0, fun _ => Subsingleton.elim .., (made · |>.1), fun i => (R.twins i).beside (kits i)⟩
def Rooting.planned : Keyed.UnderRoot.Planned := ⟨R.toGuards.planned kits, R.masters, R.master, R.owner, R.all kits made, (0 : Fin 1), id⟩
/-- Each commitment has an owner, and only equal blocks share one. -/
def Rooting.Fit : Prop := (R.toGuards.Fit kits ∧ 2 * (last + 1) + R.count ≤ 35) ∧ (∀ j, R.master (R.owner j).1 (R.owner j).2 = j) ∧ ∀ i, (∀ guard, (R.owner (R.master i guard)).2 = guard) ∧ (R.owner (R.master i true)).1 = R.keeper (R.of i)
instance : Decidable (R.Fit kits) := by unfold Rooting.Fit; infer_instance
/-- The tests of klr beside. -/
def Rooting.Beside : Prop := let head i := (kits i).lines 0; let all := List.ofFn fun i => (head i, (kits i).par.links)
  (beside all ∨ besideAny all) ∧ ((∀ i, i = (R.owner (R.master i true)).1) ∨ Klp.Rooms.common (List.ofFn head))
instance : Decidable (R.Beside kits) := by unfold Rooting.Beside; infer_instance
/-- The tests of klo group, and its counts. -/
def Grouped (stands : Fin (last + 1) → Bond.Stand) : Prop := let twins := List.ofFn fun i : Fin (last + 1) => ((i : ℕ), 0, (made i).2)
  (Bond.group (List.ofFn stands) ((List.finRange _).flatMap fun i => (List.finRange _).filterMap fun room => ((kits i).stand room).map (·.seat)) twins ∧ Bond.level (List.ofFn stands) twins) ∧
  ∀ i, Bond.within ((kits i).lines 0).serves (Bond.served twins i (stands i)) (kits i).par.requests
instance {stands} : Decidable (Grouped kits made stands) := by unfold Grouped; infer_instance
/-- No two files have one digest. -/
def Rooting.One : Prop := Distinct ((List.finRange _).flatMap fun i => let files := (kits i).files 0
  (made i).1.bytes files.schedules files.layout :: ((kits i).hashed ++ [1, 2].flatMap (Compiler.asks blake2b <| Tie.firstDigest (R.twins i).texts ((made i).1.on files.schedules false) ·)))
instance : Decidable (R.One kits made) := by unfold Rooting.One; infer_instance
end
variable [Lifetime]
/-- **Derive under a root.** -/
def Generator.deriveRooted (G : Generator) (rooting : RootGenerator) (copies : ℕ) (specs : List Spec) (par : Keyed.OwnCounts.Par) : Except String PublicParameters := do
  let kits ← G.kits copies specs par
  let R := rooting specs par
  need (R.Fit kits) "different blocks share a commitment, or there are too many"
  need (R.Beside kits) "a commitment's masks don't cover all that is opened, or programs load different rows"
  let made ← each fun i => (R.twins i).check (kits i)
  let stands ← each fun i => some? ((kits i).stand 0) ""
  need (Grouped kits made stands) "root or copies have no room for the twins, or the specs fix parts of the weights"
  need (R.One kits made) "two files have one digest"
  return ⟨R.planned kits made, specs, par⟩
def Generator.AcceptsRooted (G : Generator) (rooting : RootGenerator) (copies : ℕ) (specs : List Spec) (par : Keyed.OwnCounts.Par) : Prop := ∃ pp, G.deriveRooted rooting copies specs par = .ok pp
noncomputable section
instance : Nonempty Bond.Root := ⟨Bond.rootOf Classical.ofNonempty .empty Classical.ofNonempty⟩
def noRoot : Keyed.UnderRoot.Planned := ⟨noKits, 1, fun _ _ => 0, fun _ => (0, false), ⟨1, 1, id, id, id, fun _ => rfl, fun _ => Classical.ofNonempty, fun _ => Classical.ofNonempty⟩, (0 : Fin 1), id⟩
def Generator.plannerRooted (G : Generator) (rooting : RootGenerator) (copies : ℕ) : Keyed.OwnRoot.Planner := fun specs par => match G.deriveRooted rooting copies specs par with | .ok pp => pp.toPlanned | .error _ => noRoot
def RootGenerator.papers (rooting : RootGenerator) : KL.Picked.Root.Papers := fun pp kit => ((rooting pp.spec pp.par).twins kit).texts

/-! ## Proofs -/

omit [Lifetime] in
theorem Twin.check_iff {t : Twin} {x : Kit} {y} : t.check x = .ok y ↔ let p := x.programs 0; t.root = some y.1 ∧ Bond.lined false p.statement p.tokens t.certificates p.pinned.pin (pinOf t.texts) p.texts t.texts (t.beside x) = some y.2 ∧
    (¬y.1.alone ∨ y.1.whole (x.files 0).layout) ∧ y.1.papers.guard.part.near = none := by
  simp only [check, then_ok, need_ok, some?_ok, pure, Except.pure, Except.ok.injEq, exists_const]
  exact ⟨by rintro ⟨_, a, _, b, c, rfl⟩; exact ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨_, a, _, b, c, rfl⟩⟩
omit [Lifetime] in
theorem Twin.root_eq {t : Twin} {root} (e : t.root = some root) : papers t.texts = .ok (root.papers, true) ∧ root.proofs = t.certificates ∧ Bond.rootOf root.papers (laidOf t.texts).1 root.proofs = root := by
  unfold Twin.root at e; split at e <;> cases e; exact ⟨‹_›, rfl, rfl⟩
omit [Lifetime] in
theorem sameTexts {l src src' P Q part} (apart : Distinct l) (a : tiedAt src P part) (b : tiedAt src' Q part) (u : Compiler.asks blake2b (Tie.firstDigest src P part) ⊆ l) (v : Compiler.asks blake2b (Tie.firstDigest src' Q part) ⊆ l)
    (e : hashedFirst P part = hashedFirst Q part) : (rolesOf part).map src = (rolesOf part).map src' := by
  refine List.map_congr_left (Tie.First.only (H := l.map fun x => (x, HashCore.Game.fn blake2b x)) (fun x y d m n => ?_) (Tie.first_logged (fun _ m => List.mem_map_of_mem (u m)) (Tie.first_blake a)) (Tie.first_logged (fun _ m => List.mem_map_of_mem (v m)) (Tie.first_blake b)) e).1
  obtain ⟨_, p, ⟨⟩⟩ := List.mem_map.1 m; obtain ⟨_, q, z⟩ := List.mem_map.1 n; obtain ⟨rfl, w⟩ := Prod.mk.inj z
  exact apart _ p _ q (by rw [← Tie.hex_blake, ← Tie.hex_blake, evaluate_hash', evaluate_hash', w])
omit [Lifetime] in
/-- **klo's yeses to a twin** (plans, keep and seal) give its check. -/
theorem Twin.check_ofPrograms {t : Twin} {x : Kit} {setup : Setup} {klo : Keyed.UnderRoot.Pinned.Given} {root line} (files : x.files 0 = setup) : let p := x.programs 0
    setup.Read p.pinned.pin p.texts (some p.statement) p.tokens → klo.Yes p.pinned setup root → klo.texts = t.texts ∧ root.proofs = t.certificates →
    Bond.lined false p.statement p.tokens t.certificates p.pinned.pin (pinOf t.texts) p.texts t.texts (t.beside x) = some line → t.check x = .ok (root, line) := fun read yes ⟨u, v⟩ run =>
  have k := Keyed.UnderRoot.Pinned.Proof.ofKlo yes read
  check_iff.2 ⟨by rw [Twin.root, ← u, k.2.2.1, ← v]; exact congrArg some (yes.1 _ k.2.2.1), run, files ▸ k.1, k.2.1⟩
namespace Generator
variable {G : Generator} {rooting : RootGenerator} {copies : ℕ} {specs : List Spec} {par : Keyed.OwnCounts.Par} {pp : PublicParameters}
/-- **The check is that of klr beside and klo**, with equal blocks, counts and no collision. -/
theorem deriveRooted_iff : G.deriveRooted rooting copies specs par = .ok pp ↔ ∃ kits, Derived G copies specs par kits ∧ let R := rooting specs par; R.Fit kits ∧ R.Beside kits ∧ ∃ made, (∀ i : Fin _, (R.twins i).check (kits i) = .ok (made i)) ∧
    ∃ stands, (∀ i, (kits i).stand 0 = some (stands i)) ∧ Grouped kits made stands ∧ R.One kits made ∧ ⟨R.planned kits made, specs, par⟩ = pp := by
  simp only [deriveRooted, then_ok, need_ok, kits_iff, each_ok, some?_ok, pure, Except.pure, Except.ok.injEq, exists_const]
theorem plannedRooted_eq (ok : G.deriveRooted rooting copies specs par = .ok pp) : (G.plannerRooted rooting copies).derive specs par = pp := by
  obtain ⟨_, -, -, -, _, -, _, -, -, -, rfl⟩ := deriveRooted_iff.1 ok; simp only [Keyed.OwnRoot.Planner.derive, plannerRooted, ok]
open KL.Picked.Root in
/-- **What Derive gives passes the indexer's check**, as deriveAll_gives. -/
theorem deriveRooted_gives (ok : G.deriveRooted rooting copies specs par = .ok pp) : let sealer := resealer copies inOrder rooting.papers
    (Admitted inOrder rooting.papers sealer pp ∧ (digests inOrder rooting.papers sealer pp).evaluate blake2b = (fun passes : pp.Passes copies => ownBytes passes.tree, true)) ∧
    (Nonempty pp.Model ∧ Nonempty pp.kits.Safeguards) ∧ ∀ i room, Arch.Met (Arch.Rooted.relation pp) ⟨i, room⟩ (¬(pp.kits.kit i).first room) ((pp.kits.kit i).room room) := by
  obtain ⟨kits, k, ⟨⟨fit, few⟩, owns, sides⟩, near, made, twins, stands, stood, ⟨⟨group, level⟩, fewer⟩, apart, rfl⟩ := deriveRooted_iff.1 ok
  have texts : rooting.papers ⟨(rooting specs par).planned kits made, specs, par⟩ = fun i : Fin _ => ((rooting specs par).twins i).texts := rfl
  generalize rooting.papers = P at texts ⊢; generalize rooting specs par = R at *
  replace twins i := Twin.check_iff.1 (twins i); have root i := Twin.root_eq (twins i).1
  have same i j (e : R.master i true = R.master j true) : (kits i).block (some 0) = (kits j).block (some 0) := by rw [fit.2 i, fit.2 j, ← (sides i).2, e, (sides j).2]
  let H : Group := ⟨_, R.masters, _, k.sets, fun i room => ((kits i).programs room).plans, fun i room => ((kits i).programs room).first, fun i => ⟨(kits i).par.links, (kits i).par.requests⟩, R.master, R.owner, owns, (sides · |>.1),
    fun i j => fun | false, _ => (k.oneFrame.frame i).trans (k.oneFrame.frame j).symm | true, e => congrArg (·.half.frame) (k.onePart (same i j e)), R.all kits made⟩
  have stands' i room : ∃ line, (kits i).stand room = some line := ⟨_, by simp only [Kit.stand, Bond.standing, Main.pinned, if_pos (k.read i room).pinned, (k.read i room).read.1, if_pos (k.read i room).listed.2]; rfl⟩
  have run i := (root i).2.1 ▸ (twins i).2.1
  let rooted : H.twins.Checked (fun i => (H.sets i).setup 0) (fun i => Klp.Rooms.wide (H.plans i 0)) _ := ⟨stands, (made · |>.2), fun i => ⟨_, _, _, _, _, _, k.read i 0, stood i⟩,
    fun i => ⟨_, _, _, _, _, _, k.read i 0, run i, fun B e => by cases e.symm.trans (root i).1; exact (root i).2.2, rfl, rfl⟩, group⟩
  have flat : rooted.Level := ⟨level, by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -; exact Sets.Proof.reading k.oneFrame.frame k.oneFrame.noCollision i j⟩
  let yes : H.Checked := ⟨(kits · |>.lines), k.lined, (k.passes · |>.roster), near.1, near.2, _, fun i room _ => let ⟨line, e⟩ := stands' i room
      ⟨_, line, ⟨_, _, _, _, _, _, k.read i room, e⟩, List.mem_flatMap.2 ⟨i, List.mem_finRange _, List.mem_filterMap.2 ⟨room, List.mem_finRange _, congrArg (Option.map _) e⟩⟩⟩,
    rooted, (k.requests · |>.2), fun i => (of_decide_eq_true (fewer i)).imp_right (.imp fun _ => .imp_left fun m => (List.mem_range'_1.1 m).imp_right Nat.le_of_lt_succ), .inl flat⟩
  have read (i : Fin _) : (Listed.listed ((made i).1.on ((kits i).files 0).schedules false) (made i).1.proofs ∧ Bond.hashed false (R.twins i).texts ((kits i).files 0).schedules (made i).1) ∧
      (Bond.statement ((kits i).programs 0).statement ((kits i).programs 0).tokens ((kits i).files 0).schedules ((kits i).files 0).layout).isSome := by
    have r := ((k.passes i).each 0).reads.1; have run := run i; unfold Bond.lined at run
    obtain e | ⟨-, -, T, B, b, d, _, m, y, -⟩ := Bond.onTexts_eq false _ _ _ _ _ _ _ none _; · exact nomatch run.symm.trans e
    cases r.read.1.symm.trans b; cases (root i).1.symm.trans d; rw [(root i).2.2] at y; rw [r.read.2] at m
    exact ⟨y.2, Option.isSome_of_mem m⟩
  have mem {i x} (m) : x ∈ (List.finRange _).flatMap fun i => let files := (kits i).files 0
      (made i).1.bytes files.schedules files.layout :: ((kits i).hashed ++ [1, 2].flatMap (Compiler.asks blake2b <| Tie.firstDigest (R.twins i).texts ((made i).1.on files.schedules false) ·)) :=
    List.mem_flatMap.2 ⟨i, List.mem_finRange _, .tail _ <| List.mem_append.2 ((List.mem_append.1 m).imp_left fun m => List.mem_flatMap.2 ⟨0, List.mem_finRange _, List.mem_append_left _ m⟩)⟩
  let guards : Keyed.UnderRoot.Guards H := ⟨R.count, R.of, R.keeper, fit.1, (sides · |>.2)⟩
  obtain ⟨passes, ⟨guarded, -⟩, -⟩ := Keyed.OwnRoot.Proof.checkers_givePasses yes flat k.apart.2 guards (0 : Fin 1) id ⟨fun _ => rfl, fun _ => rfl⟩ (fun i => (twins i).2.2.1) (fun i => apart _ (List.mem_flatMap.2 ⟨i, List.mem_finRange _, .head _⟩) _ (List.mem_flatMap.2 ⟨0, List.mem_finRange _, .head _⟩)) k.oneFrame.frame ⟨k.kept, by
      rintro ⟨rooms, roots, taken, _⟩ is
      obtain rfl : rooms = fun _ => 0 := funext fun i => (is i).1
      obtain rfl : roots = fun i => (made i).1 := funext fun i => (is i).2
      exact ⟨fun i => ((kits i).programs 0).texts, fun i => (R.twins i).texts, fun i => ⟨⟨_, _, _, k.read i 0⟩, (root i).1, (read i).1⟩, fun _ ⟨_, a⟩ _ ⟨_, b⟩ => apart _ (mem a) _ (mem b)⟩⟩
    k.formed (fun i => (twins i).2.2.2) ⟨k.few.1, few⟩ (fun i room => ((kits i).programs room).pinned) (kits · |>.spec) (kits · |>.par.text)
    (fun i room => ⟨⟨k.read i room, ((k.passes i).each room).tied⟩, ((k.passes i).each room).run⟩) ⟨(k.requests · |>.1), k.few.2.2.2⟩
  have headed := headed_ofGroup yes passes
  have listed {α : Type} {l : List α} {f : Fin (lastOf specs + 1) → α} (n : l.length = lastOf specs + 1) (e : ∀ i : Fin _, l[i.1]? = some (f i)) : List.ofFn f = l :=
    List.ext_getElem (List.length_ofFn.trans n.symm) fun i _ b => (List.getElem_ofFn ..).trans (Option.some.inj ((e _).symm.trans (List.getElem?_eq_getElem b)))
  let pp : PublicParameters := ⟨R.planned kits made, specs, par⟩
  have e : Keyed.OwnRoot.ofGroup H guards (0 : Fin 1) id (fun i room => ((kits i).programs room).pinned) (kits · |>.spec) (kits · |>.par.text) par.turns = pp :=
    congrArg₂ (fun a b => (⟨R.planned kits made, a, b, par.turns⟩ : PublicParameters)) (listed k.count.1 (k.each · |>.1.1)) (listed k.count.2 (k.each · |>.1.2))
  rw [e] at passes
  have once : pp.Passes copies := { passes with few := ⟨passes.few.1, passes.few.2.trans k.few.2.1⟩ }
  have c : Checked copies inOrder P pp := ⟨⟨once, fun i => (Keyed.InOrder.Rostered.ordered (once.each i) ⟨_, _, k.lined i, (k.passes i).roster⟩).1⟩, fun i => (k.passes i).gives.1.unlisted, fun i => texts ▸ ⟨⟨(root i).1, (read i).1⟩, (read i).2⟩⟩
  have first i : tiedAt (R.twins i.1).texts ((made i).1.on ((kits i).files 0).schedules false) 1 := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (read i).1.2).1).1
  have one i := sameTexts apart (first i) (first 0) (fun _ m => mem (List.mem_append_right _ (List.mem_append_left _ m))) (fun _ m => mem (List.mem_append_right _ (List.mem_append_left _ m))) (congrArg (·.1.bound) (once.same i))
  have both := Keyed.OwnRoot.rowsAndWeights once.toAreTwins
  refine ⟨resealer_serves c ⟨k.oneText _ fit, fun i => texts ▸ one i⟩ (fun i room => ((k.passes i).each room).plain) headed, ⟨once.weights.elim fun w => ⟨(both.2 w).choose⟩, guarded⟩, fun i room => ?_⟩
  have m := k.met R.toGuards i room; obtain ⟨spot⟩ := (Final.Proof.facts ((k.sets i).setup room)).2.1
  refine ⟨m.1, fun rows s => ?_⟩
  obtain ⟨w, of⟩ := both.1 rows
  have same x : (Arch.Rooted.relation pp).holds ⟨i, room⟩ rows s x ↔ (Arch.Shared.relation pp.kits).holds ⟨i, room⟩ w s x :=
    (Arch.Proof.rootedHolds ⟨i, room, spot⟩ rows s x).trans ((and_congr_right' (Keyed.OwnRoot.holds_atWeights once.toAreTwins of ..)).trans (Arch.Proof.sharedHolds (pp := pp.kits) ⟨i, room, spot⟩ w s x).symm)
  rw [show (Arch.Rooted.relation pp).holds ⟨i, room⟩ rows s = _ from funext fun x => propext (same x)]; exact m.2 w s
theorem acceptsRooted_of (passes : ((G.plannerRooted rooting copies).derive specs par).kits.Staffed) : G.AcceptsRooted rooting copies specs par := by
  unfold AcceptsRooted; cases e : G.deriveRooted rooting copies specs par; swap; · exact ⟨_, rfl⟩
  simp only [Keyed.OwnRoot.Planner.derive, plannerRooted, e] at passes
  exact absurd ((passes.each 0).stated 0) (notPinned _)
variable (G rooting copies)
/-- **There are keys just if Derive gives no error.** -/
theorem acceptsRooted_eq : let derived := (G.plannerRooted rooting copies).derive
    (G.AcceptsRooted rooting copies = fun specs par => Keyed.Joined.UnderRoot.Passes copies inOrder (derived specs par)) ∧
    G.AcceptsRooted rooting copies = fun specs par => KL.Picked.Root.Admitted inOrder rooting.papers (KL.Picked.Root.resealer copies inOrder rooting.papers) (derived specs par) :=
  ⟨funext₂ fun _ _ => propext ⟨fun ⟨_, ok⟩ => plannedRooted_eq ok ▸ ((deriveRooted_gives ok).1.1 blake2b).toPasses, fun k => acceptsRooted_of k.once.toStaffed⟩,
    funext₂ fun _ _ => propext ⟨fun ⟨_, ok⟩ => plannedRooted_eq ok ▸ (deriveRooted_gives ok).1.1, fun k => acceptsRooted_of (k blake2b).once.toStaffed⟩⟩
open scoped ENNReal
open Arch CommitAndProve.Architecture CommitAndProve.Architecture.FromKeyed
variable {copies}
/-- **Several specs under one root**, for all generators: as Arch.Steps.isArgument_underAPinnedRoot. -/
theorem isArgument_underAPinnedRoot {seatings kept} (provider : Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings inOrder kept) (placings bit)
    (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Rooted.relation pp).showing (bit pp)) (kept pp)) :
    let X := underAPinnedRoot provider (G.plannerRooted rooting copies) placings bit; let Admits := G.AcceptsRooted rooting copies; let ε a b := Keyed.UnderRoot.Pinned.rootError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1
    X.IsSecure Admits 0 ε ε ζ ∧ TellsTheSpec X.derive Admits (fun pp room => stated ((pp.kits.kit room.1).room room.2)) (fun pp room (spec : List Dsl.Files) told => ∃ own ∈ spec[room.1.1]?, NamesDigests own (pp.kits.kit room.1).par.text told) ∧
      ∀ spec par, Admits spec par → Rooted.HoldsAsTheSpec bit (X.derive spec par) := by
  rw [(acceptsRooted_eq G rooting copies).1]; exact Steps.isArgument_underAPinnedRoot provider _ placings bit even
/-- **The same with all inputs picked after queries**, where the indexer makes the separators. -/
theorem isArgument_pickedUnderAPinnedRoot {seatings kept} (tries : KL.Picked.Root.Tries copies inOrder seatings kept) (placings bit)
    (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Rooted.relation pp).showing (bit pp)) (kept pp)) : let ε a b := KL.Picked.Root.rootedError (8579 + 10784) (a + b); let named := Arch.Picked.Rooted.named rooting.papers tries placings
    (hashedByKey (Arch.Picked.Rooted.scheme rooting.papers tries (G.plannerRooted rooting copies) (KL.Picked.Root.resealer copies inOrder rooting.papers) placings bit) (·.par.turns) (fun pp d => (named pp d).extractor) fun pp d => (named pp d).simulator).IsSecure
      (G.AcceptsRooted rooting copies) 0 ε ε fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1 := by
  rw [(acceptsRooted_eq G rooting copies).2]; exact Arch.Picked.Rooted.isArgument _ tries _ (by decide) _ placings bit even
end Generator
end
end KL.Derive
