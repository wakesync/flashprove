-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ResealRoot.lean: the separators of KL/Reseal under a pinned root. -/
import KL.ResealTop
import KL.PickedRootedMet
import KL.KeyedRootOwnMet
noncomputable section
namespace KL.Picked.Root
open KL.Klv KL.Final KL.Final.Reseal KL.Keyed KL.Bridge FlashProve FlashProve.Compiler VerifiableInference Counted
open Keyed.OwnRoot (PublicParameters)
open InOrder.OwnCounts (Order)
open _root_.KL.Picked.Root.Proof (twinAt)
open scoped Classical
local notation "Det" => DeterministicOracleAlgorithm
variable {T : Keyed.Tree} (texts : ∀ kit, (T.beside.sets kit).Room → Main.Sources) (text : ∀ kit, (T.beside.sets kit).Room → String) (twins : Fin (T.last + 1) → Main.Sources)
/-- **Under a root**: the kits' bytes, the root's frame and first bytes, those of each twin, and those of the plan that klo reads beside it. -/
def underRoot : Det (Seal T × Plans T) := do
  let setup kit := (T.sets kit).setup (T.under.room kit); let frame := T.papers.papers.guard.frame
  let kits ← forKits T.beside texts text
  let layout ← digits ((T.under.root 0).bytes (setup 0).schedules (setup 0).layout)
  let one ← first (twins 0) (twinAt (T := T) 0) 1
  let each ← Sets.inTurn fun kit => do
    let S := (setup kit).schedules
    pure (← first (twins kit) (twinAt kit) 2, ← batch (texts kit (T.under.room kit)) S (text kit (T.under.room kit)) (Compiler.hash (indexBytes S)))
  pure (⟨kits, frame.take (frame.length - 64) ++ layout, one, fun e => let kit := T.ties.memberOf e; if e = T.twinOf kit then (each kit).1 else (T.ties.tie e).root.papers.describe⟩, fun kit => ((each kit).2.2.2, (each kit).2.1))
variable (T) in
/-- What klo group tests of the constant bytes: they tell the kind of root, and twins begin otherwise than batches (Bond.headed). -/
def Headed : Prop := let frame := T.papers.papers.guard.frame; (80 ≤ frame.length ∨ ¬frame.take (frame.length - 64) <+: "root: rows alone".toUTF8.toList) ∧ ∀ e kit room, Unrelated ((T.ties.tie e).root.papers.describe.take 64) (((T.beside.sets kit).files room).schedules.describe.take 64)
variable {texts text twins} (X : Texts T) {read} (kits : X.kits = ⟨texts, (some <| text · ·), read⟩)
namespace Proof
open Reseal.Proof
include read in
theorem root_few [Lifetime] (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) : FewAlg (underRoot texts text X.texts) 8579 Any := by
  have few : T.last + 1 ≤ 32 := Beside.fewKits rooms
  have reels kit : (tapesAt (twinAt kit) 1).eraseDups.length ≤ 25 ∧ (tapesAt (twinAt kit) 2).eraseDups.length ≤ 25 := cast (by computes) (Final.Proof.reels (X.bonded (ownBytes T).1 (ownBytes T).2 own_alone kit))
  refine FewAlg.bind (kits_few read rooms) (fun _ _ => FewAlg.bind (Final.Proof.digits_few _) (fun _ _ => FewAlg.bind (a := 34) (first_few (Tie.first_few (reels 0).1))
    (fun _ _ => (Indexed.Proof.few_map _ (Kits.inTurn_few (c := fun _ => 96) fun kit => ?_)).mono (fun _ => id) (by simp; omega)) (by omega)) (by omega)) (by omega)
  exact Counted.step (first_few (Tie.batch_few (reels kit).2)) (fun _ _ => Counted.step (batch_few ((Reseal.sizes (read kit _)).1 2 (by decide)) (few_le (few_hash _) (by decide))) (fun _ _ => Counted.done trivial) (by omega)) (by omega)
theorem twinTied (kit) : (tiedAt (X.texts kit) (twinAt kit) 1 ∧ tiedAt (X.texts kit) (twinAt kit) 2) ∧ (hashedFirst (twinAt kit) 1).length = 192 ∧ (hashedFirst (twinAt kit) 2).length = 128 :=
  have k := Bool.and_eq_true_iff.1 (X.read kit).2.2; ⟨Bool.and_eq_true_iff.1 k.1, (of_decide_eq_true k.2).1⟩
theorem described (kit) : hashedFirst (twinAt (T := T) kit) 2 = (T.ties.tie (T.twinOf kit)).root.papers.describe := by rw [← (T.checks kit).1]; rfl
theorem unrelated {a b x y : Bytes} (k : Unrelated (a.take 64) (b.take 64)) (u : x.take 64 = a.take 64) (v : y.take 64 = b.take 64) : Unrelated x y := ⟨fun p => k.1 (u ▸ v ▸ p.take 64), fun p => k.2 (u ▸ v ▸ p.take 64)⟩
theorem kindTold {f : Bytes} (k : 80 ≤ f.length ∨ ¬f.take (f.length - 64) <+: "root: rows alone".toUTF8.toList) (z) : let w := "root: rows alone".toUTF8.toList; let x := f.take (f.length - 64); w <+: x ++ z ↔ w <+: x := by
  have n : "root: rows alone".toUTF8.toList.length = 16 := by decide +kernel
  exact ⟨fun p => k.elim (fun l => List.prefix_of_prefix_length_le p (List.prefix_append ..) (by rw [n, List.length_take]; omega)) (List.prefix_or_prefix_of_prefix p (List.prefix_append ..)).resolve_right, (·.trans (List.prefix_append ..))⟩
include kits in
theorem root_meets (one : Sets.OneFrame T.beside.sets) (kept : Sets.Kept T.beside.sets) (same : Reseal.OneText T.beside texts text) (plain : ∀ kit room, plainIndexes ((T.beside.sets kit).files room).schedules) (formed : T.beside.FormedOnce)
    (headed : Headed T) (alike : ∀ kit, Tie.firstDigest (X.texts kit) (twinAt kit) 1 = Tie.firstDigest (X.texts 0) (twinAt (T := T) 0) 1) :
    (underRoot texts text X.texts).evaluate blake2b = ownBytes T ∧ ∀ h, Meets X h ((underRoot texts text X.texts).evaluate h) := by
  obtain ⟨own, all⟩ := kits_meet read one kept same plain formed
  have maker kit := (Keyed.Tree.Proof.asMaker (T := T) kit).1
  refine ⟨?_, fun h => ?_⟩
  · simp only [underRoot, evaluate_bind, evaluate_pure, Sets.Proof.inTurn_eq, own, first_own (twinTied X _).1.1, first_own (twinTied X _).1.2, digits_eq, Tie.hex_blake]
    refine congrArg₂ Prod.mk (congr (congr (congrArg (Seal.mk _) ?_) ?_) (funext fun e => ?_)) (funext fun kit => ?_)
    · rw [← (of_decide_eq_true (Final.Proof.framed (T.under.taken 0))).1, maker]; exact List.take_append_drop ..
    · exact congrArg Half.bound (maker 0)
    · split; swap; · rfl
      rename_i z; exact (described _).trans (by rw [← z])
    · obtain ⟨_, _, r⟩ := read kit (T.under.room kit)
      exact congrArg (fun x : Bytes × Bytes × Bytes => (x.2.2, x.1)) (batch_own (Final.Proof.first r) r.named (plain ..) ((Final.Proof.naming r).2.trans (Option.elim_some ..)) rfl)
  obtain ⟨tied, sealed⟩ := all h; rw [← kits] at tied
  have each := kits_at one kept same h
  generalize e : (underRoot texts text X.texts).evaluate h = x
  simp only [underRoot, evaluate_bind, evaluate_pure, Sets.Proof.inTurn_eq] at e; subst e
  generalize (forKits T.beside texts text).evaluate h = y at tied sealed each
  refine ⟨⟨fun kit => ?_, tied, fun kit => ?_⟩, sealed, fun e kit room => unrelated (headed.2 e kit room) ?_ ?_⟩
  · exact (kindTold headed.1 _).trans (((kindTold headed.1 _).symm.trans (by rw [List.take_append_drop]; rfl)).trans (own_alone kit))
  · let room := T.under.room kit; let setup := (T.beside.sets kit).setup room; obtain ⟨_, _, r⟩ := read kit room
    have t := tied kit room
    have k := (ties (laid := setup.layout) (h := h) (digest := Compiler.hash (indexBytes setup.schedules)) (part := (setup.part (text kit room)).getD "") (whole := text kit room) (model := (setup.modelPart (text kit room)).getD "") (Final.Proof.first r) r.named (plain ..)).1
    simp only [Final.Once.tie, Tie.onceTie, evaluate_bind, evaluate_pure, Bool.and_eq_true] at t
    simp only [Bonded.tieOnce, Bonded.tie, evaluate_bind, evaluate_pure, evaluate_mapM, Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq]
    have a := Reseal.Proof.first_eq (src := X.texts 0) (T := twinAt (T := T) 0) (h := h) 1; have b := Reseal.Proof.first_eq (src := X.texts kit) (T := twinAt kit) (h := h) 2
    rw [(twinTied X 0).2.1] at a; rw [(twinTied X kit).2.2] at b
    refine ⟨⟨?_, ⟨⟨a.2.1, ?_⟩, .trans a.1 (.trans (by rw [← alike kit]) (by computes)), ?_, ?_, trivial⟩, nofun⟩, t.2.1⟩
    · let c := (batch (texts kit room) setup.schedules (text kit room) (Compiler.hash (indexBytes setup.schedules))).evaluate h
      have e : ({ (y.1 kit).at room with indexFrame := c.2.2, batch := c.1 } : Final.Seal) = Reseal.joined setup.schedules ((side (texts kit room) setup.schedules setup.layout ((setup.modelPart (text kit room)).getD "") false).evaluate h)
          ((side (texts kit room) setup.schedules setup.layout ((setup.part (text kit room)).getD "") true).evaluate h) c := by
        rw [each]; simp only [c, separators, Reseal.joined, batch, evaluate_bind, evaluate_pure]; rfl
      have f := (congrArg setup.sealed e).trans (sealed_eq ..)
      obtain ⟨K, _⟩ := X; cases kits
      exact (congrArg (fun F : PublicFiles => (Tie.tie _ F.schedules F.layout _ _ _).evaluate h) f).trans (cast (by computes) k)
    · dsimp only [Texts.bonded]; rw [if_pos (congrArg _ (member kit).symm), member]; exact b.2.1
    · dsimp only [Texts.bonded]; rw [if_pos (congrArg _ (member kit).symm), member]; exact b.1.trans (by computes)
    · exact (Reseal.Proof.last ((congrArg _ (digits_eq _)).trans (hexLength _))).trans ((digits_eq _).trans (.trans (by rw [← bytes_eq kit]) (by computes)))
  · dsimp only; split; swap; · rfl
    rename_i z; have b := (Reseal.Proof.first_eq (src := X.texts (T.ties.memberOf e)) (T := twinAt (T.ties.memberOf e)) (h := h) 2).2.2
    rwa [(twinTied X _).2.2, described, ← z] at b
  · obtain ⟨_, _, r⟩ := read kit room
    have n := (of_decide_eq_true (Bool.and_eq_true_iff.1 (Final.Proof.first r)).2).1
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true, hashedFirst] at n
    dsimp only; rw [each]; simp only [separators, Reseal.joined, batch, Reseal.first, hashedFirst, evaluate_bind, evaluate_pure, n.2.2]
    exact List.take_left' (by simp [n.2.2])
end Proof
variable [Lifetime] {copies : ℕ} {order : Order} {papers : Papers}
variable (copies order papers) in
def resealer : Sealer copies 8579 := fun pp passes => if c : Checked copies order papers pp then
  ⟨underRoot (pinned c).kits.texts (fun kit room => ((pp.kits.kit kit).pinned room).statement) (papers pp), Proof.root_few (pinned c) (read := (pinned c).kits.read) passes.rooms⟩ else ⟨.done (ownBytes _), trivial⟩
/-- **Under a pinned root.** -/
theorem resealer_serves {pp} (c : Checked copies order papers pp) (one : OneText papers pp) (plain : ∀ kit room, plainIndexes ((pp.kits.kit kit).files room).schedules) (headed : Headed c.once.tree) :
    Admitted order papers (resealer copies order papers) pp ∧ (digests order papers (resealer copies order papers) pp).evaluate blake2b = (fun passes : pp.Passes copies => ownBytes passes.tree, true) := by
  let P := c.once
  obtain ⟨own, all⟩ := Proof.root_meets (T := P.tree) (pinned c) (read := (pinned c).kits.read) rfl P.oneFrame P.kept one.1 plain P.formed.2.1 headed fun kit => by
    have told i : (Root.Proof.twinAt (T := P.tree) i).guard = _ ∧ drawnKinds (Root.Proof.twinAt (T := P.tree) i).kinds (Bridge.movesOf (Root.Proof.twinAt (T := P.tree) i).guard) = _ := Prod.mk.inj ((P.same (pp.twinOf i)).trans (by rw [P.one]))
    exact Root.Proof.first_eq (one.2 kit) ((told kit).1.trans (told 0).1.symm) ((told kit).2.trans (told 0).2.symm)
  refine ⟨fun h => ?_, ?_⟩ <;> rw [Proof.digests_eq c, show resealer copies order papers pp c.once = _ from dif_pos c]
  exacts [⟨c, decide_eq_true (all h).1, (all h).2.1, (all h).2.2, (all h).1.1⟩, Prod.ext (funext fun _ => own) (decide_eq_true (all _).1)]
/-- **klo group's yes gives the premise on constant bytes.** -/
theorem headed_ofGroup {G : Group} (yes : G.Checked) {guards root twinOf pinned spec parameters turns} (passes : (OwnRoot.ofGroup G guards root twinOf pinned spec parameters turns).Passes copies) : Headed passes.tree := by
  have seat {files : PublicFiles} {plans line} (k : files.Stood plans line) : line.seat.describe = files.schedules.describe := by
    obtain ⟨pin, _, _, _, _, _, read, run⟩ := k
    simp only [Bond.standing, Main.pinned, if_pos read.pinned, read.read.1, if_pos read.listed.2, read.read.2, Option.some.injEq] at run
    rw [← run]; rfl
  have strap e : (yes.rooted.line e).strap.describe = (G.twins.root e).papers.describe ∧ (yes.rooted.line e).strap.told.1 = (G.twins.root e).papers.guard := by
    obtain ⟨_, _, _, _, _, _, read, run, is, u, v⟩ := yes.rooted.twinned e
    obtain ⟨B, d, k⟩ := Bond.lined_gives _ _ _ _ _ _ _ _ _ read (X := Klp.Rooms.wide (G.plans (G.twins.memberOf e) 0)) run (by simp only [Bond.scrolls, u, v]; rfl)
    rw [is B d] at k; rw [k.1]; exact ⟨rfl, rfl⟩
  have k e := of_decide_eq_true ((of_decide_eq_true yes.rooted.group).2.2 _ (List.mem_ofFn.2 ⟨e, rfl⟩)).2
  simp only [strap] at k
  refine ⟨(k _).1, fun e kit room => ?_⟩
  obtain ⟨x, m, d⟩ : ∃ x ∈ (List.ofFn yes.rooted.stand).map (·.seat) ++ yes.seats, x.describe = ((G.sets kit).files room).schedules.describe := by
    by_cases z : room = 0
    · subst z; exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.mem_ofFn.2 ⟨kit, rfl⟩)), seat (yes.rooted.stood kit)⟩
    · obtain ⟨_, _, a, b⟩ := yes.seated kit room z; exact ⟨_, List.mem_append_right _ b, seat a⟩
  have := (k e).2 x m; rw [d] at this; exact this
end KL.Picked.Root
