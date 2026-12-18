-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootKits.lean: several kits of rooms under one root, each with a commitment to the weights and a twin of its own, in one game with one extractor. -/
import KL.FinalRoot
import KL.FinalRule
import KL.FinalSetsMany
noncomputable section
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Bond KL.Cards FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
/-- The output is valid, and under the told commitment a safeguard is extracted for which the reading is right. -/
def Rooms.TrueOf {kinds} (rooms : Rooms kinds) (weights : rooms.Weights) (found : Option rooms.Safeguard) (prompt output : List Token) (reading : Option (Option rooms.bitCheck.Reading)) : Prop :=
  rooms.ValidOutput weights prompt output ∧ ∀ read ∈ reading, ∃ safeguard ∈ found, ∀ r ∈ read, rooms.IsReading weights safeguard prompt output r
theorem Files.Alike.root {a b : Files} (h : a.Alike b) (root : Bond.Root) : root.bytes a.schedules a.layout = root.bytes b.schedules b.layout ∧ (∀ x w, root.Weighs a.schedules a.layout x w → root.Weighs b.schedules b.layout x w) ∧
    (a.layout.lineup matches .far ..) = (b.layout.lineup matches .far ..) := by
  have e : root.bytes a.schedules a.layout = root.bytes b.schedules b.layout := by
    have := (Layout.bytes_apart h.reading).2; simp only [Bool.false_eq_true, if_false] at this
    simp only [Bond.Root.bytes, Setup.reading, Bool.false_eq_true, if_false, h.programs.1, this]
  have c := Ends.Lineup.bytes_inj h.function.1
  have m : (a.layout.lineup matches .menu ..) = (b.layout.lineup matches .menu ..) ∧ (a.layout.lineup matches .far ..) = (b.layout.lineup matches .far ..) := by
    revert c; cases a.layout.lineup <;> cases b.layout.lineup <;> first | exact fun _ => ⟨rfl, rfl⟩ | nofun
  have l : a.layout.laid = b.layout.laid := congrArg (·.laid) h.layout; have v : a.layout.word = b.layout.word := congrArg (·.word) h.layout
  refine ⟨e, fun x w k => ?_, m.2⟩
  have whole : root.whole a.layout = root.whole b.layout := decide_eq_decide.2 (by rw [l, v]; exact and_congr_right' (and_congr_right' (or_congr_right (iff_of_eq (congrArg (· = true) m.1)))))
  simp only [Bond.Root.Weighs, Bond.Root.framed, Layout.branch, ← e, ← l, ← v, ← whole] at k ⊢; exact k
namespace Sets
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- **Kits under one root.** Each kit's twin is checked on the files of one of its rooms. A kit may be listed more than once, for several sites. -/
structure UnderRoot where
  room : ∀ kit, (sets kit).Room
  root : Fin (last + 1) → Bond.Root
  taken : ∀ kit, TakesRoot ((sets kit).setup (room kit)) (root kit)
  one : ∀ kit, OneRoot ((sets kit).setup (room kit)) ((sets 0).setup (room 0)) (root kit) (root 0)
/-- A kit, and what the bit check reads there, if the proof brings the told commitment to the safeguard. -/
abbrev Reading : Type := Σ kit, Option (Option (sets kit).bitCheck.Reading)
namespace UnderRoot
variable {sets} (under : UnderRoot sets)
def check (kit) := twinTo ((sets kit).setup (under.room kit)) (under.root kit)
/-- **One extractor.** -/
def rows : Commitment → QueryLog → Option Rows := rowsOfRoot (under.root 0)
def Of (kit) (rows : Rows) (weights : (sets kit).Weights) : Prop := OfTheRoot ((sets kit).setup (under.room kit)) (under.root kit) rows (weights.at (under.room kit))
theorem rows_eq (kit) : rowsOfRoot (under.root kit) = under.rows := (under.one kit).rows (under.taken kit) (under.taken 0)
theorem oneRoot (kit other) : OneRoot ((sets kit).setup (under.room kit)) ((sets other).setup (under.room other)) (under.root kit) (under.root other) := by
  have k i := (under.one i).2 ((of_decide_eq_true (Final.Proof.framed (under.taken i))).1.symm.trans ((under.one i).1 ▸ (of_decide_eq_true (Final.Proof.framed (under.taken 0))).1))
  exact ⟨(under.one kit).1.trans (under.one other).1.symm, fun _ => (k kit).trans (k other).symm⟩
/-- **The root binds**, whichever kit's texts it is opened under. -/
theorem binds (kit) : Binds (commitRoot ((sets kit).setup (under.room kit)) (under.root kit)) (rootExtractor (under.root kit)) Final.soundnessError ∧
    ∀ commitment log rows, rootExtractor (under.root kit) commitment log = some rows ↔ under.rows commitment log = some rows.1 :=
  ⟨rootBinds (under.taken kit), fun _ _ _ => under.rows_eq kit ▸ rootExtractor_iff⟩
theorem Proof.moves (kit room room') : let a := (sets kit).files room; let b := (sets kit).files room'; ∀ root : Bond.Root, root.bytes a.schedules a.layout = root.bytes b.schedules b.layout ∧
    (∀ x w, root.Weighs a.schedules a.layout x w → root.Weighs b.schedules b.layout x w) ∧ OneFunction ((sets kit).setup room) ((sets kit).setup room') := fun root =>
  let x := (sets kit).alike room; let y := (sets kit).alike room'
  have y' : ((sets kit).files 0).Alike ((sets kit).files room') := ⟨⟨y.1.1.symm, y.1.2.1.symm, y.1.2.2.symm⟩, y.2.imp .symm .symm, y.3.symm, y.4.imp .symm .symm, y.5.symm⟩
  ⟨(x.root root).1.trans (y'.root root).1, fun _ _ k => (y'.root root).2.1 _ _ ((x.root root).2.1 _ _ k), (x.root root).2.2.trans (y'.root root).2.2⟩
theorem Proof.of {kit rows weights} (a : under.Of kit rows weights) (room) : OfTheRoot ((sets kit).setup room) (under.root kit) rows (weights.at room) := (moves kit _ room _).2.1 _ _ a
theorem Proof.oneRoot (kit other room room') : OneRoot ((sets kit).setup room) ((sets other).setup room') (under.root kit) (under.root other) :=
  ⟨(under.oneRoot kit other).1, fun _ => (moves kit room _ _).1.trans (((under.oneRoot kit other).2 ((of_decide_eq_true (Final.Proof.framed (under.taken kit))).1.symm.trans
    ((under.oneRoot kit other).1 ▸ (of_decide_eq_true (Final.Proof.framed (under.taken other))).1))).trans (moves other _ room' _).1)⟩
theorem Proof.named (named : ¬(under.root 0).alone) (kit) : ¬(under.root kit).alone := by rwa [Bond.Root.alone, (under.one kit).1]
/-- **The kit doesn't change what is said**, if the root names its function: as rootFixesTheClaims, in any two rooms of any two kits. -/
theorem kitsAgree (named : ¬(under.root 0).alone) {kit other rows} {weights : (sets kit).Weights} {weights' : (sets other).Weights} (a : under.Of kit rows weights) (b : under.Of other rows weights') (room room') :
    let setup := (sets kit).setup room; let setup' := (sets other).setup room'; let own := weights.at room; let own' := weights'.at room'
    own.tensors = own'.tensors ∧ (OneFunction setup setup' → (setup.nextToken own = setup'.nextToken own' ∧ own.function.map (·.logits own.tensors) = own'.function.map (·.logits own'.tensors)) ∧
    ∀ prompt output, setup.WellFormed prompt output ∧ setup'.WellFormed prompt output → (setup.ValidOutput own prompt output ↔ setup'.ValidOutput own' prompt output) ∧
    (setup.schedules.guard.frame = setup'.schedules.guard.frame → (let x := reading setup.schedules setup.layout true; let y := reading setup'.schedules setup'.layout true; hexDigest x = hexDigest y → x = y) →
      (∀ commitment log, ∀ safeguard ∈ (sets kit).safeguardExtractor commitment log, ∀ safeguard' ∈ (sets other).safeguardExtractor commitment log, safeguard.1 = safeguard'.1) ∧
      (setup.schedules.terms.marked ∨ setup.longest = setup'.longest → ∀ (safeguard : (sets kit).Safeguard) (safeguard' : (sets other).Safeguard), safeguard.1 = safeguard'.1 →
        setup.IsWholeVerdict own (safeguard.at room) = setup'.IsWholeVerdict own' (safeguard'.at room') ∧ setup.classifier = setup'.classifier ∧ setup.IsFullVerdict own (safeguard.at room) = setup'.IsFullVerdict own' (safeguard'.at room')))) := by
  intro S S' w w'
  have k := rootFixesTheClaims (Proof.oneRoot under kit other room room') (Proof.named under named kit) (Proof.of under a room) (Proof.of under b room')
  refine ⟨k.1.2, fun far => (k.2 far).imp_right fun k p o taken => (k p o taken).imp_right fun k g apart => ⟨fun c l s x t y => ?_, fun m s t e => (k g apart).2 m _ _ e⟩⟩
  exact (k g apart).1 c l (s.at room) ((Rooms.Proof.finds _ room c l).2 ▸ Option.mem_map_of_mem _ x) (t.at room') ((Rooms.Proof.finds _ room' c l).2 ▸ Option.mem_map_of_mem _ y)
/-- Rows and coins are published, and anyone may commit again, under the texts of this kit. -/
def opens (kit) (told : Commitment) (published : RootRows (under.root kit) × RootCoins ((sets kit).setup (under.room kit)) (under.root kit)) : Test :=
  (commitRoot _ _ published.1 published.2).bind fun made => .done (made = told)
end UnderRoot
end Sets
end KL.Final
