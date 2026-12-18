-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedKitsWins.lean: kits under any bytes, beside the files that a cheater brings: one extractor for all kits, and the games that they fall to. -/
import KL.PickedKitsFalls
import KL.PickedRooms
noncomputable section
namespace KL.Picked.Kits
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Keyed (Request)
open Keyed.Beside (Safeguards)
open Picked.Proof
variable {J : Beside} (bytes : J.Seal)
theorem moves (one : Sets.OneFrame J.sets) {i j c log} (w : J.Weights) (m : weightsOf (bytes.1 i) c log = some (w.1 i)) : weightsOf (bytes.1 j) c log = some (w.1 j) := by
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → ProofFiles := fun _ => CodeToy.Argument.noFiles; let s kit := (J.sets kit).sealed (bytes.1 kit) 0
  have k := (Cards.framed_read (T := (s i).schedules) (T' := (s j).schedules) (laid := (s i).layout) (laid' := (s j).layout) U f (Sets.Proof.reading one.frame one.noCollision i j) ((bytes.2 i).1.trans (bytes.2 j).1.symm)).1 c log
  exact Sets.Proof.back (s j) U c log _ (k.symm.trans (((Final.Proof.extracted (s i) U c log).1 _ m).trans (congrArg some ((w.2 i).trans (w.2 j).symm))))
theorem oneVector (kit) {c log a b} (u : safeguardOf (bytes.1 kit) c log = some a) (v : safeguardOf (bytes.1 (J.keeper (J.guardOf kit))) c log = some b) : a.1 = b.1 := by
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → ProofFiles := fun _ => CodeToy.Argument.noFiles
  obtain ⟨-, s, i⟩ := J.alike kit; simp only [Site.stamp, Prod.mk.injEq] at s
  let S kit := ((J.sets kit).sealed (bytes.1 kit) 0).schedules.guarded ⟨⊤, ⊤, ⊤, ⊤⟩
  have k := Guarded.bare_extracted (S := S kit) (S' := S (J.keeper (J.guardOf kit))) (bytes.2 kit).2 s.1 s.2.1 s.2.2.1 (congrArg Index.spare i :) rfl rfl U f c log
  exact Option.some.inj ((Final.Proof.extractedAny ((J.sets kit).sealed (bytes.1 kit) 0) U c log a u).symm.trans (k.trans (Final.Proof.extractedAny ((J.sets _).sealed (bytes.1 _) 0) U c log b v)))
/-- Kits on one master read one vector off its digest. -/
theorem joins (one : Sets.OneFrame J.sets) : (kits bytes).Joins (fun kit => weightsOf (bytes.1 kit)) (fun kit => safeguardOf (bytes.1 kit)) (modelOf bytes) (safeguardsOf bytes) := by
  have found c log (w : J.Weights) (m : weightsOf (bytes.1 0) c log = some (w.1 0)) : modelOf bytes c log = some w :=
    (congrArg (Option.bind · _) m).trans ((dif_pos ⟨w, rfl⟩).trans (congrArg some (Sets.Weights.ext (Exists.choose_spec (p := fun v : J.Weights => v.1 0 = w.1 0) _))))
  have opened d log (s : Safeguards J) (all : ∀ master, safeguardOf (bytes.1 (J.keeper master)) (d master) log = some (s.1 _)) : safeguardsOf bytes d log = some s := by
    have e : ∃ s : Safeguards J, ∀ master, safeguardOf (bytes.1 (J.keeper master)) (d master) log = some (s.1 _) := ⟨s, all⟩
    refine (dif_pos e).trans (congrArg some (Subtype.ext (funext fun kit => Subtype.ext ?_)))
    exact (e.choose.2 kit).trans ((congrArg Subtype.val (Option.some.inj ((e.choose_spec (J.guardOf kit)).symm.trans (all _)))).trans (s.2 kit).symm)
  refine ⟨fun c log all => ?_, fun d log all => ?_, found, opened⟩
  · obtain ⟨v, m⟩ := Option.ne_none_iff_exists'.1 (all 0); obtain ⟨w, rfl⟩ := Sets.spread one 0 v
    exact ⟨w, found _ _ w m, fun _ => moves bytes one w m⟩
  choose g e using fun kit => Option.ne_none_iff_exists'.1 (all kit)
  have k master : safeguardOf (bytes.1 (J.keeper master)) (d master) log = some (g _) := (congrArg (fun j => safeguardOf (bytes.1 (J.keeper master)) (d j) log) (J.keeps master)).symm.trans (e _)
  exact ⟨⟨g, fun kit => oneVector bytes kit (e kit) (k _)⟩, opened _ _ _ k, e⟩
/-- The texts behind the files of each room. -/
structure Texts (J : Beside) where
  texts : ∀ kit, (J.sets kit).Room → Main.Sources
  statement : ∀ kit, (J.sets kit).Room → Option String
  read : ∀ kit room, ∃ pin tokens, ((J.sets kit).setup room).Read pin (texts kit room) (statement kit room) tokens
/-- The files of a room with these bytes where digests stand. -/
def Texts.picked (texts : Texts J) (kit) (room : (J.sets kit).Room) : Final.Picked :=
  { (bytes.1 kit).at room with setup := (J.sets kit).setup room, texts := texts.texts kit room, statement := texts.statement kit room, read := texts.read kit room }
/-- The test of the digests of all rooms, as klv keep runs it on each. -/
def Texts.test (texts : Texts J) : DeterministicOracleAlgorithm Bool :=
  ((List.finRange _).mapM fun kit => (List.finRange _).mapM fun room => Final.Once.tie (texts.picked bytes kit room)).bind fun tied => .done (tied.all (·.all id))
open Counted in
theorem test_few [Lifetime] (texts : Texts J) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) : FewAlg (texts.test bytes) 4416 Any := by
  rw [Fin.sum_univ_def] at rooms
  refine Keyed.Indexed.Proof.few_map _ ((Keyed.Indexed.Rooms.Proof.few_each (c := fun kit => ((J.sets kit).last + 1) * 138) (fun kit => ?_) _).mono (fun _ => id) (by rw [List.sum_map_mul_right]; omega))
  exact (Keyed.Indexed.Rooms.Proof.few_each (c := fun _ => 138) (fun _ => Final.Once.Brought.tie_few _) _).mono (fun _ => id) (by simp)
theorem test_eq (texts : Texts J) (h) : (texts.test bytes).evaluate h = decide (∀ kit room, (Final.Once.tie (texts.picked bytes kit room)).evaluate h = true) := by
  rw [Texts.test, through_evaluate_bind, evaluate_mapM, Bool.eq_iff_iff]; simp [evaluate_mapM, DeterministicOracleAlgorithm.evaluate]
theorem OpensOther.among {part h c log x told} (k : OpensOther part h [c, c] log x) (m : c ∈ told) : OpensOther part h told log x := ⟨by have := k.1; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at this; rwa [this], k.2⟩
/-- **Kits under bytes that pass their ties fall to the games at brought files.** -/
theorem falls [Lifetime] (texts : Texts J) (rule : Keyed.Beside.Rule J) {Key : Type} (key : Key → (Σ kit, (J.sets kit).Places) × ℕ) (inner) (one : Sets.OneFrame J.sets) (formed : J.FormedOnce) (masters : J.guards ≤ 16) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32)
    (sealed : ∀ kit room, (texts.picked bytes kit room).files.FormedOnce ∧ ((J.sets kit).setup room).Unlisted) {Ok : Hash → Prop} (ok : ∀ h, Ok h → ∀ kit room, (Final.Once.tie (texts.picked bytes kit room)).evaluate h = true) :
    Falls (keyed bytes rule key inner) (Keyed.Beside.relation J key) (8 + 9) 192 (2 ^ 53 + 2 ^ 47) Ok Wins (OpensOther model) (OpensOther guard) :=
  let x kit room : Final.Once.Brings := ⟨texts.picked bytes kit room, (sealed kit room).1, Final.Once.Proof.unlistedAt (sealed kit room).2⟩
  fallsKits (Y := outers bytes) (joins bytes one) (fun _ => rfl) (honest bytes formed) (fun h name => (index_honest bytes formed (roomOf key) h name (key name).1.2.2).taken)
    ((index_quiet bytes formed _ rooms).both (make_quiet bytes formed (Keyed.Beside.fewKits rooms))).pays (show J.guards + 1 ≤ _ by omega)
    (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (Rooms.Weights.at w m.1)) (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (Rooms.Weights.at w m.1) (Rooms.Safeguard.at s m.1))
    (fun kit c m => some ⟨x kit (Rooms.Proof.inRoom (rooms := J.sets kit) m).1, c, Picked.Proof.moved ((bytes.1 kit).at _) (Rooms.Proof.inRoom (rooms := J.sets kit) m).2⟩) (fun h yes kit _ _ _ _ among k => ⟨_, rfl, ⟨among, ok h yes ..⟩, wrong_moved (Rooms.Proof.wrong_inRoom (formed kit) k)⟩)
    (fun w r => some ⟨(x 0 0).1, w, r⟩) (fun _ _ _ _ _ _ m k => ⟨_, rfl, OpensOther.among (otherModel (x 0 0).1 k) m⟩)
    (fun kit w (r : Picked.Proof.Coins) => some ⟨(x kit 0).1, w, r⟩) fun _ _ kit _ _ _ _ m k => ⟨_, rfl, OpensOther.among (otherGuard (x kit 0).1 k) m⟩
end KL.Picked.Kits
