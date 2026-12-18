-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The key of a class: what the theorems on its programs assume, and what they state. -/
import Direct.Keyed
import Direct.BlindKey
import Direct.HonestBlindText
import Direct.HonestTop
import Direct.BlindOnce
import Direct.LaidGuard
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Roll
local notation "F" => ZMod prime
local notation "Values" => List ℕ → ZMod prime
theorem Inputs.texts_menu {x : Inputs} {C lines T} (m : x.menu = some (C, lines)) (e : x.texts = .ok T) : let _ := C.outline Menu.allChannels
    ∃ Y, C.once.shapes = .ok Y ∧ T = ⟨(C.once.laid Y).1, guardFrame, C.once.commitProof Y lines x.modelFile, guardProof x.guardFile,
      C.batch Y x.queryWork x.batchFile, verdicts, none⟩ := by
  unfold menu at m; unfold texts at e; split at m <;> cases m <;> rename_i l <;> rw [l] at e <;> obtain ⟨_, a, ⟨⟩⟩ := except_ok e <;> exact ⟨_, a, rfl⟩
theorem Inputs.menu_terms {x : Inputs} {C lines} (m : x.menu = some (C, lines)) : C.terms = x.terms ∧ C.cards = 8 := by
  unfold menu at m; split at m <;> cases m <;> exact ⟨rfl, rfl⟩
/-- The key of a class, in form without what rests on the words, with checked circuits. -/
structure Inputs.ClassKeyed (x : Inputs) (C : Menu.Class) (lines : String) (passes : Program → Bool) (K : Key) (N : Labels) (L : Setup) : Prop where
  (menu : x.menu = some (C, lines)) (key : key x passes = .ok K) (formed : K.listing.blinded.Formed N L)
  kind : x.packed = (C.chunks == 0) ∧ x.lineup = .menu (C.depth lines) ⟨some C.cells⟩ ∧ K.spans ≠ 48 ∧ K.spans ≠ 64
  sizes : (0 < C.host.layers ∧ C.host.layers ≤ 64 ∧ 1 < C.slots ∧ C.host.picks = 24 ∧ (C.host.grain = 256 ∨ C.host.grain = 384)) ∧ C.host.blocks = 64 ∧ C.terms.vocabulary = 2 ^ 18
  checked : ∀ P, passes P → ∀ c ∈ P.circuit, c.compiles (P.handed c) P.data (N.files c.file)
  layout : let _ := C.outline Menu.allChannels; L.lineup = x.lineup ∧ guardFits ∧ L.only .guard = [guardLaid]
/-- **What its constants meet.** -/
def Key.ClassConstant (K : Key) (N : Labels) (L : Setup) (S : Ends.Model) (Y : Ends.Honesty) (x : Dsl.Inputs) (text : String) : Prop :=
  let J := K.job N L S Y; let v := K.variant N L J (pairMeaning (K.slim N).unfed L) none; let T := v.files.schedules; let U := T.unfed
  (Snug (K.slim N) L ∧ Single L S Y ∧ Cards.shapeFaults T L ++ Cards.estates T L = []) ∧ (bif K.shared then packedSizes U L else flatSizes U L) = [] ∧ (K.terms.prompted = none ∧ K.terms.test.told = 0) ∧
    (∀ S ∈ (pairAt U L Ends.oneSlot).map (·.ends), S.ok ∧ S.question ≠ 0) ∧ Roomy U L (bif K.shared then packedBatch U else unshared U L) ∧
    ((∀ m, Direct.Coherent (J.b.data ++ J.E m)) ∧ ownInside K.terms U.part.own (J.b.rules ++ J.H.promised)) ∧ pairBlank T L = [] ∧ v.Tied x text
/-- Some rows are in the format. Their words serve where the committed rows aren't good. -/
theorem Key.ClassConstant.some {K N L S Y x text} (c : ClassConstant K N L S Y x text) : ∃ w, (pairMeaning (K.slim N).unfed L).Format w :=
  let ⟨y, _⟩ := pair_blank _ _ c.2.2.2.2.2.2.1 0 (by rw [pair, c.1.2.1.pair]; exact one_pos); ⟨_, y.1.2.2⟩

/-- **A commit proof has an honest twin.** -/
def WordedProved (x : Text) (role : Role) (f : Frame) (secret : Values → Prop) : Prop := ∃ y m, ∃ words : Values → Values,
  (Blinds x y ∧ role.Words words) ∧ (y.parameters.owns = 0 ∧ y.parameters.advice = false) ∧ y.run = m >>= Tie.finish ∧
  ∀ (P : Program) (X : Given) (Q : Play) notes, X.parameters ∈ [y.parameters, y.direct.parameters] →
    (1, f.n, f.cards * f.rows.sum) ∈ X.words ∧ [2, 3, indexZ, wordsNumber] ⊆ X.shown → f.cards * f.rows.sum ≠ 0 →
    Q.kept = [f.kept KL.given f.randomness wts, f.copy.kept KL.copy f.randomness wts] →
    ProvesText P X Q [(givenAns, .answers KL.given givenZ)] (.start Q.keptAt) (fun τ w =>
      (secret (w wts) ∧ clip [f.length - 1, f.cards * f.rows.sum - 1] (w wts) = w wts) ∧ τ wordsNumber = words (w wts)) ⊤ role m notes
variable (K : Key) (N : Labels) (L : Setup) (J : Roll.Job) (M : Meaning)
/-- **The batch serves all who accept**, under words that may be any function of the start. K lists its matrices. -/
def Key.ShowsWorded : Prop := ∃ p : Parameters, ∃ future, (K.batch.own.map (·.id) = (List.range' 1 p.owns).map ownNumber ∧ p.advice = false) ∧
  let B := K.blinded; let T := B.thin N (B.asides N L J M)
  ∀ [S : Setting] G (hs : List Holder) m, B.batch.Begun (B.batchGiven N { p with share := 0 } future J.Fits) T.pair.config T.pair.begin G →
    hs.length ≤ holders T → S.layout = J.lay m → (G.Format (S.start wts) → J.b.Format (weightsAt L (S.start wts)) ∧ Bridge.Tidy L.tidy (S.start wts)) →
    ∃ w, @K.batch.Enforces (S.withWords p.share w) [] fun _ R => (goods B N).Holds G S.start 0 0 ∧
      ServesBranch { J.b with data := J.b.data ++ J.E m } (weightsAt L (S.start wts)) (guardAt L (S.start guardWts))
        (Accepts p.owns T.part.own hs R <| leavesOf T.terms T.own ·)
/-- **It has an honest twin.** -/
def BatchWorded (mask : (List ℕ → List ℕ) → (ℕ → ℕ → F) → Leaves F → Values) (x : Text) (role : Role) (choices : Choices) : Prop :=
  ∃ y proof, ∃ words : Values → Values, (Blinds x y ∧ role.Words words) ∧ y.parameters.advice = false ∧ y.run = checkedByReaders proof >>= finishBatch ∧
  ∀ z ∈ [y, y.direct], z.expand choices = .ok K.batch → let future := z.future choices; let B := K.listing.blinded
    let W := B.promise N L J M (mask future); let R := B.batchRig N (listing B N) (B.asides N L J M) W
    let wit := batchWitness R W.aim (B.papers N (listing B N) (B.asides N L J M)).pair
    let X := (B.batchGiven N { z.parameters with share := 0 } future J.Fits).worded z.parameters.share
    (∀ [Setting], X.Frames → ∃ v, den .bare proof v) ∧ (∀ τ h, wit τ h.leaves → ∃ a, R.whom W.held τ h a) ∧
    ProvesText K.listing.batch X R.P [] (.start R.P.keptAt) (fun τ w => wit τ w ∧ τ wordsNumber = words (w wts)) (R.whom W.held)
      role (checkedByReaders proof) K.batch.notes.toList
end Readable
