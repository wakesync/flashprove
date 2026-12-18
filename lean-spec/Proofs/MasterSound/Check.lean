-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalRootsOnce
import Proofs.Hash.SameBlake
import Proofs.Iop.Commit
import Proofs.Keyed.Sides
import Proofs.Setup.Defs
import Proofs.Surface.Masters

/-! The equality protocol and its check are the implementation's twin. -/

noncomputable section
open scoped Classical
namespace Proofs.MasterSound
open Statements FlashProve
open KL.Klv (Papers Meaning)
variable {files : ParsedVerifierDescription} (E : SameWeightsVerifierDescription files)

/-- The implementation's papers of the equality protocol. They are `E.joint.schedules`, by `rfl`. -/
abbrev papers : Papers := E.contents.on (files.contents 0).schedules false

/-- The meaning with no condition on the two matrices. -/
abbrev meaning : Meaning := E.contents.meaning (files.contents 0).schedules false

/-- The implementation's compiled equality protocol, for any conditions on the two matrices. -/
abbrev modes (M : Meaning) :=
  let S := (papers E).guarded M
  FlashProve.Iop.Family.modes (T := S.kinds S.bareKinds id) S.strings S.spun

/-- An equality proof is what the implementation's check is given. -/
def given (π : EqualityProof) : KL.Bond.Given × KL.Tag × Bytes := ((π.prompt, π.output, π.strings.src, π.openings), π.strings.weights.key.src)

theorem prepared : ∃ R, KL.Klv.prepared (papers E) true (1 / 2 ^ 128) KL.perCheck = some R :=
  (Option.isSome_iff_exists.1 E.accepted).imp fun _ h => (KL.Klv.before_ok h).1

theorem vouched : ((papers E).guarded (meaning E)).Vouched (1 / 2 ^ 128) KL.perCheck :=
  (KL.Bond.Root.vouched (KL.Final.Proof.owed (files.rooms.setup 0)) E.accepted).1

theorem fits : E.contents.fits (files.contents 0).schedules (files.contents 0).layout false :=
  (KL.Bond.Root.vouched (KL.Final.Proof.owed (files.rooms.setup 0)) E.accepted).2.2

theorem passes : (papers E).pair.passes := (vouched E).passes

theorem sizes : Proofs.Setup.Sizes (papers E) := Proofs.Setup.sizes_of_passes (passes E)

theorem weights_eq (M) : E.parameters.weights =
    Before.formatOf ((papers E).guarded M).model 0 (fun _ => True) (fun _ => ((papers E).guarded M).onceData) (papers E).model.indexFrame :=
  ReadingEq.weights_eq M (fun _ => True) (prepared E).choose_spec

theorem safeguard_eq (M) : E.parameters.safeguard = Before.formatOf ((papers E).guarded M).safe (papers E).index.spare
    (fun _ => True) (((papers E).guarded M).feed · ((papers E).guarded M).guardData) (papers E).guard.indexFrame :=
  ReadingEq.safeguard_eq M (fun _ => True) (prepared E).choose_spec

theorem formed (M) : ((papers E).guarded M).FormedOnce := ⟨fun g => by have := E.formed.1.1 g; cases g <;> exact this, E.formed.1.2⟩

theorem plain (M) : ((papers E).guarded M).safe.near false = none := Proofs.Iop.near_none E.formed.2

theorem weights_side (M) : E.iop.weights.Side false (modes E M).model (modes E M).modelLink
    (((papers E).guarded M).takeOnce (fun _ => (papers E).model.indexFrame) false) (((papers E).guarded M).onceKey false) :=
  (Proofs.Iop.side_model (passes E) rfl (formed E M) (weights_eq E M)).enc

theorem safeguard_both (M) : E.iop.safeguard.Matches true ((modes E M).safeguard.get rfl) ∧
    E.iop.safeguard.LinkMatches true (modes E M).safeguardLink :=
  Proofs.Iop.safeguard_matches (S := (papers E).guarded M) (passes E) rfl (safeguard_eq E M) (plain E M)

theorem sameBatch (M) : Proofs.Iop.SameBatch E.parameters ((papers E).guarded M) :=
  have B := Proofs.Iop.sameBatch E.joint (prepared E).choose_spec ⟨files.model, ⊤, ⊤⟩ M
  ⟨B.passes, B.pt, B.batch, B.rows, B.guardRows, B.unveilArrays, B.maskShape, B.verdicts⟩

theorem arrays_eq (M) (string i) : let S := (papers E).guarded M
    E.parameters.arrays () string i = if i ∈ S.batch.book.base then S.feed string (S.batchData ()) i else 0 :=
  congrFun₂ (ReadingEq.public_eq (papers E) M true (papers E).part (papers E).data) string i

theorem bitsReadArrays_eq (M) (slot verdict) : E.parameters.bitsArrays () slot verdict = ((papers E).guarded M).reading () slot verdict := by
  funext i index
  show (if i = (papers E).told then (verdict : ZMod HashCore.F128.p128)
      else if (papers E).terms.question ≠ 0 ∧ (papers E).own.idxOf i = 9 ∧ index.headD 0 = slot then 1 else 0) =
    Function.update ((papers E).terms.unveil (papers E).own slot) (papers E).told (fun _ => (verdict : ZMod HashCore.F128.p128)) i index
  generalize papers E = T
  rw [Function.update_apply]
  by_cases t : i = T.told; · simp [t]
  simp only [if_neg t, KL.Ends.Terms.unveil, KL.Ends.Terms.leaves, KL.Ends.Terms.keys]
  generalize T.own.idxOf i = k
  by_cases q : T.terms.question = 0 <;> rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [KL.Ends.unveilOwn, q]

theorem valid_iff (Z : KL.Ends.Terms) (r : DecodedRequest) : (PlacementEq.theirs r).Valid Z ↔
    r.Fits Z.vocabulary (min (min (if Z.question = 0 then Z.rows + 1 else Z.rows) (if Z.question = 0 then Z.rows + 1 else Z.rows))
      (((if Z.shut = 0 then none else some Z.shut).map (· - Z.prompted.getD 0)).elim (if Z.question = 0 then Z.rows + 1 else Z.rows) (· - 0)) - Z.question) Z.start ∧
      ∀ n ∈ Z.prompted, n + r.text.length + Z.question ≤ if Z.rows < 2048 then 1024 else Z.rows := by
  simp only [KL.Ends.Request.Valid, KL.Ends.Request.length, KL.Ends.Request.token, PlacementEq.theirs, DecodedRequest.Fits, KL.Ends.promptRows, min_self, KL.Ends.Manner.added]
  have first (l : 0 < r.text.length) (u : ℕ) : r.text.getD 0 0 = u ↔ r.text.head? = some u := by revert l; cases r.text <;> simp
  constructor
  · rintro ⟨a, b, c, d, ⟨e, f⟩, g⟩; exact ⟨⟨c, a, b, by split_ifs at g ⊢ <;> simp only [Option.map, Option.elim] <;> omega, d, fun u k => (first (by omega) u).1 (e u k)⟩, f⟩
  · rintro ⟨⟨c, a, b, g, d, e⟩, f⟩; exact ⟨a, b, c, d, ⟨fun u k => (first (by omega) u).2 (e u k), f⟩, by split_ifs at g ⊢ <;> simp only [Option.map, Option.elim] at g <;> omega⟩

theorem own_eq (Z : KL.Ends.Terms) (B : BatchShape) (one : B.track = 1) (t : B.tokens = Z.vocabulary) (q : B.question = Z.question) (r : DecodedRequest) {slot}
    (lt : slot < B.usableSlots) (room : r.text.length ≤ B.longestIn B.positions) (k index) :
    B.clientArray Z.marked slot r k index = (PlacementEq.theirs r).own { Z with heats := 0 } slot (PlacementEq.names.getD k "") index := by
  rw [PlacementEq.array_is, one, Nat.mod_one, if_pos lt, t, q]
  by_cases z : k = 0
  · subst z; simp [KL.Ends.Request.own, PlacementEq.mark]
  rw [if_neg z, if_neg (by simp [lt, room]), if_neg (by simp)]
  exact PlacementEq.body_eq Proofs.Hash.noiseAt_eq { Z with heats := 0 } rfl r slot _ _ k z

theorem clientArrays_eq (M) {slot} (lt : slot < (papers E).slots) (x y) :
    E.parameters.clientArrays () slot x y = ((papers E).guarded M).input () slot x y := by
  show _ = ((papers E).terms.inputs (papers E).own x y).map (· slot)
  have e : KL.Ends.request x y = PlacementEq.theirs (request x y) := by rw [request_eq_old]; rfl
  unfold KL.Ends.Terms.inputs; dsimp only; rw [apply_ite (Option.map _), e]
  refine @if_ctx_congr _ _ _ (_) _ _ _ _ _ (valid_iff (papers E).terms _).symm
    (fun v => congrArg some (funext₂ fun i l => congrArg Int.cast ?_)) fun _ => rfl
  have own := own_eq (papers E).terms { batchShapeOf (papers E) false with
    positions := if (papers E).terms.question = 0 then (papers E).terms.rows + 1 else (papers E).terms.rows, classifier := none
    limit := (batchShapeOf (papers E) false).limit.map (· - (papers E).terms.prompted.getD 0) }
    rfl rfl rfl (request x y) (slot := slot) lt ((valid_iff _ _).1 v).1.2.2.2.1
  refine (if_congr .rfl (own ..) (congrArg (· * _) (own ..))).trans ?_
  show (let k := if (papers E).terms.question = 0 ∧ 7 ≤ (papers E).own.idxOf i then (papers E).own.idxOf i + 1 else (papers E).own.idxOf i
    if (papers E).terms.heats = 0 ∨ k ≠ 8 then KL.Ends.Request.own _ _ _ (PlacementEq.names.getD k "") l else _) = _
  rw [Proofs.Hash.noiseAt_eq]
  simp only [show E.joint.schedules = papers E from rfl, KL.Ends.Terms.keys]
  generalize (papers E).own.idxOf i = k
  generalize (papers E).terms = Z
  by_cases q : Z.question = 0 <;> by_cases h : Z.heats = 0 <;> rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [q, h, KL.Ends.Request.own, KL.Ends.Request.dealt, KL.Ends.Request.entered, KL.Ends.Request.closer, KL.Ends.Request.noise,
      KL.Ends.Request.token, PlacementEq.theirs]
  all_goals split_ifs <;> rfl

theorem clientAccepts_iff (M) (second held) {slot} (lt : slot < (papers E).slots) (mask x y) : E.iop.acceptsSlot () second held slot mask x y ↔
    ((papers E).guarded M).client () (Proofs.Iop.outcomeOf second held) slot mask x y := by
  show (∃ c ∈ x.head?, c < ((papers E).guarded M).classes) ∧ (∀ n ∈ x.tail.length :: y.length :: x.tail ++ y, n < 2 ^ 32) ∧
    (∃ own ∈ E.parameters.clientArrays () slot x y, E.parameters.Reads second held own mask) ↔ _
  rw [clientArrays_eq E M lt]
  rw [KL.Guarded.client, decide_eq_true_eq, KL.System.wellFormed, decide_eq_true_eq, Option.any_eq_true,
    ← and_assoc, ← and_assoc (a := x ≠ [])]
  refine and_congr (and_congr ?_ .rfl) (exists_congr fun own => and_congr .rfl ((sameBatch E M).reads_iff ..))
  cases x <;> simp

theorem readVerdict_eq (M) (second held slot mask) : E.iop.readBits () second held slot mask =
    ((papers E).guarded M).read () (Proofs.Iop.outcomeOf second held) slot mask :=
  (sameBatch E M).readVerdict_eq (p := ()) (mode := ()) (bitsReadArrays_eq E M slot) second held mask

theorem batchMatches (M) : E.iop.BatchMatches () ((modes E M).batch ()) Proofs.Iop.outcomeOf where
  configuration := by show _ = (papers E).describe ++ ([] ++ []) ++ []; simp only [List.append_nil]; rfl
  rounds string _ data data' := (sameBatch E M).rounds_eq (p := ()) (mode := ()) (arrays_eq E M) rfl _ string data.1 data'.1
  holds second held _ lt mask _ x y := (clientAccepts_iff E M second held lt mask x y).symm
  verdict second held slot _ mask := (readVerdict_eq E M second held slot mask).symm

theorem evaluate_bind {α β : Type} (h : Hash) (a : VerifiableInference.DeterministicOracleAlgorithm α)
    (f : α → VerifiableInference.DeterministicOracleAlgorithm β) : (a.bind f).evaluate h = (f (a.evaluate h)).evaluate h :=
  Src.evaluate_bind h a f

/-- The check of an equality proof is the implementation's, at every hash function. -/
theorem check_eq (U proof) (h : Hash) (master own π) : (E.iop.checkEquality () master own π).evaluate h = (decide (π.strings.Suit E.iop) &&
    (E.contents.checkOnce (files.contents 0).schedules (files.contents 0).layout false U proof master own (given π)).evaluate h) := by
  have ok : (E.contents.ahead (files.contents 0).schedules (files.contents 0).layout false ()).isSome = true := E.accepted
  unfold KL.Bond.Root.checkOnce KL.Bond.Root.bitCheckOnce
  rw [ok]
  exact HolographicProtocol.checkEquality_eq (weights_side E (meaning E)) (.plain (safeguard_both E (meaning E)).1 (safeguard_both E (meaning E)).2) (batchMatches E (meaning E))
    (takes := ((papers E).guarded (meaning E)).takeOnce (fun _ => (papers E).model.indexFrame) false) (keys := fun z => (((papers E).guarded (meaning E)).onceKey false z, none))
    (fun _ => by cases FlashProve.Compiler.Check.at _ _ <;> rfl) rfl ..

end Proofs.MasterSound
