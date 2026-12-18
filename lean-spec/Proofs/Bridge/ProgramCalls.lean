-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGames
import Proofs.Family.Programs
import Proofs.Family.PublishedFiles
import Proofs.Extra.CallsExit
import Statements.Surface.Code.Programs
/-! klv on the files of emit, for any lines, and the keys under which the Rust verifier runs. -/
noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Statements.Bridge
open Readable Proofs Proofs.Front Proofs.Core Proofs.Calls KL.Entry
open KL.Klv hiding fits checked
open KL.Hash (blake)
variable (files : AuxiliaryFiles)

theorem digest_iff (a b : String) : fileDigest a = fileDigest b ↔ fingerprint a.toUTF8.toList = fingerprint b.toUTF8.toList := by
  have chars : Function.Injective UInt8.toChar := fun a b e => UInt8.toUInt32_inj.1 (congrArg Char.val e)
  have byte (x : UInt8) : [(x.toNat / 16).digitChar, (x.toNat % 16).digitChar] = ([x / 16, x % 16].map fun d => if d < 10 then 48 + d else 87 + d).map UInt8.toChar := by
    have : ∀ n : Fin 256, let x := UInt8.ofFin n; [(x.toNat / 16).digitChar, (x.toNat % 16).digitChar] = ([x / 16, x % 16].map fun d => if d < 10 then 48 + d else 87 + d).map UInt8.toChar := by decide +kernel
    exact this x.toFin
  have e (a : String) : fileDigest a = .ofList ((fingerprint a.toUTF8.toList).map UInt8.toChar) := by
    simp only [fileDigest, fingerprint, writtenHash, concreteHash, byte, List.map_flatMap]
  rw [e, e, ← String.toList_inj, String.toList_ofList, String.toList_ofList, List.map_inj_right chars]
theorem pack_eq : Surface.keyString = Closed.pack := rfl
attribute [local irreducible] concreteHash in
theorem apart {x y : Bytes} (k : concreteHash x = concreteHash y → x = y) : Set.InjOn concreteHash {x, y} := by
  rintro _ (rfl | rfl) _ (rfl | rfl) z <;> first | rfl | exact k z | exact (k z.symm).symm
/-- The file that emit writes holds the closed key. -/
theorem filed (n : Published) {i first} (m : first ∈ firstFile files n i) : letI : Aux := ⟨files⟩; let c := realizedSlots.closed n
    ∃ few : i < c.V.last + 1, Holds c.V ⟨i, few⟩ first ∧ KL.Entry.checked (noteOf first) = label (c.statement ⟨i, few⟩) := by
  unfold firstFile at m; rw [n.rooms_eq] at m
  obtain ⟨_, u, m⟩ := Option.bind_eq_some_iff.1 m; obtain ⟨⟨_, _⟩, z, rfl⟩ := Option.map_eq_some_iff.1 m
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 u; rw [List.getElem_ofFn] at z
  first | exact ⟨_, ((n.built files).holds _).filed (KL.Dsl.ok_of z)⟩ | exact ⟨_, ((n.built files).holds _).filed (Room.written_ok (n.among _) (KL.Dsl.ok_of z))⟩
/-- On the earlier record of proof strings. -/
def ReadsKeys (V : SlotVerifier) (variant : ℕ) (read : Bytes → IndexKey × IndexKey × IndexKey) : Prop := ∀ layout key C (π : ProofStrings) requests bySlot,
  true ∈ (V false variant layout key C π requests bySlot).1 ++ (V false variant layout key C π requests bySlot).2 → read (Surface.keyString key π.weights.key π.safeguard.key) = (key, π.weights.key, π.safeguard.key)
omit files in
theorem ReadsKeys.new {files n i read} (k : ReadsKeys (explicitSlotVerifier files (Surface.ProtocolName.old n)) i read) : Surface.ReadsKeyStrings (Surface.explicitVerifier files n) i read :=
  fun layout key C C' π requests bySlot => k layout key C ⟨π.weights, π.safeguard, C', π.batch, []⟩ requests bySlot
theorem readsBack (n : Published) (i) {K : ℕ → KL.Klv.Kept} {last} (e : ∀ log i bytes key C strings requests bySlot, explicitSlotVerifier files n log i bytes key C strings requests bySlot =
      if i ≤ last then Closed.runKeyed (K i) log bytes key C strings requests bySlot else (requests.map fun _ => false, bySlot.map fun _ => false)) :
    ReadsKeys (explicitSlotVerifier files n) i (Closed.keysIn (K i)) := fun layout key C π requests bySlot m => by
  replace m : let V := explicitSlotVerifier files n false i layout key C π requests bySlot; true ∈ V.1 ++ V.2 := m
  rw [e] at m; unfold Closed.runKeyed at m; dsimp only at m
  split_ifs at m with a b; · obtain ⟨u, v, w⟩ := Closed.parts_inj b; exact Prod.ext u (Prod.ext v w)
  all_goals simp at m
abbrev lineFor (x : ProofRequest × Bytes × Bytes) : Asked := ⟨(x.1.score :: x.1.prompt, x.1.output, x.2.1.toByteArray), x.1.bits, x.2.2.toByteArray⟩
def requestIn (a : Asked) : Option (ProofRequest × Bytes × Bytes) := match a.client.1 with
  | [] => none
  | score :: prompt => some (⟨prompt, a.client.2.1, score, a.bits⟩, a.client.2.2.toList, a.opening.toList)
theorem in_line (x) : requestIn (lineFor x) = some x := by simp only [requestIn, back]
theorem line_in {a x} (m : requestIn a = some x) : lineFor x = a := by
  obtain ⟨⟨_ | _, _, _⟩, _, _⟩ := a <;> cases m; simp only [lineFor, forth]

attribute [local irreducible] noteOf blake readKept fits KL.Entry.checked label sealingAll verifyKept verifyHeld opening held holding KL.Entry.join KL.Entry.split holdSide leanVerifier committingBase Kept.commit Closed.run KL.Dsl.Spec.text in
theorem programCalls (n : Published) (i) : ∃ read, ReadsKeys (explicitSlotVerifier files n) i read ∧
    ∀ first ∈ firstFile files n i, ∀ (build : ℕ) (keys : Bytes), ∀ sealed ∈ (sealingAll (toString build) (blake false first) first keys.toByteArray).map (·.toList),
      ∀ (o : CallOptions), let S := flashProveCachingVerifier build; let x := read keys; let Apart (a b : Bytes) := Set.InjOn concreteHash {a, b}
      let Fit := ∀ t ∈ o.printedSpec, fileDigest t = fileDigest ((List.ofFn n.rooms.2)[i]?.elim "" (·.text))
      (∀ layout C (π : ProofStrings) (lines : List Asked) (bySlot : List SlotRequest), let V := explicitSlotVerifier files n false i layout x.1 C { π with weights.key := x.2.1, safeguard.key := x.2.2 }
        let Back (call : _ → _ → _ → _ → Verdicts) written (Own : Prop) := ∀ file, Apart file written → call (concreteHash written) file lines (bySlot.map fun x => ⟨x.slot, x.bits, x.opening.toByteArray⟩) =
          if file = written ∧ Fit ∧ Own then (lines.map fun a => decide (∃ y ∈ requestIn a, V [y] [] = ([true], [])), (V [] bySlot).2) else (.replicate lines.length false, .replicate bySlot.length false)
        Back (onKept build o layout C π) sealed True ∧ ∀ D D' batch slotString second, let π' := { π with safeguardCommitment := D', batch, slotString }
          (S.IsCommitmentCache sealed D π' second ∨ ∃ o' own common held, S.Parts sealed own common ∧ S.IsCommitmentCache common D π' held ∧ second ∈ S.joinParts o' own held D D') → Back (onHeld build o layout C π) second ((D, D') = (C, π.safeguardCommitment))) ∧
      ∀ g C string file file', (Apart file sealed ∧ S.commitOnKeyCache o (concreteHash sealed) file g C string ∨ ∃ own common, S.Parts sealed own common ∧ Apart file own ∧ Apart file' common ∧
          S.commitOnParts o (concreteHash own) file (concreteHash common) file' g C string) → let P := ((publishedProtocols files).protocol n).iop
        let passes {Secret} (E : Encoding Secret) key := (E.passes g P.drawString C (key, string)).evaluate blake2bHash
        Fit ∧ bif g then passes P.safeguard x.2.2 else passes P.weights x.2.1 := by
  letI : Aux := ⟨files⟩
  let r := realizedSlots; let c := r.closed n
  obtain ⟨K, kept, e⟩ := r.slotVerifier n
  refine ⟨Closed.keysIn (K i), readsBack files n i e, ?_⟩
  intro first got
  obtain ⟨few, holds, told⟩ := filed files n got
  let j : Fin (c.V.last + 1) := ⟨i, few⟩
  have text : c.statement j = (List.ofFn n.rooms.2)[i]?.elim "" (·.text) := by
    rw [n.rooms_eq]; exact ((n.built files).holds j).1.trans (congrArg (fun x : Option Room => x.elim "" (·.text)) (List.getElem?_ofFn.trans (dif_pos few))).symm
  intro build keys _ s o
  obtain ⟨sealed, seals, rfl⟩ := Option.map_eq_some_iff.1 s
  intro S x Apart Fit
  let c' : Closed := { c with indexCommitments _ := keys.toByteArray }; let raw := c'.files.raw j
  obtain ⟨-, K', r', _, u, -, -, note, -, here⟩ := sealingAll_some seals
  obtain ⟨⟨R, ready, eK⟩, -⟩ := kept j
  have z : readKept first = some (keptOf (c.V.contents j).schedules R) := by
    obtain ⟨R', ready', z⟩ := holds; cases Option.some.inj (ready.symm.trans ready'); exact z
  cases r'.symm.trans z
  rw [Quick.Run.L_toByteArray] at u
  have fit : fits o.printedSpec (toString build) (noteOf sealed.toList.toByteArray) ↔ Fit := by
    unfold fits at here ⊢; unfold Fit; simp only [digest_iff]
    rw [forth, note, told, decide_eq_true_iff, and_iff_right (of_decide_eq_true here).1, ← text]
    cases o.printedSpec; · simp
    simp only [Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, or_false, Proofs.Surface.label_iff]; exact eq_comm
  have k layout C π := calls (build := build) (slots := []) (o := o) (layout := layout) (C := C) (π := π) c.V j (raw := raw) (c.kind j) (first := first.toList) (stored := sealed.toList)
    (by rw [forth]; exact holds) (by rw [forth, forth]; exact seals) (by rw [forth]; exact here)
  refine ⟨fun layout C π a bySlot => ?_, fun g D string file file' yes => ?_⟩; swap
  · obtain ⟨_, yes⟩ := commit_back (build := build) (slots := []) yes
    obtain ⟨w, y⟩ := (k none D .empty).2.2.2 g D string _ yes
    rw [forth] at y; erw [r.protocol]
    obtain ⟨q⟩ := (KL.Final.Proof.facts (c.V.rooms.setup j)).2.1; let p : c.V.iop.BatchLayout := ⟨j, (c.V.placeEquiv j).symm q⟩
    have back : Quick.Run.L raw.indexCommitments = keys := Quick.Run.L_toByteArray _
    have e := Closed.cut_eq (raw := raw) p ready (back.symm ▸ u); rw [back, ← eK] at e
    obtain ⟨-, a, b⟩ := Closed.parts_inj (k := x.1) (a := x.2.1) (b := x.2.2) e
    have := commit_passes c.V p (raw := raw) holds seals y
    refine ⟨fit.1 w, ?_⟩
    rw [show ((r.closed n).explicit _ _).iop = c.V.iop from (congrArg (·.iop) c.separated_eq).trans (Honest.own_iop c.V), a, b]
    cases g <;> simpa only [if_true, if_false, Bool.false_eq_true, cond] using this
  intro V Back
  obtain ⟨f, none', f', each⟩ := lean_each (C := C) (layout := layout) (π := π) c.V j raw
  have at' a b := (lean_eq (version := "") (raw := c'.files.raw) (data := []) "" j layout C π a b).symm.trans (each ..)
  erw [← c'.separated_eq] at at'
  replace at' a b := Eq.trans (a := V a b) (h₂ := at' a b) <| (c.checksAll kept e ..).trans <| by
    have := c.answers_in j ready keys u layout C π a b
    rw [← eK] at this
    exact this.symm
  let b : List KL.Klv.Veiled := bySlot.map fun x => ⟨x.slot, x.bits, x.opening.toByteArray⟩
  have one : (a.map fun a => decide (∃ y ∈ requestIn a, V [y] [] = ([true], []))) = a.map f := by
    refine List.map_congr_left fun l _ => ?_
    rcases e : requestIn l with _ | y
    · refine .trans (by simp) (none' l ?_).symm
      obtain ⟨⟨_ | _, _, _⟩, _, _⟩ := l; exacts [rfl, nomatch e]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← line_in e]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', at']
    exact ⟨fun k => List.singleton_inj.1 (congrArg Prod.fst k), fun k => Prod.ext (congrArg (fun z => [z]) k) rfl⟩
  have right {y y' : Prop} {_ : Decidable y} {_ : Decidable y'} (e : y ↔ y') {g : List Asked → List KL.Klv.Veiled → Verdicts}
      (k : g = if y then fun a b => leanVerifier c.V j raw ⟨"", C, layout, π, a, b⟩ else noToAll) :
      g a b = if y' then (a.map f, (V [] bySlot).2) else (.replicate a.length false, .replicate bySlot.length false) := by
    rw [at']
    subst k; split <;> rename_i y <;> rw [e] at y
    · rw [if_pos y]; exact each ..
    · rw [if_neg y]; simp only [noToAll, b, List.map_const', List.length_map]
  obtain ⟨k₁, k₂, -⟩ := k layout C π
  unfold Back; rw [one]
  exact ⟨fun file apart => right (by rw [fit, and_true]) (k₁ file apart), fun D D' batch slotString second m file apart => right (by rw [fit]) (k₂ D D' batch slotString second m file apart)⟩
end Statements.Bridge
