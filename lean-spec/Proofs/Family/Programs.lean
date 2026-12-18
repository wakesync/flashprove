-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.Expand
import Proofs.Family.PublishedCached
import Proofs.Family.PublishedRust

/-! klv and klo on the files of emit decide as the published verifiers. For exit codes: Proved.exitCodeTellsPass. -/

noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Statements
open Readable Proofs Proofs.Front Proofs.Core Proofs.Calls KL.Entry
open KL.Klv hiding fits checked
open KL.Hash (blake)
variable (files : AuxiliaryFiles)
theorem Published.definition_eq (n : Published) : n.claim.definition = n.family.spec.toSpec := by cases n <;> rfl

attribute [local irreducible] noteOf blake readKept fits KL.Entry.checked label sealingAll verifyKept verifyHeld opening held holding KL.Entry.join KL.Entry.split holdSide leanVerifier committingBase Kept.commit Closed.run KL.Dsl.Spec.text in
/-- **klv.** Three keys are read off the string of seals; keys under which the verifier says a yes are read back off their string. Behind the seal of emit's file, on it and on all caches of both commitments,
short of a collision, pair decides as the verifier under these keys if it reads the file that was written and the spec given is the class's at some parameters, and else says no. A yes of commit is the commit verifier's. -/
theorem leanProgramDecidesAlike (n : Published) (i) : ∃ read : Bytes → IndexKey × IndexKey × IndexKey,
    (∀ log layout key C π requests, true ∈ explicitVerifier files n log i layout key C π requests → read (Closed.pack key π.weights.key π.safeguard.key) = (key, π.weights.key, π.safeguard.key)) ∧
    ∀ first ∈ firstFile files n i, ∃ code ∈ classPrinter n.claim.definition, ∃ rest, ∀ (build : ℕ) (keys : Bytes), ∀ sealed ∈ (sealingAll (toString build) (blake false first) first keys.toByteArray).map (·.toList),
      ∀ (o : CallOptions) bySlot, let S := cachingVerifierWithSlots build bySlot; let x := read keys; let Apart (a b : Bytes) := Set.InjOn concreteHash {a, b}
      let Fit := ∀ t ∈ o.printedSpec, fingerprint t.toUTF8.toList = fingerprint ("spec 3\n" ++ code ++ rest).toUTF8.toList
      (∀ B : ClientBatch, let V := explicitSlotVerifier files n false i B.batchLayout x.1 B.commitment { B.proof with weights.key := x.2.1, safeguard.key := x.2.2 }
        let Back (call : _ → _ → _ → _ → List Bool) written := ∀ file, Apart file written → call o (concreteHash written) file B =
          ((B.records.map fun r => (B.request r).any fun y => (V [y] []).1 = [true]) ++ (V [] bySlot).2).map fun yes : Bool => decide ((file = written ∧ Fit) ∧ yes)
        Back S.onKeyCache sealed ∧ ∀ batch client second, let (C, C', π) := (B.commitment, B.proof.safeguardCommitment, { B.proof with batch, slotString := client })
          (S.IsCommitmentCache sealed C π second ∨ ∃ o' own common held, S.Parts sealed own common ∧ S.IsCommitmentCache common C π held ∧ second ∈ S.joinParts o' own held C C') → Back S.onCommitmentCache second) ∧
      ∀ g C string file file', (Apart file sealed ∧ S.commitOnKeyCache o (concreteHash sealed) file g C string ∨ ∃ own common, S.Parts sealed own common ∧ Apart file own ∧ Apart file' common ∧
          S.commitOnParts o (concreteHash own) file (concreteHash common) file' g C string) → let P := ((publishedProtocols files).protocol n).iop
        let passes {Secret} (E : Encoding Secret) key := (E.passes g P.drawString C (key, string)).evaluate blake2bHash
        Fit ∧ bif g then passes P.safeguard x.2.2 else passes P.weights x.2.1 := by
  letI : Aux := ⟨files⟩
  let r := realizedSlots; let c := r.closed n
  obtain ⟨K, kept, e⟩ := r.slotVerifier n
  refine ⟨Closed.keysIn (K i), fun log layout key C π requests m => ?_, fun first m => ?_⟩
  · replace m : true ∈ (explicitSlotVerifier files n log i layout key C π requests []).1 := m
    erw [e] at m; unfold Closed.runKeyed at m; dsimp only at m
    split_ifs at m with a b; · obtain ⟨u, v, w⟩ := Closed.parts_inj b; exact Prod.ext u (Prod.ext v w)
    all_goals simp at m
  obtain ⟨few, holds, told⟩ : ∃ few : i < c.V.last + 1, Holds c.V ⟨i, few⟩ first ∧ KL.Entry.checked (noteOf first) = label (c.statement ⟨i, few⟩) := by
    unfold firstFile at m; rw [n.rooms_eq] at m
    obtain ⟨_, u, m⟩ := Option.bind_eq_some_iff.1 m; obtain ⟨⟨_, _⟩, z, rfl⟩ := Option.map_eq_some_iff.1 m
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 u; rw [List.getElem_ofFn] at z
    exact ⟨_, ((n.built files).holds _).filed (KL.Dsl.ok_of z)⟩
  let j : Fin (c.V.last + 1) := ⟨i, few⟩
  obtain ⟨code, rest, a, -, text⟩ := Extra.SpecDigest.parts (KL.Dsl.ok_of (c.ties j).whole.1)
  refine ⟨code, (congrArg printText n.definition_eq).trans (congrArg Except.toOption a), rest, fun build keys _ s o bySlot => ?_⟩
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
    unfold fits at here ⊢; unfold Fit
    rw [forth, note, told, decide_eq_true_iff, and_iff_right (of_decide_eq_true here).1, ← text]
    cases o.printedSpec; · simp
    simp only [Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, or_false, Surface.label_iff]; exact eq_comm
  have k layout C π := calls (build := build) (slots := bySlot) (o := o) (layout := layout) (C := C) (π := π) c.V j (raw := raw) (c.kind j) (first := first.toList) (stored := sealed.toList)
    (by rw [forth]; exact holds) (by rw [forth, forth]; exact seals) (by rw [forth]; exact here)
  refine ⟨fun B => ?_, fun g D string file file' yes => ?_⟩; swap
  · obtain ⟨_, yes⟩ := commit_back (build := build) (slots := bySlot) yes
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
  obtain ⟨f, none', f', each⟩ := lean_each (C := B.commitment) (layout := B.batchLayout) (π := B.proof) c.V j raw
  have at' a b := (lean_eq (version := "") (raw := c'.files.raw) (data := []) "" j B.batchLayout B.commitment B.proof a b).symm.trans (each ..)
  erw [← c'.separated_eq] at at'
  replace at' a b := Eq.trans (a := V a b) (h₂ := at' a b) <| (c.checksAll kept e ..).trans <| by
    have := c.answers_in j ready keys u B.batchLayout B.commitment B.proof a b
    rw [← eK] at this
    exact this.symm
  let a := B.records.map (asked B.sent); let b : List KL.Klv.Veiled := bySlot.map fun x => ⟨x.slot, x.bits, x.opening.toByteArray⟩
  have one : (B.records.map fun r => (B.request r).any fun y => (V [y] []).1 = [true]) = a.map f := by
    refine .trans (List.map_congr_left fun r _ => ?_) List.map_map.symm
    have k := asked_eq B r
    rcases e : B.request r with _ | ⟨x, client, opening⟩ <;> rw [e] at k
    · exact (none' _ k).symm
    rw [Option.any_some, Function.comp, k.2, Bool.eq_iff_iff, decide_eq_true_iff, at']
    exact List.singleton_inj
  have right {y y' : Prop} {_ : Decidable y} {_ : Decidable y'} (e : y ↔ y') {g : List Asked → List KL.Klv.Veiled → Verdicts}
      (k : g = if y then fun a b => leanVerifier c.V j raw ⟨"", B.commitment, B.batchLayout, B.proof, a, b⟩ else noToAll) :
      (g a b).1 ++ (g a b).2 = (a.map f ++ (V [] bySlot).2).map fun yes : Bool => decide (y' ∧ yes) := by
    rw [at']
    subst k; split <;> rename_i y <;> rw [e] at y
    · simp only [each, y, true_and, Bool.decide_eq_true, List.map_id']; rfl
    · simp only [noToAll, y, false_and, decide_false, List.map_append, List.map_map, b]; rfl
  obtain ⟨k₁, k₂, -⟩ := k B.batchLayout B.commitment B.proof
  unfold Back; rw [one]
  exact ⟨fun file apart => right (by rw [fit]) (k₁ file apart), fun batch client second m file apart => right (by rw [fit]; simp) (k₂ _ _ batch client second m file apart)⟩

open Proofs.ClosedTwin Proofs.Extra.EqualStamps in
attribute [local irreducible] decides KL.Bond.sealing Room.written blake readKept KL.Bond.verifyClosed in
/-- **klo.** The same for the twin's file, its seal and one key. -/
theorem leanProgramComparesAlike (n : PublishedSameWeights) : ∃ read : Bytes → IndexKey,
    (∀ log C M r π opening, sameWeightsVerifier files n log C M r π opening → read (Closed.pack {} π.weights.key {}) = π.weights.key) ∧
    ∀ x ∈ ((n.claim.served.rooms.2 0).written files FV.Note.mark FV.Note.twinMark).toOption, ∀ first ∈ x.2, ∀ keys : Bytes, ∀ sealed ∈ KL.Bond.sealing (blake false first) first keys.toByteArray,
      ∀ log C (π : ProofStrings) (r : ProofRequest) (opening : Bytes), let M := π.safeguardCommitment
      KL.Bond.onKept false log M C ⟨π.shared, π.links, (r.score :: r.prompt, r.output, π.slotString.toByteArray), [opening.toByteArray]⟩ (blake false sealed) sealed =
        sameWeightsVerifier files n log C M { r with bits := 0 } { π with weights.key := read keys, safeguard.key := {} } opening := by
  letI : Aux := ⟨files⟩
  obtain ⟨K, kept, form, v⟩ := realizedTwins.verifier n
  erw [v]
  refine ⟨fun s => keyIn s.toByteArray, fun log C M r π opening yes => ?_, fun ⟨_, _⟩ emits first m keys sealed takes log C π r opening => ?_⟩
  · have key := (of_decide_eq_true (Bool.and_eq_true_iff.1 yes).1).2.2
    generalize π.weights.key = a at key ⊢; obtain ⟨id, c⟩ := a
    dsimp only; rw [keyIn, KL.Bridge.Tie.toList_eq, Quick.Run.L_toByteArray]
    split at key; swap; · cases blank_iff.1 key; rfl
    have long : (id ++ (c.drop 32).take 32).length = 64 := by dsimp only at key; rw [List.length_append, List.length_take, List.length_drop]; omega
    rw [show Closed.pack {} ⟨id, c⟩ {} = id ++ (c.drop 32).take 32 ++ c from List.append_nil _]
    exact congrArg₂ _ (by rw [List.append_assoc]; exact List.take_left' key.1) (List.drop_left' long)
  rw [Published.first_eq] at emits; unfold Room.written at emits
  obtain ⟨_, k, -, y⟩ := Room.emitted_ok (ok_of emits); obtain ⟨_, u, _, w, y⟩ := y _ m
  obtain ⟨A, ahead, e⟩ := (Published.built files n).twins (Published.hasRoot n) rfl _ _ _ u k w; obtain ⟨_, ahead', rfl⟩ := id kept; cases ahead.symm.trans ahead'
  have read := e ▸ (Emit.twinFile_some y).1
  let t := realizedTwins.twin n; let V := (realized.closed n.claim.served).V; let d := (realized.closed n.claim.served).files
  have runs : Runs { t with indexCommitment := keys.toByteArray } _ := ⟨kept, form, by
    obtain ⟨_, r, size, _, s, -⟩ := KL.Bond.sealing_some takes; cases read.symm.trans r
    simp only [Kept.sealedOnce, Option.mem_def, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at s
    obtain ⟨-, ⟨_, _⟩, s, -⟩ := s
    have long : (Quick.Run.L keys.toByteArray).length = _ := .trans (by simp [Quick.Run.L]) size
    dsimp only; rw [(keyIn_src size s).1]; unfold Half.stampLength at long
    change _ = Option.elim (V.contents 0).schedules.model.part.near _ _ at long
    cases q : (V.contents 0).schedules.model.part.near <;> rw [q] at long
    exacts [List.length_eq_zero_iff.1 long, ((congrArg (· ++ _) (List.takeD_eq_take _ (by rw [long, Option.elim_some]; omega))).trans (List.take_append_drop ..)).symm]⟩
  exact (KL.Bond.onKept_closed read takes ..).trans ((runs.executable d log _ C π r opening rfl).trans (anyKeys kept form d _ _ _ _ _ _ ()).symm)

attribute [local irreducible] explicitVerifier publishedProtocols in
/-- **Honest proofs** get yeses of the verifier under the indexer's keys, and so of klv behind the seal of their string. -/
theorem publishedVerifiersAcceptHonestProofs (n : Published) : let P := (publishedProtocols files).protocol n
    ∀ chosen, n.claim.bound.Covers chosen → ∀ x ∈ P.provers, ∀ keys ∈ P.iop.generateKeys.evaluate blake2bHash,
    ∀ a b (session : (P.iop.batchProver P.IsValid x.provers chosen .univ).Session a b), ∀ view ∈ ((session.real keys).run blake2bHash).support,
    ∀ p shown π own, (some (p, shown), π, own) ∈ view.proofs → (π.weights.key, π.safeguard.key) = keys.commitKeys ∧ ∃ bytes, ∀ log,
      explicitVerifier files n log (P.iop.indexOf p) bytes (keys.indexKey p) view.key.commitment π (shown.zipWith (fun (_, r) pair => (r, pair)) own) = shown.map fun _ => true := by
  intro P chosen covered x u keys made a b session view v p shown π own m
  obtain ⟨held, named, each⟩ := ((Bridged.publishedBatchProversAreComplete files n).2 chosen covered x u _ keys made a b session view v).2 _ _ _ m
  obtain ⟨read, ⟨onto, own'⟩, e⟩ := Bridged.publishedVerifiersAreTheVerifiers files n
  obtain ⟨i, bytes, r⟩ := onto p; obtain rfl := (own' i bytes p r).1
  have all {α β γ} {R : α → β → Prop} {l l'} (k : List.Forall₂ R l l') {f : α → β → γ} {t : γ → Bool} (yes : ∀ x y, R x y → t (f x y) = true) : (l.zipWith f l').map t = l.map fun _ => true := by
    induction k <;> simp_all
  refine ⟨held, bytes, fun log => (e ..).trans ?_⟩
  rw [r]; exact all each fun ⟨_, _⟩ ⟨_, _⟩ ok => by have := ok.2; rwa [← named] at this
end Statements
