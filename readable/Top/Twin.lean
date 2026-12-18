-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The same-weights protocol of a description and that of the text, and the games on both. -/
import Top.Whole
import Top.Keyed
import Top.TwinKeys
noncomputable section
open scoped Classical Proofs Proofs.Conditions
set_option backward.isDefEq.respectTransparency.types false
namespace Readable.Top
open Statements _root_.Check
open KL.Klv hiding once
open Conform hiding Held

variable {V : ParsedVerifierDescription} (E : SameWeightsVerifierDescription V) {K : Key} {done : Job → Bool}
theorem twin_like (sound : ∀ J, done J → J.Done) {files c} (ok : twinned done files E.joint.schedules K) (d e) :
    let X := freeOf E.joint.schedules files c
    Like (Proofs.Extra.Equal.interp d e V E) (twinOf (K.twinParameters X) () e.raw.indexCommitments.toList
      ((V.contents 0).layout.laid.headD []) E.reference.layout) ∧ K.CommitComputes X K.weights X.weights := by
  intro X
  let T := E.joint.schedules; let Φ := E.parameters; let Ψ := K.twinParameters X
  obtain ⟨h, once, same⟩ := twin_parts E sound c ok
  refine ⟨?_, (once false).2 rfl fun s => ⟨_, (((Proofs.MasterSound.vouched E).settled s).1.1 _ fun j m => ?_).2⟩⟩; swap
  · exact (congrFun₂ (ReadingEq.public_eq T (Proofs.MasterSound.meaning E) false T.model.part _) s j).trans (if_pos m)
  obtain ⟨w, hw⟩ := (once false).1; obtain ⟨g, hg⟩ := (once true).1
  have fw := format_eq (X := X) h false fun _ => True; have fg := format_eq (X := X) h true fun _ => True
  obtain ⟨-, ⟨a, -⟩, -, ⟨labels, -⟩, -, mask, -⟩ := of_decide_eq_true h
  simp only [List.cons.injEq, and_true] at a
  let I := Proofs.Extra.Equal.interp d e V E
  let J := twinOf Ψ () e.raw.indexCommitments.toList ((V.contents 0).layout.laid.headD []) E.reference.layout
  let x : Twin I.iop := ⟨w, g, Statements.Held, J.iop.onlineBatch, J.iop.acceptsSlot, J.iop.readBits, fun _ => same⟩
  let f (S S' : CommitmentFormat) (r : List (Bytes × ℕ)) (n : ℕ) (m : List ℕ) : KeyedIOP (ProverDescription × Scrolls) :=
    { iop := { x.put with
        Weights := S.Secret, weights := S.encoding, Safeguard := S'.Secret, safeguard := S'.encoding, maxBatchSize _ := n
        randomString := r.flatMap fun (name, length) => (List.range length).map (name ++ littleEndian 8 ·)
        maskLength _ := 16 * (m.map (· + 1)).prod
        nextToken _ _ := none, ValidOutput _ _ _ := False, bits _ _ _ _ _ := 0, bitsAt _ _ _ _ _ := 0 }
      batchLayout := I.batchLayout, key := I.key, commitKey := I.commitKey, provers _ _ := ∅
      weights w := tensorsOf ((V.contents 0).layout.laid.headD []) (arrayOf w.1), safeguard m := tensorsOf E.reference.layout (arrayOf m.1) }
  let f' (a : Encoding I.iop.Weights) (b : Encoding I.iop.Safeguard) : KeyedIOP (ProverDescription × Scrolls) :=
    { I with iop := { x.put with weights := a, safeguard := b }, provers _ _ := ∅ }
  have first : f Ψ.weights Ψ.safeguard K.strings K.slots (tops K.batch.mask) =
      f (reformat Φ.weights Ψ.weights) (reformat Φ.safeguard Ψ.safeguard) T.index.labels T.slots T.maskShape :=
    congr (congr (congr (congr (congrArg f fw) fg) labels.symm) a.1.symm) mask.symm
  have last : f' (reformat Φ.weights Ψ.weights).encoding (reformat Φ.safeguard Ψ.safeguard).encoding = f' w.put g.put := congr (congrArg f' hw) hg
  exact (congrArg (Like I) (first.trans last)).mpr (.mk x _)
omit E in
theorem conformTwin_ok {d : VerifierDescription} {e : SameWeightsDescription} {F} (parsed : d.parsed = some F) {a}
    (yes : conformTwin (d.raw 0).texts e.raw.texts a) : let x := inputsOf (F 0).schedules (F 0).layout.lineup a
    ∃ R K J, e.parsed = some R ∧ key x = .ok K ∧ twinKey x K.weights R.papers.guard.code.n a.choices = .ok J ∧
      twinned (Conform.prove ·) (filesIn (d.raw 0).texts) (Conform.joined (F 0).schedules R.papers) J := by
  have one : (d.raw 0).parsed = some (F 0) := by
    unfold VerifierDescription.parsed at parsed; dsimp only at parsed; split at parsed <;> cases parsed
    exact (Vector.getElem_ofFn (f := fun i => (d.raw i).parsed) (0 : Fin (d.last + 1)).2).symm.trans (Option.some_get _).symm
  unfold conformTwin at yes; split at yes; swap; · cases yes
  rename_i T B read read'
  simp only [RawVerifierDescription.parsed, KL.Final.parse_iff.2 ⟨read, rfl⟩, Option.bind_some] at one
  obtain ⟨_, -, k⟩ := Option.map_eq_some_iff.1 one
  simp only [Option.any_eq_true] at yes
  obtain ⟨K, a, J, b, c⟩ := yes
  rw [← k]; exact ⟨KL.Bond.rootOf B (KL.Main.laidOf e.raw.texts).1 e.raw.certificates, K, J, by simp only [SameWeightsDescription.parsed, read'], ok_of a, ok_of b, c⟩

section
variable {D D' : Type} {I : KeyedIOP D} {J : KeyedIOP D'} (h : Like I J)
include h
theorem Like.passesAll (i b π C M r o) : J.passes i b π (J.iop.checkAll C M r · o) = I.passes i b π (I.iop.checkAll C M r · o) := by
  cases h with | mk x => simp only [x.all]; rfl
theorem Like.bare (p) : ∃ q, ∀ C M r π, J.iop.checkAll C M r (p, {}, π) = I.iop.checkAll C M r (q, {}, π) := by
  cases h with | mk x => exact ⟨p, fun C M r π => congrArg (· C M r (p, {}, π)) x.all⟩
theorem Like.scheme (o) : ∃ o', ∀ k C W, ((J.iop.safeguard.scheme true J.iop.drawString).onTensors J.safeguard).opens k C W o =
    ((I.iop.safeguard.scheme true I.iop.drawString).onTensors I.safeguard).opens k C W o' := by
  have e : (J.iop.safeguard.scheme true J.iop.drawString).onTensors J.safeguard =
      (I.iop.safeguard.scheme true I.iop.drawString).onTensors I.safeguard := by
    clear o; cases h with | mk x => simp only [Encoding.scheme, Proofs.verify]; rfl
  revert o; rw [e]; exact fun o => ⟨o, fun _ _ _ => rfl⟩
end

theorem sending_bound {M M' R : Type} (f : M' → M) (a : AdaptiveAdversary M' R) : ∀ n k, a.Bound n k → (sending f a).Bound n k := by
  induction a with
  | stop => exact fun _ _ => id
  | sample _ _ ih => exact fun _ _ h x => ih x _ _ (h x)
  | query _ _ ih | send _ _ ih => exact fun _ _ h => ⟨h.1, fun x => ih x _ _ (h.2 x)⟩
theorem sending_run {M M' R : Type} (f : M' → M) (check) (a : AdaptiveAdversary M' R) :
    (sending f a).run check = List.map (Prod.map f id) <$> a.run (check <| f ·) := by
  induction a with
  | stop => rfl
  | query i _ ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
  | sample i _ ih => exact congrArg (RandomizedAlgorithm.sample i) (funext ih)
  | send m _ ih => simp [sending, AdaptiveAdversary.run, ih]
variable {K K' : ValidityChecker} {T : Translator K} {T' : Translator K'} {L L'} {U : SameWeightsTranslator (K := K) L}
  {U' : SameWeightsTranslator (K := K') L'} {f : AnyProof T' → AnyProof T} {g : AnySameWeightsProof T' U' → AnySameWeightsProof T U}
  (hf : ∀ π, (∀ C, (f π).accepted C = π.accepted C) ∧ ∀ H E E' C s Q, (f π).RequestHolds H E E' C s Q = π.RequestHolds H E E' C s Q)
  (hg : ∀ π, (∀ C M, (g π).accepted C M = π.accepted C M) ∧ (g π).compared = π.compared)
omit E in
theorem proofs_map (π : SeparatedParameters K' T' → SeparatedParameters K T)
    (like : ∀ x, Like (π x).translated x.translated ∧ x.onTensors = (π x).onTensors ∧ x.shapes = (π x).shapes ∧
      T'.checkSeparators x.description x.separators = T.checkSeparators (π x).description (π x).separators) (a : AnyProof T') :
    ∃ b : AnyProof T, ((∀ C, b.accepted C = a.accepted C) ∧ ∀ H E E' C s Q, b.RequestHolds H E E' C s Q = a.RequestHolds H E E' C s Q) ∧
      ∀ E C Q, b.MeetsScore E C Q = a.MeetsScore E C Q := by
  obtain ⟨x, r, y, o⟩ := a
  obtain ⟨z, i, s, all, some⟩ := (like x).1.proof y
  refine ⟨⟨π x, r, z, o⟩, ⟨fun C => ?_, fun H E E' C _ Q => ?_⟩, fun E C Q => ?_⟩
  · simp only [AnyProof.accepted, (like x).2.2.2, i, s, all]
  · simp only [AnyProof.RequestHolds, (like x).2, i, s, some fun W G => W ∈ E C Q ∧ G ∈ E' z.strings.safeguardCommitment Q ∧ H (π x).onTensors W G r]
  · simp only [AnyProof.MeetsScore, (like x).2, i, ((like x).1.passes.2 fun W => W ∈ E C Q ∧ (π x).onTensors.MeetsScore W r).1]
omit E in
theorem rootOpens {P P' : Type} (π : P' → P) {S : P → CommitmentScheme Tensors IndexKey (Commitment × Bytes) Bytes} 
    {S' : P' → CommitmentScheme Tensors IndexKey (Commitment × Bytes) Bytes}
    (same : ∀ x o, ∃ o', ∀ k C W, (S' x).opens k C W o = (S (π x)).opens k C W o') {pass : P → DeterministicAlgorithm Bool}
    {X : P → Commitment → Trace → Option Tensors} {n n'} (a : Statements.Bounded n (Commitment × Statements.Bounded n' (Σ x, (IndexKey × Tensors) × (S' x).Opening))) :
    let game {P : Type} (S : P → CommitmentScheme Tensors IndexKey (Commitment × Bytes) Bytes) (pass : P → DeterministicAlgorithm Bool)
        (X : P → Commitment → Trace → Option Tensors) (a : Statements.Bounded n (Commitment × Statements.Bounded n' (Σ x, (IndexKey × Tensors) × (S x).Opening))) :=
      a.1.withTrace >>= fun z => z.1.2.1 >>= fun u => (pass u.1).toRandomized >>= fun s =>
        ((S u.1).opens u.2.1.1 (z.1.1, []) u.2.1.2 u.2.2).toRandomized >>= fun o => pure (s = true ∧ o = true ∧ X u.1 z.1.1 z.2 ≠ some u.2.1.2)
    ∃ b, game S' (pass <| π ·) (X <| π ·) a = game S pass X b := by
  choose o ho using same
  refine ⟨mapped (fun z => (z.1, mapped (fun u => ⟨π u.1, u.2.1, o u.1 u.2.2⟩) z.2)) a, ?_⟩
  simp only [mapped, log_map, bind_map_left, Prod.map, id, ho]
include hf hg
omit E in
theorem reference {E E' X ε} (h : SoundForReference T U E E' X ε) : SoundForReference T' U' E E' X ε := fun n n' k l j a => by
  refine (congrArg (Prob · _) ?_).trans_le
    (h n n' k l j (mapped (fun z => (z.1, (g <| z.2.1 ·), ⟨sending (Prod.map id f) z.2.2.1, sending_bound _ _ _ _ z.2.2.2⟩)) a))
  simp only [mapped, log_map, bind_map_left]
  refine bind_congr fun z => ?_
  simp only [Prod.map, sending_run, bind_map_left, id, hf, hg]
  refine bind_congr fun _ => bind_congr fun run => congrArg pure (propext ?_)
  refine exists_congr fun Q => and_congr_right' (and_congr_right' (exists_congr fun i => and_congr_right' ⟨?_, ?_⟩))
  · exact fun ⟨π, m, no⟩ => ⟨f π, List.mem_map.2 ⟨_, m, rfl⟩, (hf π).2 .. ▸ no⟩
  · rintro ⟨_, m, no⟩; obtain ⟨⟨⟨_, π⟩, _⟩, m, ⟨⟩⟩ := List.mem_map.1 m; exact ⟨π, m, (hf π).2 .. ▸ no⟩
omit E in
theorem anyTime {X E' ε} (h : SoundForCommitmentsAtAnyTime T U X E' ε) : SoundForCommitmentsAtAnyTime T' U' X E' ε := fun n n' k l a => by
  refine (congrArg (Prob · _) ?_).trans_le
    (h n n' k l (mapped (fun z => (z.1, ⟨sending (Prod.map id (Sum.map f g)) z.2.1, sending_bound _ _ _ _ z.2.2⟩)) a))
  simp only [mapped, log_map, bind_map_left]
  refine bind_congr fun z => ?_
  simp only [Prod.map, sending_run, bind_map_left, id]
  refine congrArg₂ bind (congrArg (AdaptiveAdversary.run · _) (funext ?_)) (funext fun run => congrArg pure (propext ?_))
  · rintro ⟨C, π | π⟩; exacts [((hf π).1 C).symm, ((hg π).1 ..).symm]
  refine forall₃_congr fun W G _ => exists_congr fun C => or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · exact fun ⟨π, m, no⟩ => ⟨f π, List.mem_map.2 ⟨_, m, rfl⟩, (hf π).2 .. ▸ no⟩
  · rintro ⟨_, m, no⟩; obtain ⟨⟨⟨_, π | π⟩, _⟩, m, ⟨⟩⟩ := List.mem_map.1 m; exact ⟨π, m, (hf π).2 .. ▸ no⟩
  · exact fun ⟨π, m, no⟩ => ⟨g π, List.mem_map.2 ⟨_, m, rfl⟩, (hg π).2 ▸ no⟩
  · rintro ⟨_, m, no⟩; obtain ⟨⟨⟨_, π | π⟩, _⟩, m, ⟨⟩⟩ := List.mem_map.1 m; exact ⟨π, m, (hg π).2 ▸ no⟩
end Readable.Top
