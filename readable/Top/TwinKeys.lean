-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The same-weights protocol of a description and that of the text run alike. -/
import Top.Keys
import Top.TwinIop
import Conform.Twin
import Proofs.Extra.EqualBridge
noncomputable section
open scoped Classical Proofs Proofs.Conditions
set_option backward.isDefEq.respectTransparency.types false
namespace Readable.Top
open Statements _root_.Check
open KL.Klv hiding once
open Conform hiding Held

theorem reads_iff {Φ Ψ : Statements.Parameters} {l r : Conform.Side} {gen fixed b own own'} {u v : Statements.Held} (e : (Conform.job l r fixed true [] [] []).Ends u v)
    (hl : Φ.batch b = l.schedule gen ∧ Φ.unveilArrays = 7 :: own ∧ l.brought = 7 :: own)
    (hr : Ψ.batch b = r.schedule gen ∧ Ψ.unveilArrays = 7 :: own' ∧ r.brought = 7 :: own') (shape : Ψ.maskShape = Φ.maskShape)
    (fits : l.brought.length = r.brought.length ∧ l.brought.Nodup ∧ r.brought.Nodup) (f : ℕ → List ℕ → Scalar) {a a' : Arrays Scalar}
    (k : ∀ i ∈ own, a i = f (own.idxOf i)) (k' : ∀ i ∈ own', a' i = f (own'.idxOf i)) (mask) : Ψ.Reads b v a' mask ↔ Φ.Reads b u a mask := by
  have reads := e.reads; have coins := e.coins
  simp only [Conform.job] at reads
  rw [List.map_fst_zip fits.1.le, List.map_snd_zip fits.1.ge] at reads
  have := Bool.eq_iff_iff.1 (reads (fun i => if i = 7 then entriesOf 16 Φ.maskShape mask else Φ.withOwn u.1 a i)
    (fun i => if i = 7 then entriesOf 16 Φ.maskShape mask else Ψ.withOwn v.1 a' i) (fun i n => ?_) (fun i n => ?_) ?_)
  · simp only [List.all_eq_true] at this
    simp only [Parameters.Reads, hl.1, hr.1, shape]
    refine List.forall_mem_map.trans (.trans ?_ List.forall_mem_map.symm)
    exact (forall₂_congr fun _ _ => solves_eq ..).trans (this.symm.trans (forall₂_congr fun _ _ => (solves_eq ..).symm))
  · rw [hl.2.2] at n; exact (if_neg (List.ne_of_not_mem_cons n)).trans (if_neg (hl.2.1 ▸ n))
  · rw [hr.2.2] at n; exact (if_neg (List.ne_of_not_mem_cons n)).trans (if_neg (hr.2.1 ▸ n))
  rw [hl.2.2, hr.2.2] at fits ⊢
  have apart := List.nodup_cons.1 fits.2.1; have apart' := List.nodup_cons.1 fits.2.2
  rintro q (_ | ⟨_, m⟩); · rfl
  obtain ⟨m₁, m₂⟩ := List.of_mem_zip (a := q.1) (b := q.2) m
  obtain ⟨n, lt, rfl⟩ := List.mem_iff_getElem.1 m
  rw [List.getElem_zipWith] at m₁ m₂ ⊢
  refine ((if_neg (ne_of_mem_of_not_mem m₁ apart.1)).trans (if_pos (hl.2.1 ▸ .tail _ m₁))).trans
    (.trans ?_ ((if_neg (ne_of_mem_of_not_mem m₂ apart'.1)).trans (if_pos (hr.2.1 ▸ .tail _ m₂))).symm)
  rw [k _ m₁, k' _ m₂, apart.2.idxOf_getElem, apart'.2.idxOf_getElem]

variable [mode : Circuits] {V : ParsedVerifierDescription} (E : SameWeightsVerifierDescription V) {K : Key} {done : Job → Bool}
omit mode in
abbrev freeOf (T : Papers) (files : ℕ → ByteArray) (c : ByteArray) : Free := ⟨name T false fun _ => True, name T true fun _ => True, T.describe, [], files, c⟩
theorem twin_parts (sound : ∀ J, done J → J.Done) {files} (c) (ok : twinned done files E.joint.schedules K) :
    let T := E.joint.schedules; let X := freeOf T files c; let Φ := E.parameters; let Ψ := K.twinParameters X
    Conform.numbers T K ∧ (∀ g, let S := formatOf T g fun _ => True; let N := name T g fun _ => True
      (∃ x : Proofs S.encoding, (reformat S (K.format X (side K g) N)).encoding = x.put) ∧ (mode.compared → (∀ s, ∃ G : KL.Ground HashCore.F128.p128,
        ∀ L ∈ (halfOf T g).part.laws, L.needs.Holds G (S.arrays s) 0 0 → L.gives.Holds G (S.arrays s) 0 0) → K.CommitComputes X (side K g) N)) ∧
    ∀ b s x y z, Same (fun u v => (twinIop Ψ ()).acceptsSlot () b v = E.iop.acceptsSlot () b u ∧ Ψ.readBits () b v = Φ.readBits () b u)
      ([(1, 1), (8, 8)] ++ named false) (Φ.verifier () b s x y z) (Ψ.verifier () b s x y z) := by
  intro T X Φ Ψ
  let o := originIn T.index.made [] T.part T.data
  simp only [twinned, twinBatch, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨h, lists, classes, question, heats, prompted⟩, A, run, ⟨one, twice⟩, ok⟩, all⟩ := ok
  refine ⟨h, fun g => once_ok (X := X) h (done := fun _ => done) (fun _ => sound) g (fun _ => True)
    fun l => List.all_eq_true.1 (List.all_eq_true.1 all g (by cases g <;> simp)) l (by cases l <;> simp), fun b s x y z => ?_⟩
  have fw := format_eq (X := X) h false fun _ => True; have fg := format_eq (X := X) h true fun _ => True
  obtain ⟨-, ⟨a, -⟩, terms, -, -, mask, told⟩ := of_decide_eq_true h
  simp only [List.cons.injEq, and_true] at a
  have shape : K.shape = batchShapeOf T false := (shape_eq h).1.trans (by rw [lists]; rfl)
  have plan b : Φ.batch b = (Conform.Side.described A (KL.cardsAt T.cards false) (KL.mask :: T.own) o).schedule (matricesOf K.kinds) := by
    have e := described (matricesOf T.kinds) (KL.Pair.ahead_ok (ok_of run)).1 (KL.cardsAt T.cards b) o
    rw [← ReadingEq.begin_eq] at e
    rw [program_kinds ok _ (matricesOf T.kinds)]
    refine .trans (.trans ?_ e.symm) (by cases b; exacts [rfl, congrArg (fun l => Schedule.mk (stepsOf _ l _) _ _) twice])
    exact congrArg₂ (scheduleOf _ _ · _ ·) (single_at one b) (by cases b <;> simp [KL.cardsAt, T])
  obtain ⟨same, fits, -⟩ := program_ok sound ok (matricesOf K.kinds) (K.array [] s) rfl
    (σ := (Φ.start () s x y z).1) (τ := (Ψ.start () s x y z).1) (fun i => by
      erw [← origin_eq h true [] T.part T.data [] s i]; change ite _ _ (_ = Φ.arrays () s i ∧ _ = Ψ.arrays () s i)
      simp only [Parameters.start, Parameters.arraysAt, withDomain, knownArrays, show Φ.index = none from rfl, show Ψ.index = none from rfl,
        show Ψ.weights.rows + Ψ.weights.spareRows = Φ.weights.rows + Φ.weights.spareRows from congrArg (fun S => S.rows + S.spareRows) fw,
        show Ψ.safeguard.rows + Ψ.safeguard.spareRows = Φ.safeguard.rows + Φ.safeguard.spareRows from congrArg (fun S => S.rows + S.spareRows) fg]
      clear * -; simp [Function.update_apply]; grind) z
  rw [← plan b] at same
  refine same.mono fun u v e => ?_
  have reads := @reads_iff Φ Ψ _ _ _ _ b T.own (K.batch.own.map (·.id)) u v e ⟨plan b, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ mask.symm fits
  refine ⟨funext₂ fun slot mask => funext₂ fun x y => propext (and_congr (by rw [← classes]) (and_congr_right' ?_)), funext₂ fun slot mask => ?_⟩
  · let B := { batchShapeOf T false with positions := T.terms.rows + 1 }
    let f (n : ℕ) (l : List ℕ) : Scalar := B.clientArray T.terms.marked slot (request x y) (if 7 ≤ n then n + 1 else n) l
    have p : Ψ.clientArrays () slot x y = if B.WellFormedFor (request x y) then some fun i => f ((K.batch.own.map (·.id)).idxOf i) else none := by
      simp only [Ψ, Key.twinParameters, shape, ← terms]; rfl
    have q : Φ.clientArrays () slot x y = if B.WellFormedFor (request x y) then some fun i => f (T.own.idxOf i) else none := by
      simp only [Φ, SameWeightsVerifierDescription.parameters, B, f, T, batchShapeOf, question, heats, prompted, true_or, true_and, if_true,
        Option.getD_none, Nat.sub_zero, Option.map_id', Option.not_mem_none, false_imp_iff, implies_true, and_true, Papers.own]
    erw [p, q]
    split; swap; · simp
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    exact reads f (fun _ _ => rfl) (fun _ _ => rfl) _
  · refine congrArg₂ (fun p n => List.find? p (List.range n)) (funext fun bits => decide_eq_decide.2 ?_) a.2.2.1.symm
    refine reads (fun n l => if n = T.own.idxOf T.told then bits else 0) (fun i m => ?_) (fun i m => ?_) _
    · exact funext fun _ => if_congr (List.idxOf_inj m).symm rfl (if_neg fun k => k.1 question)
    · exact funext fun _ => if_congr (told ▸ (List.idxOf_inj m).symm) rfl rfl
/-- **The text's IOP runs as the description's.** -/
theorem twin_ok (sound : ∀ J, done J → J.Done) {files} (c) (ok : twinned done files E.joint.schedules K) : ∃ x : Twin E.iop,
    { twinIop (K.twinParameters (freeOf E.joint.schedules files c)) () with ValidOutput _ _ _ := False } = x.put := by
  let T := E.joint.schedules; let X := freeOf T files c; let Φ := E.parameters; let Ψ := K.twinParameters X; let J := twinIop Ψ ()
  obtain ⟨h, once, same⟩ := twin_parts E sound c ok
  obtain ⟨w, hw⟩ := (once false).1; obtain ⟨g, hg⟩ := (once true).1
  have fw := format_eq (X := X) h false fun _ => True; have fg := format_eq (X := X) h true fun _ => True
  obtain ⟨-, ⟨a, -⟩, -, ⟨labels, -⟩, -, mask, -⟩ := of_decide_eq_true h
  simp only [List.cons.injEq, and_true] at a
  let x : Twin E.iop := ⟨w, g, Statements.Held, J.onlineBatch, J.acceptsSlot, J.readBits, fun _ => same⟩
  let f (S S' : CommitmentFormat) (r : List (Bytes × ℕ)) (n : ℕ) (m : List ℕ) : HolographicProtocol :=
    { x.put with
      Weights := S.Secret, weights := S.encoding, Safeguard := S'.Secret, safeguard := S'.encoding, maxBatchSize _ := n
      randomString := r.flatMap fun (name, length) => (List.range length).map (name ++ littleEndian 8 ·)
      maskLength _ := 16 * (m.map (· + 1)).prod
      nextToken _ _ := none, ValidOutput _ _ _ := False, bits _ _ _ _ _ := 0, bitsAt _ _ _ _ _ := 0 }
  let f' (a : Encoding E.iop.Weights) (b : Encoding E.iop.Safeguard) : HolographicProtocol := { x.put with weights := a, safeguard := b }
  have first : f Ψ.weights Ψ.safeguard K.strings K.slots (tops K.batch.mask) =
      f (reformat Φ.weights Ψ.weights) (reformat Φ.safeguard Ψ.safeguard) T.index.labels T.slots T.maskShape :=
    congr (congr (congr (congr (congrArg f fw) fg) labels.symm) a.1.symm) mask.symm
  have last : f' (reformat Φ.weights Ψ.weights).encoding (reformat Φ.safeguard Ψ.safeguard).encoding = f' w.put g.put := congr (congrArg f' hw) hg
  exact ⟨x, first.trans last⟩
end Readable.Top
