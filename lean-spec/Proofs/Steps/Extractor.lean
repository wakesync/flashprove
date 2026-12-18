-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Iop.Binding

/-! The extractor that reads a format alone is the implementation's. -/

noncomputable section
namespace Proofs.Steps
open Statements Proofs.Iop Proofs.Setup FlashProve.Compiler
open HashCore.F128 (p128)

def valueOf (rows : ℕ) (code : KL.Code) (o : Oracle) : List ℕ → Scalar :=
  KL.valueF KL.Word.point (KL.oracleLeaf code.n rows o.tail) (KL.readLeaf [1, rows - 1] ((o.headD []).drop 32)) (KL.samplePoints p128 ((o.headD []).take 32)) rows code

def found (frame : Statements.Bytes) (rows : ℕ) (code : KL.Code) (C : Commitment) (log : Trace) : Option (List ℕ → Scalar) :=
  (preimage log (Nat.ofBits C)).bind fun input =>
    let sealed := (preimage log (digestAt input frame.length)).getD []
    some (valueOf rows code (sampled ((sealed.drop 32).take (32 + 32 * rows))
      ((OracleFormat.toShape ⟨code.n, 16 * rows, .salted 1⟩).oracle (preimage log) (digestAt sealed 0))))

def extractor (F : CommitmentFormat) (C : Commitment) (log : Trace) : Option F.Secret :=
  F.secretIn ((found F.label (F.rows + F.spareRows) { n := F.symbols, len := F.tails + F.columns, e := F.radius, slack := 0, skip := F.skipped } C log).map
    fun V => ⟨matrixOf _ _ fun l => V ((F.tails + l.headD 0) :: l.tail), trivial⟩)

theorem mem_secretIn {F : CommitmentFormat} {x w} : F.secretIn x = some w ↔ x = some ⟨w.1, trivial⟩ := by
  obtain _ | ⟨M, _⟩ := x; · simp [CommitmentFormat.secretIn]
  refine Option.dite_none_right_eq_some.trans ⟨fun ⟨_, e⟩ => by cases e; rfl, fun e => by cases e; exact ⟨w.2, rfl⟩⟩

theorem secretIn_loose (F : CommitmentFormat) (C log) : FormatExtractor.secret extractor F C log = extractor F C log :=
  Option.ext fun _ => mem_secretIn.trans ((mem_secretIn (F := F.loose)).trans (mem_secretIn (F := F)).symm)

theorem mem_extractor {S : KL.System p128} {spare} (Z : Sized S spare) {c arrays frame C log w} :
    extractor (Before.formatOf S spare c arrays frame) C log = some w ↔ ∃ V ∈ found S.frame S.rows S.code C log,
      (KL.clip [S.code.len - S.tail - 1, S.rows - spare - 1] fun l => V ((S.tail + l.headD 0) :: l.tail)) = arrayOf w.1 := by
  have a : S.rows - spare + spare = S.rows := Nat.sub_add_cancel Z.spare.le
  have b : S.tail + (S.code.len - S.tail) = S.code.len := Nat.add_sub_cancel' Z.tail.le
  have e : found S.frame (S.rows - spare + spare) { n := S.code.n, len := S.tail + (S.code.len - S.tail), e := S.code.e, slack := 0, skip := S.code.skip } =
    found S.frame S.rows S.code := by rw [a, b]; rfl
  refine mem_secretIn.trans (Option.map_eq_some_iff.trans (exists_congr fun V => and_congr (Eq.congr_left (congrFun₂ e C log)) ?_))
  rw [← arrayOf_matrixOf (Nat.sub_pos_of_lt Z.spare) (Nat.sub_pos_of_lt Z.tail)]
  exact Subtype.ext_iff.trans arrayOf_injective.eq_iff.symm

theorem dite_iff {α : Type} {q : α → Prop} {a : α} [Decidable (q a)] {w : Subtype q} : (if h : q a then some (Subtype.mk a h) else none) = some w ↔ a = w.1 :=
  Option.dite_none_right_eq_some.trans ⟨fun ⟨_, e⟩ => by cases e; rfl, fun e => by subst e; exact ⟨w.2, rfl⟩⟩

theorem system_extracts {S : KL.System p128} (yes : S.accepts) (pt : S.pt = KL.Word.point) {F : CommitmentFormat} {c arrays frame}
    (e : F = Before.formatOf S 0 c arrays frame) (equiv : F.Secret ≃ S.Weights) (val : ∀ w, arrayOf w.1 = (equiv w).1) :
    (fun C log => ((S.scheme.dress S.schemeLayout).salted.extractor S.scheme.extract C log).map equiv.symm) = extractor F := by
  subst e
  refine funext₂ fun C log => Option.ext fun w => ?_
  rw [mem_extractor (sized yes pt (.inl rfl)), val, Option.map_eq_some_iff]
  simp only [Equiv.symm_apply_eq, exists_eq_right, found, Option.mem_def, Option.bind_eq_some_iff, valueOf, ← pt]
  refine Option.bind_eq_some_iff.trans ⟨fun ⟨_, a, b⟩ => ⟨_, ⟨_, a, rfl⟩, by classical exact dite_iff.1 b⟩, fun ⟨_, ⟨_, a, b⟩, k⟩ => ⟨_, a, ?_⟩⟩
  cases b; classical exact dite_iff.2 k

theorem safeguard_extracts {S : KL.Guarded p128} (yes : S.passes) (pt : S.pt = KL.Word.point) {F : CommitmentFormat} {c arrays frame}
    (e : F = Before.formatOf S.safe S.index.spare c arrays frame) (equiv : F.Secret ≃ S.Bare) (val : ∀ g, arrayOf g.1 = (equiv g).1) :
    (fun C log => ((S.indexScheme.dress S.guardLayout).salted.extractor S.indexScheme.extract C log).map equiv.symm) = extractor F := by
  subst e
  have cut (V : List ℕ → Scalar) : KL.clip S.toPair.bare (S.safe.payload V) =
      KL.clip [S.safe.code.len - S.safe.tail - 1, S.safe.rows - S.index.spare - 1] fun l => V ((S.safe.tail + l.headD 0) :: l.tail) := by
    refine KL.clip_congr fun l m => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := KL.In.two m
    exact KL.clip_in _ (KL.In.pair hx (hy.trans (Nat.sub_le_sub_right (Nat.sub_le ..) 1)))
  refine funext₂ fun C log => Option.ext fun w => ?_
  erw [mem_extractor (sized (S := S.safe) (KL.Guarded.sides yes).2 pt (.inr (spare_lt yes)))]
  rw [val, Option.map_eq_some_iff]
  simp only [Equiv.symm_apply_eq, exists_eq_right, found, Option.mem_def, Option.bind_eq_some_iff, valueOf, ← pt, ← cut]
  refine Option.bind_eq_some_iff.trans ⟨fun ⟨_, a, b⟩ => ⟨_, ⟨_, a, rfl⟩, by classical exact dite_iff.1 b⟩, fun ⟨_, ⟨_, a, b⟩, k⟩ => ⟨_, a, ?_⟩⟩
  cases b; classical exact dite_iff.2 k

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope)

theorem extractors_eq [files.Wide] : files.extractor = extractor (files.format false) ∧
    files.safeguardExtractor = extractor (files.format true) :=
  ⟨system_extracts (S := files.ownSystem) (KL.Guarded.sides (files.kernel_passes 0)).1 rfl (files.weights_eq 0) files.arraysEquiv fun _ => rfl,
    safeguard_extracts (files.kernel_passes 0) rfl (files.safeguard_eq 0) files.safeguardEquiv fun _ => rfl⟩

theorem secrets_eq [files.Wide] : FormatExtractor.secret extractor (files.format false) = files.extractor ∧ FormatExtractor.secret extractor (files.format true) = files.safeguardExtractor :=
  ⟨(funext₂ (secretIn_loose _)).trans (extractors_eq files).1.symm, (funext₂ (secretIn_loose _)).trans (extractors_eq files).2.symm⟩

theorem loose_binds (b) : BindsWith (commitOf (files.format b).loose b files.iop.randomString)
    (extractor (files.format b).loose) fixedBindingError := by
  let S := (files.rooms.setup 0).kernel
  have z := sizes (files.rooms.setup 0)
  have calls : S.calls ≤ 2 ^ 49 := (KL.Final.Proof.checked (files.rooms.setup 0).accepted).2.1.trans (by norm_num)
  cases b
  · let U : KL.System p128 := { S.model with Format _ := True }
    have yes : U.accepts := (KL.Guarded.sides (files.kernel_passes 0)).1
    have e : (files.format false).loose = Before.formatOf U 0 (fun _ => True) (fun _ => U.onceData) _ := congrArg (·.loose) (files.weights_eq 0)
    let q : (files.format false).loose.Secret ≃ U.Weights := weightsEquivOf (files.contents 0).schedules z.rows z.tail fun _ => True
    exact system_extracts yes rfl e q (fun _ => rfl) ▸ system_binds yes rfl e q (fun _ => rfl) ((commit_calls S).1.trans calls)
  · let U : KL.Guarded p128 := { S with Shaped _ := True }
    have yes : U.passes := files.kernel_passes 0
    have e : (files.format true).loose = Before.formatOf U.safe U.index.spare (fun _ => True) (U.feed · U.guardData) _ := congrArg (·.loose) (files.safeguard_eq 0)
    let q : (files.format true).loose.Secret ≃ U.Bare := safeguardEquivOf (files.contents 0).schedules z fun _ => True
    exact safeguard_extracts yes rfl e q (fun _ => rfl) ▸ safeguard_binds yes rfl e q (fun _ => rfl) ((commit_calls S).2.trans calls)

end Proofs.Steps
