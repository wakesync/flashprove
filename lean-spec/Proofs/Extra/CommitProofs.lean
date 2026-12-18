-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Sound
import Proofs.Goals.CoreCommit
import Proofs.Pair.Given

open scoped Proofs.Conditions

/-! A commit string passes only for a digest whose matrix is a secret. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Extra.Commits
open Statements Proofs.Core Proofs.Picked Proofs.Iop Proofs.Steps Proofs.Setup Proofs.Front
open KL.Final.Once (tie)
open KL.Picked (broughtError)
open FlashProve.Compiler (endRule)

theorem bind_add {α β} (p : PMF α) {f g k : α → PMF β} {s} (le : ∀ a, (f a).toOuterMeasure s ≤ (g a).toOuterMeasure s + (k a).toOuterMeasure s) :
    (p.bind f).toOuterMeasure s ≤ (p.bind g).toOuterMeasure s + (p.bind k).toOuterMeasure s := by
  simp only [PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_add, ← mul_add]; gcongr with a; exact le a

theorem fooled_add {R} {P : Type} {A : P → PreprocessingArgument R} {E E₁ E₂ : ∀ pp, (A pp).Extractor} {ε} {Answer : P → Type} {check} {W W₁ W₂ : ∀ pp, Option R.Model → Option R.Constraints → Answer pp → Prop}
    (a : PreprocessingArgument.RarelyFooled E₁ ε check W₁) (b : PreprocessingArgument.RarelyFooled E₂ ε check W₂)
    (split : ∀ pp C C' Q x, W pp ((E pp).model C Q) ((E pp).constraints C' Q) x →
      W₁ pp ((E₁ pp).model C Q) ((E₁ pp).constraints C' Q) x ∨ W₂ pp ((E₂ pp).model C Q) ((E₂ pp).constraints C' Q) x) :
    PreprocessingArgument.RarelyFooled E (fun n => 2 * ε n) check W := by
  intro n₀ n₁ n₂ picker
  have m {α} (a : RandomizedAlgorithm α) (s) : Measurable fun h => (a.run h).toOuterMeasure s := by
    have := CommitAndProve.measurable_prob_run a.toSrc.toCommitAndProve s
    simpa only [VerifiableInference.RandomizedOracleAlgorithm.run_toCommitAndProve, RandomizedAlgorithm.run_toSrc] using! this
  refine le_trans ((MeasureTheory.lintegral_mono fun h => ?_).trans (MeasureTheory.lintegral_add_left (m _ _) _).le) ((add_le_add (a _ _ _ picker) (b _ _ _ picker)).trans_eq (two_mul _).symm)
  simp only [RandomizedAlgorithm.run_bind]
  refine bind_add _ fun ⟨c, Q⟩ => ?_
  obtain _ | ⟨pp, keys, ⟨C, C'⟩, next⟩ := c; · simp
  simp only [RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure]
  refine bind_add _ fun x => ?_
  simp only [PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  rename_i k
  obtain u | u := split _ _ _ _ _ k.2
  · rw [if_pos (by exact ⟨k.1, u⟩)]; exact le_self_add
  · exact le_add_left (if_pos (by exact ⟨k.1, u⟩)).ge

/-- The part of a matrix that holds the secret. -/
def inner (S : CommitmentFormat) (M : ℕ → ℕ → Scalar) : S.loose.Secret := ⟨fun r k => M r (S.tails + k), trivial⟩
def codeOf (S : CommitmentFormat) (t : (List ℕ → Scalar) → Tensors) : MatrixCode :=
  ⟨S.rows + S.spareRows, S.tails + S.columns, S.skipped, fun M => t (arrayOf (inner S M).1)⟩

theorem matrix_inner {S : CommitmentFormat} {M} {w : S.Secret} (e : w.1 = (inner S M).1) : S.matrix w M = M := funext₂ fun r k => by
  unfold CommitmentFormat.matrix; split; swap; · rfl
  rename_i h; rw [e]; exact congrArg (M r) (Nat.add_sub_cancel' h.2.1)
theorem inner_matrix (S : CommitmentFormat) (w : S.Secret) (p) : (inner S (S.matrix w p)).1 = w.1 := funext₂ fun r k => by
  show S.matrix w p r (S.tails + k) = _
  unfold CommitmentFormat.matrix
  rw [dif_pos ⟨r.2, Nat.le_add_right .., by simp⟩]; simp

theorem encodes (S : CommitmentFormat) (t string) (w : S.Secret) (ρ : Padding) : S.encoding.EncodesAs (codeOf S t) string w ρ (S.matrix w (ρ string)) := ⟨rfl, rfl⟩
theorem encodes' {S : CommitmentFormat} {t string M} {w : S.Secret} (e : w.1 = (inner S M).1) : S.encoding.EncodesAs (codeOf S t) string w (fun _ => M) M := by
  have := encodes S t string w fun _ => M
  rwa [matrix_inner e] at this

theorem commit_on (S : CommitmentFormat) (t g string M salts) : (S.encoding.onMatrices (codeOf S t)).commit g string M ((), salts) =
    S.loose.encoding.commit g string (inner S M) (fun _ => M, salts) := by
  obtain ⟨a, b⟩ := encodes' (S := S.loose) (t := t) (string := string) (M := M) (w := inner S M) rfl
  unfold Encoding.commit; dsimp only; rw [a, b]; rfl

theorem opened_on {S : CommitmentFormat} {t g pieces C x M salts h} {draw} (d : draw = pieces.mapM fun name => Statements.hash (tagged 11 name))
    (yes : (S.encoding.passesOn (codeOf S t) g draw C (x, M, salts)).evaluate h = true) : (commitOf S.loose g pieces (inner S M) (fun _ => M, salts)).evaluate h = C := by
  have k := (both yes).2
  subst d
  simp only [Encoding.scheme, decides_iff, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, commit_on] at k
  simpa [commitOf] using! k

/-- The safeguard's side without its condition. -/
def bareGuard (x : KL.Final.Picked) : KL.Guarded HashCore.F128.p128 := { x.files.kernel with Shaped _ := True }
theorem bare_passes (x : KL.Final.Picked) : (bareGuard x).passes := (KL.Final.Proof.renamed x).1.1.passes
def barePart (x : KL.Final.Picked) : FlashProve.Compiler.Committed ℕ (bareGuard x).Bare := ((later (bareGuard x).indexScheme).dress (bareGuard x).guardLayout).salted
def bareFound (x : KL.Final.Picked) (C : Commitment) (Q : Trace) : Option (bareGuard x).Bare := (barePart x).extractor (bareGuard x).indexScheme.extract C Q

open KL KL.Klv KL.Final FlashProve FlashProve.Compiler AnyFiles Counted Final.Once Final.Once.Brought KL.Picked.Proof in
theorem opensBare : KL.Picked.Game 8 (fun h told log (y : Σ x : KL.Final.Picked, (bareGuard x).Bare × (barePart x).Randomness) =>
    let c := (((barePart y.1).commit y.1.files.kernel.index.pieces y.2.1 y.2.2).underRule endRule).evaluate h
    (tie y.1).evaluate h = true ∧ c ∈ told ∧ bareFound y.1 c log ≠ some y.2.1) (broughtError 0) :=
  let part (p : KL.Final.Picked) : KL.Picked.Opening :=
    ⟨_, barePart p, p.files.kernel.index.pieces, _, ⟨Final.Proof.opened (later_decodes (Guarded.index_decodes (bare_passes p))) trivial, rfl⟩,
      fun _ _ => few_le (few_commit _ (small_salted ((bareGuard p).safe.sizes (Guarded.sides (bare_passes p)).2).1) rfl (Nat.zero_le _) ..) (commit_sizes p).2⟩
  (openTold Bridge.Tie.spelled_few part tie tie_few).via (fun y => ⟨y.1, y.2⟩) (fun _ _ _ _ k => ⟨k.1, k.2.1, fun t => k.2.2 t.2⟩) fun _ _ => le_rfl

theorem bare_extract (S : KL.Guarded HashCore.F128.p128) {o t} (b : S.indexScheme.extract o = some t) :
    ({ S with Shaped _ := True } : KL.Guarded _).indexScheme.extract o = some ⟨t.1, t.2.1, trivial⟩ := by
  obtain ⟨h, e⟩ := Option.dite_none_right_eq_some.1 b
  cases e
  exact dif_pos ⟨h.1, trivial⟩

theorem bare_of {x : KL.Final.Picked} {C Q t} (m : t ∈ x.safeguard C Q) : t.1 ∈ (bareFound x C Q).map (·.1) := by
  obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_right_eq_some.1 m).2
  exact Option.map_eq_some_iff.2 ⟨⟨t.1, t.2.1, trivial⟩, Option.bind_eq_some_iff.2 ⟨_, a, bare_extract _ b⟩, rfl⟩

section
variable {files V} (c : Chosen files V) (y : DomainSeparators)

abbrev first : CommitmentFormat := reformed (V.parameters 0).weights y.label y.proofLabel (y.commitIndexLabels.map (·.1))
abbrev second : CommitmentFormat := reformed (V.parameters 0).safeguard y.label' y.proofLabel' (y.commitIndexLabels.map (·.2))

theorem loose_at (w : (first (V := V) y).loose.Secret) (r) : let x := c.picked y 0; ∃ (w' : (loose x).Weights) (r' : _), w'.1 = arrayOf w.1 ∧ ∀ h,
    (commitOf (first y).loose false x.files.kernel.index.pieces w r).evaluate h = (((weightsPart x).commit x.files.kernel.index.pieces w' r').underRule endRule).evaluate h := by
  intro x
  let S := x.files.kernel
  let w' : (loose x).Weights := ⟨arrayOf w.1, clip_arrayOf _, trivial⟩
  have yes : (loose x).accepts := (KL.Guarded.sides (KL.Final.Proof.renamed x).1.1.passes).1
  have e : (first y).loose = Before.formatOf (loose x) 0 (fun _ => True) (fun _ => (loose x).onceData) (x.files.onceFrame false) := (congrArg (·.loose) (weights_in V 0 x rfl)).trans (by unfolds)
  refine ⟨w', (fun string => tailsOf (r.1 string), r.2), rfl, fun h => ?_⟩
  refine (commitOf_eq (system_shaped e) (system_encodes yes rfl e _ _ (w := w) (w' := w') (padding := r.1)
    (τ := tailsOf (r.1 (stringAt S.index.pieces h))) rfl (fun _ _ _ _ => rfl) r.2)).trans ?_
  exact (ruled_later (loose x).scheme _ _ _ (fun string => tailsOf (r.1 string)) _ h).symm

theorem bare_at (g : (second (V := V) y).loose.Secret) (r) : let x := c.picked y 0; ∃ (g' : (bareGuard x).Bare) (r' : _), g'.1 = arrayOf g.1 ∧ ∀ h,
    (commitOf (second y).loose true x.files.kernel.index.pieces g r).evaluate h = (((barePart x).commit x.files.kernel.index.pieces g' r').underRule endRule).evaluate h := by
  intro x
  let S := bareGuard x
  let g' : S.Bare := ⟨arrayOf g.1, clip_arrayOf _, trivial⟩
  have yes := bare_passes x
  have e : (second y).loose = Before.formatOf S.safe S.index.spare (fun _ => True) (S.feed · S.guardData) (x.files.onceFrame true) := (congrArg (·.loose) (safeguard_in V 0 x rfl)).trans (by unfolds)
  let tape (string : List Bytes) : S.indexScheme.Randomness := (tailsOf (r.1 string), fun s => spareOf S.guard.tail (r.1 s))
  refine ⟨g', (tape, r.2), rfl, fun h => ?_⟩
  refine (commitOf_eq (safeguard_shaped yes e) (safeguard_encodes yes rfl e _ _ (g := g) (g' := g') (padding := r.1)
    (τ := tailsOf (r.1 (stringAt S.index.pieces h))) (rest := fun s => spareOf S.guard.tail (r.1 s)) rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) r.2)).trans ?_
  exact (ruled_later S.indexScheme _ _ _ tape _ h).symm

/-- As sends_alone, for the picked files themselves. -/
theorem sends_picked (a b : IndexKey) (C C' : Commitment) (u v : Option (Bytes × Bytes)) : let P := V.iopWith y; ∃ x : Option KL.Picked.Message, ∀ h Q, (checkSeparators files y 0).evaluate h = true →
    (P.weights.keyPasses a).evaluate h = true → (P.safeguard.keyPasses b).evaluate h = true →
    (∀ f ∈ u, (P.weights.verify false false P.drawString a (C, f.1) f.2).evaluate h = true) →
    (∀ f ∈ v, (P.safeguard.verify true false P.drawString b (C', f.1) f.2).evaluate h = true) →
    ¬ ((u.isSome → ((c.picked y 0).weights C Q).isSome) ∧ (v.isSome → ((c.picked y 0).safeguard C' Q).isSome)) → ∃ z ∈ x, WinsTold h [C, C'] Q z := by
  intro P
  refine ⟨if apart : _ then some ⟨⟨_, c.formed y 0 apart⟩, (C, C'), .inl (sealsOf a b, u.map fun f : Bytes × Bytes => f.1 ++ f.2, v.map fun f : Bytes × Bytes => f.1 ++ f.2)⟩ else none,
    fun h Q labelled ta tb yes yes' no => ?_⟩
  obtain ⟨apart, tied⟩ := c.passes (i := 0) labelled
  obtain ⟨taken, p, q⟩ := keys_at c y (takes_iff.1 ta) (takes_iff.1 tb)
  have string : P.randomString = (c.picked y 0).files.tagged.randomString := V.randomString_eq 0
  refine ⟨_, dif_pos apart, ⟨⟨.head _, .tail _ (.head _)⟩, tied⟩, ⟨taken, ?_, ?_⟩, fun k => no ⟨fun s => k.1 (Option.isSome_map.trans s), fun s => k.2 (Option.isSome_map.trans s)⟩⟩
  · obtain _ | f := u; · rfl
    have := perhaps_of p (yes f rfl); rw [string] at this; exact this
  · obtain _ | f := v; · rfl
    have := perhaps_of q (yes' f rfl); rw [string] at this; exact this
end

abbrev PP := SeparatedParameters flashProveChecker flashProveTranslator
def parsed (pp : PP) : ParsedVerifierDescription := (reads pp).choose
theorem chose (pp : PP) : Chosen pp.description (parsed pp) := (reads pp).choose_spec.1
theorem meant (pp : PP) : Says pp.onTensors pp.shapes (parsed pp) := (reads pp).choose_spec.2
def at0 (pp : PP) : KL.Final.Picked := (chose pp).picked pp.separators 0
def code (pp : PP) : MatrixCode := codeOf (first (V := parsed pp) pp.separators) (tensorsOf (((parsed pp).contents 0).layout.laid.headD []))
def code' (pp : PP) : MatrixCode := codeOf (second (V := parsed pp) pp.separators) (safeguardTensorsOf (((parsed pp).contents 0).layout.laid.headD []))
def asTensors (a : List ℕ → Scalar) : Tensors := fun _ _ l => (a l).valMinAbs
theorem asTensors_inj {a b} (e : asTensors a = asTensors b) : a = b := funext fun l => ZMod.injective_valMinAbs (congrFun (congrFun₂ e 0 "") l)
def found₁ (pp : PP) : (oldArgument pp).Extractor := ⟨fun C Q => ((at0 pp).weights C.1 Q).map fun _ => (0 : Tensors), fun C Q => ((at0 pp).safeguard C.1 Q).map fun _ => (0 : Tensors)⟩
def found₂ (pp : PP) : (oldArgument pp).Extractor := ⟨fun C Q => (rows (at0 pp) C.1 Q).map asTensors, fun C Q => ((bareFound (at0 pp) C.1 Q).map (·.1)).map asTensors⟩

variable (pp : PP)
theorem interp_eq : pp.translated = interp pp.description (parsed pp) pp.separators := (chose pp).interpret _
theorem first_eq : (first (V := parsed pp) pp.separators).encoding = ((parsed pp).iopWith pp.separators).weights := reformed_encoding ..
theorem second_eq : (second (V := parsed pp) pp.separators).encoding = ((parsed pp).iopWith pp.separators).safeguard := reformed_encoding ..
theorem draw_eq : ((parsed pp).iopWith pp.separators).drawString = (at0 pp).files.kernel.index.pieces.mapM fun name => Statements.hash (tagged 11 name) :=
  congrArg (List.mapM (fun name => Statements.hash (tagged 11 name))) ((parsed pp).randomString_eq 0)

theorem secrets (string) : (∀ w ρ, ∃ M, (code pp).tensors M = pp.translated.weights w ∧ pp.translated.iop.weights.EncodesAs (code pp) string w ρ M) ∧
    ∀ g ρ, ∃ M, (code' pp).tensors M = pp.translated.safeguard g ∧ pp.translated.iop.safeguard.EncodesAs (code' pp) string g ρ M := by
  rw [interp_eq]
  exact ⟨fun w ρ => ⟨_, congrArg (tensorsOf _ <| arrayOf ·) (inner_matrix (first pp.separators) w (ρ string)), encodes (first pp.separators) _ string w ρ⟩,
    fun g ρ => ⟨_, congrArg (safeguardTensorsOf _ <| arrayOf ·) (inner_matrix (second pp.separators) g (ρ string)), encodes (second pp.separators) _ string g ρ⟩⟩

theorem model_right {C Q M v} (m : v ∈ (at0 pp).weights C Q) (e : arrayOf (inner (first (V := parsed pp) pp.separators) M).1 ∈ rows (at0 pp) C Q) :
    (code pp).tensors M ∈ modelExtractor C Q ∧ ∃ w ρ, (code pp).tensors M = pp.translated.weights w ∧ ∀ string, pp.translated.iop.weights.EncodesAs (code pp) string w ρ M := by
  obtain ⟨w, same, found⟩ := model_of (meant pp) rfl m
  have k : w.1 = (inner (first (V := parsed pp) pp.separators) M).1 := arrayOf_injective (same.symm.trans (Option.mem_unique (mem_rows.2 m) e))
  have t : (code pp).tensors M = Front.weightsOf _ w := congrArg (tensorsOf _ <| arrayOf ·) k.symm
  rw [interp_eq]
  exact ⟨t ▸ found, w, fun _ => M, t, fun u => encodes' (string := u) (S := first pp.separators) k⟩

theorem safeguard_right {C Q M v} (m : v ∈ (at0 pp).safeguard C Q) (e : arrayOf (inner (second (V := parsed pp) pp.separators) M).1 ∈ (bareFound (at0 pp) C Q).map (·.1)) :
    (code' pp).tensors M ∈ safeguardExtractor C Q ∧ ∃ g ρ, (code' pp).tensors M = pp.translated.safeguard g ∧ ∀ string, pp.translated.iop.safeguard.EncodesAs (code' pp) string g ρ M := by
  obtain ⟨w, same, found⟩ := safeguard_of (meant pp) rfl m
  have k : w.1 = (inner (second (V := parsed pp) pp.separators) M).1 := arrayOf_injective (same.symm.trans (Option.mem_unique (bare_of m) e))
  have t : (code' pp).tensors M = safeguardOf _ w := congrArg (safeguardTensorsOf _ <| arrayOf ·) k.symm
  rw [interp_eq]
  exact ⟨t ▸ found, w, fun _ => M, t, fun u => encodes' (string := u) (S := second pp.separators) k⟩

theorem sends (a b : IndexKey) (C C' : Commitment) (u v : Option (Bytes × Bytes)) : let P := pp.translated.iop; ∃ x : Option KL.Picked.Message, ∀ h Q, (checkSeparators pp.description pp.separators 0).evaluate h = true →
    (P.weights.keyPasses a).evaluate h = true → (P.safeguard.keyPasses b).evaluate h = true →
    (∀ f ∈ u, (P.weights.verify false false P.drawString a (C, f.1) f.2).evaluate h = true) →
    (∀ f ∈ v, (P.safeguard.verify true false P.drawString b (C', f.1) f.2).evaluate h = true) →
    ¬ ((u.isSome → ((at0 pp).weights C Q).isSome) ∧ (v.isSome → ((at0 pp).safeguard C' Q).isSome)) → ∃ z ∈ x, WinsTold h [C, C'] Q z := by
  rw [interp_eq]; exact sends_picked (chose pp) pp.separators a b C C' u v

theorem opens₁ {C x M salts h} (yes : (pp.translated.iop.weights.passesOn (code pp) false pp.translated.iop.drawString C (x, M, salts)).evaluate h = true) :
    (commitOf (first (V := parsed pp) pp.separators).loose false (at0 pp).files.kernel.index.pieces (inner _ M) (fun _ => M, salts)).evaluate h = C := by
  rw [interp_eq] at yes
  exact opened_on (x := x) (draw_eq pp) (by rw [first_eq]; exact yes)
theorem opens₂ {C x M salts h} (yes : (pp.translated.iop.safeguard.passesOn (code' pp) true pp.translated.iop.drawString C (x, M, salts)).evaluate h = true) :
    (commitOf (second (V := parsed pp) pp.separators).loose true (at0 pp).files.kernel.index.pieces (inner _ M) (fun _ => M, salts)).evaluate h = C := by
  rw [interp_eq] at yes
  exact opened_on (x := x) (draw_eq pp) (by rw [second_eq]; exact yes)

theorem codes : matrixCode pp.description false = code pp ∧ matrixCode pp.description true = code' pp := by
  unfold matrixCode; rw [show chosen _ = some _ from chose pp]; exact ⟨rfl, rfl⟩

omit pp in
theorem alone {E E' : TensorExtractor} {ε} {Answer : PP → Type} {check W} (z : PreprocessingArgument.RarelyFooled (Answer := Answer) (E.compiled E' flashProveTranslator) ε check W) :
    Statements.RarelyFooled SeparatedParameters.checkedKeys ε (fun pp k (C : Commitment) => check pp k (C, []) (C, [])) fun pp C Q => W pp ((E.compiled E' _ pp).model (C, []) Q) ((E.compiled E' _ pp).constraints (C, []) Q) :=
  Pair.blocks_via (fun _ => id) (fun pp => (checked_eq pp).trans (by simp only [Option.map_id_fun, id, bind_pure]; rfl)) (fun C => ((C, []), (C, []))) (fun _ _ _ _ _ => id) (fun _ _ _ _ => id) (Pair.as_blocks.1 z)

attribute [local irreducible] Statements.RarelyFooled PreprocessingArgument.RarelyFooled Encoding.EncodesAs modelExtractor safeguardExtractor in
omit pp in
theorem _root_.Proved.commitProofsRejectNonSecrets : delta% Statements.Goal.commitProofsRejectNonSecrets := by
  intro K T c c'
  rw [show c = code from funext fun pp => (codes pp).1, show c' = code' from funext fun pp => (codes pp).2]
  refine ⟨_, _, flashProveBindsAndIsSound, secrets, ?_, ?_⟩
  · refine alone (E := modelExtractor) (E' := safeguardExtractor) (W := fun pp m _ (_, M, _) => ¬ ((code pp).tensors M ∈ m ∧ ∃ w ρ, (code pp).tensors M = pp.translated.weights w ∧ ∀ string, pp.iop.weights.EncodesAs (code pp) string w ρ M))
      (check := fun pp _ (C, _) _ => pp.iop.weights.passesOn (code pp) false pp.iop.drawString C) ?_
    refine fooled_add (E₁ := found₁) (E₂ := found₂) (W₁ := fun _ m _ _ => m = none) (W₂ := fun pp m _ x => asTensors (arrayOf (inner (first (V := parsed pp) pp.separators) x.2.1).1) ∉ m)
      (fooled_of_game broughtTold index_asks within (fun _ C => C.1) fun pp keys ⟨C, _⟩ C' ⟨x, M, salts⟩ => ?_)
      (fooled_of_game opensModel index_asks within (fun _ C => C.1) fun pp keys ⟨C, _⟩ C' ⟨x, M, salts⟩ => ?_) fun pp C C' Q ⟨x, M, salts⟩ no => ?_
    · refine (sends pp x.1 keys.1.2 C C'.1 (some ((pp.iop.weights.split C x.2).1.2, (pp.iop.weights.split C x.2).2)) none).imp fun _ k h Q made yes no => ?_
      obtain ⟨l, -, b, -⟩ := index_gives made
      have yes := (both yes).1
      exact k h Q (Labelled.first pp (labels_pass l)) (both yes).1 b (fun _ e => Option.some.inj e ▸ (both yes).2) (fun _ e => nomatch e)
        fun s => Option.isSome_iff_ne_none.1 (s.1 rfl) (Option.map_eq_none_iff.1 no)
    · obtain ⟨w', r', same, e⟩ := loose_at (chose pp) pp.separators (inner _ M) (fun _ => M, salts)
      refine ⟨some ⟨_, w', r'⟩, fun h Q made yes no => ⟨_, rfl, ?_⟩⟩
      dsimp only; rw [(e h).symm.trans (opens₁ pp yes)]
      exact ⟨((chose pp).passes (i := 0) (Labelled.first pp (labels_pass (index_gives made).1))).2, .head _,
        fun m => no (Option.mem_map_of_mem asTensors (Option.map_eq_some_iff.2 ⟨_, m, same⟩))⟩
    · by_contra! k
      obtain ⟨v, m⟩ := Option.ne_none_iff_exists'.1 (mt Option.map_eq_none_iff.2 k.1)
      obtain ⟨a, u, e⟩ := Option.mem_map.1 k.2
      exact no (model_right pp m (asTensors_inj e ▸ u))
  · refine alone (E := modelExtractor) (E' := safeguardExtractor) (W := fun pp _ m (_, M, _) => ¬ ((code' pp).tensors M ∈ m ∧ ∃ g ρ, (code' pp).tensors M = pp.translated.safeguard g ∧ ∀ string, pp.iop.safeguard.EncodesAs (code' pp) string g ρ M))
      (check := fun pp _ _ (C, _) => pp.iop.safeguard.passesOn (code' pp) true pp.iop.drawString C) ?_
    refine fooled_add (E₁ := found₁) (E₂ := found₂) (W₁ := fun _ _ m _ => m = none) (W₂ := fun pp _ m x => asTensors (arrayOf (inner (second (V := parsed pp) pp.separators) x.2.1).1) ∉ m)
      (fooled_of_game broughtTold index_asks within (fun _ C => C.1) fun pp keys C ⟨C', _⟩ ⟨x, M, salts⟩ => ?_)
      (fooled_of_game opensBare index_asks within (fun _ C => C.1) fun pp keys C ⟨C', _⟩ ⟨x, M, salts⟩ => ?_) fun pp C C' Q ⟨x, M, salts⟩ no => ?_
    · refine (sends pp keys.1.1 x.1 C.1 C' none (some ((pp.iop.safeguard.split C' x.2).1.2, (pp.iop.safeguard.split C' x.2).2))).imp fun _ k h Q made yes no => ?_
      obtain ⟨l, a, -, -⟩ := index_gives made
      have yes := (both yes).1
      exact k h Q (Labelled.first pp (labels_pass l)) a (both yes).1 (fun _ e => nomatch e) (fun _ e => Option.some.inj e ▸ (both yes).2)
        fun s => Option.isSome_iff_ne_none.1 (s.2 rfl) (Option.map_eq_none_iff.1 no)
    · obtain ⟨w', r', same, e⟩ := bare_at (chose pp) pp.separators (inner _ M) (fun _ => M, salts)
      refine ⟨some ⟨_, w', r'⟩, fun h Q made yes no => ⟨_, rfl, ?_⟩⟩
      dsimp only; rw [(e h).symm.trans (opens₂ pp yes)]
      exact ⟨((chose pp).passes (i := 0) (Labelled.first pp (labels_pass (index_gives made).1))).2, .tail _ (.head _),
        fun m => no (Option.mem_map_of_mem asTensors (Option.map_eq_some_iff.2 ⟨_, m, same⟩))⟩
    · by_contra! k
      obtain ⟨v, m⟩ := Option.ne_none_iff_exists'.1 (mt Option.map_eq_none_iff.2 k.1)
      obtain ⟨a, u, e⟩ := Option.mem_map.1 k.2
      exact no (safeguard_right pp m (asTensors_inj e ▸ u))

end Proofs.Extra.Commits
