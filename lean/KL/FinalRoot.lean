-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRoot.lean: a root for the weights, with a twin; the safeguard's own commitment is told. The root binds, and statements 1 and 3 hold for a setup and for rooms. -/
import KL.RootGame
import KL.FinalKitsCheck
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
noncomputable section
variable (setup : Setup) (root : Bond.Root)
/-- The check of the setup's commitment against the root (compares_eq: klo's). -/
def twinTo : Commitment → Commitment → Bond.Given → Test := compares setup (some root) false
/-- klo's checks of the texts. -/
def TakesRoot : Prop := (root.ahead setup.schedules setup.layout false ()).isSome
/-- **The extractor**: the rows under the root. It reads the root's frame and sizes alone. -/
def rowsOfRoot : Commitment → QueryLog → Option Rows := Bond.rowsOf root.papers.guard
/-- The weights have the tensors of these rows that the root lists. -/
def OfTheRoot (rows : Rows) (weights : setup.Weights) : Prop := root.Weighs setup.schedules setup.layout rows weights.1
/-- Rows in the root's shape. -/
def RootRows : Type := {rows : Rows // clip root.papers.guard.shape rows = rows}
abbrev rootKernel := (root.on setup.schedules false).guarded (root.meaning setup.schedules false)
abbrev rootParts := let kernel := rootKernel setup root; Iop.Family.modes (T := kernel.kinds kernel.bareKinds id) kernel.strings kernel.spun
abbrev RootCoins : Type := ((rootParts setup root).safeguard.get rfl).Randomness
/-- **The root's commitment.** -/
def commitRoot (rows : RootRows root) (coins : RootCoins setup root) : DeterministicOracleAlgorithm Commitment :=
  (((rootParts setup root).safeguard.get rfl).commit (rootParts setup root).randomString ⟨rows.1, rows.2, trivial⟩ coins).underRule endRule
def rootExtractor (commitment : Commitment) (log : QueryLog) : Option (RootRows root) := (rowsOfRoot root commitment log).map (⟨clip _ ·, clip_clip ..⟩)
/-- The error of the proofs, that of the twin, and a term for collisions. -/
def withTwin (error : ℕ → ℕ → ℝ≥0∞) (queries checks : ℕ) : ℝ≥0∞ := error (queries + 1) checks + soundnessError (queries + 1) + collisionError queries
end

variable {setup : Setup} {root : Bond.Root}
theorem rootExtractor_iff {commitment log rows} : rootExtractor root commitment log = some rows ↔ rowsOfRoot root commitment log = some rows.1 :=
  ⟨fun m => let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 m; a.trans (congrArg some ((rows_clip a).symm.trans (congrArg (·.1) e))), fun m => Option.map_eq_some_iff.2 ⟨_, m, Subtype.ext rows.2⟩⟩
theorem Proof.binds_of {A B C : Type} {commit : A → C → _} {e e' ε} (w : B → A) (found : ∀ c log x, e c log = some (w x) → e' c log = some x) (k : Binds commit e ε) : Binds (fun x => commit (w x)) e' ε := fun sample =>
  Among.binds (B := ⟨B, Unit, fun _ => (), C, Unit, fun _ _ => none, sample, fun x => commit (w x), fun _ _ _ _ => .done (), fun _ _ _ _ => .done false⟩) (A := ⟨A, Unit, fun _ => (), C, Unit, fun _ _ => none, sample, commit, fun _ _ _ _ => .done (), fun _ _ _ _ => .done false⟩) w id (fun _ _ => rfl) found (k sample)
/-- **The root binds**, for each setup or room whose twin's texts pass. -/
theorem rootBinds (taken : TakesRoot setup root) : Binds (commitRoot setup root) (rootExtractor root) soundnessError := by
  obtain ⟨_, second, ⟨-, binds⟩, -, reads⟩ := rootsBind root false taken
  have := Proof.binds_of (e' := rootExtractor root) (fun x : RootRows root => (⟨x.1, x.2, trivial⟩ : (rootKernel setup root).Bare)) (fun c l x m =>
    let ⟨_, a, e⟩ := reads c l _ m; rootExtractor_iff.2 (a.trans (congrArg some (e.trans (rows_clip a)).symm))) binds
  unfold commitRoot; exact this
/-- Rows that are equal by the twin's pairs are the weights'. -/
theorem ofTheRoot_ofEqual (taken : TakesRoot setup root) {weights : setup.Weights} {rows} (equal : Bond.Equal root.pairs weights.1 rows) : OfTheRoot setup root rows weights :=
  let ⟨t, all, word⟩ := of_decide_eq_true (Root.vouched (Proof.owed setup) taken).2.2
  ⟨t, fun d => carries_ok equal (each all rfl d), fun n => congrArg ZMod.val (terms_ok equal (word.resolve_left n) ok_zero)⟩
theorem Proof.framed (taken : TakesRoot setup root) : root.framed setup.schedules setup.layout := (of_decide_eq_true (Root.vouched (Proof.owed setup) taken).2.2).1
/-- Two roots with one frame, whose digest doesn't collide. -/
def OneRoot (setup other : Setup) (root root' : Bond.Root) : Prop := root.papers.guard.frame = root'.papers.guard.frame ∧
  let a := root.bytes setup.schedules setup.layout; let b := root'.bytes other.schedules other.layout; hexDigest a = hexDigest b → a = b
variable {other : Setup} {root' : Bond.Root}
/-- They have one extractor. -/
theorem OneRoot.rows (one : OneRoot setup other root root') (taken : TakesRoot setup root) (taken' : TakesRoot other root') : rowsOfRoot root = rowsOfRoot root' :=
  (Rooted.laid_same (Proof.framed taken) (Proof.framed taken') one.1 one.2).1
/-- Under one reading of the weights too, a vector is the root's in both setups or in none. -/
theorem OneRoot.carries (one : OneRoot setup other root root') (taken : TakesRoot other root') (read : reading setup.schedules setup.layout false = reading other.schedules other.layout false)
    {rows} {weights : setup.Weights} {weights' : other.Weights} (same : weights.1 = weights'.1) (of : OfTheRoot setup root rows weights) : OfTheRoot other root' rows weights' := by
  obtain ⟨-, o, word⟩ := Rooted.laid_same of.1 (Proof.framed taken) one.1 one.2
  obtain ⟨⟨-, -, -, -, u, v⟩, -⟩ := Layout.bytes_apart read; simp only [Bool.false_eq_true, if_false] at u v
  have at' (L : Layout) (d) : (L.only .weight).getD d [] = (L.laid.getD d []).filter (·.n.kind = .weight) := by
    rw [Layout.only, show [] = List.filter (fun x : Entry => x.n.kind = .weight) [] from rfl, List.getD_map]; rfl
  have cut {L L' : Layout} (e : L.only .weight = L'.only .weight) (d) (σ : Leaves (ZMod HashCore.F128.p128)) {n : Spec.Nm} (k : n.kind = .weight) : Bridge.read (L.laid.getD d []) σ n = Bridge.read (L'.laid.getD d []) σ n := by
    have f (E : List Entry) : (E.filter (·.n.kind = .weight)).find? (·.n = n) = E.find? (·.n = n) := by
      rw [List.find?_filter]; congr 1; funext x; by_cases z : x.n = n <;> simp [z, k]
    funext l; rw [Bridge.read, Bridge.read, ← f, ← at', e, at', f]
  refine ⟨Proof.framed taken, fun d y m k => ?_, fun n => ?_⟩
  · have m' : y ∈ root.layout.laid.getD d [] := List.mem_of_mem_filter (at' _ d ▸ o ▸ (at' _ d).symm ▸ List.mem_filter.2 ⟨m, decide_eq_true k⟩)
    rw [← same, ← cut u d _ k, ← cut o d _ k]; exact of.2.1 d y m' k
  · rw [← same, Layout.branch, ← v trivial, Layout.branch, ← word]; exact of.2.2 (word ▸ n)
theorem Proof.read_root (one : OneRoot setup other root root') (named : ¬root.alone) {rows} {weights : setup.Weights} {weights' : other.Weights} (a : OfTheRoot setup root rows weights) (b : OfTheRoot other root' rows weights') :
    drawing setup.schedules.terms.toManner setup.layout.lineup = drawing other.schedules.terms.toManner other.layout.lineup ∧ setup.layout.laid.length = other.layout.laid.length ∧
    setup.layout.branch weights.1 = other.layout.branch weights'.1 ∧ weights.tensors = weights'.tensors := by
  have named' : ¬root'.alone := by rwa [Bond.Root.alone, ← one.1]
  have x := Rooted.whole a named; have y := Rooted.whole b named'
  have e := one.2 ((of_decide_eq_true a.1).1.symm.trans (one.1 ▸ (of_decide_eq_true b.1).1))
  rw [Bond.Root.bytes, Bond.Root.bytes, if_neg named, if_neg named'] at e
  obtain ⟨⟨-, -, -, -, o, word⟩, u⟩ := Layout.bytes_apart e
  have same : root.layout.branch rows = root'.layout.branch rows := by rw [Layout.branch, word rfl]; rfl
  exact ⟨u, x.3.trans (.trans (by simpa [Layout.only] using congrArg List.length o) y.3.symm), x.4.trans (same.trans y.4.symm),
    x.5.trans (.trans (by rw [Layout.at, Layout.at, same]; exact tensors_only o ..) y.5.symm)⟩
theorem Proof.oneVector {A B : PublicFiles} (frame : A.schedules.guard.frame = B.schedules.guard.frame) (read : reading A.schedules A.layout true = reading B.schedules B.layout true) {c log} :
    ∀ s ∈ A.safeguardExtractor c log, ∀ t ∈ B.safeguardExtractor c log, s.1 = t.1 := fun s a t b => by
  obtain ⟨x, i, e⟩ := (reads A.schedules A.meaning A.kernel.bareKinds id).2 c log s a; obtain ⟨y, j, f⟩ := (reads B.schedules B.meaning B.kernel.bareKinds id).2 c log t b
  obtain ⟨⟨s1, s2, s3, -⟩, s4⟩ := Layout.bytes_apart read
  rw [Rooted.rows_same frame s1 s2 s3] at i; cases Option.mem_unique i j
  exact e.trans (.trans (congrArg (clip · x) (show A.schedules.pair.bare = B.schedules.pair.bare from congrArg₂ ([·, ·]) (congrArg₂ (fun (C : Code) t => C.len - t - 1) s1 s3) (congrArg₂ (· - · - 1) s2 (asked_inj s4).2))) f.symm)
theorem Proof.fullAt (u : drawing setup.schedules.terms.toManner setup.layout.lineup = drawing other.schedules.terms.toManner other.layout.lineup) (n : setup.layout.laid.length = other.layout.laid.length)
    {weights : setup.Weights} {weights' : other.Weights} (br : setup.layout.branch weights.1 = other.layout.branch weights'.1) (read : reading setup.schedules setup.layout true = reading other.schedules other.layout true)
    {safeguard : setup.Safeguard} {safeguard' : other.Safeguard} (st : safeguard.tensors weights = safeguard'.tensors weights') (whole : setup.IsWholeVerdict weights safeguard = other.IsWholeVerdict weights' safeguard') (ending : setup.ending = other.ending) :
    setup.classifier = other.classifier ∧ setup.IsFullVerdict weights safeguard = other.IsFullVerdict weights' safeguard' := by
  obtain ⟨-, q⟩ := Layout.bytes_apart read
  simp only [if_true] at q; replace q := (asked_inj q).1
  replace u := drawing_core u ending
  have c : setup.classifier = other.classifier := by rw [Proof.classifier_eq, Proof.classifier_eq]; exact congrArg (·.prompted) q
  let f (P : Player) := (P.ends.many, P.ends.flags, P.ends.number, P.ends.question, P.ends.differs)
  have k {x B q} : (setup.layout.lineup.members x B q).map f = (other.layout.lineup.members x B q).map f := by
    revert u; rcases setup.layout.lineup with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rcases other.layout.lineup with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rintro ⟨⟩ <;> rfl
  have h : (other.layout.members (Bridge.unshared setup.schedules setup.layout) setup.schedules.terms.toManner).map f = (pair other.schedules other.layout).map f := by rw [q]; exact Lineup.map_members _
  have a : weights.function.map f = weights'.function.map f := by
    unfold PublicFiles.Weights.function PublicFiles.functions
    rw [br, ← List.getElem?_map, ← List.getElem?_map, ← h, pair, pairAt, Setup.members, n]; exact congrArg (·[_]?) k
  refine ⟨c, ?_⟩; unfold PublicFiles.IsFullVerdict PublicFiles.IsWholeVerdict at *; rw [c]
  generalize weights.function = A, weights'.function = B at a whole; cases A <;> cases B <;> try cases a
  · simp
  rename_i P P'; simp only [Option.map, Option.some.injEq, Prod.mk.injEq, f, Option.mem_def, exists_eq_left'] at a whole ⊢
  have e (p r v) := congrFun₃ whole p r v
  cases other.classifier; · exact whole
  funext p r v; rw [st] at e; simp only [Behind.sense, Option.elim, Behind.ninth, Behind.marked, e, a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2, st]
theorem Proof.verdictsAt (u : drawing setup.schedules.terms.toManner setup.layout.lineup = drawing other.schedules.terms.toManner other.layout.lineup) (n : setup.layout.laid.length = other.layout.laid.length)
    {weights : setup.Weights} {weights' : other.Weights} (br : setup.layout.branch weights.1 = other.layout.branch weights'.1) (wt : weights.tensors = weights'.tensors) {prompt output} (taken : setup.WellFormed prompt output ∧ other.WellFormed prompt output)
    (read : reading setup.schedules setup.layout true = reading other.schedules other.layout true) (mark : setup.schedules.terms.marked ∨ setup.longest = other.longest) {safeguard : setup.Safeguard} {safeguard' : other.Safeguard} (same : safeguard.1 = safeguard'.1) (ending : setup.ending = other.ending) :
    setup.IsWholeVerdict weights safeguard = other.IsWholeVerdict weights' safeguard' ∧ setup.classifier = other.classifier ∧ setup.IsFullVerdict weights safeguard = other.IsFullVerdict weights' safeguard' := by
  obtain ⟨⟨-, -, -, -, o, -⟩, q⟩ := Layout.bytes_apart read
  simp only [if_true] at o q
  have st : safeguard.tensors weights = safeguard'.tensors weights' := by rw [PublicFiles.Safeguard.tensors, Layout.at, tensors_only o, br, same]; rfl
  have whole := (Proof.tensorsFix setup other u n _ _ br wt _ _ taken ending).2 (asked_inj q).1 mark _ _ st
  exact ⟨whole, fullAt u n br read st whole ending⟩
theorem Proof.viewed (named : ¬root.alone) {rows} {weights : setup.Weights} (a : OfTheRoot setup root rows weights) : reading (root.named setup.schedules) (root.read setup.layout) false = root.bytes setup.schedules setup.layout := by
  have o : (root.read setup.layout).only .weight = root.layout.only .weight := (Rooted.only_mixed (v := .guard) (by decide) (Rooted.whole a named).3 _).2
  rw [Bond.Root.bytes, if_neg named]; simp only [reading, Setup.reading, Layout.bytes, Bool.false_eq_true, if_false, o]; rfl
/-- Both or neither are of the function for long requests in bf16. -/
abbrev OneFunction (setup other : PublicFiles) : Prop := setup.ending = other.ending
/-- **Statement 7 under a root that names its function.** Weights of the same rows have one branch and the same tensors, in any setups, with any commitments of their own. With OneFunction they have one function and one relation.
Under one frame of the safeguard too, a commitment gives one safeguard, and whole verdicts agree (with marks, or at equal lengths), also a classifier's bit. -/
theorem rootFixesTheClaims (one : OneRoot setup other root root') (named : ¬root.alone) {rows} {weights : setup.Weights} {weights' : other.Weights} (a : OfTheRoot setup root rows weights) (b : OfTheRoot other root' rows weights') :
    (setup.layout.branch weights.1 = other.layout.branch weights'.1 ∧ weights.tensors = weights'.tensors) ∧ (OneFunction setup other →
    (setup.nextToken weights = other.nextToken weights' ∧ weights.function.map (·.logits weights.tensors) = weights'.function.map (·.logits weights'.tensors)) ∧
    ∀ prompt output, setup.WellFormed prompt output ∧ other.WellFormed prompt output → (setup.ValidOutput weights prompt output ↔ other.ValidOutput weights' prompt output) ∧
    (setup.schedules.guard.frame = other.schedules.guard.frame → (let x := reading setup.schedules setup.layout true; let y := reading other.schedules other.layout true; hexDigest x = hexDigest y → x = y) →
      (∀ commitment log, ∀ safeguard ∈ setup.safeguardExtractor commitment log, ∀ safeguard' ∈ other.safeguardExtractor commitment log, safeguard.1 = safeguard'.1) ∧
      (setup.schedules.terms.marked ∨ setup.longest = other.longest → ∀ (safeguard : setup.Safeguard) (safeguard' : other.Safeguard), safeguard.1 = safeguard'.1 →
        setup.IsWholeVerdict weights safeguard = other.IsWholeVerdict weights' safeguard' ∧ setup.classifier = other.classifier ∧ setup.IsFullVerdict weights safeguard = other.IsFullVerdict weights' safeguard'))) := by
  obtain ⟨u, n, br, wt⟩ := Proof.read_root one named a b
  have named' : ¬root'.alone := by rwa [Bond.Root.alone, ← one.1]
  refine ⟨⟨br, wt⟩, fun far => ⟨?_, fun p o taken => ⟨(Proof.tensorsFix setup other u n _ _ br wt _ _ taken far).1, fun g apart => ?_⟩⟩⟩
  · have x := (Rooted.whole a named).means (Proof.tie setup); have y := (Rooted.whole b named').means (Proof.tie other)
    have k := (Cards.fixed_read setup.kernel.bareKinds id ((Proof.viewed named a).trans ((one.2 ((of_decide_eq_true a.1).1.symm.trans (one.1 ▸ (of_decide_eq_true b.1).1))).trans (Proof.viewed named' b).symm)) one.1 far).1
    refine ⟨(x.2.2.1 _).trans ((congrFun k.2.2.2.1 rows).trans (y.2.2.1 _).symm), ?_⟩
    have := congrArg (Option.map (·.2)) (x.2.1.trans ((k.2.2.1 rows).trans y.2.1.symm))
    simp only [Cards.logits, Option.map_map] at this; exact this
  have read := apart (tied_eq (Proof.tie setup) (Proof.tie other) true g)
  exact ⟨fun _ _ => Proof.oneVector g read, fun mark _ _ e => Proof.verdictsAt u n br wt taken read mark e far⟩

/-! ## 1 and 3 -/

theorem Proof.steady (files : PublicFiles) {c l l'} (same : rowsOf files.schedules.guard c l = rowsOf files.schedules.guard c l') : files.safeguardExtractor c l = files.safeguardExtractor c l' := by
  have k l : files.safeguardExtractor c l = (rowsOf files.schedules.guard c l).bind fun x => let s := clip files.schedules.pair.bare x
      if h : clip files.schedules.pair.bare s = s ∧ files.meaning.Shaped s then some ⟨s, h⟩ else none := by
    rw [Bond.rowsOf, Committed.extractor, Option.bind_assoc]; rfl
  rw [k, k, same]
theorem Proof.still' (files : PublicFiles) : Stable (rowsOfRoot root) (fun c l => some (files.safeguardExtractor c l)) collisionError := stable_of (rows_stable _ files.schedules.guard) fun _ _ _ => steady files
theorem Proof.unwrap {R S} {r : Bond.Reader R} {g : Bond.Reader S} {δ} (k : Stable r (fun c l => some (g c l)) δ) : Stable r g δ := fun _ _ told a b m n ha hb => by
  refine le_trans (MeasureTheory.lintegral_mono fun _ => ?_) (k _ _ told a b m n ha hb)
  exact (PMF.toOuterMeasure _).mono fun _ k y => k ⟨y.1, Option.some.inj y.2⟩
end KL.Final
