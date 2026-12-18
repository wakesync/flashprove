-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IopOnceOurs.lean: our one-time proofs with their indexes are such oracle proofs, sound round by round, and the verifier under all keys is the compiler's output. -/
import KL.IopOnceCompiled
import KL.IopIndexedSound
noncomputable section
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference Paths
open scoped ENNReal NNRat Classical
/-- No step sends or queries the seal's name. -/
def Ops.Spares : Ops → Prop
  | .reject | .check _ => True
  | .commit id _ _ o => id ≠ dom ∧ o.Spares
  | .query _ f _ _ _ _ o => f ≠ dom ∧ o.Spares
  | .draw _ _ _ o | .send _ _ o | .define _ _ _ o | .ghost _ _ o | .routine _ _ o => o.Spares
theorem Ops.Spares.avoids {p} [Big p] {G : Ground p} {α} {out : Leaves (ZMod p) → Coins (ZMod p) → α} : ∀ {o : Ops} {σ ρ}, o.Spares → (o.verifier G out σ ρ).Avoids dom := by
  intro o; induction o <;> intro σ ρ s
  case reject => trivial
  case check => unfold Ops.verifier; split <;> trivial
  case commit ih => exact ⟨s.1, ih s.2⟩
  case query ih => exact ⟨fun m => s.1 (List.mem_singleton.1 m).symm, fun _ => ih s.2⟩
  all_goals rename_i ih; first | exact ih s | exact fun _ => ih s
theorem opsOf_spares {cfg} : ∀ {ms z}, Apart z → (opsOf cfg ms z).Spares
  | [], z, _ => by unfold opsOf; split <;> trivial
  | m :: ms, z, a => by
    unfold opsOf; split; · trivial
    rename_i y h; have ih := @opsOf_spares cfg ms y (step_apart cfg h a)
    cases m
    case define => simp only [Move.ops]; split <;> exact ih
    case ghost => simp only [Move.ops]; cases Fact.told .. <;> exact ih
    case commit =>
      simp only [step] at h; split at h; swap; · cases h
      obtain ⟨y, h, -⟩ := Option.map_eq_some_iff.1 h; exact ⟨(fix_apart h a).2.1, ih⟩
    case query =>
      simp only [step] at h; split at h; swap; · cases h
      rename_i c; exact ⟨fun m => a.2 (m ▸ c.1), ih⟩
    all_goals exact ih
theorem Public.later_spares {n rows} : ∀ {o hot clear o'}, Public.later n rows o hot clear = some o' → o.Spares → o'.Spares := by
  intro o; induction o <;> intro hot clear o' e s <;> simp only [Public.later, Option.ite_none_left_eq_some, Option.map_eq_some_iff, Option.some.injEq] at e
  case reject => exact e ▸ s
  case check => exact e ▸ s
  case define ih =>
    obtain ⟨-, e⟩ := e
    split at e; swap
    · replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e; exact (ih e s :)
    split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at e
    obtain ⟨-, _, e, rfl⟩ := e; exact ⟨by decide, ih e s⟩
  all_goals rename_i ih; obtain ⟨-, _, e, rfl⟩ := e; first | exact (ih e s :) | exact ⟨s.1, ih e s.2⟩
theorem Public.keyed_spares {n rows ans} : ∀ {o o'}, Public.keyed n rows ans o = some o' → o.Spares → o'.Spares := by
  intro o; induction o <;> intro o' e s <;> simp only [Public.keyed, reduceCtorEq] at e
  rename_i ih
  split at e
  · split at e <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, reduceCtorEq] at e
    obtain ⟨-, _, e, rfl⟩ := e; exact (later_spares e s :)
  · replace e := Option.map_eq_some_iff.1 e; obtain ⟨_, e, rfl⟩ := e; exact (ih e s :)
variable {p : ℕ} [Big p]
namespace System
variable (A : System p)
/-- The keyed one-time verifier from these leaves. -/
def keyedOnce (answers : Bytes) (second : Bool) (point answer : Bytes) : Iop.Verifier ℕ Bytes := let rows := A.onceSizes.2.2
  (Public.keyed A.onceSizes.1 rows (fun x y => number ((answers.drop (16 * (x * rows + y))).take 16)) (A.onceSteps second)).elim .reject fun steps =>
    steps.verifier A.toGround (fun σ _ => A.index (A.offline second) σ) (A.seen false A.onceData (samplePoints p point) (readLeaf [1, A.rows - 1] answer)) 0
theorem onceFrom_eq (sealed second point answer) : A.onceFrom sealed second (A.seen false A.onceData (samplePoints p point) (readLeaf [1, A.rows - 1] answer)) = (A.keyedOnce (sealed.drop 64) second point answer).dress (A.layoutOf false (A.offline second).moves) 0 0 0 := by
  have e : answersIn A.onceSizes.2.2 sealed = fun x y => (number (((sealed.drop 64).drop (16 * (x * A.onceSizes.2.2 + y))).take 16) : ℤ) := funext₂ fun _ _ => by rw [answersIn, List.drop_drop]
  rw [onceFrom, keyedOnce, e]; cases Public.keyed .. <;> rfl
theorem rounds_of {Z} (X : Iop.Scheme ℕ Z) {B : Iop.SchemeLayout ℕ} (e : B.sealName = dom ∧ B.proof = A.schemeLayout.proof) (s o) : (∀ l, X.proof l s = A.scheme.proof l s → X.rounds B l s o = A.scheme.rounds A.schemeLayout l s o) ∧
    ∀ sealed, X.proof false s = A.keyedOnce (List.drop 64 sealed) → (X.dress B).rounds s o = A.onceRounds sealed o := by
  have n : A.schemeLayout.sealName = dom := rfl
  have y b : A.schemeLayout.proof false b = A.layoutOf false (A.offline b).moves := rfl
  refine ⟨fun l k => by simp only [Iop.Scheme.rounds, e.1, e.2, k, n], fun sealed k => ?_⟩
  show ite _ (Iop.Scheme.rounds _ B false s o) _ = _
  simp only [onceRounds, Iop.Scheme.rounds, onceFrom_eq, e.1, e.2, k, y]
theorem layout_tagged (t) : (A.tagged t).schemeLayout.proof = A.schemeLayout.proof := by simp only [schemeLayout, layoutOf, Programs.tossesOf]; rfl
theorem keyedOnce_avoids (answers second point answer) : (A.keyedOnce answers second point answer).Avoids dom := by
  unfold keyedOnce; dsimp only; cases e : Public.keyed ..; · trivial
  exact (Public.keyed_spares e (opsOf_spares ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩)).avoids
/-- **The index of a one-time program.** The data may follow the string: R gives the system at each. -/
def indexOnce (R : List Bytes → System p) : OnceIndex ℕ := let rows := A.onceSizes.2.2
  { name := indexWord, size := ⟨A.onceSizes.1, 16 * rows⟩, word := column rows (A.onceIndex [] indexWord), answerLength := 32 * rows, answers sample := writeLeaf [1, rows - 1] (A.onceIndex sample indexAns)
    True sample answers := answers.length = 32 * rows ∧ readLeaf [1, rows - 1] answers = A.onceIndex sample indexAns
    direct tag linking string := ((R string).tagged tag.1).scheme.proof linking string, keyed tag answers string := ((R string).tagged tag.1).keyedOnce answers }
theorem index_proof (R) {Z} (X : Iop.Scheme ℕ Z) (tag : Tag) (s) : (∀ l, ((A.indexOnce R).held X tag).proof l s = ((R s).tagged tag.1).scheme.proof l s) ∧ ∀ a, ((A.indexOnce R).under X tag a).proof false s = ((R s).tagged tag.1).keyedOnce a := by
  refine ⟨fun l => ?_, fun a => ?_⟩
  · cases l <;> simp only [Iop.Scheme.proof, OnceIndex.held, indexOnce, if_true, Bool.false_eq_true, if_false]
  · simp only [Iop.Scheme.proof, OnceIndex.under, indexOnce, Bool.false_eq_true, if_false]
variable {A}
theorem ties_once (F : A.FormedOnce) (yes : A.accepts) (one : A.OneSetting) (forcing : A.Forcing) (far : Certified A.toGround A.certs) (word point answer other second) (apart : A.scheme.Separates word point) {claim : Bytes → Prop} {answers : Bytes} {own : Oracle}
    (holds : own.length = A.onceSizes.1) (true' : readLeaf [1, A.onceSizes.2.2 - 1] answers = A.onceAnswers A.points) (near : ∀ q ∈ A.once.near, Public.Near A.pt (oracleLeaf A.onceSizes.1 A.onceSizes.2.2 own - A.onceWord) A.points q.1 q.2)
    (h : ∀ index, let w := A.load word (readLeaf [1, A.rows - 1] answer) (samplePoints p point) false; A.Format w → A.Fixes index other w → claim index) :
    (A.keyedOnce answers second point answer).Enforces claim [(given, word), (indexWord, own)] (A.errors.model false second) := by
  have cut : (List.replicate 64 0 ++ answers).drop 64 = answers := List.drop_left' (List.length_replicate ..)
  have k := F.enforces (sealed := List.replicate 64 0 ++ answers) (cut.symm ▸ true') holds second point answer (os := [(given, word)]) (by simp [given, indexWord]) (F.once_enforces (sealed := List.replicate 64 0 ++ answers) yes far one forcing (cut.symm ▸ true') holds near second answer other apart h)
  rwa [onceFrom_eq, cut, Iop.Proof.enforcesDressed fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj] at k
end System
namespace Guarded
variable (S : Guarded p) (front : ℕ) (frame : Bytes) (frames : Bool → Bytes)
/-- **The indexes of our one-time proofs**, and their layout. -/
def onces : (S.indexed front).Onces := fun guard => if S.hasIndex guard then some ((S.stack guard).indexOnce (S.stackAt guard)) else none
def onceLayout : IndexedIop.OnceLayout S.Mode := ⟨fun guard => ⟨(.whole, false), frames guard, fun tag => (S.stack guard).bound ++ tag.1 ++ (S.stack guard).frame⟩, fun _ => S.ownLength⟩
theorem layout_at (g s) : (S.stackAt g s).schemeLayout.proof = (S.stack g).schemeLayout.proof := by cases g; exacts [rfl, by simp only [System.schemeLayout, System.layoutOf, Programs.tossesOf]; rfl]
theorem rounds_at (g) {Z} (X : Iop.Scheme ℕ Z) {B : Iop.SchemeLayout ℕ} (e : B.sealName = dom ∧ B.proof = (S.stack g).schemeLayout.proof) (tag : Tag) (s o) : let J := (S.stack g).indexOnce (S.stackAt g); let A := (S.stackAt g s).tagged tag.1
    (∀ l, (J.held X tag).rounds B l s o = A.scheme.rounds A.schemeLayout l s o) ∧ ∀ sealed, ((J.under X tag (sealed.drop 64)).dress B).rounds s o = A.onceRounds sealed o := by
  intro J A
  have k := A.rounds_of (B := B) (Z := Z) (e := ⟨e.1, e.2.trans (((S.stackAt g s).layout_tagged _).trans (S.layout_at g s)).symm⟩) (s := s) (o := o)
  exact ⟨fun l => (k _).1 l ((System.index_proof ..).1 l), fun sealed => (k _).2 sealed ((System.index_proof ..).2 _)⟩
/-- **The verifier under all keys is the compiler's.** -/
theorem onces_eq (U : ServiceTypes) (proof : U.Package → ProofFiles) : (S.onces front).outer (S.indexedLayout front frame) (S.onceLayout frames) U proof = S.outer frames front frame U proof := by
  let O := S.onces front; let L := S.indexedLayout front frame; let D := S.onceLayout frames
  have l g : O.stampLength g = S.stampLength g := by unfold IndexedIop.Onces.stampLength stampLength; simp only [O, onces]; split <;> rfl
  have a n g : O.stampAt n g = S.stampAt n g := by funext z; simp only [IndexedIop.Onces.stampAt, stampAt, l]
  have k t : O.keysAt L D t = (S.onceKey false (t false), S.onceKey true (t true)) := by
    refine Prod.ext ?_ ?_ <;> simp only [IndexedIop.Onces.keysAt, O, onces, onceKey] <;> split <;> try exact Option.map_none ..
    all_goals exact congrArg some (congrArg₂ (Paths.Once.mk _ _ _ _) (funext₂ fun s o => (S.rounds_at _ _ (by exact ⟨rfl, rfl⟩) _ s o).2 _) (funext₂ fun s o => (S.rounds_at _ _ (by exact ⟨rfl, rfl⟩) _ s o).1 _))
  have t g z : O.takeAt D g z = S.takeOnce frames g z := by
    simp only [IndexedIop.Onces.takeAt, O, onces, takeOnce]; split; swap; · rfl
    unfold System.unsealsOnce; rw [Option.elim_some]; unfold OnceIndex.take
    by_cases long : 64 ≤ z.2.length
    · have e : (z.2.drop 64).length = 32 * (S.stack g).onceSizes.2.2 ↔ z.2.length = 64 + 32 * (S.stack g).onceSizes.2.2 := by rw [List.length_drop]; omega
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
      congr 1; exact propext (and_congr_right' (and_congr_left' e))
    · simp only [_root_.guard, if_neg long]; rfl
  have m g : O.makeAt D g = S.makeOne frames g := by simp only [IndexedIop.Onces.makeAt, O, onces, makeOne]; split <;> rfl
  have q x g : O.packed x g = S.stampsOf x g := by simp only [IndexedIop.Onces.packed, O, onces, stampsOf]; split <;> rfl
  have d x g : (O.outer L D U proof).direct x g = S.directOf x g := by
    cases g <;> simp only [IndexedIop.Onces.outer, O, onces, directOf, cond_true, cond_false] <;> split <;> try exact Option.map_none ..
    all_goals exact congrArg some (congrArg₂ (Direct.mk _) (funext₂ fun s o => congrArg (ite _ · _) ((S.rounds_at _ _ (by exact ⟨rfl, rfl⟩) _ s o).1 false)) (funext₂ fun s o => (S.rounds_at _ _ (by exact ⟨rfl, rfl⟩) _ s o).1 _))
  unfold IndexedIop.Onces.outer outer at *
  congr 1
  · exact (S.indexed_eq front frame U proof).2.2
  · funext _ z; exact (k _).trans (congrArg₂ Prod.mk (congrArg _ (congrFun (a _ _) z)) (congrArg _ (congrFun (a _ _) z)))
  · funext _ z; unfold takePacked; simp only [← l, ← t, ← a]; rfl
  · unfold makeOnce; simp only [← m]; rfl
  · funext _ _ _; simp only [← q]; rfl
  · funext x; exact k _
  · exact funext₂ d
variable {S} (F : S.FormedOnce)
include F
theorem FormedOnce.alike (g s) (has : S.hasIndex g) (tag : Tag) : let A := S.stack g; let B := (S.stackAt g s).tagged tag.1
    B.FormedOnce ∧ B.onceSizes = A.onceSizes ∧ B.onceWord = A.onceWord ∧ B.onceAnswers B.points = A.onceIndex (IndexedIop.sample tag) indexAns ∧ B.points = readLeaf [1] (IndexedIop.sample tag) := by
  intro A B
  obtain ⟨G, rows⟩ := F.at g s has
  have sz : B.onceSizes = A.onceSizes := by cases g <;> rfl
  have r : B.onceRows = A.onceRows := (G.rows_tagged _).trans rows
  have pts : B.points = readLeaf [1] (IndexedIop.sample tag) := System.points_tagged _ tag.2
  exact ⟨G.tagged _, sz, by simp only [System.onceWord, sz, r]; cases g <;> rfl, by rw [((F.1 g has).onceAt _).2, pts]; simp only [System.onceAnswers, sz, r]; rfl, pts⟩
theorem FormedOnce.inlinesOne (g) (has : S.hasIndex g) {Z} (s : Iop.Scheme ℕ Z) (name : s.word.1 = given) : ((S.stack g).indexOnce (S.stackAt g)).Inlines s := by
  have pos := (F.1 g has).positive.2.2.2
  have cut (a : Bytes) : (List.replicate 64 0 ++ a).drop 64 = a := List.drop_left' List.length_replicate
  refine ⟨name ▸ (show given ≠ indexWord by decide), fun _ => column_length pos _ _, fun z => ⟨?_, ?_⟩, fun _ _ k => k.1, fun t a x b y z => ?_, fun t a x b y z k => ?_⟩
  · show (writeLeaf _ _).length = _; rw [writeLeaf_length]; simp [volume]; omega
  · show readLeaf _ (writeLeaf _ _) = _; rw [readLeaf_writeLeaf, ((F.1 g has).onceAt _).2]; exact clip_clip ..
  · obtain ⟨G, sz, -⟩ := F.alike g x has t
    have k := (G.calm (List.replicate 64 0 ++ a) b (((S.stackAt g x).tagged t.1).seen false ((S.stackAt g x).tagged t.1).onceData (samplePoints p y) (readLeaf [1, ((S.stackAt g x).tagged t.1).rows - 1] z))).1
    rw [System.onceFrom_eq, cut, sz] at k; exact IndexedIop.Proof.reads_of_calm _ k
  obtain ⟨G, sz, w, ans, -⟩ := F.alike g x has t
  have e := G.inlined (sealed := List.replicate 64 0 ++ a) (E := 0) (g := column (S.stack g).onceSizes.2.2 ((S.stack g).onceIndex [] indexWord)) (by rw [cut, sz, ans]; exact k.2) (fun i _ j c => by
    rw [((F.1 g has).onceAt _).1, ← w, ← sz, column, readLeaf_writeLeaf, clip_in _ (In.single (by omega))]; exact (add_zero _).symm) b y z
  rw [G.near_zero, update_eq_self_iff.2 (G.start ..).2.symm, System.onceFrom_eq, cut, inline_dress _ _ (fun _ => rfl) _ 0 0 0 0] at e
  exact (IndexedIop.Proof.undress_dress ..).symm.trans ((congrArg IndexedIop.Proof.undress e).trans (IndexedIop.Proof.undress_dress ..))
theorem FormedOnce.inlines : (S.onces front).Inlines ∧ (S.onces front).Plain (S.indexedLayout front frame) (S.onceLayout frames) := by
  have one g : ∀ J ∈ S.onces front g, S.hasIndex g ∧ J = (S.stack g).indexOnce (S.stackAt g) := fun J m => let k := Option.ite_none_right_eq_some.1 m; ⟨k.1, (Option.some.inj k.2).symm⟩
  refine ⟨⟨fun J m => ?_, fun J m => ?_⟩, fun J m => ?_, fun J m => ?_, fun _ _ _ _ k => congrArg (64 + ·) k.1⟩ <;> obtain ⟨has, rfl⟩ := one _ J m
  exacts [F.inlinesOne _ has _ rfl, F.inlinesOne _ has _ rfl, ⟨show dom ≠ indexWord ∧ dom ≠ given by decide, fun _ _ => rfl, ⟨8 * _, by show 16 * _ = _; ring⟩, rfl⟩, ⟨show dom ≠ indexWord ∧ dom ≠ given by decide, fun _ _ => rfl, ⟨8 * _, by show 16 * _ = _; ring⟩, rfl⟩]
variable {round total : ℚ≥0} (c : S.Vouched round total) (G : S.Formed) {string : ℝ≥0∞} (rare : chance (List.range S.index.counts.sum) (¬ S.Far ·) ≤ string) {claim : S.Mode → S.model.Weights → List Token → List Token → Prop} {right : S.Mode → S.model.Weights → S.Bare → List Token → List Token → ℕ → Prop}
  (gives : ∀ mode w prompt output, (S.relation w mode prompt output → claim mode w prompt output) ∧ ∀ s v, S.IsRight mode w.1 s.1 prompt output v → right mode w s prompt output v)
omit F in
theorem onces_is {g} {J} (m : J ∈ S.onces front g) : S.hasIndex g ∧ J = (S.stack g).indexOnce (S.stackAt g) := let k := Option.ite_none_right_eq_some.1 m; ⟨k.1, (Option.some.inj k.2).symm⟩
include c in
theorem FormedOnce.tiesOne (g) (has : S.hasIndex g) (s tag) (word point answer other second) : let B := (S.stackAt g s).tagged (tag : Tag).1; let J := (S.stack g).indexOnce (S.stackAt g); let w := B.load word (readLeaf [1, B.rows - 1] answer) (samplePoints p point) false
    B.scheme.Separates word point → ∀ claim : Bytes → Prop, ((∀ index, B.Format w → B.Fixes index other w → claim index) → ∀ answers own, J.size.Holds own → J.True (IndexedIop.sample tag) answers → (S.stackAt g s).PartedOnce own (IndexedIop.sample tag) →
      (J.keyed tag answers s second point answer).Enforces claim [(given, word), (indexWord, own)] (B.errors.model false second)) ∧
    ((∀ index, B.Fixes index other w → claim index) → (J.direct tag true s second point answer).Enforces claim [(given, word)] (B.errors.model true second)) := by
  intro B J w apart claim
  have c' := c.onceTagged fun _ => tag.1
  obtain ⟨K, sz, wd, ans, pts⟩ := F.alike g s has tag
  obtain ⟨yes, one, forcing, far⟩ : B.accepts ∧ B.OneSetting ∧ B.Forcing ∧ Certified B.toGround B.certs := by
    cases g
    · exact ⟨(sides c'.passes).1, ⟨(c'.settled s).1.1, nofun⟩, ⟨(c'.forces s).1.1, nofun⟩, c'.distance.1⟩
    · exact ⟨(sides c'.passes).2, (c'.settled s).2, (c'.forces s).2.1, c'.distance.1⟩
  refine ⟨fun h answers own holds true' near => System.ties_once K yes one forcing far word point answer other second apart (holds.1.trans (congrArg (·.1) sz.symm)) (by rw [ans, sz]; exact true'.2) (fun q m => ?_) h,
    fun h => System.once_enforces yes far one forcing ((of_decide_eq_true yes).2.2.2.2.2 second).2.2.2.1 answer other apart fun index _ b => h index b⟩
  have e : (S.stackAt g s).onceWord = B.onceWord := by simp only [System.onceWord, B, (F.at g s has).1.rows_tagged]; rfl
  have := near q m; rw [e, ← pts] at this; exact this
/-- **Sound round by round**, at the errors of the direct proofs and 2^-140 a sample. -/
def FormedOnce.onceRounds : (S.onces front).RoundByRound (c.indexedRounds front G rare gives) where
  Parts g s := (S.stackAt g s).PartedOnce
  index g J m s _ _ := (F.at g s (onces_is front m).1).1.near _
  model J m s _ tag := by
    obtain ⟨has, rfl⟩ := onces_is front m
    let B := (S.stackAt false s).tagged tag.1
    refine ⟨fun word point answer => B.Format (B.load word (readLeaf [1, B.rows - 1] answer) (samplePoints p point) false), fun word point answer copies second _ _ apart _ _ => ?_⟩
    intro Tied
    have tied index (format : B.Format (B.load word (readLeaf [1, B.rows - 1] answer) (samplePoints p point) false)) (fixes : B.Fixes index (copies 1) (B.load word (readLeaf [1, B.rows - 1] answer) (samplePoints p point) false)) : Tied index := fun _ n _ a b _ => by
      obtain rfl : n = 1 := le_antisymm b a
      exact ⟨⟨_, clip_clip _ _, format⟩, dif_pos _, fixes⟩
    have k := F.tiesOne c false has s tag word point answer (copies 1) second apart
    exact ⟨(k _).1 fun i a b => ⟨a, tied i a b⟩, (k _).2 fun i b a => tied i a b⟩
  safeguard J m s _ tag := by
    obtain ⟨has, rfl⟩ := onces_is front m
    let B := (S.stackAt true s).tagged tag.1
    refine ⟨fun word point answer => B.Format (B.load word (readLeaf [1, B.rows - 1] answer) (samplePoints p point) false), fun word point answer copies second _ _ apart _ _ => ?_⟩
    intro Tied
    have tied index (format : B.Format (B.load word (readLeaf [1, B.rows - 1] answer) (samplePoints p point) false)) (fixes : B.Fixes index (copies 1) (B.load word (readLeaf [1, B.rows - 1] answer) (samplePoints p point) false)) : Tied index := fun _ n _ a b _ => by
      obtain rfl : n = 1 := le_antisymm b a
      exact ⟨⟨_, clip_clip _ _, (c.blind (B.load word (readLeaf [1, B.rows - 1] answer) (samplePoints p point) false) (clip_clip _ _)).1.2 format.1⟩, dif_pos _, ⟨_, clip_clip _ _, format⟩, rfl, fixes⟩
    have k := F.tiesOne c true has s tag word point answer (copies 1) second apart
    exact ⟨(k _).1 fun i a b => ⟨a, tied i a b⟩, (k _).2 fun i b a => tied i a b⟩
include c in
theorem FormedOnce.regularOne (g) {Z} (X : Iop.Scheme ℕ Z) (B : Iop.SchemeLayout ℕ) (e : B.sealName = dom ∧ B.proof = (S.stack g).schemeLayout.proof) (r : X.Regular B (up round) (S.stack g).errors.model) {a l}
    (small : Small 35 (X.dress B).salted.copy.2 ∧ ∀ u v : Bytes, ∀ x ∈ [((X.dress B).anchor.1, (X.dress B).anchor.2, u), ((X.dress B).sealName, (X.dress B).sealShape, v)], Small 35 x.2.1) (files : B.publicFiles = [])
    (plain : Cheap (X.dress B).salted a ∧ Cheap ((X.dress B).salted.via ⟨B.linkLabel, X.rounds B true⟩) l) (le : 47 + queriesOf ((S.stack g).link · |>.moves) ≤ l) :
    OnceIndex.Regular (S.onces front g) X B ((S.onceLayout frames).side g) (up round) (S.stack g).errors.model a (47 + 2 ^ 45) l := by
  refine ⟨small.1, ?_⟩
  by_cases has : S.hasIndex g; swap; · rw [onces, if_neg has]; exact ⟨r, plain⟩
  rw [onces, if_pos has]
  have count s (t : Tag) l x : ∀ e ∈ (((S.stackAt g s).tagged t.1).credited false (((S.stackAt g s).tagged t.1).tie l x).moves).map up, e ≤ up round := by have := (Pair.bounded_round c.count.1).2.1 g l x; cases g <;> exact this
  have credit s (t : Tag) l o : B.credit (S.stack g).errors.model l o = ((S.stackAt g s).tagged t.1).schemeLayout.credit ((S.stackAt g s).tagged t.1).errors.model l o := by unfold Iop.SchemeLayout.credit; rw [e.2]; cases g <;> rfl
  have rounds (t : Tag) l s o : ((((S.stack g).indexOnce (S.stackAt g)).held X t).rounds B l s o).Regular (up round) (B.credit (S.stack g).errors.model l o) 0 0 := by
    rw [(S.rounds_at g X e t s o).1, credit s t]
    refine ⟨List.nodup_singleton _, fun found => ?_⟩
    rw [if_neg Bool.false_ne_true]; dsimp only; rw [System.proof_eq, System.credit_once]
    exact (verifier_costs ..).regular (System.low _ _ _) (count _ _ _ _)
  refine ⟨⟨e.1 ▸ (show dom ≠ indexWord by decide), ⟨8 * _, by show 16 * _ = _; ring⟩, fun x y z => Subtype.ext (List.append_cancel_left (List.append_cancel_right z))⟩, fun t => ⟨⟨⟨⟨r.1.1, fun l s b x y => ?_⟩, r.2, fun l => ⟨(r.3 l).1, (r.3 l).2.1, fun s o => ?_, (r.3 l).2.2.2⟩⟩,
    by show B.publicFiles.length ≤ 2; simp [files], fun s o u v w => ?_⟩, fun answers s => ⟨fun _ _ _ _ => e.1 ▸ System.keyedOnce_avoids .., fun o => ?_⟩⟩⟩
  · erw [e.1, (System.index_proof ..).1, System.proof_eq]
    exact verifier_avoids _ _ _ _ _ _ _ ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩
  · cases l; swap; · exact rounds t true s o
    show (ite _ _ _ : Rounds _ _).Regular _ _ _ _; split; exacts [rounds t false s o, trivial]
  · show Counted.Few (((((S.stack g).indexOnce (S.stackAt g)).held X t).rounds B true s o).run _ _) _ _
    rw [(S.rounds_at g X e t s o).1]
    exact few_le (System.few_rounds _ true s o _ _ (small.2 _ _)) (le_trans (by cases g <;> exact le_rfl) le)
  have K := (F.alike g s has t).1
  have q := (S.rounds_at g X e t s o).2 (List.replicate 64 0 ++ answers); rw [List.drop_left' List.length_replicate] at q
  dsimp only; erw [q, credit s t]
  refine ⟨?_, fun u v z w => K.few_rounds _ _ _ _ (List.forall_mem_append.2 ⟨small.2 _ _, List.forall_mem_singleton.2 ⟨Nat.clog_le_of_le_pow (F.1 g has).positive.2.1, nofun⟩⟩)⟩
  unfold System.onceRounds; split; swap; · trivial
  refine ⟨List.nodup_singleton _, fun found => ?_⟩
  rw [if_neg Bool.false_ne_true]
  obtain ⟨-, v, q, a, b⟩ := K.calm (List.replicate 64 0 ++ answers) (Iop.isSecond o) _
  dsimp only; rw [q, System.credit_once]
  exact a.regular (System.low _ _ _) (count _ _ false _)
omit F in
theorem guard_cheap (yes : S.passes) : Cheap (S.indexScheme.dress S.guardLayout).salted (47 + queriesOf (S.guard.offline · |>.moves)) ∧
    Cheap ((S.indexScheme.dress S.guardLayout).salted.via ⟨S.guardLayout.linkLabel, S.indexScheme.rounds S.guardLayout true⟩) (47 + queriesOf (S.link · |>.moves) + queriesOf (S.guard.link · |>.moves)) := by
  refine ⟨⟨Nat.zero_le _, fun s o _ _ _ => ?_⟩, Nat.zero_le _, fun s o _ _ _ => few_le (index_few true s o _ _ (S.safe.small_roots (sides yes).2 _ _)) (Nat.add_le_add_right (Nat.le_add_right _ _) _)⟩
  show Counted.Few ((ite _ _ _ : Rounds ℕ _).run _ _) _ _
  split; exacts [index_few false s o _ _ (S.safe.small_roots (sides yes).2 _ _), failR]
omit F in
theorem keyed_few (G : S.Formed) (answers o x t) {roots} (small : ∀ e ∈ roots, Small 35 (e : ℕ × TreeShape × Bytes).2.1) : Counted.Few (((S.keyedFrom answers o x).dress (S.batchLayout o) 0 0 0).run t roots) (2 ^ 47) Any := by
  obtain ⟨v, q, z, -⟩ := (G.calm (List.replicate 64 0 ++ answers) o x).2
  rw [roundsFrom_eq, List.drop_left' (List.length_replicate ..)] at q
  rw [q]; exact z.few' small
include c G in
/-- **The layout is regular.** -/
theorem FormedOnce.onceRegular (U proof) (mode : S.Mode) (apart : Injective S.describe) (long : ∀ m, front ≤ (S.describe m).length) (small : 1 / 2 ^ 140 ≤ round)
    (far : ((∀ guard, S.hasIndex guard) → frames false ≠ frames true) ∧ ∀ guard, S.hasIndex guard → frames guard ≠ frame) :
    (S.onces front).Regular (S.indexedLayout front frame) (S.onceLayout frames) U proof (c.indexedRounds front G rare gives) (up round) (up (total + 3 / 2 ^ 140)) (S.calls + 2 * (47 + 2 ^ 45) + 2 ^ 47 + 9) 1 := by
  have has {g} (e : (S.onces front g).isSome) : S.hasIndex g := let ⟨_, m⟩ := Option.isSome_iff_exists.1 e; (onces_is front m).1
  have yes := sides c.passes; have links := S.cheapLinks U proof mode c.passes
  have R := c.indexedRegular front G rare gives frame U proof mode apart long small
  refine ⟨⟨_, _, R⟩, fun m => ?_, ⟨allPlace front fun g => (S.stack g).bound.length, fun _ => le_rfl, fun m rest => List.mem_singleton.2 (.symm ?_), fun g l tag rest _ => List.mem_singleton.2 (.symm ?_)⟩,
    fun g e => ⟨fun _ => far.2 g (has e), fun e' => ?_⟩, 47 + queriesOf (S.offline · |>.moves), 47 + queriesOf (S.guard.offline · |>.moves), 47 + 2 ^ 45, 47 + queriesOf (S.link · |>.moves) + queriesOf (S.guard.link · |>.moves), 2 ^ 47, ?_, ?_, ?_, fun m answers s o x y t roots root k => ?_⟩
  · rw [up_add]; exact add_le_add (priced (S := fun _ : Unit => S) (fun _ => c) ()) (le_of_eq (by simp [indexedOdds, up, div_eq_mul_inv]))
  · rw [placeOf_batch]
    show HashCore.Game.digAt (firstInput "batch" (_ ++ m.2.1 ++ _ ++ rest)) _ = _
    rw [← List.take_append_drop 32 m.2.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    exact first_digAt _ _ _ _ (by rw [List.length_take_of_le (long _)]; rfl) (List.length_take_of_le (by rw [m.2.2]; decide))
  · rw [placeOf_once]
    show HashCore.Game.digAt (firstInput _ (_ ++ tag.1 ++ _ ++ rest)) _ = _
    rw [← List.take_append_drop 32 tag.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    exact first_digAt _ _ _ _ rfl (List.length_take_of_le (by rw [tag.2]; decide))
  · have all : ∀ x, S.hasIndex x := fun x => by cases g <;> cases x <;> first | exact has e | exact has e'
    cases g; exacts [far.1 all, (far.1 all).symm]
  · exact F.regularOne front frames c false (S.tagged front).model.scheme (S.tagged front).model.schemeLayout ⟨rfl, rfl⟩ R.model ⟨small_salted (S.model.sizes yes.1 true).1, S.model.small_roots yes.1⟩ rfl ⟨S.model.named_cheap given _ _ _ yes.1, links.1⟩ (Nat.le_add_right _ _)
  · exact F.regularOne front frames c true (S.tagged front).indexScheme (S.tagged front).guardLayout ⟨rfl, rfl⟩ R.safeguard ⟨small_salted (S.safe.sizes yes.2 true).1, S.safe.small_roots yes.2⟩ rfl (guard_cheap (S := S.tagged front) c.passes) (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  · have := S.le_asks
    show 2 * (32 + S.index.pieces.length + _ + _ + Nat.clog 2 1 + Nat.clog 2 1) + _ + _ + _ + _ ≤ S.asks + 2 * S.index.counts.sum + _ + _ + _
    rw [Nat.clog_one_right, Index.length_pieces]; omega
  · have small : Small 35 (indexShape S.indexSizes.1 S.indexSizes.2.2) := ⟨Nat.clog_le_of_le_pow G.positive.2.1, nofun⟩
    exact keyed_few G answers (Iop.isSecond o) (((S.tagged front).at s).seenBoth m x.1 y.1) t (List.forall_mem_append.2 ⟨k, fun _ m => by cases List.mem_singleton.1 m; exact small⟩)
end Guarded
end KL
