-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.TaggedTroupe
import Proofs.Batch.Kernel
import Proofs.Checks.TopEq
import Proofs.Iop.Kernel
import Proofs.Keyed.Held

/-! The page's online prover is the kernel's `entry` and `attemptBoth`, for any kernel. -/

noncomputable section
open scoped Classical
namespace Proofs.Batch
open Statements HashCore.F128
open Top (tapeOf)
open Proofs.Iop (SameBatch outcomeOf)

section page
variable (Φ : Parameters) (plan : ProverProgram) (p : Φ.BatchLayout) (format : Bool → CommitmentFormat)
  (M : Bool → List Bytes → List ℕ → Scalar) (tables : List Bytes → Arrays Scalar)
  (Valid : List Token → List Token → Prop) (verdictAt : ℕ → ℕ) (ρ : Bool → RandomTape) (τ : RandomTape)
  (texts : List (List Token × List Token))

def masksOf (slot : ℕ) : Bytes × Bytes :=
  let mask (own : Arrays Scalar) : Bytes := bytesOf 16 Φ.maskShape (plan.mask τ (Φ.withOwn (Φ.arrays p []) own))
  (mask ((Φ.clientArrays p slot (texts.getD slot ([], [])).1 (texts.getD slot ([], [])).2).getD 0),
    mask (Φ.bitsArrays p slot 0))

def KeepsOf (second : Bool) (held : Held) : Prop :=
  (∀ equation ∈ (Φ.batch second).equations, held.Solves equation) ∧ ∀ slot < Φ.slots,
    (Valid (texts.getD slot ([], [])).1 (texts.getD slot ([], [])).2 →
      Φ.acceptsSlot p second held slot (masksOf Φ plan p τ texts slot).1 (texts.getD slot ([], [])).1 (texts.getD slot ([], [])).2) ∧
    Φ.readBits p second held slot (masksOf Φ plan p τ texts slot).2 = some (verdictAt slot)

def startOf (string : List Bytes) (sample sample' : Bytes) : Held :=
  let copy (g : Bool) := ((format g).encode (ρ g) 1 (format g).copySymbols (M g string)).2
  withArrays [(5, M false string), (4, (copy false).1), (1, (copy false).2), (12, M true string),
    (11, (copy true).1), (8, (copy true).2)] (Φ.start p string sample sample' [])

/-- `Parameters.onlineProver`, with its parts named. -/
def onlineOf : OnlineProver where
  masks _ := masksOf Φ plan p τ texts
  prover second string sample sample' _ := follow (tables string) τ (KeepsOf Φ plan p Valid verdictAt τ texts second)
    (plan.instructions second string) 0 (startOf Φ p format M ρ string sample sample')

/-- The parameters with the point of the index among their arrays. -/
@[reducible] def pointed (point : Bytes) : Parameters := { Φ with arrays p s := Φ.arraysAt p s point, index := none }

theorem held_eq {P : HolographicProtocol} (m : P.BatchLayout × KL.Tag) : (Φ.onlineProver p plan format M tables Valid verdictAt texts ρ τ).held m =
    onlineOf (pointed Φ (m.2.1.drop 32)) plan p format M tables Valid verdictAt ρ τ texts := rfl

end page

/-- The page's parameters at a placement are the kernel's at a mode. -/
structure Describes (Φ : Parameters) (p : Φ.BatchLayout) (S : KL.Guarded p128) (mode : S.Mode) : Prop where
  same : SameBatch Φ S
  slots : Φ.slots = S.slots
  classes : S.classes = 42
  arrays : ∀ string i, Φ.arrays p string i = if i ∈ S.batch.book.base then S.feed string (S.batchData mode) i else 0
  client : ∀ slot < S.slots, ∀ x y, Φ.clientArrays p slot x y = S.input mode slot x y
  bitsRead : ∀ slot verdict, Φ.bitsArrays p slot verdict = S.reading mode slot verdict

/-- The page's plan for batches is the implementation's, for the first branch of the rules. -/
structure Steers (plan : ProverProgram) (S : KL.Guarded p128) (H : KL.PairPlans) : Prop where
  mask : plan.mask = fun τ σ => definedArray (fun i => ((H.plan true false 0).randoms.lookup i).elim (σ i) fun a => τ.array a.1 a.2) 0
    (H.plan true false 0).maskParams (H.plan true false 0).maskBody
  follows : ∀ second string ω (t : S.Reel H) (result : _ → _ → KL.System.Outcome p128) keeps (ours : Held → Prop) σ,
    (∀ σ κ, ours (σ, κ) ↔ keeps (S.final second) σ κ) →
    follow ω (tapeOf t) ours (plan.instructions second string) 0 (σ, 0) = Check.strategyOf
      (KL.prover S.config S.toGround ω (KL.tapeLeaf t) result keeps (H.plan true second 0).acts (S.online second) S.begin σ 0)

variable {Φ : Parameters} {p : Φ.BatchLayout} {S : KL.Guarded p128} {mode : S.Mode} {plan : ProverProgram} {H : KL.PairPlans}

theorem Describes.tagged (D : Describes Φ p S mode) (F : S.Formed) (some : Φ.index.isSome) (front tag) :
    Describes (pointed Φ (tag.1.drop 32)) p (S.tagged front) (mode, tag) := by
  refine ⟨{ D.same with }, D.slots, D.classes, fun s i => ?_, D.client, D.bitsRead⟩
  show Φ.arraysAt p s _ i = if i ∈ S.batch.book.base then S.feed s (Function.update (S.batchData mode) KL.indexZ _) i else 0
  rw [F.feed_update s (.head _), Parameters.arraysAt, if_pos some]
  by_cases e : i = 2 ^ 24
  · subst e; erw [Function.update_self, Function.update_self, if_pos F.based.1]; exact Top.entries_eq ..
  · rw [Function.update_of_ne e, Function.update_of_ne (show i ≠ KL.indexZ from e), D.arrays]

theorem Steers.tagged (k : Steers plan S H) (front) : Steers plan (S.tagged front) H := ⟨k.mask, k.follows⟩

/-- The kernel at a string, with other data and conditions for the safeguard's commitment. -/
@[reducible] def atWith (S : KL.Guarded p128) (s : List Bytes) (gd : Arrays Scalar) (sh : (List ℕ → Scalar) → Prop) : KL.Guarded p128 :=
  { S.at s with guardData := gd, Shaped := sh }
variable {gd : Arrays Scalar} {sh : (List ℕ → Scalar) → Prop}

theorem own_ok {cfg owed plan slots size} {fin : KL.Mind} {i how} (acts : List KL.Act) : ∀ h : KL.Mind,
    acts.foldlM (fun h a => h.step cfg owed plan slots size a) h = some fin → .own i how ∈ acts →
      i ∉ h.z.ids ∧ ∃ now, how.ok now slots size := by
  intro h e m
  obtain ⟨a, b, rfl⟩ := List.append_of_mem m
  rw [List.foldlM_append] at e
  obtain ⟨g, eg, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨g', e, -⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨d, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨new, ok⟩, -⟩ := Option.ite_none_right_eq_some.1 e
  exact ⟨fun k => new (List.mem_append_left _ (List.map_subset _ (KL.Mind.cp_run_below eg).1.2.1 k)), _, ok⟩

theorem ownPass_visible (yes : S.passes) (second σ κ mine m) :
    S.ownPass (second, KL.visible (S.final second) σ, κ) mine m = S.ownPass (second, σ, κ) mine m := by
  have final := (KL.Pair.ran yes second).2.1
  have self : KL.Sees (S.final second).shown σ σ := fun _ _ => rfl
  refine Bool.eq_iff_iff.2 (List.all_eq_true.trans (.trans (forall₂_congr fun c m => ?_) List.all_eq_true.symm))
  exact (KL.cp_visible_sees.check final (List.mem_filter.1 m).1).trans (self.check final (List.mem_filter.1 m).1).symm

section
variable (D : Describes Φ p S mode) (steers : Steers plan S H) {s : List Bytes} (r : Ready (atWith S s gd sh) H)
  {W : (atWith S s gd sh).Witnesses} {x : (atWith S s gd sh).Secrets} {requests} (zero : W.model.branch x.1 = 0)
  (ruled : 0 < S.batch.rules.length) (met : (atWith S s gd sh).Met H W x mode requests)
include D steers r zero ruled met

theorem mask_eq (t : S.Reel H) (own own' : Arrays Scalar) (alike : ∀ i ≠ S.told, own i = own' i) :
    bytesOf 16 Φ.maskShape (plan.mask (tapeOf t) (Φ.withOwn (Φ.arrays p []) own)) = (atWith S s gd sh).sealed H W mode x t own' := by
  have reads := r.maskReads (zero ▸ ruled) met
  rw [zero] at reads
  have blind := ((of_decide_eq_true r.plans).2.2.2.2.2.2 0 ruled).1
  obtain ⟨fin, e, -⟩ := KL.Guarded.final_of r.passes r.plans false (d := 0) ruled
  rw [Top.bytes_eq, KL.Guarded.sealed, zero, D.same.maskShape, steers.mask]
  refine congrArg _ ((Check.defined_id (F := Scalar) _ 0 _ _).trans ?_)
  refine congrArg _ (funext fun l => KL.sumT_congr _ (fun i m => ?_) (fun _ _ => rfl) fun _ _ _ _ => rfl)
  show ((H.plan true false 0).randoms.lookup i).elim (Φ.withOwn (Φ.arrays p []) own i) _ =
    if i ∈ S.config.own then own' i else ((H.plan true false 0).randoms.lookup i).elim (S.feed s (S.batchData mode) i) _
  cases u : (H.plan true false 0).randoms.lookup i with
  | some q =>
    obtain ⟨new, _, ok⟩ := own_ok _ _ e (KL.Plan.cp_mem_randoms.1 (KL.mem_of_lookup u))
    refine (Top.array_eq t _ _ (of_decide_eq_true ok).2).trans (if_neg fun o => new ?_).symm
    rcases List.mem_cons.1 o with rfl | o
    · simp [KL.PairPlans.begin, KL.Pair.begin, KL.Programs.start, KL.State.ids]
    · exact List.map_subset _ (fun _ m => List.mem_append_right _ (List.mem_append_right _ m)) o
  | none =>
    rw [Option.elim_none, Option.elim_none, Parameters.withOwn, D.same.unveilArrays]
    refine if_ctx_congr .rfl (fun _ => alike i (ne_of_mem_of_not_mem m (blind _ (.head _)))) fun n => ?_
    have base : i ∈ S.batch.book.base := (reads i m).elim (fun v => (List.mem_append.1 v).resolve_right n) fun ⟨a, b, v⟩ => by
      simpa using List.lookup_eq_none_iff.1 u (i, a, b) (KL.Plan.cp_mem_randoms.2 v)
    have none : S.index.made.lookup i = none := List.lookup_eq_none_iff.2 fun q mq =>
      bne_iff_ne.2 fun k => blind q.1 (.tail _ (List.mem_map_of_mem mq)) (k ▸ m)
    rw [D.arrays, if_pos base]
    simp only [KL.Guarded.feed, KL.make, none, Option.elim_none]

theorem entry_eq (t : S.Reel H) (texts) {slot} (lt : slot < S.slots) : (atWith S s gd sh).entry H W mode x t texts slot =
    ⟨(masksOf Φ plan p (tapeOf t) texts slot).1, List.replicate 20 0, (masksOf Φ plan p (tapeOf t) texts slot).2,
      (texts.getD slot ([], [])).1, (texts.getD slot ([], [])).2⟩ := by
  simp only [masksOf, D.client slot lt, D.bitsRead]
  rw [mask_eq D steers r zero ruled met t _ _ fun _ _ => rfl,
    mask_eq D steers r zero ruled met t (S.reading mode slot 0) (S.unveil mode slot) fun _ n => Function.update_of_ne n _ _]
  rfl

theorem keeps_iff (t : S.Reel H) {texts : List (List Token × List Token)} {Valid : List Token → List Token → Prop} {verdictAt : ℕ → ℕ}
    (valid : ∀ slot, Valid (texts.getD slot ([], [])).1 (texts.getD slot ([], [])).2 ↔
      S.relation x.1 mode (texts.getD slot ([], [])).1 (texts.getD slot ([], [])).2)
    (verdicts : ∀ slot < S.slots, verdictAt slot = W.verdict mode x texts slot) (second σ κ) :
    KeepsOf Φ plan p Valid verdictAt (tapeOf t) texts second (σ, κ) ↔ KL.allPass S.config (S.final second) σ κ ∧
      (atWith S s gd sh).Served H W mode x t texts (second, KL.visible (S.final second) σ, κ) := by
  have yes := D.same.passes
  refine and_congr ?_ ?_
  · rw [D.same.batch]
    exact Top.keeps_eq _ _ _ _ _ _ σ κ (Iop.online_runs yes second) (KL.Pair.ran yes second).2.1
  rw [D.slots]
  refine forall₂_congr fun slot lt => ?_
  simp only [entry_eq D steers r zero ruled met t texts lt]
  rw [D.same.clientAccepts_iff D.classes (D.client slot lt _ _), D.same.readVerdict_eq (D.bitsRead slot), verdicts slot lt]
  refine and_congr (imp_congr (valid slot) ?_) ?_
  · show _ ↔ S.client mode _ _ _ _ _ = true
    simp only [KL.Guarded.client, decide_eq_true_eq]
    simp only [ownPass_visible yes, outcomeOf]
  · show _ ↔ S.read mode _ _ _ = _
    simp only [KL.Guarded.read, ownPass_visible yes, outcomeOf]; rfl

end

/-- The page's two matrices and their copies are the implementation's, at this string. -/
structure Copies (format : Bool → CommitmentFormat) (M : Bool → List Bytes → List ℕ → Scalar) (ρ : Bool → RandomTape)
    (s : List Bytes) (K : KL.Guarded p128) (H : KL.PairPlans) (w g : List ℕ → Scalar) (drawn : K.Both H) : Prop where
  weights : M false s = w
  rows : M true s = g
  model : ((format false).encode (ρ false) 1 (format false).copySymbols w).2 =
    (K.model.rowsOf (K.model.tailOf _ drawn.1 1) w, K.model.wordOf (K.model.tailOf _ drawn.1 1) w)
  safe : ((format true).encode (ρ true) 1 (format true).copySymbols g).2 =
    (K.safe.rowsOf (K.safe.tailOf _ drawn.2 1) g, K.safe.wordOf (K.safe.tailOf _ drawn.2 1) g)

theorem start_eq (D : Describes Φ p S mode) (plain : Φ.index = none) {format M ρ s} {x : (atWith S s gd sh).Secrets} {drawn}
    (c : Copies format M ρ s (atWith S s gd sh) H x.1.1 x.2.1 drawn) (a b) :
    startOf Φ p format M ρ s a b = ((atWith S s gd sh).startBoth H mode x drawn a b, 0) := by
  simp only [startOf, c.weights, c.rows, c.model, c.safe, D.same.start_eq D.arrays plain]
  refine Prod.ext (funext fun i => ?_) rfl
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | n + 13 => rfl

/-- The page's strategy for a batch is the implementation's. -/
theorem prover_eq (D : Describes Φ p S mode) (plain : Φ.index = none) (steers : Steers plan S H) {s : List Bytes} (r : Ready (atWith S s gd sh) H)
    {W : (atWith S s gd sh).Witnesses} {x : (atWith S s gd sh).Secrets} {requests} (zero : W.model.branch x.1 = 0)
    (ruled : 0 < S.batch.rules.length) (met : (atWith S s gd sh).Met H W x mode requests) (t : S.Reel H)
    {texts : List (List Token × List Token)} {Valid : List Token → List Token → Prop} {verdictAt : ℕ → ℕ}
    (valid : ∀ slot, Valid (texts.getD slot ([], [])).1 (texts.getD slot ([], [])).2 ↔
      S.relation x.1 mode (texts.getD slot ([], [])).1 (texts.getD slot ([], [])).2)
    (verdicts : ∀ slot < S.slots, verdictAt slot = W.verdict mode x texts slot)
    {format M ρ drawn} (c : Copies format M ρ s (atWith S s gd sh) H x.1.1 x.2.1 drawn)
    {tables : List Bytes → Arrays Scalar} (same : tables s = (atWith S s gd sh).tables W mode x texts) (second a b) :
    (onlineOf Φ plan p format M tables Valid verdictAt ρ (tapeOf t) texts).prover second s a b [] =
      Check.strategyOf ((atWith S s gd sh).attemptBoth H W false mode x drawn t texts a b second) := by
  simp only [onlineOf, start_eq D plain c, same]
  refine (steers.follows second s _ t (fun σ κ => (second, σ, κ))
    (fun z σ κ => KL.allPass S.config z σ κ ∧ (atWith S s gd sh).Served H W mode x t texts (second, KL.visible z σ, κ))
    (KeepsOf Φ plan p Valid verdictAt (tapeOf t) texts second) _ (keeps_iff D steers r zero ruled met t valid verdicts second)).trans ?_
  rw [KL.Guarded.attemptBoth, zero]
  rfl

end Proofs.Batch
