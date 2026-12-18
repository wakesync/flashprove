-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchServes.lean: completeness of batches with links, from services that serve in every run. After KL/KeyedGRunServes. -/
import KL.ArchBatchHides
import KL.KeyedGRunServes
noncomputable section
namespace KL.Keyed.InBatches
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (BatchOf eachMarked)
open CommitAndProve.Preprocessing (Argument Linking Relation renewing)
open scoped ENNReal Classical
variable {Mode Weights Safeguard Key ι : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {key : Key → Mode}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {R : Relation Key Weights Safeguard (BatchOf Asked) Unit}
/-- **All that P gives out, one of the providers p can give out**, the same one all along. -/
structure Follows {A B : Type} (P : Provider Mode Weights Safeguard A B) (p : ι → Provider Mode Weights Safeguard A B) where
  Rel : ∀ w s i, ((p i).service w s).State → (P.service w s).State → Prop
  start : ∀ w s h, ∀ r ∈ (P.sample.run h).support, ∃ i, ∃ r' ∈ ((p i).sample.run h).support,
    (P.releaseModel w r = (p i).releaseModel w r' ∧ P.releaseSafeguard w s r = (p i).releaseSafeguard w s r') ∧ Rel w s i ((p i).begin w s r') (P.begin w s r)
  link : ∀ w s h i σ τ n, Rel w s i σ τ → ∀ y ∈ (((P.service w s).link τ n).run h).support, ∃ σ', (y.1, σ') ∈ ((((p i).service w s).link σ n).run h).support ∧ Rel w s i σ' y.2
  batch : ∀ w s h i σ τ m l, Rel w s i σ τ → ∀ y ∈ (((P.service w s).batch τ m l).run h).support, ∃ σ', (y.1, y.2.1, σ') ∈ ((((p i).service w s).batch σ m l).run h).support ∧ Rel w s i σ' y.2.2
  part : ∀ w s h i σ τ n, Rel w s i σ τ → ∀ y ∈ (((P.service w s).part τ n ()).run h).support, ∃ σ', (y.1, σ') ∈ ((((p i).service w s).part σ n ()).run h).support ∧ Rel w s i σ' y.2
def Follows.same {A B : Type} (P : Provider Mode Weights Safeguard A B) : Follows P fun _ : Unit => P :=
  ⟨fun _ _ _ => Eq, fun _ _ _ r m => ⟨(), r, m, ⟨rfl, rfl⟩, rfl⟩, fun _ _ _ _ _ _ _ e y m => ⟨y.2, e ▸ m, rfl⟩, fun _ _ _ _ _ _ _ _ e y m => ⟨y.2.2, e ▸ m, rfl⟩, fun _ _ _ _ _ _ _ e y m => ⟨y.2, e ▸ m, rfl⟩⟩
open Keyed.Proof.Serving AsRun.Proof in
def Follows.fromKeys {A B : Type} {n} (p : Fin (n + 1) → Provider Mode Weights Safeguard A B) (K : KeyPlan (Turn Mode Weights Safeguard)) : Follows ((Provider.drawn p).fromKeys K) p where
  Rel w s i σ τ := τ.1 = ⟨i, σ⟩
  start w s h := by
    rintro ⟨⟨i, r⟩, held⟩ m
    obtain ⟨j, k⟩ := mem_sample (f := fun i => (p i).sample.bind fun drawn => .done (⟨i, drawn⟩ : Σ i, (p i).Randomness)) (derive_support K.derivation _ (Provider.drawn p).sample [] [] _ m)
    obtain ⟨r', k, e⟩ := mem_bind.1 k
    cases mem_pure.1 e; exact ⟨i, r, k, ⟨rfl, rfl⟩, rfl⟩
  link := by
    rintro w s h i σ ⟨_, held⟩ n rfl y m
    obtain ⟨⟨⟨_, _⟩, held'⟩, m₂, e⟩ := mem_bind.1 m; obtain rfl := mem_pure.1 e
    obtain ⟨z, mz, e⟩ := mem_bind.1 (derive_support _ _ _ _ _ _ m₂)
    cases mem_pure.1 e; exact ⟨z.2, mz, rfl⟩
  batch := by
    rintro w s h i σ ⟨_, held⟩ mode l rfl y m
    obtain ⟨⟨⟨_, _⟩, held'⟩, m₂, e⟩ := mem_bind.1 m; obtain rfl := mem_pure.1 e
    obtain ⟨z, mz, e⟩ := mem_bind.1 (derive_support _ _ _ _ _ _ m₂)
    cases mem_pure.1 e; exact ⟨z.2.2, mz, rfl⟩
  part := by
    rintro w s h i σ ⟨_, held⟩ n rfl y m
    obtain ⟨a, m₂, e⟩ := mem_bind.1 m; obtain rfl := mem_pure.1 e
    obtain ⟨z, mz, e⟩ := mem_bind.1 m₂; obtain rfl := mem_pure.1 e
    exact ⟨z.2, mz, rfl⟩
theorem opensFromKeys {n} {p : Fin (n + 1) → Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {K} (each : ∀ i, Opens (p i)) : Opens ((Provider.drawn p).fromKeys K) := fun w s r h => each r.1.1 w s r.1.2 h
namespace Proof.Serving
open Keyed.Proof.Serving hiding Kept
open AsRun.Proof (servedAt)
open InBatches.Proof.Hides (linked marked_at request_at)
theorem eachMarked_yes {Rq O : Type} {f : Hash} {check : Rq → O → CommitAndProve.OracleAlgorithm 256 Bool} {own : ℕ → O} :
    ∀ l : List (Rq × ℕ), (∀ m ∈ l, (check m.1 (own m.2)).run f = PMF.pure true) → (eachMarked check l (l.map (own ·.2))).run f = PMF.pure true
  | [], _ => rfl
  | m :: l, k => by simp only [List.map_cons, eachMarked, CommitAndProve.run_bind, k m (.head _), eachMarked_yes l fun x y => k x (.tail _ y), PMF.pure_bind]; rfl
theorem proof_eq (requests : List Asked) (file : ProofFiles) (package all) {m : Asked × ℕ} (e : requests[m.2]? = some m.1) :
    proofFor (sharedOf file) (ownAt requests package all m.2) = proofOf file (package m.2).2 ((if m.1.bits.isSome then all else none).map (slotPart (some m.2))) := by
  simp only [proofFor, sharedOf, ownAt, proofOf, e, Option.bind_some]
  split; swap; · rfl
  obtain _ | all := all; · rfl
  simp only [Option.elim_some, Option.map_some, slotPart, cutTo]; cases all.2.1[m.2]? <;> rfl
variable {P : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {p : ι → Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} (X : Follows P p) {budget : LinkBudget} {w : Weights} {s : Safeguard}
variable (Fits key budget w s) in
/-- The provider's state stands for a reachable point of one service, and every proof so far passes. -/
def Kept (f : Hash) (i : ι) (admits : Option Mode → List ClientRequest → Prop) (r : P.Randomness) (c : Commitment) (files : List ProofFiles)
    (sessions : List ((Key × Option (BatchOf Asked)) × (linked modes part Fits P key).Proof)) (st : (linked modes part Fits P key).State) : Prop :=
  ∃ view σ τ, let t := turnsOf (sessions.map (·.1)); let setup := files.headD CodeToy.Argument.noFiles
    (At ((p i).service w s) budget endRule f admits view t σ ∧ X.Rel w s i σ τ) ∧ c = view.commitment ∧ files = view.published ∧
      st = (view.links.getLast?.map (linkOf modes part), ⟨w, s, r, τ, t.count .batch, t.count .link⟩) ∧
      ∀ x ∈ sessions, CommitAndProve.Preprocessing.Passes f ((linked modes part Fits P key).verify (((), ()), key x.1.1)
        (cut (headLength modes.model) (c, setup.weights)).1 (cut (headLength part) (setup.safeguardCommitment, setup.safeguardWeights)).1 x.1.2 x.2)
theorem verify_batch {f : Hash} {model guard : Sealed} {link : Option ((Bytes × Bytes) × Bytes × Bytes)} {mode} {batch : BatchOf Asked} {shared} {own : ℕ → Own} (ok : Linked modes part (endRule.on f) model.1 guard.1 link)
    (k : ∀ m ∈ batch.marked, Check.at (endRule.on f) (checkRequest modes part Fits mode m.1.score (model.1, link.elim model.2 (·.1.1)) (guard.1, link.elim guard.2 (·.1.2)) m.1.request (proofFor shared (own m.2))) = some ()) :
    ((linked modes part Fits P key).verify (((), ()), mode) model guard (some batch) (.inr (link, shared, batch.marked.map (own ·.2)))).run f = PMF.pure true := by
  cases link with
  | none => exact eachMarked_yes _ fun m y => run_decides (k m y)
  | some l =>
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (verify_link (provider := P) (key := fun name => (key name, 0)) (Fits := Fits) (ck := ((), ())) ok)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (eachMarked_yes _ fun m y => run_decides (k m y))).trans (PMF.pure_bind ..))
omit X in
theorem keyed {α : Type} {rest : (linked modes part Fits P key).Keys → CommitAndProve.OracleAlgorithm 256 α} {f : Hash} {out} (m : out ∈ (((linked modes part Fits P key).withKeys rest).run f).support) :
    ∃ a ∈ ((rest (InBatches.Proof.Hides.keys modes part Fits P key)).run f).support, out = some a := by
  obtain ⟨a, m, e⟩ := mem_then.1 (show out ∈ (CommitAndProve.OracleAlgorithm.run f (CommitAndProve.OracleAlgorithm.bind (rest _) _)).support from m)
  exact ⟨a, m, mem_done.1 e⟩
theorem Kept.step {turns : ℕ} {admits : Mode → List ClientRequest → Prop} {f : Hash} {i} (has : modes.safeguard = some part)
    (serves : HoldsInEveryRun (running (p i) budget w s) (limits admits (turns + 1)) fun hash => Serves modes part Valid IsVerdict budget w s (endRule.on hash))
    (few : turns < 2 ^ 64) (any : 1 ≤ budget.batches) (ordered : InOrder (p i)) {mode} (none' : admits mode []) (fits : ∀ mode prompt output, Valid mode w prompt output → Fits mode prompt output)
    (one : ∀ mode prompt output a b, Valid mode w prompt output → IsVerdict mode w s prompt output a → IsVerdict mode w s prompt output b → a = b)
    {r c files sessions st x out} (inv : Kept Fits key X budget w s f i (limits admits (turns + 1)).admits r c files sessions st)
    (asked : ∀ batch ∈ x.2, admits (key x.1) ((BatchOf.requests batch).map Asked.client) ∧
      ∀ m ∈ BatchOf.marked batch, let prompt := m.1.score :: m.1.words; Valid (key x.1) w prompt m.1.reply ∧ ∀ bits ∈ m.1.bits, IsVerdict (key x.1) w s prompt m.1.reply bits)
    (allowed : renewing budget.links budget.batches turns (sessions.map (·.1)) x) (made : out ∈ (((linked modes part Fits P key).prove (((), ()), key x.1) st x.2).run f).support) :
    Kept Fits key X budget w s f i (limits admits (turns + 1)).admits r c files (sessions ++ [(x, out.1)]) out.2 := by
  obtain ⟨view, σ, τ, ⟨a, rel⟩, rfl, rfl, rfl, all⟩ := inv
  obtain ⟨short, within⟩ := allowed
  have short' : (turnsOf (sessions.map (·.1))).length + 1 ≤ turns := by rw [turnsOf, List.length_map]; exact short
  obtain ⟨name, _ | batch⟩ := x
  · obtain ⟨mid, m₁, e⟩ := mem_then.1 made
    obtain ⟨⟨file, τ'⟩, m₅, e'⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
    obtain ⟨σ', m₂, rel⟩ := X.link _ _ _ _ _ _ _ rel _ m₅
    have e : out = (.inl (linkOf modes part file), some (linkOf modes part file), ⟨w, s, r, τ', (turnsOf (sessions.map (·.1))).count .batch, (turnsOf (sessions.map (·.1))).count .link + 1⟩) := by
      rw [mem_done.1 e, mem_pure.1 e']; rfl
    clear made; subst e
    obtain ⟨view', a', hc', hp', hl⟩ := a.link (by rw [turnsOf_links]; exact within) rfl m₂
    have k := (a'.probe has serves few (by simpa using short') (mode := mode) (by simpa [LinkBudget.Allows] using Nat.lt_of_succ_le any) none').2
    rw [hl, List.getLast?_concat, hc', hp'] at k
    refine ⟨view', σ', τ', ?_⟩
    rw [List.map_append, turnsOf_append]
    refine ⟨⟨a', rel⟩, hc'.symm, hp'.symm, by simp [hl, turnsOf], fun y hy => (List.mem_append.1 hy).elim (all y) fun hy => ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    exact Keyed.Proof.Serving.passes (AsRun.Proof.verify_linked (provider := P) (Fits := Fits) (key := fun name => (key name, 0)) (name := name) (l := linkOf modes part file) (model := (cut _ (view.commitment, _)).1) (guard := (cut _ (_, _)).1) k)
  · obtain ⟨admitted, right⟩ := asked batch rfl
    obtain ⟨mid, m₁, e⟩ := mem_then.1 made
    obtain ⟨mid', m₁, e₀⟩ := mem_then.1 m₁
    obtain ⟨⟨file, package, τ'⟩, m₅, m₃⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
    obtain ⟨⟨bits, τ''⟩, m₆, e'⟩ := mem_bind.1 m₃
    obtain ⟨σ', m₂, rel⟩ := X.batch _ _ _ _ _ _ _ _ rel _ m₅
    obtain ⟨σ'', m₄, rel⟩ := X.part _ _ _ _ _ _ _ rel _ m₆
    have e : out = (.inr (view.links.getLast?.map (linkOf modes part), sharedOf file.1, batch.marked.map (ownAt batch.requests package bits ·.2)), view.links.getLast?.map (linkOf modes part),
        ⟨w, s, r, τ'', (turnsOf (sessions.map (·.1))).count .batch + 1, (turnsOf (sessions.map (·.1))).count .link⟩) := by
      rw [mem_done.1 e, mem_done.1 e₀, mem_pure.1 e']; rfl
    clear made m₁ m₃ m₅ m₆ e' e₀; subst e
    obtain ⟨view', a', hc', hp', hl, ⟨own, here⟩, before, here', ask⟩ := a.serve (mode := key name) (asked := true) (by rw [LinkBudget.Allows, turnsOf_batches]; exact within) admitted m₂ m₄
    obtain ⟨-, ok, k⟩ := servedAt (Fits := Fits) has (a'.shows serves few (by simpa using short'.trans (Nat.le_succ _))) here (before.trans (hl ▸ rfl)) here'
    rw [hl, hc', hp'] at k ok
    refine ⟨view', σ'', τ'', ?_⟩
    rw [List.map_append, turnsOf_append]
    refine ⟨⟨a', rel⟩, hc'.symm, hp'.symm, by simp [hl, turnsOf], fun y hy => (List.mem_append.1 hy).elim (all y) fun hy => ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    refine Keyed.Proof.Serving.passes (verify_batch ok fun m mem => ?_)
    obtain ⟨valid, verdict⟩ := right m mem
    rw [proof_eq _ _ _ _ (request_at mem)]
    refine k m.1.score m.1.request m.2 (package m.2).2 _ (List.mem_map.2 ⟨(_, m.2), List.mem_zipIdx_iff_getElem?.2 ((List.getElem?_map ..).trans (congrArg _ (request_at mem))), congrArg (_, ·, _) (ordered _ _ _ _ _ _ _ m₂ m.2)⟩)
      (fun b => ?_) valid (fits _ _ _ valid) fun b hb b' hb' => one _ _ _ _ _ valid hb' (verdict b hb)
    rw [if_pos (show m.1.bits.isSome from b)]; exact ask rfl
end Proof.Serving
open Keyed.Proof.Serving InBatches.Proof.Serving InBatches.Proof.Hides in
/-- **Completeness with links**, with error 0, for any relation under which what is asked is admitted, and the marked requests are right. -/
theorem directServes {P : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {p : ι → Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} (X : Follows P p)
    (has : modes.safeguard = some part) (starts : ∀ i, Starts (p i)) (opens : Opens P) (ordered : ∀ i, InOrder (p i)) {budget : LinkBudget} {turns} {admits : ι → Weights → Safeguard → Mode → List ClientRequest → Prop}
    (some : 1 ≤ budget.batches ∧ turns < 2 ^ 64)
    (asked : ∀ i w s name batch, R.holds name w s batch → R.takes name batch → admits i w s (key name) (batch.requests.map Asked.client) ∧
      ∀ m ∈ batch.marked, let prompt := m.1.score :: m.1.words; Valid (key name) w prompt m.1.reply ∧ ∀ bits ∈ m.1.bits, IsVerdict (key name) w s prompt m.1.reply bits)
    (empty : ∀ i w s, ∃ mode, admits i w s mode []) (fits : ∀ mode w prompt output, Valid mode w prompt output → Fits mode prompt output)
    (one : ∀ mode w s prompt output a b, Valid mode w prompt output → IsVerdict mode w s prompt output a → IsVerdict mode w s prompt output b → a = b)
    (serves : ∀ i w s, HoldsInEveryRun (running (p i) budget w s) (limits (admits i w s) (turns + 1)) fun hash => Serves modes part Valid IsVerdict budget w s (endRule.on hash)) :
    CommitAndProve.Preprocessing.Completeness R.withLinks ((directBatches modes part Fits P key).linking (directLinks modes part Fits P key)).argument (renewing budget.links budget.batches turns) 0 := by
  refine ⟨Keyed.Proof.Serving.opening (Fits := Fits) (key := fun name => (key name, 0)) opens, fun w s V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m₀ ⟨v, hv, bad⟩ => bad ?_))⟩
  obtain ⟨any, few⟩ := some
  obtain ⟨v', m, e⟩ := InBatches.Proof.Serving.keyed m₀
  obtain rfl : v' = v := Option.some.inj (e.symm.trans hv)
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨r₀, hr, e₁, -, e₂, rfl⟩ := committed (Fits := Fits) (key := fun name => (key name, 0)) m₁ m₂
  obtain ⟨i, r, hr, ⟨u₁, u₂⟩, rel⟩ := X.start w s _ r₀ hr
  obtain ⟨⟨c, files, σ⟩, started, e₃⟩ := (PMF.mem_support_map_iff ..).1 ((starts i w s (endRule.on f)).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩ :)
  simp only [Prod.mk.injEq] at e₃
  obtain ⟨e₄, e₅, rfl⟩ := e₃
  rw [u₁, ← e₄] at e₁; rw [u₂, ← e₅] at e₂
  have begun : At ((p i).service w s) budget endRule f (limits (admits i w s) (turns + 1)).admits _ [] _ := .start started
  obtain ⟨mode, none'⟩ := empty i w s
  have once := (begun.probe has (serves i w s) few (Nat.zero_le _) (mode := mode) any none').1
  obtain ⟨rfl, rfl⟩ := e₁; obtain ⟨rfl, rfl⟩ := e₂
  obtain ⟨ivk, _, _, _, _, -, -, -, -, all⟩ := loop (A := linked modes part Fits P key) (Z := Z) (f := f) (start := InBatches.Proof.Hides.opening modes part Fits P key c files)
    (InBatches.Proof.Serving.Kept Fits key X budget w s f i (limits (admits i w s) (turns + 1)).admits r₀ c files)
    (fun v st x out _ inv chosen made => InBatches.Proof.Serving.Kept.step X has (serves i w s) few any (ordered i) none' (fits · w) (one · w s) inv
      (fun batch mem => asked i w s x.1 batch ((fair v x chosen).1 batch mem) ((fair v x chosen).2.1 batch mem)) (fair v x chosen).2.2 made)
    (V _) ⟨_, [], [], []⟩ _ rfl ⟨_, _, _, ⟨begun, rel⟩, rfl, rfl, rfl, fun _ k => nomatch k⟩ _ m
  unfold CommitAndProve.Preprocessing.Served
  rw [ivk]
  exact ⟨⟨Keyed.Proof.Serving.passes (run_decides once.1), Keyed.Proof.Serving.passes (run_decides once.2)⟩, all⟩
end KL.Keyed.InBatches
