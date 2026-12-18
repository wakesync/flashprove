-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Prover.Steps
import Proofs.Standard.Renewals

/-! The states of the page's services against those of the implementation's, step by step. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Prover
open Statements
open VerifiableInference (ServiceTypes RandomizedOracleAlgorithm Served LinkBudget)
open FlashProve.Compiler (Protocol Strategies LinkStrategies Honest bitsOf besideSetup endRule)

theorem run_bind' {α β : Type} (h : Hash) (a : RandomizedOracleAlgorithm α) (f : α → RandomizedOracleAlgorithm β) :
    (a.bind f).run h = (a.run h).bind fun x => (f x).run h := Src.run_bind h a f

theorem run_done {α : Type} (h : Hash) (a : α) : (RandomizedOracleAlgorithm.done a).run h = PMF.pure a := rfl

def srcTurn : Turn → Served
  | .batch => .batch | .renewal => .link | .refused => .refused

def srcBudget (budget : ChosenProofBound) : LinkBudget := ⟨budget.links, budget.batches⟩

theorem count_srcTurn (turns : List Turn) (t : Turn) : (turns.map srcTurn).count (srcTurn t) = turns.count t := by
  induction turns with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.count_cons, List.count_cons, ih]; cases a <;> cases t <;> simp [srcTurn]

theorem allows_iff {A B : Type} (μ : A → B) (budget : ChosenProofBound) (turns : List Turn) (move : Option A) :
    (srcBudget budget).Allows (turns.map srcTurn) (move.map μ) ↔ budget.Allows turns move := by
  rw [ChosenProofBound.Allows_eq_old]
  cases move with
  | none => exact iff_of_eq (congrArg (· < _) (count_srcTurn turns .renewal))
  | some m =>
    refine iff_of_eq (congrArg (· < _) (Eq.trans ?_ (count_srcTurn _ .batch)))
    rw [← List.map_reverse, List.takeWhile_map]
    congr 3; funext t; cases t <;> simp [srcTurn]

theorem batchAt_eq (turns : List Turn) (n) : VerifiableInference.batchAt (turns.map srcTurn) n = batchAt turns n := by
  unfold VerifiableInference.batchAt batchAt
  rw [← List.map_take, ← count_srcTurn _ .batch, List.getElem?_map]
  rcases turns[n]? with _ | _ | _ | _ <;> simp [srcTurn]

/-- The first of the published files. There is only one. -/
def firstFiles (l : List SrcFiles) : SrcFiles := l.headD ⟨[], [], [], [], fun _ => false, [], []⟩


/-- The seals of a batch's slots, then its proof. -/
def withSeals (slots : ℕ) (file : SrcBatchFile) : Bytes :=
  ((List.range slots).map fun i => sealBytes (file.2.2 i)).flatten ++ file.1.batch

def pageTurnFile (setup : Setups) (slots : ℕ) : Option (KeyedFile ⊕ List SrcFiles) → Option (IndexKey × Bytes ⊕ ProofStrings) :=
  Option.map (Sum.map (fun f => (.of f.1, withSeals slots f.2)) fun l => pageFiles setup (firstFiles l))

def turnInput : Option (KeyedFile ⊕ List SrcFiles) → Option BitString
  | some (.inl file) => some (bitsOf (tagged 9 file.2.1.batch))
  | _ => none

def pageTurnPackage (setup : Setups) (digest : Digest) :
    Option (KeyedFile ⊕ List SrcFiles) → Option (ℕ × Option Bytes) → Option ProofStrings
  | some (.inl file), own => own.map (pagePackage setup file.2 digest)
  | _, _ => none

/-- A turn's file with what is added. -/
def addedTurn {P : HolographicProtocol} {M : Type} (A : Keyed.Adding P M) :
    Option P.BatchLayout → Option (SrcBatchFile ⊕ List SrcFiles) → Option (KeyedFile ⊕ List SrcFiles)
  | some p, some (.inl f) => some (.inl (added A p f))
  | _, f => f.bind (·.getRight?.map .inr)

/-- A bit check has the new file of its batch. -/
def newPart {R : Type} : Option (KeyedFile ⊕ List SrcFiles) → SrcFiles × List Bytes × R → SrcFiles × List Bytes × R
  | some (.inl f) => fun e => (f.2.1, e.2)
  | _ => id

/-- The new files of the turns that served a batch. -/
def batchFiles (l : List (Option (KeyedFile ⊕ List SrcFiles))) : List KeyedFile := l.filterMap (·.bind (·.getLeft?))

theorem batchFiles_batch (l f) : batchFiles (l ++ [some (.inl f)]) = batchFiles l ++ [f] := by simp [batchFiles]

theorem batchFiles_other (l z) (no : ∀ f, z ≠ some (.inl f)) : batchFiles (l ++ [z]) = batchFiles l := by
  rcases z with _ | f | _ <;> simp [batchFiles] at no ⊢

def turnOf : Option (KeyedFile ⊕ List SrcFiles) → Turn
  | some (.inl _) => .batch | some (.inr _) => .renewal | none => .refused

theorem batchFiles_at (l : List (Option (KeyedFile ⊕ List SrcFiles))) : ∀ {n i}, batchAt (l.map turnOf) n = some i →
    ∃ f, l[n]? = some (some (.inl f)) ∧ (batchFiles l)[i]? = some f := by
  induction l with
  | nil => intro n i e; simp [batchAt] at e
  | cons a l ih =>
    rintro (_ | n) i e
    · rcases a with _ | f | _ <;> simp [batchAt, turnOf] at e
      exact ⟨f, rfl, by subst e; rfl⟩
    · simp only [batchAt, List.map_cons, List.getElem?_cons_succ, List.take_succ_cons, List.count_cons, Option.ite_none_right_eq_some, Option.some.injEq] at e
      obtain ⟨f, u, v⟩ := ih (n := n) (by rw [batchAt, if_pos e.1])
      refine ⟨f, u, ?_⟩
      rw [← e.2]
      rcases a with _ | g | _ <;> simpa [batchFiles, turnOf] using v

variable {P : HolographicProtocol} (H : HonestProvers P) (secrets : P.Secrets)
  {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (A : Keyed.Adding P T.Mode) (Good : P.BatchLayout → Texts → Prop) (x : Secrets)

structure Related (side : Strategies protocol Secrets Tape) (h : Hash) (setup : Setups) (news : List KeyedFile) (state : H.State)
    (s : T.Randomness × List (SrcFiles × List Bytes × List Report)) : Prop where
  serving : ∃ l, Keyed.ServingBy H secrets Good x A side h state.ρ state.ρ' state.releases s.1 l ∧ state.published = pageFiles setup l
  setups : setup = A.setup
  bitChecks : state.openings = List.zipWith (fun f e => pageEvidence setup (f.2.1, e.2)) news s.2
  count : news.length = s.2.length

structure RelatedLinks (side : Strategies protocol Secrets Tape) (later : LinkStrategies protocol Secrets Tape) (h : Hash)
    (setup : Setups) (news : List (Option (KeyedFile ⊕ List SrcFiles))) (state : List Turn × H.State)
    (s : List Served × Option (ℕ × later.Fresh) × T.Randomness × List (SrcFiles × List Bytes × List Report)) : Prop where
  turns : s.1 = state.1.map srcTurn
  files : news.map turnOf = state.1
  renewing : Keyed.Renewing H secrets Good x A side later h state.2.ρ state.2.salts s.2.2.1
  now : s.2.1.elim (Related H secrets A Good x side h setup (batchFiles news) state.2 s.2.2) fun c =>
    Related H secrets A Good x (side.afterLink later c.1 c.2) h setup (batchFiles news) state.2 s.2.2

variable {H secrets A Good x} {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape}
  {h : Hash} {setup : Setups}

theorem run_honest_start : (honest.service x).start.run h = (honest.sample.run h).map fun r =>
    let made := (honest.release honest.first x r).evaluate h; (made.1, made.2, r, []) := by
  simp only [Honest.service, Src.run_bind, Src.run_step, PMF.pure_bind, Src.run_pure]; rfl

theorem related_start {side : Strategies protocol Secrets Tape} {a : H.Tape × Salts} {r l}
    (k : Keyed.ServingBy H secrets Good x A side h a.1 none ((H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash h)) r l) :
    Related (Report := Report) H secrets A Good x side h A.setup [] (startState H secrets h a) (r, []) :=
  ⟨⟨l, k, k.shows none rfl nofun⟩, rfl, rfl, rfl⟩

/-- The starts are coupled, and whatever else `X` says of the tapes is kept. -/
theorem start_coupled {add : Commitment → SrcFiles → Keyed.Adding P T.Mode} {X : H.Tape → Salts → T.Randomness → Prop} (k : Coupled (fun (a : H.Tape × Salts) r =>
      let first := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash h); ∃ l, let A := add first.1.commitment l
      Keyed.ServingBy H secrets Good x A honest.toStrategies h a.1 none first r l ∧ X a.1 a.2 r)
      (salted H.sampleTape 32 h) (honest.sample.run (ruledHash h))) :
    Coupled (fun (a : Commitment × ProofStrings × H.State)
        (b : Commitment × List SrcFiles × T.Randomness × List (SrcFiles × List Bytes × List Report)) =>
      let A := add b.1 (firstFiles b.2.1)
      a.1 = b.1 ∧ a.2.1 = pageFiles A.setup (firstFiles b.2.1) ∧
        Related H secrets A Good x honest.toStrategies h A.setup [] a.2.2 b.2.2 ∧ X a.2.2.ρ a.2.2.salts b.2.2.1)
      ((H.service secrets).start.run h) ((honest.service x).start.run (ruledHash h)) := by
  rw [run_start, run_honest_start]
  refine k.map fun a _ r _ ⟨l, k, more⟩ => ?_
  dsimp only
  rw [k.release]
  exact ⟨rfl, k.shows none rfl nofun, related_start k, more⟩

theorem Related.batch (slot : ∀ mode (t : Tape mode) i, honest.slot t i = i) {news state s p requests}
    (k : Related H secrets A Good x honest.toStrategies h setup news state s)
    (suits : Suits H secrets Good (honest.relation x (A.mode p)) (protocol (A.mode p)).slots p requests)
    (theirs : List VerifiableInference.ClientRequest)
    (texts : (theirs.map fun q => (q.prompt, q.output)) = H.scored secrets.1 requests) :
    Coupled (fun (a : (IndexKey × Bytes) × (ℕ → ProofStrings) × H.State)
        (b : SrcBatchFile × (ℕ → ℕ × Option Bytes) × T.Randomness × List (SrcFiles × List Bytes × List Report)) =>
      let z := added A p b.1
      a.1 = (.of z.1, z.2.1.batch) ∧
      (∀ i < requests.length, a.2.1 i = pagePackage setup z.2 (h (bitsOf (tagged 9 z.2.1.batch))) (b.2.1 i)) ∧
      Related H secrets A Good x honest.toStrategies h setup (news ++ [z]) a.2.2 b.2.2 ∧
      a.2.2.ρ = state.ρ ∧ a.2.2.salts = state.salts ∧ b.2.2.1 = s.1)
      (((H.service secrets).batch state p requests).run h) (((honest.service x).batch s (A.mode p) theirs).run (ruledHash h)) := by
  obtain ⟨l, serving, published⟩ := k.serving
  refine (batch_coupled honest slot serving published suits theirs texts s.2).mono
    fun a _ b _ ⟨file, packages, e, ea, eb, _⟩ => ⟨file, packages, ?_⟩
  rw [ea, eb]
  exact ⟨⟨⟨l, serving, published⟩, k.setups, by simp [k.bitChecks, List.zipWith_append k.count], by simp [k.count]⟩, rfl, rfl, rfl⟩

theorem Related.batchWithSeals (slot : ∀ mode (t : Tape mode) i, honest.slot t i = i) (masked : Masked H secrets) {news state s p requests}
    (k : Related H secrets A Good x honest.toStrategies h setup news state s)
    (suits : Suits H secrets Good (honest.relation x (A.mode p)) (protocol (A.mode p)).slots p requests)
    (theirs : List VerifiableInference.ClientRequest)
    (texts : (theirs.map fun q => (q.prompt, q.output)) = H.scored secrets.1 requests) :
    Coupled (fun (a : (IndexKey × Bytes) × (ℕ → ProofStrings) × H.State)
        (b : SrcBatchFile × (ℕ → ℕ × Option Bytes) × T.Randomness × List (SrcFiles × List Bytes × List Report)) =>
      let z := added A p b.1
      a.1 = (.of z.1, withSeals (P.maxBatchSize p) z.2) ∧
      (∀ i < requests.length, a.2.1 i = pagePackage setup z.2 (h (bitsOf (tagged 9 z.2.1.batch))) (b.2.1 i)) ∧
      Related H secrets A Good x honest.toStrategies h setup (news ++ [z]) a.2.2 b.2.2 ∧
      a.2.2.ρ = state.ρ ∧ a.2.2.salts = state.salts ∧ b.2.2.1 = s.1)
      (((H.serviceWithEnvelopes secrets).batch state p requests).run h) (((honest.service x).batch s (A.mode p) theirs).run (ruledHash h)) := by
  have run : ((H.serviceWithEnvelopes secrets).batch state p requests).run h = (((H.service secrets).batch state p requests).run h).map
      fun (a : (IndexKey × Bytes) × (ℕ → ProofStrings) × H.State) =>
        ((a.1.1, ((a.2.2.openings.getLast?.elim [] (·.2)).map (sealsIn (ruledHash h) (P.maskLength p))).flatten ++ a.1.2), a.2) := by
    refine (RandomizedAlgorithm.run_bind ..).trans (congrArg _ (funext fun ⟨⟨key, file⟩, package, state⟩ => ?_))
    simp only [RandomizedAlgorithm.run_bind, run_ruled, PMF.pure_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.evaluate_mapM]; rfl
  rw [run, ← PMF.map_id (RandomizedOracleAlgorithm.run _ _)]
  obtain ⟨l, serving, published⟩ := k.serving
  refine (batch_coupled honest slot serving published suits theirs texts s.2).map
    fun a _ b _ ⟨file, packages, e, ea, eb, seals⟩ => ⟨?_, packages, ?_⟩ <;> dsimp only [id]
  · rw [withSeals]; erw [← seals masked]; rw [ea, file]; simp [pageEvidence]
  · rw [ea, eb]
    exact ⟨⟨⟨l, serving, published⟩, k.setups, by simp [k.bitChecks, List.zipWith_append k.count], by simp [k.count]⟩, rfl, rfl, rfl⟩

variable (budget : ChosenProofBound)

theorem startLinks_coupled {add : Commitment → SrcFiles → Keyed.Adding P T.Mode} {X : H.Tape → Salts → T.Randomness → Prop} (k : Coupled (fun (a : H.Tape × Salts) r =>
      let first := (H.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash h); ∃ l, let A := add first.1.commitment l
      Keyed.ServingBy H secrets Good x A honest.toStrategies h a.1 none first r l ∧
        Keyed.Renewing H secrets Good x A honest.toStrategies later h a.1 a.2 r ∧ X a.1 a.2 r)
      (salted H.sampleTape 32 h) (honest.sample.run (ruledHash h))) :
    Coupled (fun (a : Commitment × ProofStrings × List Turn × H.State)
        (b : Commitment × List SrcFiles × List Served × Option (ℕ × later.Fresh) × T.Randomness × List (SrcFiles × List Bytes × List Report)) =>
      let A := add b.1 (firstFiles b.2.1)
      a.1 = b.1 ∧ a.2.1 = pageFiles A.setup (firstFiles b.2.1) ∧
        RelatedLinks H secrets A Good x honest.toStrategies later h A.setup [] a.2.2 b.2.2 ∧ X a.2.2.2.ρ a.2.2.2.salts b.2.2.2.2.1)
      ((H.renewingService budget secrets).start.run h)
      (((honest.linkingService later x).within (srcBudget budget)).start.run (ruledHash h)) := by
  have a : (H.renewingService budget secrets).start.run h =
      ((H.service secrets).start.run h).map fun a => (a.1, a.2.1, [], a.2.2) := RandomizedAlgorithm.run_bind ..
  have b : ((honest.linkingService later x).within (srcBudget budget)).start.run (ruledHash h) =
      ((honest.service x).start.run (ruledHash h)).map fun a => (a.1, a.2.1, [], none, a.2.2) := by
    refine (Src.run_bind ..).trans ?_
    erw [Src.run_bind, PMF.bind_bind]
    exact congrArg _ (funext fun _ => PMF.pure_bind ..)
  rw [a, b]
  rw [run_start, run_honest_start, PMF.map_comp, PMF.map_comp]
  refine k.map fun a _ r _ ⟨l, k, renewing, more⟩ => ?_
  dsimp only [Function.comp]
  rw [k.release]
  exact ⟨rfl, k.shows none rfl nofun, ⟨rfl, rfl, renewing, related_start k⟩, more⟩

theorem RelatedLinks.setups {side : Strategies protocol Secrets Tape} {news state s}
    (k : RelatedLinks (Report := Report) H secrets A Good x side later h setup news state s) :
    (setup = A.setup ∧ setupsOf state.2.published = setup) ∧
      state.2.openings = List.zipWith (fun f e => pageEvidence setup (f.2.1, e.2)) (batchFiles news) s.2.2.2 ∧ (batchFiles news).length = s.2.2.2.length := by
  obtain ⟨t, _ | c, s⟩ := s <;> exact ⟨⟨Related.setups k.now, (Related.serving k.now).elim fun _ e => congrArg setupsOf e.2⟩, Related.bitChecks k.now, Related.count k.now⟩

theorem RelatedLinks.batch (slot : ∀ mode (t : Tape mode) i, honest.slot t i = i) (masked : Masked H secrets) {news state s} {move : Option P.BatchLayout} {requests}
    (k : RelatedLinks H secrets A Good x honest.toStrategies later h setup news state s)
    (suits : ∀ p ∈ move, Suits H secrets Good (honest.relation x (A.mode p)) (protocol (A.mode p)).slots p requests)
    (theirs : List VerifiableInference.ClientRequest)
    (texts : move.isSome → (theirs.map fun q => (q.prompt, q.output)) = H.scored secrets.1 requests) :
    Coupled (fun (a : Option (IndexKey × Bytes ⊕ ProofStrings) × (ℕ → Option ProofStrings) × List Turn × H.State)
        (b : Option (SrcBatchFile ⊕ List SrcFiles) × (ℕ → Option (ℕ × Option Bytes)) × List Served × Option (ℕ × later.Fresh) ×
          T.Randomness × List (SrcFiles × List Bytes × List Report)) =>
      let z := addedTurn A move b.1
      a.1 = pageTurnFile setup (move.elim 0 P.maxBatchSize) z ∧
      (∀ digest, (∀ input ∈ turnInput z, digest = h input) →
        ∀ i < requests.length, a.2.1 i = pageTurnPackage setup digest z (b.2.1 i)) ∧
      RelatedLinks H secrets A Good x honest.toStrategies later h setup (news ++ [z]) a.2.2 b.2.2)
      (((H.renewingService budget secrets).batch state move requests).run h)
      ((((honest.linkingService later x).within (srcBudget budget)).batch s (move.map A.mode) theirs).run (ruledHash h)) := by
  obtain ⟨turns, state⟩ := state
  obtain ⟨turns', current, r, bitChecks⟩ := s
  obtain rfl : turns' = turns.map srcTurn := k.turns
  simp only [HonestProvers.renewingService, Service.withRenewals, VerifiableInference.LinkingService.within, allows_iff]
  by_cases allowed : budget.Allows turns move
  swap
  · rw [if_neg allowed, if_neg allowed]
    have no : addedTurn A move none = none := by cases move <;> rfl
    refine Coupled.pure ?_
    dsimp only; rw [no]
    exact ⟨rfl, fun _ _ _ _ => rfl, by simp [srcTurn], by simp [k.files, turnOf], k.renewing, (batchFiles_other news none fun _ => nofun).symm ▸ k.now⟩
  rw [if_pos allowed, if_pos allowed]
  cases move with
  | none =>
    simp only [RandomizedAlgorithm.run_bind, run_ruled, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind,
      Honest.linkingService, VerifiableInference.Service.linking, Src.run_bind, Src.run_step, Src.run_pure,
      Option.map_none, run_bind', run_done]
    rw [salted_bind]
    refine (k.renewing ((turns.map srcTurn).count .link + 1)).map fun b _ fresh _ ⟨l, serving⟩ =>
      ?_
    have e := serving.shows (some state.published) rfl (by rintro _ ⟨⟩; exact k.setups.1.2.trans k.setups.1.1)
    rw [← k.setups.1.1] at e
    dsimp only at serving e ⊢
    erw [serving.release]
    exact ⟨congrArg (some ∘ Sum.inr) e, fun _ _ _ _ => rfl, by simp [srcTurn], by simp [k.files, turnOf, addedTurn], k.renewing, ⟨l, serving, e⟩, k.setups.1.1,
      (batchFiles_other news (some (.inr _)) fun _ => nofun).symm ▸ k.setups.2.1, (batchFiles_other news (some (.inr _)) fun _ => nofun).symm ▸ k.setups.2.2⟩
  | some p =>
    simp only [Option.map_some, RandomizedAlgorithm.run_bind, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind,
      Honest.linkingService, VerifiableInference.Service.linking, Src.run_bind, Src.run_pure,
      run_bind', run_done]
    obtain _ | ⟨n, fresh⟩ := current
    · refine (Related.batchWithSeals slot masked k.now (suits p rfl) theirs (texts rfl)).map fun a _ b _ ⟨file, packages, related, e₁, e₂, e₃⟩ =>
        ⟨congrArg (some ∘ Sum.inl) file, fun d e i lt => e _ rfl ▸ congrArg some (packages i lt), by simp [srcTurn], by simp [k.files, turnOf, addedTurn], ?_, (batchFiles_batch news _).symm ▸ related⟩
      dsimp only; rw [e₁, e₂, e₃]; exact k.renewing
    · refine (Related.batchWithSeals (honest := honest.afterLink later n fresh) slot masked k.now (suits p rfl) theirs (texts rfl)).map
        fun a _ b _ ⟨file, packages, related, e₁, e₂, e₃⟩ =>
        ⟨congrArg (some ∘ Sum.inl) file, fun d e i lt => e _ rfl ▸ congrArg some (packages i lt), by simp [srcTurn], by simp [k.files, turnOf, addedTurn], ?_, (batchFiles_batch news _).symm ▸ related⟩
      dsimp only; rw [e₁, e₂, e₃]; exact k.renewing

theorem RelatedLinks.bitCheck {news state s} (k : RelatedLinks H secrets A Good x honest.toStrategies later h setup news state s) (n) :
    ∃ e : Option (SrcFiles × List Bytes × List Report),
      (H.renewingService budget secrets).ask state n () = pure ((news[n]?.bind fun f => e.map (newPart f)).map (pageEvidence setup), state) ∧
      ((honest.linkingService later x).within (srcBudget budget)).part s n () = pure (e, s) := by
  obtain ⟨turns, state⟩ := state
  obtain ⟨turns', current, r, bitChecks⟩ := s
  obtain rfl : turns' = turns.map srcTurn := k.turns
  simp only [HonestProvers.renewingService, Service.withRenewals, VerifiableInference.LinkingService.within, batchAt_eq]
  cases e : batchAt turns n with
  | none => exact ⟨none, by cases news[n]? <;> rfl, rfl⟩
  | some i =>
    refine ⟨bitChecks[i]?, ?_, rfl⟩
    obtain ⟨f, u, v⟩ := batchFiles_at news ((congrArg (batchAt · n) k.files).trans e)
    have : state.openings[i]? = _ := congrArg (·[i]?) k.setups.2.1
    rw [List.getElem?_zipWith', v] at this
    rw [u, Option.bind_some, Option.map_map]
    exact congrArg (fun z => (pure (z, turns, state) : RandomizedAlgorithm _)) (this.trans (by dsimp only; cases bitChecks[i]? <;> rfl))

end Proofs.Prover
