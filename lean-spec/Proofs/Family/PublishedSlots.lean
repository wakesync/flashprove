-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.PublishedBoxes
import Statements.Code.SlotsBoxes
import Proofs.Extra.LabelChecks
import Proofs.Extra.Pieces
import Proofs.Extra.SlotsIdle
import Proofs.Family.One
import Proofs.Groups.Near

/-! The theorems on slots, scores and digests that need no published protocol, and a corollary of two that do. -/

noncomputable section
open scoped Classical ENNReal
open Statements KL
open KL.Eval (Scored)

theorem Bridged.passingRecordGroupsHaveSmallGaps (group : KL.Final.Record)
    (passes : verifierTools.aggregateScoreTest group)
    (D : Scored) (standard : IsStandard D) (run : Eval.Run)
    (valid : ∀ r ∈ group.lines, r.score.isSome →
      ∃ score, ShowsMetScore D run r score) :
    let R := group.lines.filter (!·.probe)
    let L := lossOf run
    let M := outputTokens
    (∀ r ∈ group.lines, r.score.isSome ∧ (r.beyond.isSome ∨
      group.edge + 1 < r.prompt.length + M [r] → L [r] = 0)) ∧
    (∀ r ∈ R, r.reply ≠ [] ∧ r.ending ≠ "") ∧
    ((R.filter (·.temperature ≠ 0)).map
      fun r => Nat.ofDigits 256 (r.seed.toList.map (·.toNat))).Nodup ∧
    5 * L R ≤ 1024 * (M R + 40 * R.length) ∧
    let F := R.filter (·.ending = "finished")
    let F' := F.filter fun r => !r.cut ∧ r.temperature ∈ [0, 256]
    (∀ r ∈ F, M [r] = 1 → L [r] < 512) ∧
    (F'.countP fun r => (gapsOf run r).getLast?.any (512 ≤ ·)) ≤
      3 + 24 * F'.length / 1000 ∧
    let X (r : KL.Final.Line) : Bool :=
      let (G, _) := r.score.getD 0
      64 * (M [r] + 128) < G
    R.countP X ≤ 3 + 64 * R.length / 1000 ∧
    M (R.filter X) ≤ M R / 20 ∧
    let samples := ([0, 256].map (sampleOf group)).filter
      (30 ≤ ·.length)
    samples ≠ [] ∧ ∀ S ∈ samples,
      64 * S.length ≤ M S ∧ M S ≤ 1024 * S.length ∧
      L S ≤ 228 * M S ∧
      S.length ≤
        5 * (S.countP fun r => (gapsOf run r).all (· ≤ 2816)) ∧
      S.countP X ≤ 1 + S.length / 100 ∧
      M (S.filter X) ≤ min (M S / 20) (1024 + M S / 250) ∧
      L (S.filter (!X ·)) + 128 * M (S.filter X) ≤
        31 * (M S + 128 * S.length) ∧
      (S.map fun r =>
        min ((L [r] : ℚ) / (M [r] + min (M [r]) 128 : ℕ)) 128).sum ≤
        31 * S.length :=
  Proved.passingGroupsHaveSmallGaps group passes D standard run valid

theorem Bridged.someRecordGroupPasses :
    ∃ (group : KL.Final.Record) (D : Scored) (R : Eval.Run),
      verifierTools.aggregateScoreTest group ∧
      group.lines.length = 30 ∧
      IsStandard D ∧ (∀ text u, R.logits text u = 0) ∧
      ∀ r ∈ group.lines, r.temperature = 0 ∧ r.reply.length = 64 ∧
        ShowsMetScore D R r ⟨some 8, some 0, true⟩ :=
  Proved.someGroupPassesTheTest

theorem Bridged.segmentsCoverRequests (first w : ℕ) (wide : 2 ≤ w)
    (r : Eval.Request) :
    let pieces := requestPieces first w r
    (∀ l : List ℕ, l.length ≤ w ⌈/⌉ 4 →
      (l <:+: r.prompt → ∃ x ∈ pieces, l <:+: x.prompt) ∧
      (l <:+: r.reply → ∃ x ∈ pieces, l <:+: x.reply)) ∧
    (∀ (R : Eval.Run) added, w + 1 + added ≤ R.context →
      (∀ u ∈ first :: r.text, u < R.vocab) →
      ∀ x ∈ pieces, x.WellFormed R (some first) added) ∧
    ∀ k, verifierTools.cutRequest first (w + 1) k r.prompt r.reply =
      pieces[k]?.map fun x =>
        (x.prompt, x.reply, x.seed, x.temperature) :=
  Proved.piecesCoverTexts first w wide r

theorem Bridged.digestFixesCommitKeyLabel {Secret Secret' : Type} (S : Encoding Secret)
    (S' : Encoding Secret') (hash : Hash) (C : Commitment)
    (head head' : Bytes)
    (passes : ∃ ofSafeguard linking draw key π,
      (S.verify ofSafeguard linking draw key (C, head) π).evaluate hash)
    (passes' : ∃ ofSafeguard linking draw key π,
      (S'.verify ofSafeguard linking draw key (C, head') π).evaluate hash) :
    let x := tagged 7 (S.label ++ (head.drop 2).take 32)
    let x' := tagged 7 (S'.label ++ (head'.drop 2).take 32)
    S.label = S'.label ∨
      x ≠ x' ∧ (digestOf x).evaluate hash = (digestOf x').evaluate hash :=
  Proved.digestFixesLabel S S' hash C head head' passes passes'

theorem Bridged.verificationSplitsInTwoChecks (P : HolographicProtocol) (h : Hash)
    (C C' : Commitment) (r : ProofRequest) (p key)
    (strings : ProofStrings) (opening other : Bytes) :
    let x := r.score :: r.prompt
    (decides (P.checkAll C C' r (p, key, strings) opening)).evaluate h ↔
      P.Allows p x ∧ strings.safeguardCommitment = C' ∧
      (P.verify C x r.output (p, key, strings)).evaluate h ∧
      (decides (P.checkWithoutMessages C C'
        ⟨slotNumber strings.slotString, r.bits, opening⟩
        (p, key, { strings with slotString := other }))).evaluate h :=
  Proved.requestInTwoChecks P h C C' r p key strings opening other

theorem Bridged.slotOpeningNeedsNoQueries (P : HolographicProtocol)
    (IsValid H bound secrets) (t : ℕ) :
    (P.slotOpeningProver IsValid H bound secrets t).WorksAtMost
      (Set.range (.inl ∘ .inl))ᶜ t := by
  refine ⟨?_, ?_⟩
  · rintro keys s ((y | y) | y) i u
    exacts [(i ⟨y, rfl⟩).elim, trivial, trivial]
  · rintro x l y n u a
    obtain ⟨y, rfl⟩ := not_not.1 n
    exact ENat.natCast_lt_natCast.2 (by convert (Proofs.Extra.Idle.twice l).trans_lt a.1)

open Proofs.Games Proofs.Steps Proofs.Core.At Proofs.Extra.Sharp in
theorem Single.digestsAnnouncedInStages {claim} (P : ExplicitProtocol claim) (i : ℕ)
    (small : P.argument.index.toRandomized.QueryBound i)
    (E E') (δ ε : ℕ → ℝ≥0∞)
    (stable : IsStable (fun C Q => (E C Q, E' C Q)) δ)
    {Answer : Type} (check Wrong)
    (rarely : (P.extractor E E').RarelyFooled (Answer := Answer) ε check Wrong)
    (n : ℕ) (adversary : P.argument.Keys → Bounded n
      ((Commitment × Bytes) × (Commitment × Bytes) × Answer)) :
    Prob (do
        let (some (keys, (C, head), (C', head'), answer), all) ←
          (afterIndexer P.argument.index adversary).withTrace | pure False
        let passes ← (check keys (C, head) (C', head') answer).toRandomized
        let After (D : Commitment) (Q : Trace) :=
          Q <+: all ∧ List.ofFn D ∈ Q.queries
        pure (passes = true ∧ ¬ ∃ M B,
          (∀ Q, After C Q → E C Q = M) ∧ (∀ Q, After C' Q → E' C' Q = B) ∧
          ¬ Wrong M B answer))
      {won | won} ≤ ε n + δ (i + n) := by
  let A := P.argument
  let late (c : A.Commitment × A.Commitment × Answer) : (A.Commitment × A.Commitment) × Bounded 0 Answer := ((c.1, c.2.1), ⟨pure c.2.2, trivial⟩)
  let other : A.Keys → Bounded n ((A.Commitment × A.Commitment) × Bounded 0 Answer) := fun keys => ⟨late <$> (adversary keys).1, (queryBound_map ..).2 (adversary keys).2⟩
  let c := afterIndexer A.index adversary
  have e' : afterIndexer A.index other = Option.map (fun x => (x.1, late x.2)) <$> c := by
    simp only [afterIndexer, other, c, map_bind]
    refine bind_congr fun | none => rfl | some _ => ?_
    simp only [bind_map_left, map_bind]; rfl
  have bound : c.QueryBound (i + (n + 0)) := bound_bind small fun
    | none => trivial | some keys => bound_bind (adversary keys).2 fun _ => trivial
  refine le_trans (prob_le_add fun h => ?_) (add_le_add (rarely n 0 other) (stable _ ((fun _ => ()) <$> c) ((queryBound_map ..).2 bound)))
  erw [e']
  simp only [RandomizedAlgorithm.run_bind, logged_map, PMF.bind_map]
  refine bind_le_add _ fun ⟨o, Q₁⟩ => ?_
  obtain _ | ⟨keys, ⟨C, _⟩, ⟨C', _⟩, a⟩ := o
  · exact le_trans (le_of_eq ((PMF.toOuterMeasure_pure_apply False _).trans (if_neg id))) bot_le
  simp only [late, Function.comp, Option.map_some, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact bot_le
  rename_i won
  by_cases wrong : Wrong (E C Q₁) (E' C' Q₁) a
  · exact le_add_right (if_pos ⟨won.1, wrong⟩).ge
  refine le_add_left (if_pos (by_contra fun k => won.2 ⟨_, _, fun Q a => congrArg Prod.fst (by_contra fun e : ¬ (E C Q, E' C Q) = _ => k ⟨_, _, a.1, a.2, e⟩),
    fun Q a => congrArg Prod.snd (by_contra fun e : ¬ (E C' Q, E' C' Q) = _ => k ⟨_, _, a.1, a.2, e⟩), wrong⟩)).ge

/-- From completeness of batch provers and the theorem on the explicit verifier, for any protocol and verifier. -/
theorem Proofs.Family.acceptsHonest {claim} (P : ExplicitProtocol claim) (V : ExplicitVerifier)
    (complete : ∀ chosen, claim.bound.Covers chosen → ∀ x ∈ P.provers, let Z := P.iop.batchProver P.IsValid x.provers chosen .univ
      ∀ hash, ∀ keys ∈ P.iop.generateKeys.evaluate hash, ∀ n k (session : Z.Session n k), ∀ view ∈ ((session.real keys).run hash).support,
        P.iop.DisclosedPass session.secrets.val hash keys.commitKeys keys.indexKey view)
    (decisions : ∃ read : (variant : ℕ) → Option Bytes → Option P.iop.BatchLayout, (∀ p, ∃ i bytes, read i bytes = some p) ∧
      ∀ logging i bytes key C strings requests, V logging i bytes key C strings requests = requests.map fun (r, client, opening) => (read i bytes).any fun p =>
        (decides (P.iop.checkAll C strings.safeguardCommitment r (p, key, { strings with slotString := client }) opening)).evaluate blake2bHash) :
    ∀ p, ∃ i bytes, ∀ chosen, claim.bound.Covers chosen →
    ∀ x ∈ P.provers, ∀ keys ∈ P.iop.generateKeys.evaluate blake2bHash,
      let Z := P.iop.batchProver P.IsValid x.provers chosen .univ
      ∀ n k (session : Z.Session n k),
      ∀ view ∈ ((session.real keys).run blake2bHash).support,
      ∀ disclosed strings own,
        (some (p, disclosed), strings, own) ∈ view.proofs → ∀ logging,
        V logging i bytes (keys.indexKey p)
            view.key.commitment strings
            (disclosed.zipWith (fun (_, r) pair => (r, pair)) own) =
          disclosed.map fun _ => true := by
  obtain ⟨read, all, eq⟩ := decisions
  intro p
  obtain ⟨i, bytes, e⟩ := all p
  refine ⟨i, bytes, fun chosen covered x u keys made n k session view v shown strings own m logging => ?_⟩
  obtain ⟨-, named, each⟩ := (complete chosen covered x u _ keys made n k session view v).2 _ _ _ m
  have all {α β γ} {R : α → β → Prop} {l l'} (k : List.Forall₂ R l l') {f : α → β → γ} {t : γ → Bool} (yes : ∀ x y, R x y → t (f x y) = true) : (l.zipWith f l').map t = l.map fun _ => true := by
    induction k <;> simp_all
  rw [eq]
  simp only [e, Option.any_some, named]
  exact all each fun ⟨_, _⟩ ⟨_, _⟩ ok => named ▸ ok.2
