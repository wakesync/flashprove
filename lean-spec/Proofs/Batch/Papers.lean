-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Batch.Assemble
import Proofs.Plans.Kernel

/-! The hypotheses of `runs_kernel` and `Hands` for the kernel of any checked papers, and `Realizes` for any kernel. -/

noncomputable section
namespace Proofs.Batch
open Statements Proofs.Prover Proofs.Writer HashCore.F128
open Proofs.Plans (KernelOf tapesOf)
open FlashProve.Compiler.CodeToy (uniform)

theorem ruled_batch {S : KL.Guarded p128} {H : KL.PairPlans} (plans : H.passes S.toPair) {V : KL.Witness S.model}
    (total : S.model.Total (S.plansOf H false) V) : 0 < S.batch.rules.length :=
  Nat.zero_lt_of_lt (((total V.blank).1.trans_eq (List.length_map _)).trans_eq (of_decide_eq_true plans).2.1)

theorem steers {F : KL.Final.PublicFiles} {X : KL.Klv.Scrolls} {S : KL.Guarded p128} (K : KernelOf F.schedules S) (yes : S.passes)
    (passes : (X.plans F.schedules.pair).passes F.schedules.pair) (ruled : 0 < S.batch.rules.length) :
    Steers (batchProgramOf F X S.Format) S (X.plans F.schedules.pair) where
  mask := by
    rw [batchProgramOf, Top.mask_of _ F.schedules.pair.config (KL.PairPlans.begin F.schedules.pair false) _ _ _ _ _ rfl]
    rfl
  follows second s ω t result keeps ours σ same := (Plans.instructs_batch K passes ruled second s).follow_eq t ω result
    (fun _ e => Option.some.inj ((Iop.online_runs yes second).symm.trans e) ▸ same) σ 0

section
variable {T : KL.Klv.Papers} {X : KL.Klv.Scrolls} {S : KL.Spun p128} {proofs most round all}
  (K : KernelOf T S) (v : S.Vouched round all) (honest : KL.Klv.honest T X proofs most)
include K v honest

theorem ready (s) : Ready (S.at s) (X.plans T.pair) := by
  obtain ⟨⟨plans, hopes, -, far⟩, rare, -⟩ := KL.Klv.honest_plain honest K.pair K.pt K.gen
  refine ⟨v.passes, v.settled s, (KL.Spun.settled v s).2, plans, ?_, _, _, hopes, far, rare.trans_lt (by rw [one_div, ENNReal.inv_lt_one]; norm_num)⟩
  simp only [KL.Klv.honest, KL.Klv.efforts, KL.Klv.measured, Bool.and_eq_true, decide_eq_true_eq] at honest
  exact (K.pair ▸ honest.2.1.1 : 0 < S.toPair.slots)

theorem begins {W : S.Witnesses} (meets : S.Meets (X.plans T.pair) W) : Begins S (X.plans T.pair) W :=
  have k := (KL.Klv.honest_plain honest K.pair K.pt K.gen).1
  ⟨v.passes, k.1, v.settled, meets.1, meets.2.1, k.2.2.1⟩

theorem begins_link {W : S.Witnesses} (meets : S.Meets (X.plans T.pair) W) (links : KL.Klv.honestLinks T X) :
    Begins S.atLink (S.after (X.plans T.pair) (X.links T.pair)) (W.atLink S) :=
  have k := (KL.Klv.links_plain honest links K.pair K.pt K.gen (budget := ⟨0, 0⟩) (Nat.zero_le _) 0 0).1
  (begins K v honest meets).atLink k.2.1 k.2.2.2.1

end

theorem copies {F : KL.Final.PublicFiles} {X : KL.Klv.Scrolls} (u : Plans.Usable F.schedules X) (N : KL.Klv.Meaning)
    {format : Bool → CommitmentFormat} {c c'} (weights : format false = formatOf F.schedules false c)
    (safeguard : format true = formatOf F.schedules true c') {M s w g} (a : M false s = w) (b : M true s = g) (drawn) :
    Copies format M (tapesOf drawn) s ((F.schedules.guarded N).at s) (X.plans F.schedules.pair) w g drawn :=
  ⟨a, b, weights ▸ congrArg Prod.snd ((u.model N c s).encode_copy drawn.1 w),
    safeguard ▸ congrArg Prod.snd ((u.safe N c' s).encode_copy drawn.2 g)⟩

theorem batch_work {S : KL.Guarded p128} (toils : ∀ second, S.toils second 32) (second j) : (S.batchLayout second).work j ≤ 32 :=
  getD_le (of_decide_eq_true (toils second)).2 j

section spun
variable {P : HolographicProtocol} (HP : HonestProvers P) (secrets : P.Secrets)
  (S : KL.Spun p128) (H : KL.PairPlans) (W : S.Witnesses) (x : S.Secrets) (trees : ℕ)
  (reel : S.Reel H → HP.BatchTape) (μ : P.BatchLayout → S.Mode) (Good : P.BatchLayout → Texts → Prop)

/-- `Batches` for a single kernel. It comes from `runs_kernel` at `(W.at · x)` and `(W.load · x)`. -/
abbrev SpunBatches := Batches HP secrets S H W x trees reel S.strings.batch (S.entry H W)
  (fun m x drawn t texts s => (S.at s).attemptBoth H (W.at s x) false m (W.load s x) drawn t texts) μ Good

/-- The page's protocol is this kernel's. -/
structure SpunFits : Prop where
  some : Nonempty P.BatchLayout
  same : ∀ p, P.Matches p (FlashProve.Iop.Family.linked (T := S.kinds S.bareKinds id) S.strings S.spun (μ p))
  slots : ∀ p, P.maxBatchSize p = S.slots
  enough : Enough S.toPair trees

variable {HP secrets S H W x trees reel μ Good} {tape : S.Both H → HP.Tape} (fits : SpunFits S trees μ)
  (hands : Hands HP secrets S H W x trees tape reel) (runs : ∀ drawn, SpunBatches HP secrets S H W x trees reel μ Good (tape drawn) none drawn)
include fits hands

theorem SpunFits.source : (sourceOf S H S.strings.batch S.spun.batch).Fits P μ trees :=
  fits_of fits.some fits.same (fun _ _ => batch_work hands.begins.toils _)
    (fits.enough.imp_right fun k => ⟨k.1, fun p => (fits.slots p).trans_le k.2.1⟩)

include runs

theorem spun_dressed (first) : Realizes HP secrets (T := S.dressedTypes H) μ Good x
    (S.dressed H W first trees).toStrategies (S.dressed H W first trees).sample :=
  (sourceOf S H S.strings.batch S.spun.batch).realizes (S.workers H W S.bareKinds id id) x (fits.source hands)
    (S.customs H W S.bareKinds id id first) (S.even H W S.bareKinds id id first) (hands.first runs)

theorem spun_links {link L} (more : LinkHands HP secrets S H W x trees tape link L)
    (runs' : ∀ drawn fresh, SpunBatches HP secrets S H W x trees reel μ Good (tape drawn) (some (link fresh)) (S.renewBoth H drawn fresh)) (first) :
    RealizesLinks HP secrets (T := S.dressedTypes H) μ Good x
      (S.dressed H W first trees).toStrategies (S.dressed H W first trees).sample (S.later H W L first trees) :=
  (sourceOf S H S.strings.batch S.spun.batch).realizesLinks (S.workers H W S.bareKinds id id) x (fits.source hands)
    (S.customs H W S.bareKinds id id first) (S.even H W S.bareKinds id id first) (uniform _) (S.linkers H W L) (S.renewBoth H)
    (hands.links runs more runs')

end spun

section troupe
variable {P : HolographicProtocol} (HP : HonestProvers P) (secrets : P.Secrets) {I : Type} (C : KL.Troupe p128 I) (x : C.Secrets)
  (reel : C.S.Reel C.H → HP.BatchTape) (μ : P.BatchLayout → C.Mode) (Good : P.BatchLayout → Texts → Prop)

abbrev attemptOf (m : C.Mode) (x : C.Secrets) (drawn : C.S.Both C.H) (t : C.S.Reel C.H) (texts : Texts) (s : List Bytes) :
    Bytes → Bytes → Bool → FlashProve.Iop.Prover ℕ (KL.System.Outcome p128) :=
  ((C.crew s x).at m.1).attemptBoth (C.plan m.1) ((C.crew s x).wit m.1) false m.2 (C.W.load s x) drawn t texts

abbrev TroupeBatches := Batches HP secrets C.S C.H C.W x (2 ^ 26) reel C.strings.batch C.entry (attemptOf C) μ Good

variable {HP secrets C x reel μ Good}

theorem ready_of_steady {w b n g ε} (k : C.Steady w b n g ε) (small : ε < 1) (i s) : Ready ((C.crew s x).at i) (C.plan i) :=
  have k := k.1 s x
  have ⟨plans, _, certs, tails, a, b, c⟩ := k.plans i
  ⟨(k.each i).passes, (k.each i).settled, (k.each i).fed, plans, (k.small.2 i).1.1.1, certs, tails, a, b, c.trans_lt small⟩

theorem runs_troupe {Φ : Parameters} {p : Φ.BatchLayout} {m : C.Mode} {plan : ProverProgram}
    (D : Describes Φ p (C.room m.1) m.2) (plain : Φ.index = none) (steers : Steers plan (C.room m.1) (C.plan m.1)) (r : ∀ s, Ready ((C.crew s x).at m.1) (C.plan m.1))
    (requests) (zero : C.W.model.branch x.1 = 0) (ruled : 0 < (C.room m.1).batch.rules.length) (met : C.Met x m requests) (t : C.S.Reel C.H)
    {Valid : List Token → List Token → Prop} {verdictAt : ℕ → ℕ}
    (valid : ∀ text ∈ KL.System.texts requests, Valid text.1 text.2 ↔ C.relation x.1 m text.1 text.2) (empty : ¬Valid [] [])
    (verdicts : ∀ slot < (C.room m.1).slots, verdictAt slot = C.verdict m x (KL.System.texts requests) slot)
    {format M ρ} (drawn : C.S.Both C.H) (c : ∀ s, Copies format M ρ s (C.S.at s) C.H x.1.1 (C.W.load s x).2.1 drawn)
    {tables : List Bytes → Arrays Scalar}
    (same : ∀ s, tables s = Function.update (C.tables s m x (KL.System.texts requests)) KL.guardWts (C.W.load s x).2.1) :
    Runs (2 ^ 26) (C.strings.batch m).slots (KL.System.texts requests)
      (onlineOf Φ plan p format M tables Valid verdictAt ρ (Top.tapeOf t) (KL.System.texts requests))
      (fun s => (C.S.at s).Indexed C.H (C.W.load s x) drawn) (fun s => (C.S.at s).copies C.H (C.W.load s x) drawn)
      (fun s a b second => (C.strings.batch m).online s [0, second.toUInt8] (a, []) (b, []))
      (C.entry m x t (KL.System.texts requests)) (attemptOf C m x drawn t (KL.System.texts requests)) := by
  have k := runs_with (gd := fun s => (C.S.at s).guardData) (sh := fun s => (C.S.at s).Shaped) D plain steers r (fun s => (C.crew s x).wit m.1) (fun s => C.W.load s x) requests (fun _ => zero) ruled met t
    (fun _ => valid) empty (fun _ => verdicts) drawn (fun s => ⟨(c s).1, (c s).2, (c s).3, (c s).4⟩) same (enough_page _)
  exact ⟨k.entry, k.plays, k.accepts⟩

theorem troupe_links {tape link L} (some : Nonempty P.BatchLayout)
    (same : ∀ p, P.Matches p (FlashProve.Iop.Family.linked (T := C.kinds (C.S.Both C.H)) C.strings C.spun (μ p)))
    (toils : ∀ i second, (C.room i).toils second 32)
    (hands : Hands HP secrets C.S C.H C.W x (2 ^ 26) tape reel) (more : LinkHands HP secrets C.S C.H C.W x (2 ^ 26) tape link L)
    (runs : ∀ drawn, TroupeBatches HP secrets C x reel μ Good (tape drawn) none drawn)
    (runs' : ∀ drawn fresh, TroupeBatches HP secrets C x reel μ Good (tape drawn) (.some (link fresh)) (C.S.renewBoth C.H drawn fresh)) (first blank V) :
    RealizesLinks HP secrets (T := C.dressedTypes) μ Good x
      (C.dressed first blank V (2 ^ 26)).toStrategies (C.dressed first blank V (2 ^ 26)).sample (C.later L first blank V (2 ^ 26)) :=
  (sourceOf C.S C.H C.strings.batch C.spun.batch).realizesLinks C.workers x
    (fits_of some same (fun p _ => batch_work (toils (μ p).1) _) (.inl rfl))
    (C.customs first blank V) (C.even first blank V) (uniform _) (KL.Spun.linkers C.S C.H C.W L) (C.S.renewBoth C.H)
    (hands.links runs more runs')

theorem follows_each {P : HolographicProtocol} {HP : HonestProvers P} {secrets S H W x trees tape reel link L} {Mode : Type}
    {batch : Mode → FlashProve.Iop.Online ℕ ℕ} {laid entry attempt μ Good} (hands : Hands HP secrets S H W x trees tape reel)
    (runs : ∀ drawn, Batches HP secrets S H W x trees reel batch entry attempt μ Good (tape drawn) none drawn)
    (more : LinkHands HP secrets S H W x trees tape link L)
    (runs' : ∀ drawn fresh, Batches HP secrets S H W x trees reel batch entry attempt μ Good (tape drawn) (some (link fresh)) (S.renewBoth H drawn fresh))
    (hash ρ r) (e : ρ = tape r) :
    (sourceOf S H batch laid).FollowsFirst HP secrets μ Good trees (fun _ => uniform (S.Reel H)) (workersOf S H W batch laid entry attempt) x ρ r ∧
      Coupled (fun ρ' fresh => (sourceOf S H batch laid).FollowsLink HP secrets μ Good trees (fun _ => uniform (S.Reel H))
          (workersOf S H W batch laid entry attempt) x ρ ρ' r (S.linkers H W L x r fresh) (S.renewBoth H r fresh))
        (HP.sampleLinkTape.run hash) ((uniform (S.Both H)).run (ruledHash hash)) := by
  subst e
  exact ⟨follows_of (ρ' := none) (hands.begins.opens x r) hands.sampleBatch (hands.model r) (hands.guard r) (runs r),
    .of_map_left link (by rw [more.sample, Plans.run_uniform]) fun fresh _ =>
      follows_of (ρ' := some _) (more.begins.opens_link x r fresh) hands.sampleBatch (more.model r fresh) (more.guard r fresh) (runs' r fresh)⟩

set_option backward.isDefEq.respectTransparency false in
/-- `Batch.troupe_links`, for each draw. -/
theorem troupe_matched {tape link L} (some : Nonempty P.BatchLayout)
    (same : ∀ p, P.Matches p (FlashProve.Iop.Family.linked (T := C.kinds (C.S.Both C.H)) C.strings C.spun (μ p)))
    (toils : ∀ i second, (C.room i).toils second 32)
    (hands : Hands HP secrets C.S C.H C.W x (2 ^ 26) tape reel) (more : LinkHands HP secrets C.S C.H C.W x (2 ^ 26) tape link L)
    (runs : ∀ drawn, TroupeBatches HP secrets C x reel μ Good (tape drawn) none drawn)
    (runs' : ∀ drawn fresh, TroupeBatches HP secrets C x reel μ Good (tape drawn) (.some (link fresh)) (C.S.renewBoth C.H drawn fresh))
    (first blank V h) (a : HP.Tape × Salts) (r : C.S.Both C.H × Salts) (e : a.1 = tape r.1) (near : Near (2 ^ 26) a.2 r.2) :
    let side := (C.dressed first blank V (2 ^ 26)).toStrategies
    Serving (T := C.dressedTypes) HP secrets μ Good x side h a.1 none ((HP.commitOutputs secrets a.1 none a.2 a.2).evaluate (ruledHash h)) r ∧
      Renewing (T := C.dressedTypes) HP secrets μ Good x side (C.later L first blank V (2 ^ 26)) h a.1 a.2 r := by
  let Z := sourceOf C.S C.H C.strings.batch C.spun.batch
  have fits : Z.Fits P μ (2 ^ 26) := fits_of some same (fun p _ => batch_work (toils (μ p).1) _) (.inl rfl)
  have f := follows_each (S := C.S) (H := C.H) (W := C.W) (laid := C.spun.batch) hands runs more runs' h a.1 r.1 e
  let laws := C.customs first blank V; let draws := C.even first blank V
  exact ⟨Z.serving x fits f.1 near near (Z.dressed (2 ^ 26) laws draws).toStrategies r (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ _ _ => rfl) h,
    fun number => (salted_near f.2 fits.most 32).mono fun _ _ fresh _ ⟨f, near', _⟩ =>
      Z.serving x fits f near near'
        ((Z.dressed (2 ^ 26) laws draws).toStrategies.afterLink
          (Z.later (2 ^ 26) laws draws (uniform _) (KL.Spun.linkers C.S C.H C.W L) (C.S.renewBoth C.H)) number fresh) r
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) h⟩

theorem met_tagged (free : ∀ i, (C.room i).toPair.unkeyed) (free' : ∀ i, (C.plans i).unkeyed) (front) {i m l} (tag) (k : C.Met x ⟨i, m⟩ l) :
    (C.tagged front).Met x ⟨i, m, tag⟩ l := fun s =>
  (KL.Guarded.met_through (S := (C.crew s x).at i) (f := Prod.fst) (free i)
    (fun _ => (C.room i).feed_off fun _ h => Function.update_of_ne (KL.off_points h) ..) (free' i) rfl rfl rfl).2 (k s)

theorem runs_tagged {Φ : Parameters} {p : Φ.BatchLayout} {i m tag front} {plan : ProverProgram}
    (D : Describes Φ p ((C.room i).tagged (front i)) (m, tag)) (plain : Φ.index = none) (steers : Steers plan ((C.room i).tagged (front i)) (C.plan i))
    {w b n g ε} (steady : (C.tagged front).best.Steady w b n g ε) (small : ε < 1)
    (requests) (zero : C.W.model.branch x.1 = 0) (ruled : 0 < (C.room i).batch.rules.length) (met : (C.tagged front).Met x ⟨i, m, tag⟩ requests) (t : C.S.Reel C.H)
    {Valid : List Token → List Token → Prop} {verdictAt : ℕ → ℕ}
    (valid : ∀ text ∈ KL.System.texts requests, Valid text.1 text.2 ↔ C.relation x.1 ⟨i, m⟩ text.1 text.2) (empty : ¬Valid [] [])
    (verdicts : ∀ slot < (C.room i).slots, verdictAt slot = C.verdict ⟨i, m⟩ x (KL.System.texts requests) slot)
    {format M ρ} (drawn : C.S.Both C.H) (c : ∀ s, Copies format M ρ s (C.S.at s) C.H x.1.1 (C.W.load s x).2.1 drawn)
    {tables : List Bytes → Arrays Scalar}
    (same : ∀ s, tables s = Function.update (C.tables s ⟨i, m⟩ x (KL.System.texts requests)) KL.guardWts (C.W.load s x).2.1) :
    let B := (C.tagged front).best; let m : B.Mode := ⟨i, m, tag⟩
    Runs (2 ^ 26) (B.strings.batch m).slots (KL.System.texts requests)
      (onlineOf Φ plan p format M tables Valid verdictAt ρ (Top.tapeOf t) (KL.System.texts requests))
      (fun s => (B.S.at s).Indexed B.H (B.W.load s x) drawn) (fun s => (B.S.at s).copies B.H (B.W.load s x) drawn)
      (fun s a b second => (B.strings.batch m).online s [0, second.toUInt8] (a, []) (b, []))
      (B.entry m x t (KL.System.texts requests)) (attemptOf B m x drawn t (KL.System.texts requests)) :=
  runs_troupe (C := (C.tagged front).best) (m := ⟨i, m, tag⟩) D plain steers (ready_of_steady steady small i) requests zero ruled
    (KL.Troupe.Fits.met (C := C.tagged front) ⟨_, met⟩) t valid empty verdicts drawn c fun s => (same s).trans (congrArg (Function.update · _ _) (met.own s).symm)

end troupe

section held
variable {P : HolographicProtocol} {HP : HonestProvers P} {secrets : P.Secrets} {S : KL.Spun p128} {H : KL.PairPlans} {W : S.Witnesses} {x : S.Secrets} {trees : ℕ}

theorem Hands.held {tape reel} (k : Hands HP secrets S H W x trees tape reel) : Hands HP.held secrets S H W x trees tape reel :=
  ⟨k.begins, k.sample, fun h m => k.sampleBatch h m.1, k.model, k.guard⟩
theorem LinkHands.held {tape link L} (k : LinkHands HP secrets S H W x trees tape link L) : LinkHands HP.held secrets S H W x trees tape link L :=
  ⟨k.begins, k.sample, k.model, k.guard⟩
theorem Hands.tagged {tape reel front} (k : Hands HP secrets S H W x trees tape reel) (b : Begins (S.tagged front) H (W.tagged front)) :
    Hands HP secrets (S.tagged front) H (W.tagged front) x trees tape reel :=
  ⟨b, k.sample, k.sampleBatch, fun d s => let c := k.model d s; ⟨c.1, c.2, c.3, c.4⟩, fun d s => let c := k.guard d s; ⟨c.1, c.2, c.3, c.4⟩⟩
theorem LinkHands.tagged {tape link L front} (k : LinkHands HP secrets S H W x trees tape link L)
    (b : Begins (KL.Spun.atLink (S.tagged front)) ((S.tagged front).after H L) ((W.tagged front).atLink _)) :
    LinkHands HP secrets (S.tagged front) H (W.tagged front) x trees tape link L :=
  ⟨b, k.sample, fun d f s => let c := k.model d f s; ⟨c.1, c.2, c.3, c.4⟩, fun d f s => let c := k.guard d f s; ⟨c.1, c.2, c.3, c.4⟩⟩
end held
end Proofs.Batch
