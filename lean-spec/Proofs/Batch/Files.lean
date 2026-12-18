-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalKeyedSealedRooms
import Proofs.Batch.Papers
import Proofs.Iop.Files
import Proofs.Outputs.Equiv
import Proofs.Plans.Files
import Proofs.Setup.Admitted

/-! The hypotheses of the assembly, for checked files and accepted plans. -/

noncomputable section
namespace Proofs.Batch
open Statements Proofs.Prover Proofs.Witnesses HashCore.F128
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} {contents : Fin (files.last + 1) → KL.Klv.Scrolls} {T : Tables files}
open Proofs.Plans (tapesOf KernelOf)
open Top (tapeOf)

theorem kernelOf (F : KL.Final.PublicFiles) : KernelOf F.schedules F.kernel := {}

theorem describes (i p) : Describes (files.parameters i) p (files.rooms.setup i).kernel (files.placeEquiv i p) :=
  ⟨files.sameBatch i, files.slots_eq i, (KL.Final.Proof.facts (files.rooms.setup i)).1, files.arrays_eq i p,
    fun _ lt => files.clientArrays_eq_of i Proofs.Hash.noiseAt_eq p _ lt, files.bitsReadArrays_eq i p _⟩

theorem room_facts [files.Faithful] (accepted : Accepted files contents) (i p) {R : KL.Guarded p128} (e : R = (files.rooms.setup i).kernel)
    {m : R.Mode} (hm : m ≍ files.placeEquiv i p) {H} (eH : H = (contents i).plans (files.contents i).schedules.pair)
    (ruled : 0 < R.once.rules.length) :
    Describes (files.parameters i) p R m ∧ Steers (batchProgramOf (files.variant i) (contents i) files.IsWeights) R H ∧
      (∀ s, Ready (R.at s) H) ∧ 0 < R.batch.rules.length := by
  subst e eH
  obtain rfl := eq_of_heq hm
  obtain ⟨most, -, honest⟩ := (accepted.sane i).honest
  have ruled := ruled.trans_eq (of_decide_eq_true (accepted.sane i).passes).2.1
  rw [show files.IsWeights = _ from congrArg Prod.fst (files.conditions_eq i)]
  exact ⟨describes i p, steers (kernelOf _) (files.kernel_passes i) (accepted.sane i).passes ruled,
    ready (kernelOf (files.rooms.setup i).toPublicFiles) (Setup.vouched (files.rooms.setup i)) honest, ruled⟩

theorem tagged_facts [files.Faithful] (accepted : Accepted files contents) (i p) {R : KL.Guarded p128} (e : R = (files.rooms.setup i).kernel)
    {m : R.Mode} (hm : m ≍ files.placeEquiv i p) {H} (eH : H = (contents i).plans (files.contents i).schedules.pair)
    (ruled : 0 < R.once.rules.length) (front tag) :
    Describes (pointed (files.parameters i) (tag.1.drop 32)) p (R.tagged front) (m, tag) ∧ Steers (batchProgramOf (files.variant i) (contents i) files.IsWeights) (R.tagged front) H ∧
      (∀ s, Ready ((R.tagged front).at s) H) ∧ 0 < R.batch.rules.length := by
  obtain ⟨D, steers, -, ruled⟩ := room_facts accepted i p e hm eH ruled
  subst e eH
  obtain ⟨most, -, honest⟩ := (accepted.sane i).honest
  have F : (files.rooms.setup i).kernel.Formed := (files.formed i).1
  exact ⟨D.tagged F rfl front tag, steers.tagged front, ready (S := (files.rooms.setup i).kernel.tagged front) {}
    (KL.Spun.vouched_tagged (Setup.vouched (files.rooms.setup i)) F.free F.none) honest, ruled⟩

theorem room_toils (accepted : Accepted files contents) (i second) : (files.rooms.setup i).kernel.toils second 32 := by
  obtain ⟨most, -, honest⟩ := (accepted.sane i).honest
  exact (KL.Klv.honest_plain (S := (files.rooms.setup i).kernel) honest rfl rfl rfl).1.2.2.1 second

theorem not_valid_nil (w y) : ¬files.iop.ValidOutput w [] y := fun h => absurd h.1.2.2.2.1 (Nat.lt_irrefl 0)

theorem valid_iff [files.Faithful] (O : files.OutputsAgree) {p texts} (admitted : files.iop.Admitted p (requestsOf texts)) (w) :
    ∀ text ∈ texts, files.iop.ValidOutput w text.1 text.2 ↔
      (files.rooms.setup p.1).ValidOutput ((files.weightsEquiv w).at p.1) text.1 text.2 := by
  rintro ⟨x, y⟩ m
  rw [O.validOutput_room_iff]
  refine (and_iff_right_of_imp fun v => ?_).symm
  rcases x with _ | ⟨c, x⟩
  · exact (not_valid_nil _ _ v).elim
  exact (O.wellFormed_room p.1 _ _).1 ((files.wellFormed_iff_at admitted (List.mem_map_of_mem m) c).1 v.1)

theorem admitted_texts {p : files.iop.BatchLayout} {requests} (h : files.iop.Admitted p (requestsOf (KL.System.texts requests))) :
    (files.rooms.setup p.1).Admitted (files.placeEquiv p.1 p.2) requests :=
  (files.src_admitted_iff p.1 p.2 requests).2 ((congrArg _ List.map_map).mp h.1)

theorem few_of {S : KL.Pair} {trees} (enough : Enough S trees) : Plans.Few S false trees :=
  enough.symm.imp_left fun k g second => (k.2.2 second).2 g

theorem few_link {S : KL.Pair} {trees} (enough : Enough S.atLink trees) : Plans.Few S true trees :=
  enough.symm.imp_left fun k g second => by have := (k.2.2 second).2 g; rwa [KL.Pair.side_atLink] at this

theorem texts_onto (texts : Texts) : ∃ requests, KL.System.texts requests = texts :=
  ⟨texts.map fun t => ⟨0, t.1, t.2⟩, by simp [KL.System.texts, Function.comp_def]⟩

local notation "S₀" => KL.Final.PublicFiles.kernel (KL.Final.Setup.toPublicFiles (KL.Final.Rooms.setup (ParsedVerifierDescription.rooms files) 0))
local notation "H₀" => KL.Klv.Scrolls.plans (contents 0) (KL.Klv.Papers.pair (KL.Final.Files.schedules (files.contents 0)))
local notation "L₀" => KL.Klv.Scrolls.links (contents 0) (KL.Klv.Papers.pair (KL.Final.Files.schedules (files.contents 0)))

theorem begins_named {S : KL.Spun p128} {H W} (k : Begins S H W) (y) {V : (S.named y).Witnesses} (model : V.model.branch = W.model.branch ∧ V.model.once = W.model.once)
    (safe : ∀ s, (V.safe s).branch = (W.safe s).branch ∧ (V.safe s).once = (W.safe s).once) : Begins (S.named y) H V := by
  refine ⟨KL.Pair.passes_named _ _ k.passes, KL.PairPlans.passes_named _ _ k.plans, k.settled, fun w => ?_, fun s w => ?_,
    fun s => KL.Pair.toils_named _ _ (k.toils s)⟩
  · rw [model.1, model.2]; exact ⟨(k.model w).1, (k.model w).2.1, nofun⟩
  · rw [(safe s).1, (safe s).2]; exact ⟨(k.safe s w).1, (k.safe s w).2.1, nofun⟩

theorem _root_.Proofs.Writer.Commits.direct {Secret Secret' trees} {S : Encoding Secret} {secret} {c : Committer S} {scheme : FlashProve.Iop.Scheme ℕ Secret'} {prover : scheme.Prover} {string} {key : IndexKey}
    (k : Writer.Commits trees S secret (c.at (key.sample.take 32)) prover string) : Writer.Commits trees (S.direct key) secret (c.direct key) prover string := ⟨k.1, k.2, k.3, k.4⟩

variable (files) in
/-- The first bytes end with the points of these keys. -/
def Points (y : KL.Names (S₀).Mode) (keys : IndexKey × IndexKey) : Prop :=
  Plans.Pointed (files.format false) y.bound (keys.1.sample.take 32) ∧ Plans.Pointed (files.format true) y.guardBound (keys.2.sample.take 32)

variable [files.Faithful] (accepted : Accepted files contents) {W : (files.rooms.setup 0).kernel.Witnesses}
  (meets : (files.rooms.setup 0).kernel.Meets ((contents 0).plans (files.contents 0).schedules.pair) W) (once : Once T W)
include accepted meets once

theorem hands [files.Faithful] {trees} (enough : Enough (files.contents 0).schedules.pair trees) (alone classes secrets) {y keys} (pts : Points files y keys) :
    Hands ((T.provers contents alone classes).direct keys) secrets ((S₀).named y) H₀ (W.named y) (src secrets) trees tapesOf tapeOf := by
  obtain ⟨most, -, honest⟩ := (accepted.sane 0).honest
  have k := Plans.first_commits accepted meets once y pts.1 pts.2 (few_of enough) alone classes secrets
  exact ⟨begins_named (begins (kernelOf (files.rooms.setup 0).toPublicFiles) (Setup.vouched (files.rooms.setup 0)) honest meets) y ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩,
    Plans.run_sampleTape T contents alone classes, Plans.run_sampleBatchTape T contents alone classes,
    fun drawn s => (k drawn s).1.direct, fun drawn s => (k drawn s).2.direct⟩

theorem linkHands [files.Faithful] (links : KL.Klv.honestLinks (files.contents 0).schedules (contents 0)) {trees}
    (enough : Enough (files.contents 0).schedules.pair.atLink trees) (alone classes secrets) {y keys} (pts : Points files y keys) :
    LinkHands ((T.provers contents alone classes).direct keys) secrets ((S₀).named y) H₀ (W.named y) (src secrets) trees tapesOf tapesOf L₀ := by
  obtain ⟨most, -, honest⟩ := (accepted.sane 0).honest
  have k := Plans.link_commits accepted meets once y pts.1 pts.2 links (few_link enough) alone classes secrets
  exact ⟨begins_named (S := (S₀).atLink) (begins_link (kernelOf (files.rooms.setup 0).toPublicFiles) (Setup.vouched (files.rooms.setup 0)) honest meets links) y ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩,
    Plans.run_sampleLinkTape T contents alone classes, fun a b s => (k a b s).1.direct, fun a b s => (k a b s).2.direct⟩

theorem copies_first [files.Faithful] (secrets) (drawn : (S₀).Both H₀) (s) :
    Copies files.format (T.matrix secrets) (tapesOf drawn) s ((S₀).at s) H₀ (src secrets).1.1 (W.load s (src secrets)).2.1 drawn :=
  have u := Plans.usable accepted meets
  ⟨rfl, ((once secrets).rows s).symm, congrArg Prod.snd ((u.kernelModel (files.rooms.setup 0).meaning.Format s).encode_copy drawn.1 _),
    congrArg Prod.snd ((u.kernelSafe (files.rooms.setup 0).meaning.Shaped s).encode_copy drawn.2 _)⟩

omit accepted meets once in
theorem Copies.renew {format M ρ s K H w g} {fresh : KL.Guarded.Both K H} (c : Copies format M ρ s K H w g fresh) (drawn) :
    Copies format M ρ s K H w g (K.renewBoth H drawn fresh) := by
  have a : K.model.tailOf _ (K.renewBoth H drawn fresh).1 1 = K.model.tailOf _ fresh.1 1 := tailOf_renew K.model (K.plansOf H false) drawn.1 fresh.1 1
  have b : K.safe.tailOf _ (K.renewBoth H drawn fresh).2 1 = K.safe.tailOf _ fresh.2 1 := tailOf_renew K.safe (K.plansOf H true) drawn.2 fresh.2 1
  exact ⟨c.1, c.2, a ▸ c.3, b ▸ c.4⟩

end Proofs.Batch
