-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchRootSound.lean: binding, soundness and one request at each place for batches under a pinned root, from the game on digests. After KL/KeyedGRootSound and KL/ArchBatchKitsOwn. -/
import KL.ArchBatchRootWrap
import KL.ArchBatchPlaces
noncomputable section
namespace KL.Keyed.InBatches.Rooted
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted MeasureTheory
open CommitAndProve (OracleAlgorithm prob BatchOf allMarked allMarked_mem)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.Sound
open Keyed.Kits (Seals Outers)
open Keyed.Kits.Root (Twinned KitFiles OwnKey checkOwn commitKeys pinnedByKit)
open Keyed.Kits.Root.Pinned (someFile someRequest noRows noSafeguards wrongRequest)
open KL.Keyed.Kits.Outers.Own (modelDigest masterDigest modelOf safeguardOf)
open KL.Keyed.Kits.Outers.Own.Proof (checkAt_iff)
open KL.Keyed.InBatches.Proof (linked_run)
open KL.Keyed.InBatches.Rooted.Proof
local notation "Det" => DeterministicOracleAlgorithm
attribute [local irreducible] endRule
variable {K : Keyed.Kits} {R : K.Root} {Key : Type} {T : Steps R} {Y : K.Outers} {compare : Twinned Y} {P : R.Providers Y.Made} {key : Key → Y.seals.Place} {index : Det (Key → Paths.Indexed Y.Tag)}
namespace Proof
variable (T compare P key index) in
def ownKeys (made : (Key → Paths.Indexed Y.Tag) × Y.Made) : (own T compare P key index).Keys :=
  (pins compare P key index).keys ((Keyed.Kits.Root.ahead compare P (Kits.zero key) index).keys (Keyed.Kits.Root.Proof.keys Y.seals _ (Kits.zero key) index endRule made.1) (commitKeys Y made.2))
theorem own_index : (own T compare P key index).index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (ownKeys T compare P key index made)) := by
  simp only [own, Pins.argument, CommitKeys.argument, Keyed.Kits.Root.sealedBy, Keyed.Kits.Root.ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem index_eq : (ownLinked T compare P key index).index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made =>
    .pure (some (Argument.Keys.withGroups (A := (ownBatches T compare P key index).argument) (fun name => (key name).1) (ownKeys T compare P key index made))) :=
  (congrArg (OracleAlgorithm.bind · _) own_index).trans (CommitAndProve.Preprocessing.Proof.bind_assoc ..)
theorem request_of {h} {vk : OwnKey Y} {root masters} {x : KitFiles × Bytes} {link : Option Link} {request proof} (yes : Check.at h (checkOwn compare vk root masters x link request proof) = some ()) :
    Check.at h (Outers.Own.checkAt vk.1 [x.1.digest] masters (link.map (·.1)) request ((x.1.file, x.2), proof)) = some () := by
  simp only [checkOwn, Check.at_bind, Option.bind_eq_some_iff] at yes
  obtain ⟨_, -, _, -, _, -, k⟩ := yes; exact k
end Proof
variable {rows : Commitment → QueryLog → Option R.Rows} {safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards} {inner : R.BySlot} {count : ℕ}
/-- Games on the commitments are those of single requests. -/
theorem sameGame {S} {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε} : let W := pinnedByKit compare P (Kits.zero key) index rows safeguards S; let X := batched T compare P key index rows safeguards inner count; let kit name := (key name).1
    CheatsAtMost (W.linking.argument kit) (W.linking.extractor kit W.extractor) judge Wrong ε → CheatsAtMost (X.named.linking.argument kit) (X.named.linking.extractor kit X.named.extractor) judge Wrong ε := fun k a b St c p x y => by
  refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (k a b St c p x y)
  exact congrArg (OracleAlgorithm.bind _) (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl)
theorem ownBinding {S β} : let W := pinnedByKit compare P (Kits.zero key) index rows safeguards S; let X := batched T compare P key index rows safeguards inner count; let kit name := (key name).1
    Binding (W.linking.argument kit) (W.linking.extractor kit W.extractor) β → Binding (X.named.linking.argument kit) (X.named.linking.extractor kit X.named.extractor) β :=
  fun k => ⟨(sameGame k.1 :), (sameGame k.2 :), (sameGame k.3 :), (sameGame k.4 :)⟩
section
variable {takes e' Valid IsVerdict} {ε : ℕ → ℝ≥0∞} (joins : ∀ kit d log, ∀ g ∈ e' kit (d (K.guardOf kit)) log, ∃ s ∈ safeguards d log, K.safeguard s kit = g) (honest : Y.Honest takes)
  (game : OnDigests ((Once.both index Y.make).underRule endRule) (fun h (c : K.Told) log (x : Σ kit, Keyed.Kits.Root.Tie Y × Y.Brought kit) => R.WrongAt compare takes rows e' Valid IsVerdict h x.1 (K.under c x.1) log x.2.1 x.2.2) ε)
  (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {Q : Relation Key R.Rows K.Safeguards Asked Unit} {room}
  (right : ∀ name r s (x : Asked), let kit := (key name).1; let prompt := x.score :: x.words
    Valid kit (key name).2 r prompt x.reply → (∀ bits ∈ x.bits, IsVerdict kit (key name).2 r (K.safeguard s kit) prompt x.reply bits) → Q.holds name r s x)
  (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash ((Y.outer (key name).1).inner.take ((key name).2, made.tag) made.sealed) = some ())
include joins honest game has right taken in
attribute [local irreducible] ownSays in
/-- **Soundness**: each marked request is right for the root's rows. -/
theorem ownSound : let X := batched T compare P key index rows safeguards inner count; let kit name := (key name).1
    Soundness (Q.inBatches room fun _ _ _ _ => ()).withLinks (X.named.linking.argument kit) (X.named.linking.extractor kit X.named.extractor) fun a b => ε (a + b) := by
  refine Indexed.Proof.cheats_of index_eq (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (run_own ..)) fun a b St committer prover few few' => ?_
  let sent (c : (List Commitment × List Commitment × ((Key → Paths.Indexed Y.Tag) × Y.Made) × St) × QueryLog)
      (x : Key × ((K.Kit → Option KitFiles) × (K.Kit → Option KitFiles)) × Option (BatchOf Asked) × ((Link × Unit) ⊕ (Option (Link × Unit) × ((KitFiles × Bytes) × Shared) × List Own))) : Σ kit, Keyed.Kits.Root.Tie Y × Y.Brought kit :=
    let made := c.1.2.2.1; let kit := (key x.1).1; let mine := made.1 x.1
    if bad : ∃ y : Option (Link × Unit) × ((KitFiles × Bytes) × Shared) × Asked × Own, (∃ batch ∈ x.2.2.1, ∃ parts, x.2.2.2 = .inr (y.1, y.2.1, parts) ∧ ∃ i : ℕ, (∃ m ∈ batch.marked[i]?, m.1 = y.2.2.1) ∧ parts[i]? = some y.2.2.2) ∧
        ¬∃ w ∈ rows (modelDigest c.1.1) c.2, ∃ s ∈ safeguards (masterDigest c.1.2.1) c.2, Q.holds x.1 w s y.2.2.1 then let y := bad.choose
      someRequest (key x.1, y.2.2.1.score) ((mine.tag, (Y.outer kit).pack (key x.1).2 mine.sealed (made.2 kit)), (made.2 kit false).tag, (made.2 kit false).sealed) c.1.2.1 y.2.1.1 (y.1.map (·.1)) y.2.2.1.request (proofFor y.2.1.2 y.2.2.2)
    else if rows (modelDigest c.1.1) c.2 = none then someFile made.2 false x.2.1.1 else someFile made.2 true x.2.1.2
  refine le_trans (lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (game a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (modelDigest c.1, masterDigest c.2.1)) sent).2
  rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨e₀, yes, wrong⟩
  simp only [Bool.and_eq_true, isSome_unit] at yes
  obtain rfl : made = _ := e₀.trans (Once.Proof.both_eq ..)
  change ¬∃ w ∈ rows (modelDigest cm) log, ∃ s ∈ safeguards (masterDigest cm') log, ∀ r ∈ request, ∀ m ∈ BatchOf.marked r, Q.holds name w s m.1 at wrong
  generalize HashRule.on endRule hash = h at yes ⊢
  let Lost (x : Σ kit, Keyed.Kits.Root.Tie Y × Y.Brought kit) := R.WrongAt compare takes rows e' Valid IsVerdict h x.1 (K.under (modelDigest cm, masterDigest cm') x.1) log x.2.1 x.2.2
  change Lost (dite ..)
  split <;> rename_i bad
  · obtain ⟨⟨batch, rfl, parts, e₁, i, ⟨m, sits, is⟩, mine⟩, no⟩ := bad.choose_spec
    generalize bad.choose = y at *
    obtain ⟨link, shared, asked, part⟩ := y
    obtain rfl : proof = _ := e₁
    have last := yes.2; unfold ownSays at last
    obtain ⟨_, o, last⟩ := allMarked_mem last i m sits
    obtain rfl := Option.some.inj (mine.symm.trans o); subst is
    let kit := (key name).1; let made := Y.make.evaluate h
    have ok : (Y.outer kit).Honest h (made kit) := by dsimp only [made]; rw [Outers.Proof.make_eq]; exact (honest ..).1
    exact wrongRequest (key := fun name => (key name, m.1.score)) (takes := takes) (Rel := ⟨fun n w s r => Q.holds n w s ⟨m.1.score, r.words, r.reply, r.bits⟩, fun _ _ => True, fun _ _ _ _ => ()⟩) joins has (fun n w s r => right n w s ⟨_, r.words, r.reply, r.bits⟩)
      ((Keyed.Kits.Root.Steps.own_iff_underSeals (vk := (⟨((key name, m.1.score), (index.evaluate h name).tag, (index.evaluate h name).sealed), (Y.outer kit).keys (made kit)⟩, (made kit false).tag, (made kit false).sealed))
        (taken h name) (ok.own (_, _) _ (taken h name))).1 (isSome_unit.1 last)) no
  split; · exact noRows (e' := e') (Valid := Valid) (IsVerdict := IsVerdict) honest yes.1.1 ‹_›
  obtain ⟨w, u⟩ := Option.ne_none_iff_exists'.1 ‹_›
  refine noSafeguards (R := R) (compare := compare) (rows := rows) (Valid := Valid) (IsVerdict := IsVerdict) joins honest yes.1.2 (Option.eq_none_iff_forall_ne_some.2 fun s v => wrong ⟨w, u, s, v, ?_⟩)
  rintro batch rfl m mem
  have last := yes.2
  obtain _ | ⟨link, shared, parts⟩ := proof <;> unfold ownSays at last; · cases last
  obtain ⟨i, sits⟩ := List.mem_iff_getElem?.1 mem
  obtain ⟨part, o, -⟩ := allMarked_mem last i m sits
  by_contra no
  refine bad ⟨(link, shared, m.1, part), ⟨batch, rfl, parts, rfl, i, ⟨m, sits, rfl⟩, o⟩, fun ⟨w', u', s', v', k⟩ => no ?_⟩
  cases u.symm.trans u'; cases v.symm.trans v'; exact k
end

/-! ## One request at each place -/

section
variable {first n : ℕ} (slotted : ∀ kit mode, Slotted ((K.modes kit).at (Y.place kit mode))) (short : FewAlg (Once.both index Y.make) first Any)
  (few : ∀ kit mode sealed cs files kept, Few (((Y.outer kit).inner.key mode sealed).batch cs files kept) n Any) (small : first ≤ 2 ^ 53 + 2 ^ 50 ∧ n ≤ 2 ^ 50)
include slotted short few small
theorem pairs {Answer : Type} (link : Answer → Option Link) (read : Answer → Key × ((KitFiles × Bytes) × Shared) × (Asked × Own) × Asked × Own) : let X := batched T compare P key index rows safeguards inner count
    CheatsAtMost X.argument X.extractor (fun keys c c' x => let z := read x; let check (one : Asked × Own) := decides (checkOwn compare (scored (keys.2 z.1).2 one.1.score) c c' z.2.1.1 (link x) one.1.request (proofFor z.2.1.2 one.2))
      (check z.2.2.1).bind fun a => (check z.2.2.2).bind fun b => .pure (a && b)) (fun _ _ x => let z := read x; placeOf z.2.2.1.2 = placeOf z.2.2.2.2 ∧ ¬z.2.2.1.1.Same z.2.2.2.1) fun a b => Final.indexedError (a + b) := by
  intro X
  let check h (made : (Key → Paths.Indexed Y.Tag) × Y.Made) c c' x (one : Asked × Own) := let z := read x
    (Check.at (endRule.on h) (checkOwn compare (scored ((ownKeys T compare P key index made).2 z.1).2 one.1.score) c c' z.2.1.1 (link x) one.1.request (proofFor z.2.1.2 one.2))).isSome
  refine Indexed.Proof.cheats_of (A := X.argument) own_index (tells := fun h made c c' x => check h made c c' x (read x).2.2.1 && check h made c c' x (read x).2.2.2) (fun hash made cm cm' x => linked_run (run_decides ..)) fun a b St committer prover u v => ?_
  refine le_trans (le_trans (lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (rareAfter short u (fun c => v c.2.2)
    (fun c x => let z := read x; let kit := (key z.1).1; let made := c.2.2.1.1 z.1; let m := (modelOf kit [z.2.1.1.1.digest] z.2.1.1.1.file).1; let g := (safeguardOf kit c.2.1 z.2.1.1.2).1; let heads := (link x).map (·.1)
      pairCheck _ (sharedCheck (K.part kit) (Y.outer kit).inner ((key z.1).2, made.tag) made.sealed (m.1, heads.elim m.2 (·.1)) (g.1, heads.elim g.2 (·.2)) z.2.1.2) z.2.2.1 z.2.2.2) (fun _ _ => few_pair (slotted _ _) (few_shared (few _) ..) ..)
    (fun x => let z := read x; placeOf z.2.2.1.2 = placeOf z.2.2.2.2 ∧ ¬z.2.2.1.1.Same z.2.2.2.1) fun _ _ _ _ _ good run logged bad => bad.2 (pair_same (slotted _ _) good run logged bad.1)))
    ((add_le_add (collision_mono (by omega)) le_rfl).trans (Final.Keyed.Proof.opensWithin (first := 2 ^ 54) le_rfl (a + b)))
  rintro z ⟨-, yes, bad⟩
  replace yes := (Bool.and_eq_true ..).mp yes
  exact ⟨passes_pair (checkAt_iff.1 (request_of (isSome_unit.1 yes.1))).2 (checkAt_iff.1 (request_of (isSome_unit.1 yes.2))).2, bad⟩
theorem sameAtEachPlace : let X := batched T compare P key index rows safeguards inner count; X.batching.SameAtEachPlace X.extractor Asked.Same fun a b => Final.indexedError (a + b) :=
  pairs slotted short few small (fun _ => none) id
theorem sameOnLinks : let X := batched T compare P key index rows safeguards inner count; X.batching.SameOnLinks X.linking X.extractor Asked.Same fun a b => Final.indexedError (a + b) :=
  pairs slotted short few small (fun x : Link × _ => some x.1) Prod.snd
end
theorem ownBlind : (batched T compare P key index rows safeguards inner count).simulator.toSimulator.ReadsOnly BatchOf.marked := fun _ _ _ _ _ e => by
  simp only [batched, ownSimulator, aheadSimulator, CommitKeys.simulatorByKey, sealedSimulator, directSimulator, Kits.directSimulator, e]
theorem ownGivesKeys : (own T compare P key index).GivesKeys := fun f => by
  rw [CommitAndProve.PrCoins, own_run, CommitAndProve.prob_pure]; exact if_neg nofun
end KL.Keyed.InBatches.Rooted
