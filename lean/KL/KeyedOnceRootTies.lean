-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootTies.lean: steps 5 and 7 under a root and all keys, with BLAKE2b, are the kits' checks, the twins' checks and the verifier under all keys; and a yes of klo, run after klo seal, is a yes of a twin's check. After KL/KeyedRootTies and KL/OnceSchemeTie. -/
import KL.KeyedOnceRootGrove
import KL.KeyedOnceRootGame
import KL.KeyedRootTies
import KL.KeyedOnceKitsTie
import KL.FinalRootOnceExit
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open Keyed.Top (atKit linkAt CutAtHeads)
open Quick.Run (L)
open Keyed.Proof.Sound
open scoped ENNReal Classical
namespace Kits.Root.Tie
variable {K : Kits} {T : K.Root} {Y : K.Outers} {compare : Twinned Y} {P : T.Providers Y.Made} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag)}
theorem index_run (f) : (ahead compare P key index).linking.argument.index.run f = .pure (some (Proof.keysOnce compare P key index (index.evaluate (endRule.on f), Y.make.evaluate (endRule.on f)))) := by
  rw [Proof.indexOnce_eq]; erw [CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind, Once.Proof.both_eq]; rfl
/-- All kits' files pass alone, all twins pass, and the joined files pass at the key's kit. -/
theorem acceptsAll (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (hash : Hash) (made once) (name : Key) : let h := endRule.on hash; let kit := (key name).1.1; let mode := (key name).1.2
    (Y.outer kit).Honest h (once kit) → Check.at h ((Y.outer kit).inner.take (mode, (made name).tag) (made name).sealed) = some () → ∀ (model safeguard : Told K × Shown K) link request proof,
    ((ahead compare P key index).linking.argument.acceptsAll (Proof.keysOnce compare P key index (made, once)) model.1 safeguard.1 (name, (model.2, safeguard.2), some request, .inr (link, proof))).run hash =
      PMF.pure (decide ((∀ other, (safeguard.1.2 other).1 = (safeguard.1.2 (K.leader other)).1 ∧ Outers.Alone Y h once (ofKits model) (ofKits safeguard) link other ∧
          (compare other model.1.1.1 (model.1.2 other).1 (T.given model.1 model.2 other, (once other false).tag, (once other false).sealed)).evaluate h = true) ∧
        Once.Joined (Y.outer kit) (K.part kit) (K.Fits kit) h (mode, (made name).tag) ((Y.outer kit).pack mode (made name).sealed (once kit)) (key name).2 (atKit kit (ofKits model)) (atKit kit (ofKits safeguard)) (linkAt kit link) request proof)) := by
  intro h kit mode honest taken model safeguard link request proof
  obtain ⟨a, b, c⟩ := honest.own _ _ taken
  refine (run_acceptsAll (A := (ahead compare P key index).linking.argument) hash (run_decides ..) (run_decides ..) (Proof.run_verifyOnce ..)).trans (congrArg PMF.pure (Bool.eq_iff_iff.2 ?_))
  rw [decide_eq_true_iff, Once.Proof.joined_iff (has kit)]; dsimp only at a b c ⊢; rw [a, b]
  simp only [Bool.and_eq_true, isSome_unit]
  refine (and_congr (and_congr Proof.modelOnce_iff Outers.Proof.safeguards_iff) Outers.Proof.lastStep_iff).trans ⟨fun ⟨⟨u, v⟩, linked, last⟩ => ?_, fun ⟨all, _, _, _, last⟩ => ?_⟩
  · have each other : Outers.Alone Y h once (ofKits model) (ofKits safeguard) link other := ⟨⟨(u other).1, (v other).2⟩, fun _ m => by
      obtain ⟨l, m', rfl⟩ := Option.map_eq_some_iff.1 m; exact Outers.Proof.links_iff.1 (linked l m') other⟩
    exact ⟨fun other => ⟨(v other).1, each other, (u other).2⟩, ⟨taken, c⟩, (each kit).1, (each kit).2, by cases link <;> exact last⟩
  exact ⟨⟨fun i => ⟨(all i).2.1.1.1, (all i).2.2⟩, fun i => ⟨(all i).1, (all i).2.1.1.2⟩⟩, fun l m => Outers.Proof.links_iff.2 fun i => (all i).2.1.2 _ (Option.map_eq_some_iff.2 ⟨l, m, rfl⟩), by cases link <;> exact last⟩
theorem accepts_named (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (hash : Hash) (rows safeguards inner count) : let A := (namedOnce compare P key index rows safeguards inner count).linking.argument
    let h := endRule.on hash; let once kit := (Y.outer kit).make.evaluate h; ∃ keys, A.index.run hash = .pure (some keys) ∧ ∀ name, let kit := (key name).1.1; let mode := (key name).1.2; let made := index.evaluate h name
    (Y.outer kit).Honest h (once kit) → Check.at h ((Y.outer kit).inner.take (mode, made.tag) made.sealed) = some () → ∀ (model safeguard : Told K × Shown K) link request proof,
    (A.acceptsAll keys model.1 safeguard.1 (name, (model.2, safeguard.2), some request, .inr (link, proof))).run hash =
      PMF.pure (decide ((∀ other, (safeguard.1.2 other).1 = (safeguard.1.2 (K.leader other)).1 ∧ Outers.Alone Y h once (ofKits model) (ofKits safeguard) link other ∧
          (compare other model.1.1.1 (model.1.2 other).1 (T.given model.1 model.2 other, (once other false).tag, (once other false).sealed)).evaluate h = true) ∧
        Once.Joined (Y.outer kit) (K.part kit) (K.Fits kit) h (mode, made.tag) ((Y.outer kit).pack mode made.sealed (once kit)) (key name).2 (atKit kit (ofKits model)) (atKit kit (ofKits safeguard)) (linkAt kit link) request proof)) :=
  ⟨_, (index_run _).trans (by rw [Outers.Proof.make_eq]; rfl), acceptsAll (compare := compare) (P := P) (key := key) (index := index) has hash (index.evaluate (endRule.on hash)) fun kit => (Y.outer kit).make.evaluate (endRule.on hash)⟩
end Kits.Root.Tie
namespace Tree
open Kits.Root (Told Shown ofKits)
open Once.Kits (PassUnder)
variable {T : Tree}
variable (T) in
/-- With BLAKE2b, the check of a kit's twin passes under this tag and seal. -/
def TwinPassesOnce (stamp : Tag × Bytes) (model : Told (Beside.tagged T.beside) × Shown (Beside.tagged T.beside)) (kit : Fin (T.last + 1)) : Prop :=
  (T.under.checkOnce kit model.1.1.1 (model.1.2 kit).1 (T.rooted.given model.1 model.2 kit, stamp)).evaluate blake2b = true
set_option maxHeartbeats 400000 in
attribute [local irreducible] blake2b in
/-- **The verifier.** Steps 5 and 7 say yes just if the safeguards' digests agree, all kits' one-time files and links pass alone, all twins pass, and OnceAccepts holds at the key's room. -/
theorem atKeyOnce [Lifetime] (formed : T.beside.FormedOnce) {Key : Type} (key : Key → (Beside.seals T.beside).Place × ℕ) (rule : T.Rule) (standIn) : let A := (sealedOnce key rule standIn).linking.argument; let h := endRule.on blake2b
    let once kit := (T.sets kit).outer.make.evaluate h
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ name (model safeguard : Told (Beside.tagged T.beside) × Shown (Beside.tagged T.beside)) link request proof,
      let kit := (key name).1.1; let setup := (T.sets kit).setup (key name).1.2.1; let made := (setup.sealing.make (Final.Proof.facts setup).2.1.some).evaluate h
      (A.acceptsAll keys model.1 safeguard.1 (name, (model.2, safeguard.2), some request, .inr (link, proof))).run blake2b =
        PMF.pure (decide ((∀ other, (safeguard.1.2 other).1 = (safeguard.1.2 (T.keeper (T.guardOf other))).1 ∧
            PassUnder ((T.sets other).setup 0) (once other) (atKit other (ofKits model)) (atKit other (ofKits safeguard)) (linkAt other link) ∧ T.TwinPassesOnce (stampsOf (once other) false) model other) ∧
          Once.OnceAccepts setup (key name).1.2.2 made.tag ((T.sets kit).outer.pack (key name).1.2 made.sealed (once kit)) (key name).2 (atKit kit (ofKits model)) (atKit kit (ofKits safeguard)) (linkAt kit link) request proof)) := by
  unfold sealedOnce; intro A h once
  let I := Beside.index T.beside (Beside.roomOf key); let Y := Beside.outers T.beside
  obtain ⟨keys, run, k⟩ := Kits.Root.Tie.accepts_named (T := T.rooted) (Y := Y) (compare := T.under.twinOnce) (P := rule.providers) (key := key) (index := I) (fun _ => rfl) blake2b T.extractor (Beside.safeguardsExtractor T.beside) (Ring.onceInner standIn) Lifetime.turns
  refine ⟨keys, run, fun name model safeguard link request proof => ?_⟩
  intro kit setup made; let rooms := T.sets kit
  refine (k name (Beside.onceHonest formed h kit).1 (Beside.index_honest (fun i => (formed i).1) (Beside.roomOf key) h name (key name).1.2.2).taken model safeguard link request proof).trans (congrArg PMF.pure (decide_eq_decide.2 ?_))
  have alone other : Kits.Outers.Alone Y h once (ofKits model) (ofKits safeguard) link other ↔ PassUnder ((T.sets other).setup 0) (once other) (atKit other (ofKits model)) (atKit other (ofKits safeguard)) (linkAt other link) := .rfl
  have twins other : (T.under.twinOnce other model.1.1.1 (model.1.2 other).1 (T.rooted.given model.1 model.2 other, (once other false).tag, (once other false).sealed)).evaluate h = true ↔ T.TwinPassesOnce (stampsOf (once other) false) model other := by
    rw [TwinPassesOnce, Sets.UnderRoot.twinOnce_eq, stampsOf]
  refine (and_congr_right fun all => ?_).trans (and_congr_left' (forall_congr' fun other => and_congr .rfl (and_congr (alone other) (twins other))))
  erw [show I.evaluate h name = made from Beside.at_index ..]
  exact (Once.Kits.Proof.joined_iff (formed kit)).trans (and_iff_right (Once.Kits.Proof.cut_ofPass ((alone kit).1 (all kit).2.1)))
/-- Without an index the check reads no stamp. -/
theorem twinOnce_bare {kit} (no : ¬((T.sets kit).setup (T.under.room kit)).kernel.hasIndex false) (root own given stamp stamp') : T.under.twinOnce kit root own (given, stamp) = T.under.twinOnce kit root own (given, stamp') := by
  let setup := (T.sets kit).setup (T.under.room kit); let S := (T.under.root kit).system setup.schedules false
  replace no : ¬S.hasIndex false := no
  have take : (S.takeOnce (fun _ => setup.schedules.model.indexFrame) false) = fun _ => pure () := funext fun _ => if_neg no
  have keys : (fun stamp => (S.onceKey false stamp, (none : Option (Paths.Once ℕ)))) = fun _ => (none, none) := funext fun _ => congrArg (·, none) (if_neg no)
  unfold Sets.UnderRoot.twinOnce; dsimp only; erw [take, keys]; rfl
variable {model : Told (Beside.tagged T.beside) × Shown (Beside.tagged T.beside)} {kit : Fin (T.last + 1)} {shared receipt report} (holds : Holds model kit shared receipt report)
include holds
/-- **A yes of klo, run after klo keep and klo seal, is a yes of the twin's check** (Once.twinExits), on the texts of the root and, if the weights' program has an index, a stamp that is this tag and seal. -/
theorem twinPassesOnce_ofKlo {pin texts stamp code} {tag : Tag} {sealed : Bytes} : let setup := (T.sets kit).setup (T.under.room kit); let root := T.under.root kit
    (setup.kernel.hasIndex false → L stamp = tag.1 ++ sealed) → (∀ B, Main.papers texts = .ok (B, true) → Bond.rootOf B (Main.laidOf texts).1 root.proofs = root) →
    Final.Once.TwinPassed setup pin texts root.proofs model.1.1.1 (model.1.2 kit).1 (kloFiles (T.ties.tie (T.twinOf kit)).request shared receipt report) stamp code → T.TwinPassesOnce (tag, sealed) model kit := by
  rintro setup root stamped is ⟨R, ⟨-, d, e, -⟩, -, ⟨tag', named, yes⟩, -⟩
  have e' : T.rooted.given model.1 model.2 kit = (kloFiles (T.ties.tie (T.twinOf kit)).request shared receipt report).given false model.1.1.1 (model.1.2 kit).1 := by
    obtain ⟨⟨a, b⟩, c, d⟩ := holds
    simp only [Kits.Root.given, a, b, c, d]; rfl
  rw [e.trans (is _ d)] at yes
  rw [TwinPassesOnce, e']
  by_cases has : setup.kernel.hasIndex false
  · obtain rfl : tag' = tag := Subtype.ext ((named has).trans (stamped has ▸ List.take_left' tag.2))
    rw [stamped has, List.drop_left' tag'.2] at yes; exact yes
  rw [Sets.UnderRoot.twinOnce_eq, twinOnce_bare has _ _ _ _ (tag', (L stamp).drop 64), ← Sets.UnderRoot.twinOnce_eq]; exact yes
end Tree
end KL.Keyed
