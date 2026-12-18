-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceRootSound.lean: binding and soundness for kits under one root and commit keys. The error is twice that of one kit: once for the kits, and once for the twins. After KL/KeyedRootSound. -/
import KL.KeyedOnceRootGame
import KL.KeyedOnceRootGrove
import KL.KeyedRootSound
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed.Tree
open FlashProve FlashProve.Compiler VerifiableInference Paths KL.Final KL.Klv KL.Bond KL.Bridge Counted
open CommitAndProve.Preprocessing (Binding Soundness)
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.OneGame Beside
variable {T : Tree} [Lifetime] {Key : Type} (rooms : ∑ kit, ((T.beside.sets kit).last + 1) ≤ 32) (formed : Sets.AllFormedOnce T.beside.sets) (one : Sets.OneFrame T.beside.sets)
  (twins : T.under.Kept) (shaped : T.under.TwinsFormed) (kept : Sets.Kept T.beside.sets)
namespace Proof
variable (room : Key → Σ kit, (T.beside.sets kit).Room)
include rooms formed
theorem shortOnce : FewAlg (Once.both (index T.beside room) (outers T.beside).make) (2 ^ 54) Any :=
  (Once.Proof.few_both (index_few formed.2.1 room rooms) (make_few formed.2.1 (fewKits rooms))).mono (fun _ => id) (by norm_num)
include kept in
/-- **The kits**, each at its own digest. -/
theorem ownGameOnce : (outers T.beside).GameAt (onceTakes T.beside) (T.beside.sets · |>.extractor) (T.beside.sets · |>.safeguardExtractor)
    (fun kit m w => ((T.beside.sets kit).setup m.1.1.1).ValidOutput (Rooms.Weights.at w m.1.1.1)) (fun kit m w s => ((T.beside.sets kit).setup m.1.1.1).IsVerdict (Rooms.Weights.at w m.1.1.1) (Rooms.Safeguard.at s m.1.1.1))
    Kits.Root.own ((Once.both (index T.beside room) (outers T.beside).make).underRule endRule) fun q => Rooted.Proof.rest q + collisionErrorAt (10 + 1 + (T.last + T.guards - 7)) (q + 2 ^ 55) :=
  gameOnce rooms formed room kept (fun c : Kits.Root.Digests (tagged T.beside) => List.ofFn c.2.1 ++ List.ofFn c.2.2) (fun _ => by rw [List.length_append, List.length_ofFn, List.length_ofFn]; show T.last + 1 + T.guards ≤ _; omega) _
    fun c _ => ⟨List.mem_append_left _ (List.mem_ofFn.2 ⟨_, rfl⟩), List.mem_append_right _ (List.mem_ofFn.2 ⟨_, rfl⟩)⟩
include one twins shaped kept in
/-- **The twins.** -/
theorem twinGameOnce : T.rooted.TwinGameOnce (Y := outers T.beside) T.under.twinOnce (T.beside.sets · |>.extractor) T.extractor (fun kit rows w => T.under.Of kit rows.1.1 w)
    ((Once.both (index T.beside room) (outers T.beside).make).underRule endRule) fun q => Rooted.Proof.rest q + collisionErrorAt (10 + 1 + (T.last - 6)) (q + 2 ^ 55) := by
  obtain ⟨⟨-, plain⟩, made, once, ⟨few, few'⟩, runs⟩ := Beside.Proof.indexingOnce rooms formed room
  rw [plain]
  refine (Rooted.Proof.twinGameOnce kept formed twins shaped (C := Kits.Root.Digests (tagged T.beside)) (·.1) (·.2.1) (f := Sets.Keyed.Proof.each T.beside.sets) (fun m => ((formed.2.1 m.1).2 m.2).1) few few' ((shortOnce rooms formed room).mono (fun _ => id) (Nat.le_add_right ..)) runs).worse id
    fun h c log ⟨kit, _⟩ => And.imp (fun yes => (T.under.twinOnce_eq ..).trans ((evaluate_underRule ..).symm.trans yes)) (mt ?_)
  rintro ⟨x, mx, r, mr, equal⟩ w found
  obtain ⟨_, m, e⟩ := (Rooms.Proof.rows (T.beside.sets kit) (T.under.room kit)).1 _ _ w found
  cases Option.mem_unique mx m
  replace equal : Equal (T.under.root kit).pairs w.1 r := (congrArg (Equal _ · r) (e.trans (rows_clip mx))).mpr equal
  obtain ⟨all, rfl⟩ := Sets.spread one kit w
  have k := Proof.asMaker (T := T) kit
  replace mr : r ∈ rowsOfRoot T.papers c.1 log := (congrArg (Bond.rowsOf · c.1 log) k.1).symm.trans mr
  let rows : RootRows T.papers := ⟨r, rows_clip mr⟩
  have paired : ∃ weights : T.beside.Weights, Bond.Equal T.papers.pairs (weights.1 0).1 rows.1 := ⟨all, k.2 ▸ all.2 kit ▸ equal⟩
  exact ⟨⟨rows, paired⟩, Option.bind_eq_some_iff.2 ⟨rows, rootExtractor_iff.2 mr, dif_pos paired⟩, ofTheRoot_ofEqual (T.under.taken kit) equal⟩
omit rooms formed [Lifetime] in
theorem bothOnce (few : 2 * (T.last + 1) + T.guards ≤ 35) (q) :
    Rooted.Proof.rest q + collisionErrorAt (10 + 1 + (T.last + T.guards - 7)) (q + 2 ^ 55) + (Rooted.Proof.rest q + collisionErrorAt (10 + 1 + (T.last - 6)) (q + 2 ^ 55)) ≤ 2 * indexedError q :=
  Rooted.Proof.twice (by have := masters (T := T); omega)
end Proof
variable (few : 2 * (T.last + 1) + T.guards ≤ 35) (key : Key → (seals T.beside).Place × ℕ) (rule : T.Rule) (standIn : T.ring.circle.Secrets)
include rooms formed one twins shaped kept few
/-- **Soundness with links, under a root and all keys.** Reply and verdict are those of the key's room, at all weights with the tensors of the root's rows. -/
theorem onceSound : let N := sealedOnce key rule standIn
    Soundness (T.relation key).withLinks N.linking.argument (N.linking.extractor N.extractor) fun a b => 2 * indexedError (a + b) :=
  Kits.Root.soundOnce (Y := outers T.beside) (P := rule.providers) (key := key) (index := index T.beside (roomOf key)) (δ := (2 * indexedError ·)) (taggedJoins one) (onceHonest formed.2.1) (Proof.ownGameOnce rooms formed kept _)
    (Proof.twinGameOnce rooms formed one twins shaped kept _) (Proof.bothOnce few) (fun _ => rfl)
    (fun h name => (index_honest (formedOnce formed).2 (roomOf key) h name (key name).1.2.2).taken) fun name _ _ _ _ _ _ of valid right _ all =>
      have k := Proof.sameUnder of (all _) (key name).1.2.1; ⟨(congrFun₂ k.1 ..).mp valid, fun bits m => (congrFun (congrFun₃ k.2 ..) _).mp (right bits m)⟩
/-- **Binding under a root and all keys.** The root opens to one choice of rows. -/
theorem onceBound : let N := sealedOnce key rule standIn; Binding N.linking.argument (N.linking.extractor N.extractor) fun a b => 2 * indexedError (a + b) := by
  have masters : T.guards ≤ 16 := by have := Proof.masters (T := T); omega
  let I := Once.both (index T.beside (roomOf key)) (outers T.beside).make
  have short := Proof.shortOnce rooms formed (roomOf key); have plain := (Beside.Proof.indexingOnce rooms formed (roomOf key)).1.2
  have double q : indexedError q ≤ 2 * indexedError q := le_mul_of_one_le_left' one_le_two
  have small q : _ ≤ 2 * indexedError q := ((Keyed.Beside.Proof.collide (J := T.beside) (k := 1) masters (q := q) (n := 2 ^ 54 + q + 2 ^ 48) (m := q + 2 ^ 55) (by omega)).trans_eq (by rw [Nat.cast_one, one_mul, indexedError])).trans (double q)
  have opened : (tagged T.beside).Opened (T.beside.sets · |>.extractor) (T.beside.sets · |>.safeguardExtractor) (I.underRule endRule) (2 * indexedError ·) := by
    rw [plain]; exact (opened short).imp (·.more small) (·.more small)
  have root : T.rooted.Opened T.extractor (I.underRule endRule) (2 * indexedError ·) := by
    rw [plain]
    refine ((rootGame Proof.taken short).worse (fun x => (x.1.1, x.2)) fun h c log x => And.imp_right (mt fun m => Option.bind_eq_some_iff.2 ⟨_, m, dif_pos x.1.2⟩)).more fun q => le_trans (add_le_add ?_ le_rfl) (small q)
    unfold collisionErrorAt; gcongr; omega
  exact Kits.Root.boundOnce (Y := outers T.beside) (P := rule.providers) (key := key) (taggedJoins one) (onceHonest formed.2.1) (Proof.ownGameOnce rooms formed kept _)
    (Proof.twinGameOnce rooms formed one twins shaped kept _) (Proof.bothOnce few) opened root
end KL.Keyed.Tree
