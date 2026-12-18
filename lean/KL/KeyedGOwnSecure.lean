-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnSecure.lean: all four properties for kits whose commitments are digests, and their verifier at a key. -/
import KL.KeyedGOwnSound
import KL.KeyedGOwnGame
import KL.KeyedOnceKitsTie
noncomputable section
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open Kits.Outers.Own (only modelOf safeguardOf)
open Keyed.Proof.Sound
open scoped ENNReal Classical
variable {J : Final.Beside} {Key : Type}
theorem someSafeguards_of {d log} {s : Safeguards J} (some' : (∃ kit, ((J.sets kit).safeguardExtractor (d (J.guardOf kit)) log).isSome) ∧ ∀ kit, ∀ own ∈ (J.sets kit).safeguardExtractor (d (J.guardOf kit)) log, s.1 kit = own) :
    ∃ t ∈ someSafeguards J d log, ∀ kit, ∀ own ∈ (J.sets kit).safeguardExtractor (d (J.guardOf kit)) log, t.1 kit = own :=
  have all : ∃ t : Safeguards J, (∃ kit, ((J.sets kit).safeguardExtractor (d (J.guardOf kit)) log).isSome) ∧ ∀ kit, ∀ own ∈ (J.sets kit).safeguardExtractor (d (J.guardOf kit)) log, t.1 kit = own := ⟨s, some'⟩
  ⟨_, dif_pos all, all.choose_spec.2⟩
/-- What one kit finds is its reading of what is extracted. -/
theorem joinsAlone (common : J.Common) : (tagged J).JoinsAlone (fun kit c log => (Sets.extractor J.sets c log).map (·.1 kit)) (J.sets · |>.safeguardExtractor) (Sets.extractor J.sets) (someSafeguards J) := by
  refine ⟨fun _ _ _ _ => Option.map_eq_some_iff.1, fun kit d log g m => ?_⟩
  obtain ⟨all, e⟩ := spread common fun j => ((J.sets (J.keeper j)).safeguardExtractor (d j) log).getD (J.site _).provider.tables.blank
  obtain ⟨t, u, v⟩ := someSafeguards_of (s := all) ⟨⟨kit, Option.isSome_of_mem m⟩, fun i own y => Subtype.ext (by
    obtain ⟨z, a, b⟩ := Option.map_eq_some_iff.1 ((oneVector common _ log (J.keeps (J.guardOf i))).trans (congrArg (Option.map _) y))
    rw [all.2 i, e, a]; exact b)⟩
  exact ⟨t, u, v kit g m⟩
/-- Where all keepers find theirs, nothing is filled in. -/
theorem someSafeguards_ofAll (d log) (s : Safeguards J) (m : safeguardsExtractor J d log = some s) : someSafeguards J d log = some s := by
  obtain ⟨all, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 m
  have k master : (J.sets (J.keeper master)).safeguardExtractor (d (J.guardOf (J.keeper master))) log = some (all.choose.1 _) := (congrArg (fun j => (J.sets (J.keeper master)).safeguardExtractor (d j) log) (J.keeps master)).trans (all.choose_spec _)
  obtain ⟨t, u, v⟩ := someSafeguards_of (s := all.choose) ⟨⟨_, Option.isSome_of_mem (k (J.guardOf 0))⟩, fun i own y => Subtype.ext ((all.choose.2 i).trans (Proof.oneVector i y (all.choose_spec _)).symm)⟩
  exact u.trans (congrArg some (Subtype.ext (funext fun i => Subtype.ext ((t.2 i).trans ((congrArg Subtype.val (v _ _ (k _))).trans (all.choose.2 i).symm)))))
variable [Lifetime] (key : Key → (seals J).Place × ℕ) (rule : Rule J) (standIn : J.StandIn)
theorem own_secure (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (common : J.Common) (masters : J.guards ≤ 16) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (all : Sets.AllFormedOnce J.sets) {N links turns α ζ} (few : N ≤ turns)
    (below : (once key rule standIn).Secure (relation J key) N links turns α (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) ζ) :
    (own key rule standIn).Secure (relation J key) N links turns α (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) ζ := by
  have game := onDigests rooms all (roomOf key) masters one kept
  rw [← (Proof.indexingOnce rooms all (roomOf key)).1.2] at game
  exact Kits.Outers.Own.secure (Y := outers J) (joinsAlone common) (onceHonest all.2.1) game (fun _ => rfl) (Holds := Valid J) (Tells := IsVerdict J) (Admits := Admits J) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ _ => id)
    (fun h name => (index_honest (formedOnce all).2 (roomOf key) h name (key name).1.2.2).taken) J.keeps someSafeguards_ofAll few below
attribute [local irreducible] blake2b in
/-- Steps 5 and 7 on one kit's files. -/
theorem own_atKey (formed : J.FormedOnce) : let A := (own key rule standIn).linking.argument; let h := endRule.on blake2b; let once kit := ((J.sets kit).setup 0).outer.make.evaluate h
    ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ name c c' (files : Bytes × Bytes) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) request proof,
      let kit := (key name).1.1; let setup := (J.sets kit).setup (key name).1.2.1; let made := (setup.sealing.make (Final.Proof.facts setup).2.1.some).evaluate h
      let model := modelOf (K := tagged J) kit c files.1; let safeguard := safeguardOf (K := tagged J) kit c' files.2
      (A.acceptsAll keys c c' (name, (only (K := tagged J) kit files.1, only (K := tagged J) kit files.2), some request, .inr (link.map fun l => (only (K := tagged J) kit l.1, fun _ => l.2), files, proof))).run blake2b =
        PMF.pure (decide (Top.CutAtHeads ((J.sets kit).setup 0) model safeguard link ∧ Once.OnceAccepts setup (key name).1.2.2 made.tag ((J.sets kit).outer.pack (key name).1.2 made.sealed (once kit)) (key name).2 model safeguard link request proof)) := by
  intro A h once
  dsimp only [A, own, Kits.Outers.Own.named]
  let Y := outers J; let I := index J (roomOf key); let P := rule.onceProvider
  have runs := Kits.Outers.Own.Proof.index_run (Y := Y) (provider := P) (key := key) (index := I) blake2b
  rw [Once.Proof.both_eq, Kits.Outers.Proof.make_eq] at runs
  refine ⟨Kits.Outers.Own.Proof.allKeys Y P key I (I.evaluate h, once), runs, fun name c c' files link request proof => ?_⟩
  have taken := (index_honest (fun kit => (formed kit).1) (roomOf key) h name (key name).1.2.2).taken
  rw [← show I.evaluate h name = _ from at_index (roomOf key) h name]
  exact Kits.Outers.Own.Proof.run_only (Y := Y) (provider := P) (key := key) (index := I) (fun _ => rfl) blake2b (I.evaluate h) once name c c' request link files proof _ taken
    (oncePacks h _ (_, _) _ _ taken (onceHonest formed h _).2) (Once.Kits.Proof.joined_iff (formed _))
end KL.Keyed.Beside
