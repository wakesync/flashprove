-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From Klv.onSealed to the verifier under the keys, by KL's theorems. -/
import KL.FinalOnceEntry
import KL.RequestSound
namespace FV.Kept
open KL KL.Klv KL.Final KL.Hash KL.Paths KL.Final.Proof
open Quick.Run (L)

attribute [local irreducible] Entry.noteOf Entry.fits Entry.checked blake readKept Kept.sealed Kept.sealedAll Entry.sealsPass in
/-- Behind klv keep and klv seal, a yes of onSealed is the answer of the verifier under the keys. -/
theorem onSealed_setup [reading : SlotsRead] {pin texts certificates once batch statement tokens build build' kept seals sealed k}
    (keeps : Entry.keep pin texts certificates once batch statement tokens build = some kept)
    (takes : Entry.sealingAll build' (blake false kept) kept seals = some sealed) (read : readKept sealed = some k) :
    ∃ setup : Setup, setup.Read pin texts statement tokens ∧ setup.Beside certificates once batch ∧ setup.FormedOnce ∧ k.papers.allows = setup.allows ∧
      ∃ tag, setup.OnceTags (L seals) tag ∧ ∀ c c' shared links places all evidence,
        let said := onSealed false (some (k, k.heads false c c' shared links (k.papers.lists.isEmpty ∧ links = (none, none)))) shared.batch places all evidence
        said ≠ Entry.no all → Once.Answer setup tag seals c c' (places.getD .empty) shared links all evidence said := by
  obtain ⟨files, reads, beside, R, ready, same, kind⟩ := Final.Proof.kept_ready keeps
  obtain ⟨-, k₀, a, k', s, back, passes, -⟩ := Entry.sealingAll_some takes
  obtain rfl : keptOf files.schedules R = k₀ := Option.some.inj (same.symm.trans a)
  obtain rfl : k' = k := Option.some.inj (back.symm.trans read)
  have lists : k'.papers.lists = files.schedules.lists ∧ k'.papers.allows = files.allows := by
    obtain ⟨-, _, s₁, -, _, -, _, -, rfl⟩ := all_some s; obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁; exact ⟨rfl, rfl⟩
  obtain ⟨tag, tags⟩ := Once.Proof.tagged ready s passes
  refine ⟨⟨files, Option.isSome_iff_exists.2 ⟨_, ready⟩, Final.Proof.listed _ reads.listed.1⟩, reads, beside,
    (Once.Proof.formed ready (Once.Proof.batch_fits s) (all_formed s)).1, lists.2, tag, tags, fun c c' shared links places all evidence => ?_⟩
  intro said yes
  refine Once.Proof.sealed_answers files ready s tags passes kind false c c' shared links shared.batch places (by_contra fun other => ?_) all evidence
  have no : said = Entry.no all := by
    simp only [said]; unfold onSealed onOpened
    rw [Option.map_some, Option.filter_some, if_neg fun u => other (by
      revert u; rw [show _ = _ from kind, lists.1]; cases places <;> cases files.schedules.lists.isEmpty <;> simp)]; rfl
  exact yes no

/-- The texts and the side files fix the setup. -/
theorem unique {a b : Setup} {pin texts statement tokens c o n} (x : a.Read pin texts statement tokens) (y : b.Read pin texts statement tokens)
    (p : a.Beside c o n) (q : b.Beside c o n) : a = b := by
  have s : a.schedules = b.schedules := congrArg Prod.fst (Except.ok.inj (x.read.1.symm.trans y.read.1))
  have l := x.read.2.symm.trans y.read.2
  have k : a.shared = b.shared := by rw [x.kind, y.kind, s]
  have f : a.further = b.further := by
    have u := x.stated; have v := y.stated; rw [s, l] at u
    split at u <;> rename_i h
    · rw [if_pos h] at v; exact u.trans v.symm
    · rw [if_neg h] at v; exact u.2.trans v.2.symm
  obtain ⟨p1, p2, p3⟩ := p; obtain ⟨q1, q2, q3⟩ := q
  clear x y
  obtain ⟨⟨⟨⟩, _, _⟩, _, _⟩ := a; obtain ⟨⟨⟨⟩, _, _⟩, _, _⟩ := b
  dsimp only at s l k f p1 p2 p3 q1 q2 q3
  subst s l k f p1 p2 p3 q1 q2 q3; rfl
end FV.Kept
