-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Long.Outputs
import Proofs.Verdicts.Defs

/-! The bits of the protocol are the implementation's. -/

section
open KL KL.Final KL.Final.Proof
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted PublicFiles
open scoped ENNReal NNRat Classical
theorem Proofs.oneVerdict (setup : KL.Final.Setup) (w : setup.Weights) (s : setup.Safeguard) {p o} (fit : (request p o).Valid setup.schedules.terms) : ∃! v, setup.IsVerdict w s p o v := by
  obtain ⟨_, m, -⟩ := w.plain.2.2.1.1
  obtain ⟨P, m, -⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  obtain ⟨h, -, all⟩ := honest_of setup m
  have z := (facts setup).2.2.2; have t := z.2.2 P (List.mem_of_getElem? m)
  have q := (congrArg (·.question) t).trans_ne (question setup)
  obtain ⟨v, hv, uv⟩ : ∃! v, setup.IsFullVerdict w s p o v := by
    unfold PublicFiles.IsFullVerdict; rcases cl : setup.classifier with _ | n
    · obtain ⟨a, ha, ua⟩ := sole setup m q w.tensors (s.tensors w) p o
      exact ⟨a, ⟨P, m, ha⟩, by rintro v ⟨_, n, r⟩; cases Option.mem_unique m n; exact ua v r⟩
    have same : P.ends.toTerms = setup.schedules.terms := by
      obtain ⟨x, -, pr⟩ := Option.bind_eq_some_iff.1 cl
      obtain ⟨_, no, _⟩ | ⟨_, _, y, _⟩ | ⟨_, _, no, _⟩ := Proofs.Verdicts.route setup
      exacts [(nomatch no.symm.trans pr), (y.2.1 P (List.mem_of_getElem? m)).1, (nomatch no.symm.trans pr)]
    have k := (all w.tensors (s.tensors w) (p, o)).2 (same ▸ fit) q
    obtain ⟨more, hm, um⟩ := sole setup m q w.tensors (s.tensors w) (Behind.marked P.ends (Behind.joined ((List.range n).map fun k => (P.ends.number (s.tensors w) (3 + P.ends.question + k)).toNat) p)) o
    exact ⟨_, ⟨P, m, _, (all ..).1, more, (k _).2 rfl, hm, rfl⟩, by rintro v ⟨_, n', a, -, b, ra, rb, rfl⟩; cases Option.mem_unique m n'; rw [(k a).1 ra, um b rb]⟩
  exact ⟨_, ⟨fun _ => fit, v, hv, rfl⟩, by rintro _ ⟨-, v', h', rfl⟩; exact congrArg _ (uv v' h')⟩
end

theorem Statements.withSecrets_eq {F : KL.Final.PublicFiles} (w : F.Weights) (g : F.Safeguard) (f) : Statements.withSecrets F w.1 g.1 f = f w g := dif_pos ⟨w.2, g.2⟩

theorem Statements.ParsedVerifierDescription.verdicts {scope} (files : Statements.ParsedVerifierDescription scope) : files.VerdictsAgree where
  isVerdict p w g w' g' a b x y fit v := by
    have one := Proofs.oneVerdict _ w' g' fit
    have e : files.iop.bits p w g x y = Classical.epsilon ((files.rooms.setup p.1).IsVerdict w' g' x y) := by
      have k (i) (e : i = p.1) : Statements.withSecrets (files.variant i).toPublicFiles (Statements.arrayOf w.1) (Statements.arrayOf g.1) (fun w g => Classical.epsilon ((files.variant i).IsVerdict w g x y)) =
          Classical.epsilon ((files.rooms.setup p.1).IsVerdict w' g' x y) := by
        subst e; rw [← a, ← b]; exact Statements.withSecrets_eq w' g' _
      exact k _ (if_pos fit)
    rw [e]
    exact ⟨fun h => one.unique h (Classical.epsilon_spec one.exists), fun h => h ▸ Classical.epsilon_spec one.exists⟩
  verdictAt _ p w g w' g' a b places same texts _ slot _ := by
    dsimp only [Statements.ParsedVerifierDescription.iop]
    erw [← a, ← b]; refine (Statements.withSecrets_eq w' g' _).trans ?_
    erw [show KL.Final.PublicFiles.readPlaces _ _ = some places from same]; rfl

class Proofs.KnownVerdicts (scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel) : Prop where
  agree : ∀ files : Statements.ParsedVerifierDescription scope, files.VerdictsAgree

instance : Proofs.KnownVerdicts Statements.constrainedModelOf := ⟨fun files => files.verdicts⟩

namespace Statements.ParsedVerifierDescription
variable {scope} (files : ParsedVerifierDescription scope)
theorem full_verdictsAgree [k : Proofs.KnownVerdicts scope] : files.VerdictsAgree := k.agree files
theorem outputsAgree [Proofs.KnownOutputs scope] : files.OutputsAgree := files.full_outputsAgree
theorem verdictsAgree [Proofs.KnownVerdicts scope] : files.VerdictsAgree := files.full_verdictsAgree
theorem tokensAgree [Proofs.KnownOutputs scope] : files.TokensAgree := files.full_tokensAgree
end Statements.ParsedVerifierDescription
