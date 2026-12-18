-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Plans.Tape
import Proofs.Writer.Salts

/-! What it means that the page's provers have drawn the implementation's tapes and salts. -/

namespace Proofs.Sites
open Statements HashCore.F128

def Drawn {n m n' m' : ℕ} (a : (Bool → RandomTape) × Salts) (r : (KL.Tape p128 n m × KL.Tape p128 n' m') × Salts) : Prop :=
  a.1 = Plans.tapesOf r.1 ∧ Writer.Near (2 ^ 26) a.2 r.2 ∧ FlashProve.Compiler.Salts.Full r.2 32 ∧ a.2 ∈ ((drawSalts 32).run default).support

attribute [local irreducible] drawSalts in
theorem drawn_of {n m n' m' : ℕ} {tape h ν} (k : Prover.Coupled (fun a (r : (KL.Tape p128 n m × KL.Tape p128 n' m') × Salts) =>
    a.1 = Plans.tapesOf r.1 ∧ Writer.Near (2 ^ 26) a.2 r.2 ∧ FlashProve.Compiler.Salts.Full r.2 32) (Prover.salted tape 32 h) ν) : Prover.Coupled Drawn (Prover.salted tape 32 h) ν :=
  k.mono fun _ m _ _ k => by
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨_, s, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨k.1, k.2.1, k.2.2, cast (congrArg (_ ∈ PMF.support ·) ((Writer.run_drawSalts 32 h).trans (Writer.run_drawSalts 32 default).symm)) s⟩

end Proofs.Sites
