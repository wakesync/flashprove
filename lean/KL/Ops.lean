-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Ops.lean: what the verifier does, read off the kernel's run. -/
import KL.Kernel
import KL.LateCode
namespace KL
inductive Ops
  | reject
  | check (claims : List Claim)
  | draw (now : ℕ) (counts : List ℕ) (made : List (ℕ × ℕ × Made)) (rest : Ops)
  | send (id : ℕ) (shape : List ℕ) (rest : Ops)
  | commit (id n rows : ℕ) (rest : Ops)
  | query (id f M s i r : ℕ) (rest : Ops)
  | define (id : ℕ) (params : List Var) (body : List Term) (rest : Ops)
  | ghost (id : ℕ) (g : Ghost) (rest : Ops)
  | routine (id : ℕ) (R : Routine) (rest : Ops)
deriving DecidableEq
/-- One move, at this round; the flag says whether leaves are shown. -/
def Move.ops (now : ℕ) (shown : List ℕ → Bool) : Move → Option (Ops → Ops)
  | .draw _ counts made _ => some (.draw now counts made)
  | .send id shape => some (.send id shape)
  | .commit id n rows => some (.commit id n rows)
  | .query id f M s i r => some (.query id f M s.top i.top r.top)
  | .define id params body => if shown (ids body) then some (.define id params body) else none
  | .ghost f => (f.told shown).map fun q => .ghost q.1 q.2
  | _ => none
def opsOf (cfg : Config) : List Move → State → Ops
  | [], z => if z.final cfg then .check (z.checks.filter (·.shared cfg)) else .reject
  | m :: ms, z => match step cfg z m with
    | none => .reject
    | some z' => (m.ops z.now (· ⊆ z.shown)).getD id (opsOf cfg ms z')
open FlashProve FlashProve.Compiler Function in
noncomputable def Ops.verifier {p : ℕ} [Big p] (G : Ground p) {α : Type} (out : Leaves (ZMod p) → Coins (ZMod p) → α) : Ops → Leaves (ZMod p) → Coins (ZMod p) → Iop.Verifier ℕ α
  | .reject, _, _ => .reject
  | .check cs, σ, ρ => if cs.all (·.check σ ρ) then .accept (out σ ρ) else .reject
  | .draw now counts made o, σ, ρ => .toss counts.sum fun coins => o.verifier G out (make G (rawOf counts coins) made σ) (drawAt ρ now (coinsOf p (rawOf counts coins)))
  | .send id shape o, σ, ρ => .message (width id * volume shape) fun bytes => o.verifier G out (update σ id (readAt (width id) shape bytes)) ρ
  | .commit id n rows o, σ, ρ => .oracle id ⟨n, width id * rows⟩ (o.verifier G out σ ρ)
  | .query id f M s i r o, σ, ρ => .query [f] (placesOf (σ M) (s + 1) (i + 1)) fun found => o.verifier G out (update σ id (columnsLeaf (width f) (σ M) (s + 1) (i + 1) (r + 1) (found.headD []))) ρ
  | .define id params body o, σ, ρ => o.verifier G out (update σ id (bodyVal σ ρ params [] body)) ρ
  | .ghost id g o, σ, ρ => o.verifier G out (update σ id (g.val σ)) ρ
  | .routine id R o, σ, ρ => o.verifier G out (update σ id (R.val σ)) ρ
/-- The evaluators take these steps. -/
def Ops.sane : Ops → Bool
  | .reject | .check _ => true
  | .define _ params _ o => params.Nodup && o.sane
  | .ghost id g o => ((Fact.is id g).told fun _ => true).isSome && o.sane
  | .draw _ _ _ o | .send _ _ o | .commit _ _ _ o | .query _ _ _ _ _ _ o | .routine _ _ o => o.sane
theorem verifier_ops {p : ℕ} [Big p] {cfg} {G : Ground p} {α : Type} {out : _ → _ → α} : ∀ ms z σ ρ, verifier cfg G out ms z σ ρ = (opsOf cfg ms z).verifier G out σ ρ
  | [], z, _, _ => by by_cases f : z.final cfg <;> simp [verifier, opsOf, Ops.verifier, f]
  | m :: ms, z, _, _ => by
    rw [verifier, opsOf]; cases step cfg z m; rfl
    cases m <;> simp only [verifier_ops ms, Move.ops, decide_eq_true_eq] <;> first | rfl | (split <;> rfl) | (cases Fact.told _ _ <;> rfl)
end KL
