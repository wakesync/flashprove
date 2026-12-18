-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceShown
import Proofs.Joint.Turns

/-! Services of the implementation behind a first step, and what a program notes of their first files. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover
open VerifiableInference (Recast DeterministicOracleAlgorithm)
open FlashProve.Compiler.Joint (ownFace)
variable {Mode Mode' B M B' A E Y : Type}

/-- It asks little, and for no client's seal. -/
structure Fine (X : Adds Mode' B M B') (a : ℕ) : Prop where
  plain : Plain X
  asks : X.Asks a (5 * 2 ^ 47 + 4)
  blind : KL.Final.Keyed.Proof.Blind X

/-- The start also shows what a program makes of the first files. -/
def noting (X : Adds Mode' B M B') (extra : Commitment → B → DeterministicOracleAlgorithm E) : Adds Mode' B M (B' × E) :=
  ⟨X.Known × E, fun c p => do pure (← X.start c p, ← extra c p), fun p k => (X.shows p k.1, k.2), fun k => X.mode k.1, X.back, fun k => X.back_mode k.1, fun k => X.file k.1, X.part⟩

theorem noting_start (X : Adds Mode' B M B') (extra : Commitment → B → DeterministicOracleAlgorithm E) (h c p) :
    ((noting X extra).start c p).evaluate h = ((X.start c p).evaluate h, (extra c p).evaluate h) := by
  simp only [noting, Src.evaluate_bind, Src.evaluate_pure]

theorem Fine.noting {X : Adds Mode' B M B'} {a b} (k : Fine X a) {extra : Commitment → B → DeterministicOracleAlgorithm E}
    (few : ∀ c p, (extra c p).asExperimentStep.QueryBound b) : Fine (noting X extra) (a + b) :=
  ⟨⟨k.plain.part, fun z => k.plain.packages z.1, fun z => k.plain.idle z.1⟩,
    ⟨fun c p => FlashProve.Compiler.Ride.qb_bind (fun _ => FlashProve.Compiler.Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (few c p)) _ _ (k.asks.1 c p), fun z => k.asks.2 z.1⟩, fun z => k.blind z.1⟩

theorem Keeps.noting {X : Adds Mode' B M B'} {t u t' u'} (k : Keeps X t u t' u') (extra : Commitment → B → DeterministicOracleAlgorithm E) :
    Keeps (noting X extra) t u t' u' := ⟨fun z => k.takes z.1, fun z => k.tells z.1⟩

variable (R : Y → Adds Mode' B M B') {back : Mode' → M} (same : ∀ y, (R y).back = back)

/-- The programs that the first step's value names. -/
def behind : Adds Mode' (B × Y) M B' := Recast.behind (I := ownFace Mode' B ℕ) R back newPart same fun _ => id

variable {R same}

theorem Fine.behind {a} (k : ∀ y, Fine (R y) a) : Fine (behind R same) a :=
  ⟨⟨rfl, fun z => (k z.1).plain.packages z.2, fun z => (k z.1).plain.idle z.2⟩, Recast.Asks.behind fun y => (k y).asks, fun z => (k z.1).blind z.2⟩

theorem Keeps.behind {t u t' u'} (k : ∀ y, Keeps (R y) t u t' u') : Keeps (behind R same) t u t' u' := ⟨fun z => (k z.1).takes z.2, fun z => (k z.1).tells z.2⟩

theorem behind_start (h c p y) : ((behind R same).start c (p, y)).evaluate h = ⟨y, ((R y).start c p).evaluate h⟩ := by
  simp only [behind, Recast.behind, Src.evaluate_bind, Src.evaluate_pure]

variable {score : Mode → ClientRequest → Option ℕ} {Z : Service (turnFace Mode A)} {admits h}

/-- The same turns on other states. -/
theorem Sims.along {C} {Z' : Src Mode' B} {Z'' : Src Mode' C} {slots ν a b} (k : Sims score Z Z' admits h slots ν a b) (f : Z'.State → Z''.State)
    (batch : ∀ s m l, Z''.batch (f s) m l = (Z'.batch s m l).bind fun y => .done (y.1, y.2.1, f y.2.2))
    (part : ∀ s i, Z''.part (f s) i () = (Z'.part s i ()).bind fun y => .done (y.1, f y.2)) : Sims score Z Z'' admits h slots ν a (f b) := by
  obtain ⟨Q, sim, begun⟩ := k
  refine ⟨fun log a c => ∃ b, c = f b ∧ Q log a b, ⟨?_, ?_⟩, b, rfl, begun⟩
  · rintro log a _ m l ⟨b, rfl, r⟩ ok
    rw [batch, run_bind', ← PMF.bind_pure ((Z.batch a m l).run h)]
    exact (sim.batch log a b m l r ok).bind fun u _ v _ ⟨file, packages, next⟩ => Coupled.pure ⟨file, packages, _, rfl, next⟩
  · rintro before m z after a _ ⟨b, rfl, r⟩
    obtain ⟨e, u, v⟩ := sim.bitCheck _ _ _ _ _ _ r
    exact ⟨e, u, by rw [part, v]; rfl⟩

/-- At one hash function, the first step has one value. -/
theorem Starts.behind {τ : Turns Mode M} {first : DeterministicOracleAlgorithm Y} {s : Y → Src Mode' B} {read} :
    let y := first.evaluate (ruledHash h); Starts τ score Z (s y) admits h (R y) read →
    Starts τ score Z (Z' := VerifiableInference.Service.after (I := ownFace Mode' B ℕ) first.asExperimentStep s) admits h (behind R same) read := by
  intro y k
  simp only [Starts, VerifiableInference.Service.after, run_bind', Src.run_step, PMF.pure_bind]
  rw [← PMF.bind_pure (Z.start.run h)]
  refine Coupled.bind k fun a _ b _ ⟨u, v, w⟩ => Coupled.pure ?_
  dsimp only
  erw [behind_start]
  exact ⟨u, v, w.along (Z'' := VerifiableInference.Service.after (I := ownFace Mode' B ℕ) first.asExperimentStep s) (⟨y, ·⟩) (fun _ _ _ => rfl) fun _ _ => rfl⟩

/-- Zero knowledge of the page's service from that of a source, under all that is added. -/
theorem transfer {τ : Turns Mode M} {Z' : Src Mode' B} {X : Adds Mode' B M B'} {read takes tells takes' tells' leak sim ε t a} (fine : Fine X a) (keeps : Keeps X takes tells takes' tells')
    (own : score.FactorsThrough τ.mode) (starts : ∀ h, Starts τ score Z Z' admits h X read)
    (told : ∀ b : Batch Mode, admits b.mode (b.members.map (·.1)) → Tells τ score takes tells leak b)
    (zk : VerifiableInference.ZeroKnowledgeBy sim Z' (fun b => PMF.pure (tells' b)) ⟨takes', t, 2 ^ 64 + t + t * (5 * 2 ^ 47 + 4) + a, 2 ^ 64⟩ ε) :
    ZeroKnowledgeBy (simulator τ X read sim) Z leak ⟨admits, t, 2 ^ 64, 2 ^ 64⟩ (ε + 1 / 2 ^ 250) :=
  hides fine.plain own starts told (ruled_recast keeps fine.asks zk)

end Proofs.Joint
