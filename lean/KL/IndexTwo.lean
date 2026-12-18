-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexTwo.lean: several programs on one pair of commitments with one index and one string. At each string they are those of KL/GuardTwo. -/
import KL.GuardTwo
import KL.IndexProver
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted CodeToy.Argument
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]
namespace Cast
variable {I : Type} (C : Cast p I)
/-- Each program makes its own matrices from the string. -/
abbrev room (i : I) : Spun p := C.S.swap (C.shift i)
def fed (string : List Bytes) : Cast p I := ⟨C.S.at string, fun i => { C.shift i with batchData m := (C.room i).feed string ((C.shift i).batchData m) }⟩
def strings : Iop.Family C.Mode C.S.model.Weights C.S.Bare ℕ := { C.S.strings with batch := fun m => (C.room m.1).strings.batch m.2 }
def spun : Iop.FamilyLayout C.Mode ℕ ProofFiles := { C.S.spun with batch := fun m => (C.room m.1).spun.batch m.2 }
end Cast
/-- With their plans, and the honest side: one index, tables at each string, verdicts. -/
structure Troupe (p : ℕ) [Big p] (I : Type) extends Cast p I where
  H : PairPlans
  W : Spun.Witnesses S
  plans : I → PairPlans
  tables : List Bytes → (Σ i, (shift i).Mode) → Spun.Secrets S → Texts → Leaves (ZMod p)
  verdict : (Σ i, (shift i).Mode) → Spun.Secrets S → Texts → ℕ → ℕ
  /-- The slots that all programs have. -/
  seats : ℕ
namespace Troupe
variable {I : Type} (C : Troupe p I)
abbrev Secrets : Type := Spun.Secrets C.S
/-- The crew at a string and at secrets. -/
def crew (string : List Bytes) (x : C.Secrets) : Crew p I := ⟨C.fed string, C.H, C.W.at string x, C.plans, fun m _ => C.tables string m x, fun m _ => C.verdict m x, C.seats⟩
abbrev plan (i : I) : PairPlans := (C.plans i).fit C.H
/-- At every string the tables meet the rules and promises of the program that the mode names. -/
def Met (x : C.Secrets) (m : C.Mode) (requests : List ClientRequest) : Prop := ∀ string, (C.crew string x).Met (C.W.load string x) m requests
abbrev kinds (R : Type) : ServiceTypes := bitCheckTypes C.Mode C.S.model.Weights R C.S.Bare
/-- Masks don't read the string. -/
def entry (m : C.Mode) (x : C.Secrets) := ((C.crew [] x).at m.1).entry (C.plan m.1) ((C.crew [] x).wit m.1) m.2 (C.W.load [] x)
def workers : Iop.Provers (T := C.kinds (C.S.Both C.H)) C.strings C.Secrets fun _ => C.S.Reel C.H where
  secrets provider w := (w, provider)
  randomness drawn := C.S.model.tailOf _ drawn.1 0
  committers x drawn := ⟨⟨x.1, C.S.model.tailOf _ drawn.1 0, fun _ _ => column C.S.model.rows (C.S.model.wordOf (C.S.model.tailOf _ drawn.1 1) x.1.1),
    fun _ => C.S.model.attemptOnce _ C.W.model false x.1 drawn.1⟩, fun _ h => Option.some.inj h ▸ Spun.guardProver C.S C.H C.W x drawn.2⟩
  holds _ _ _ := ⟨rfl, rfl⟩
  prover m x drawn tape texts := ⟨1, C.entry m x tape texts, fun string data data' second =>
    ([0, second.toUInt8], ((C.crew string x).at m.1).attemptBoth (C.plan m.1) ((C.crew string x).wit m.1) false m.2 (C.W.load string x) drawn tape texts data.1 data'.1 second)⟩
  slot _ i := i
def relation (x : C.S.model.Weights) (m : C.Mode) := (C.room m.1).relation x m.2
def reports (x : C.Secrets) (m : C.Mode) (requests : List ClientRequest) : List ℕ := (List.range (C.room m.1).slots).map (C.verdict m x (System.texts requests))
variable (first : C.Mode) (blank : C.Secrets)
def customs (Valid : C.Secrets → Prop) : Iop.Hiding C.workers ℕ where
  sample := PMF.uniformOfFintype (C.S.Both C.H)
  tape _ := PMF.uniformOfFintype (C.S.Reel C.H)
  first := first
  relation x := C.relation x.1
  reports x m requests _ := C.reports x m requests
  verdictOf := some
  Valid := Valid
  blank := blank
  masks m outcome slot prompt output := ((C.room m.1).input m.2 slot prompt output).map fun mine => ((C.room m.1).unsealed (C.plan m.1) outcome mine, List.replicate 20 0)
  verdictMasks m outcome slot verdict := (C.room m.1).unsealed (C.plan m.1) outcome ((C.room m.1).reading m.2 slot (verdict.getD 0))
def tells (x : C.Secrets) (batch : VerifiableInference.Batch C.Mode) : PMF (BatchLeak ℕ) := let corrupted := batch.members.zipIdx.filter (·.1.2)
  PMF.pure ((corrupted.map fun member => decide (C.relation x.1 batch.mode member.1.1.prompt member.1.1.output), corrupted.map (·.2)), C.reports x batch.mode (batch.members.map (·.1)))
def even (Valid) : (C.customs first blank Valid).honest.Draws := ⟨CodeToy.uniform (C.S.Both C.H), fun _ => CodeToy.uniform (C.S.Reel C.H), CodeToy.map_uniform _, fun _ => CodeToy.map_uniform _⟩

/-! ## The service -/
abbrev bitCheckKinds : ServiceTypes := C.kinds (C.S.Both C.H × Salts)
def staff : Iop.Provers (T := C.bitCheckKinds) C.strings C.Secrets fun _ => C.S.Reel C.H × Salts := saltedProvers C.workers
def terms (limits : Limits C.Mode) : ServiceClaims C.bitCheckKinds where
  relation mode w := C.relation w mode
  variants _ prompt := [prompt]
  ClaimChoice := Unit
  claimChoice _ := ()
  claimed _ _ _ := id
  InBatch _ file package := package.batch = file
  IsReceipt proof := proof.client.length = 100 ∧ proof = { noFiles with client := proof.client }
  limits := limits
  ClientLeak := List Bool × List ℕ
  clientLeak _ w batch := ((C.room batch.mode.1).leak w ⟨batch.mode.2, batch.members⟩).map fun told => (told.1, ())
/-- Every crew is steady, and verdicts read the safeguard's own rows. -/
def Steady (w b s : ℕ) (g ε : ℝ≥0∞) : Prop := (∀ string x, (C.crew string x).Steady w b s g ε) ∧ ∀ i, (C.room i).Blind
def leakError (w b s : ℕ) (g ε : ℝ≥0∞) (batches queries : ℕ) : ℝ≥0∞ :=
  Compiler.hidingError ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, s, C.S.toPair.sizes.start, b⟩ 1 batches queries
/-- **Some tables meet the rules and promises of the mode's program** at every string, for all clients in the relation and all bit checks. -/
def Fits (x : C.Secrets) (m : C.Mode) (requests : List ClientRequest) : Prop := ∃ ω : List Bytes → _, Met { C with tables := fun s _ _ _ => ω s } x m requests
def Serve (x : C.Secrets) (m : C.Mode) (texts : Texts) (ω : List Bytes → Leaves (ZMod p)) : Prop := ∀ requests, System.texts requests = texts → Met { C with tables := fun s _ _ _ => ω s } x m requests
open Classical in
@[irreducible] def prefer {α} [Nonempty α] (P : α → Prop) (a : α) : α := if P a then a else epsilon P
theorem prefer_ok {α} [Nonempty α] {P : α → Prop} (a) : ((∃ b, P b) → P (prefer P a)) ∧ (P a → prefer P a = a) := by
  unfold prefer; exact ⟨fun h => by split; exacts [‹_›, Classical.epsilon_spec h], fun h => if_pos h⟩
/-- The honest side takes its own tables where they meet the rules, and else any that do. -/
def best : Troupe p I := { C with tables := fun s m x texts => prefer (C.Serve x m texts) (C.tables · m x texts) s }
theorem serve {C : Troupe p I} {x m requests ω} (k : Met { C with tables := fun s _ _ _ => ω s } x m requests) : C.Serve x m (System.texts requests) ω := fun r e s => by
  have l : r.length = requests.length := by simpa [System.texts] using congrArg List.length e
  have k := k s
  unfold Crew.Met Guarded.Met at k ⊢; rwa [e, l]
theorem Fits.met {C : Troupe p I} {x m requests} (k : C.Fits x m requests) : C.best.Met x m requests :=
  (prefer_ok (P := C.Serve x m (System.texts requests)) (C.tables · m x (System.texts requests))).1 (k.imp fun _ => serve) requests rfl
theorem Met.own {C : Troupe p I} {x m requests} (k : C.Met x m requests) (s) : C.best.tables s m x (System.texts requests) = C.tables s m x (System.texts requests) :=
  congrFun ((prefer_ok (P := C.Serve x m (System.texts requests)) (C.tables · m x (System.texts requests))).2 (serve k)) s
end Troupe
end KL
