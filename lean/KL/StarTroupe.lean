-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarTroupe.lean: several programs on one pair of commitments as a part of KL/Star. -/
import KL.StarSpun
import KL.RideTroupe
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.auxLemma false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference
variable {Report : Type}
/-- A service whose modes, secrets and randomness are given. -/
structure Parts (Mode Secrets Randomness Report : Type) where
  T : ServiceTypes
  (Safeguard Verdict : Type)
  Tape : Mode → Type
  protocol : Mode → Protocol T.Weights Safeguard Verdict
  honest : Honest (T := { T with Mode, Randomness }) protocol Secrets Tape Report
  later : LinkStrategies (T := { T with Mode, Randomness }) protocol Secrets Tape
  told : Secrets → VerifiableInference.Batch Mode → BatchLeak Report
abbrev Node.parts (A : Node Report) : Parts A.T.Mode A.Secrets A.T.Randomness Report := { A with }
abbrev Parts.node {Mode Secrets Randomness} (A : Parts Mode Secrets Randomness Report) (budget : LinkBudget) : Node Report := { A with T := { A.T with Mode, Randomness }, Secrets, budget, admits _ _ := True }
/-- Other valid secrets and admitted batches. -/
abbrev Node.narrow (A : Node Report) (V : A.Secrets → Prop) (admits : A.T.Mode → List ClientRequest → Prop) : Node Report := { A with honest := { A.honest with Valid := V }, admits }
abbrev narrow (S : Star Report) (V : ∀ i, (S.node i).Secrets → Prop) (admits : ∀ i, (S.node i).T.Mode → List ClientRequest → Prop) : Star Report := { S with node i := (S.node i).narrow (V i) (admits i) }
theorem narrow_program (S : Star Report) (V admits) (z : S.Secrets) : program (S := S.narrow V admits) { z with } = program z := by
  delta program programs; delta Node.program; delta Node.turn Node.bitCheck; delta Node.turn.match_1 Node.bitCheck.match_1 Node.bitCheck.match_3; rfl
end FlashProve.Compiler.Star
namespace KL.Troupe
open FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open _root_.KL.Guarded (sides)
variable {p : ℕ} [Big p] {I : Type} (C : Troupe p I) (L : PairLinks) (first : C.Mode) (blank : C.Secrets) (trees : ℕ) (budget : LinkBudget)
def node : Star.Node ℕ := ⟨C.dressedTypes, _, _, C.Secrets, _, C.firstAt, C.dressed first blank (fun _ => True) trees, C.later L first blank (fun _ => True) trees, budget, fun x batch => let corrupted := batch.members.zipIdx.filter (·.1.2)
  ((corrupted.map fun member => decide (C.relation x.1 batch.mode member.1.1.prompt member.1.1.output), corrupted.map (·.2)), C.reports x batch.mode (batch.members.map (·.1))), fun _ _ => True⟩
variable {C L first blank trees budget}
theorem begins {y} (b : (C.node L first blank trees budget).Begins y) : (∃ m : C.Mode, ∃ d, y = chainInput zeros "batch" ((C.room m.1).describe m.2 ++ d)) ∨ ∃ l ∈ ["link", "link2", "weights", "safeguard", "sample", "sample2"], ∃ d, y = chainInput zeros l d := by
  obtain ⟨m, b | ⟨_, u, b⟩⟩ := b; · exact .inl ⟨m, b⟩
  rcases List.mem_pair.1 u with rfl | rfl <;> obtain ⟨_, b | ⟨-, b⟩⟩ | ⟨_, ⟨⟩, _, b | ⟨-, b⟩⟩ := b
  exacts [.inr ⟨"weights", by simp, _, b⟩, .inr ⟨"sample", by simp, _, b⟩, .inr ⟨"safeguard", by simp, _, b⟩, .inr ⟨"sample2", by simp, _, b⟩,
    .inr ⟨"link", by simp, _, b⟩, .inr ⟨"sample", by simp, _, b⟩, .inr ⟨"link2", by simp, _, b⟩, .inr ⟨"sample2", by simp, _, b⟩]
variable {w b n : ℕ} {g ε : ℝ≥0∞} (k : C.Steady w b n g ε)
include k
theorem Steady.shown (x h) : ∀ r ∈ (lawOf (C.node L first blank trees budget).honest.sample).support, let a := ((C.node L first blank trees budget).sides x r).evaluate h
    ∀ c, ∃ u, Spun.Shares C.S C.H C.W c x a.1 r.1 u (a.2 c).data.1 ∧ KL.Shows (a.2 c) u := fun r m => by
  have full : r.2.Full 32 := salts_full (x := CodeToy.uniform _) (fun _ => trivial) m
  let s := (drawString C.S.index.pieces).evaluate h; have c := k.1 s x; have yes := sides c.base.1.passes
  simp only [Star.Node.sides, evaluate_bind, evaluate_pure]
  erw [release_at (P := C.firstAt first) rfl]
  rintro (_ | _)
  · have k := System.shows (S := C.S.model) yes.1 c.sides.1 ⟨c.base.1.settled.1.1, nofun⟩ c.once.1 x.1 r.1.1 (q := (C.workers.committers x r.1).model.dress C.S.spun.model) (s := s) h KL.given full ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
    exact ⟨_, ⟨rfl, k.2⟩, k.1⟩
  · have k := System.shows (S := (C.S.at s).safe) yes.2 c.sides.2 c.base.1.settled.2 c.once.2 (C.W.load s x).2 r.1.2 (q := (Spun.guardProver C.S C.H C.W x r.1.2).dress C.S.guardLayout) (s := s) (σ := upper r.2) h guardWord
      (fun j => (full _).trans (by simp [zeroSalts])) ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
    exact ⟨_, ⟨rfl, k.2⟩, k.1⟩
set_option maxHeartbeats 800000 in
theorem Steady.nodeGood {K V admits} {asks wide serves start e : ℕ} (k' : (C.atLink L K).Steady w b n g ε) (links : L.passes C.S.toPair C.H) (met : ∀ x m requests, V x ∧ admits m requests ∨ x = blank ∧ requests = [] → C.Met x m requests)
    (room : w + n + 2 ≤ trees) (one : C.S.Mode) (few : ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ e) (most : start + e ≤ asks)
    (le : C.S.toPair.sizes.start ≤ start ∧ (Spun.atLink C.S).toPair.sizes.start ≤ start) (more : C.H.opens ≤ wide ∧ wide * serves ≤ C.H.opens * C.H.serves) (spare : budget.links * L.opens ≤ C.H.spare) :
    Nonempty (((C.node L first blank trees budget).narrow V admits).Good ⟨wide, serves, C.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ L.opens asks) := by
  obtain ⟨⟨h, u⟩, form⟩ := k.laidHides first blank trees met room le.1
  obtain ⟨⟨h', u'⟩, form'⟩ := Steady.laidHides (C := C.atLink L K) first blank trees (V := V) (admits := admits) k' met room le.2
  obtain ⟨q⟩ := k.hidesLinks first blank trees k' links rfl h h' (u'.trans u.symm).le budget.links
  have yes : C.S.passes := k.one.base.1.passes; have yes' : (Spun.atLink C.S).passes := k'.one.base.1.passes
  have each i : (C.room i).passes := (k.one.each i).passes
  have anew mode x r n f : Few (((C.later' L first blank V trees).after mode).release (((C.dressed first blank V trees).afterLink (C.later' L first blank V trees) n f).committers mode x r)) _ _ :=
    Spun.few_renewed (H := C.H) (W := C.W) (L := L) one trees yes yes' one x r n f
  have ease : HidingBounds.Eases ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩ ⟨wide, serves, C.H.spare, ε, g⟩ := ⟨more.1, more.2, le_rfl, le_rfl, le_rfl⟩
  have G := k.given (D := Empty.elim) (U := nofun) (certs := nofun) (tails := nofun) (ε' := 0) (moves := 0) first blank trees nofun ⟨nofun, nofun, nofun, nofun⟩ nofun room one few most (h.eased ease) form le.1
  have side {a : Release ℕ} (u : ∀ c, Few (a.statement c) 2 Any) : Few (Star.sideOf a) 2 Any := Counted.step (u 1) (fun _ _ => done trivial) le_rfl
  have := few first.1
  unfold node; rw [later_eq]
  refine ⟨⟨h.eased ease, form, q.eased ease, C.formLinks L K first blank V trees yes yes' _ (k.cladWithin first blank room) (k'.cladWithin first blank room) le.2 form', spare,
    fun _ => ⟨⟨nofun, nofun, rfl, rfl⟩, _, rfl, ⟨nofun, nofun, rfl, rfl⟩, show guardWord ≠ KL.given by decide⟩, withSalts_noQuery (program := CodeToy.uniform (C.S.Both C.H)) (fun _ => trivial) _ _ _, fun m x r => ?_,
    fun m x r n f => ⟨fun s _ _ _ => ?_, fun _ _ s _ _ _ => (((C.crew s x).at m.1).both_follows _ _ (each m.1) ..).even.salted _⟩, ⟨G.one.2.2.trans (by omega), fun x r => ⟨⟨(G.turn x r).1, ?_⟩, (G.turn x r).2⟩⟩,
    fun x r n f => ⟨?_, fun m t texts names => ?_⟩, fun m x r f texts n _ kind => fresh_to (form.saltsOnline m x (C.S.renewBoth C.H r.1 f.1, r.2) texts n _ kind) (·.1) (fun _ => rfl) fun _ _ => rfl, fun x s c r m => ?_⟩⟩
  · exact G.even m x r
  · exact ⟨(((Spun.atLink C.S).model.once_follows _ _ (sides yes').1 ..).even (cards := fun _ => 0)).salted _, ((((Spun.atLink C.S).at s).safe.once_follows _ _ (sides yes').2 ..).even (cards := fun _ => 0)).salted _⟩
  · exact Counted.step (Spun.few_start (H := C.H) (W := C.W) one trees yes one x r) (fun _ u => Counted.step (side u.1) (fun _ _ => Counted.step (side u.2) (fun _ _ => Counted.step (Spun.few_string C.S yes) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)) (by omega)
  · exact Counted.step (anew first x r n f) (fun _ _ => done trivial) (by omega)
  · exact few_le (Spun.few_proving (anew m x r n f) (of_decide_eq_true (each m.1)).2.1 rfl rfl (Spun.few_string C.S yes) (few_batch first trees each m x (C.S.renewBoth C.H r.1 f.1, r.2) t _ _))
      (show _ + 37 * (C.room m.1).slots + _ + C.S.index.counts.sum + _ ≤ _ by have := few m.1; omega)
  have full : r.2.Full 32 := salts_full (x := CodeToy.uniform _) (fun _ => trivial) m
  exact List.forall_mem_cons.2 ⟨fun _ => (full _).trans (by simp [zeroSalts, littleEndian]), List.forall_mem_singleton.2 fun _ => (full _).trans (by simp [zeroSalts, littleEndian])⟩
end KL.Troupe
