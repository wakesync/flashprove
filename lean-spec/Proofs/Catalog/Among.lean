-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalRequestRootTurns

/-! Proofs for one member of a family stay sound amid checks for the others, each under commitments of its own. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Among
open KL KL.Visit KL.Final KL.Bond FlashProve FlashProve.Compiler VerifiableInference

section
variable {ι : Type} {Sent Seen : ι → Type}
  (answer : ∀ i, Ids → Sent i → DeterministicOracleAlgorithm (Seen i)) (Lost : ∀ i, Ids → QueryLog → Sent i → Seen i → Prop)

def answerAny (c : ι → Ids) (x : Σ i, Sent i) : DeterministicOracleAlgorithm (Σ i, Seen i) := do pure ⟨x.1, ← answer x.1 (c x.1) x.2⟩

def LostAt (j : ι) (c : ι → Ids) (log : QueryLog) (x : Σ i, Sent i) (r : Σ i, Seen i) : Prop :=
  x.1 = j ∧ ∀ s, r = ⟨x.1, s⟩ → Lost x.1 (c x.1) log x.2 s

theorem evaluate_answerAny (h c x) : (answerAny answer c x).evaluate h = ⟨x.1, (answer x.1 (c x.1) x.2).evaluate h⟩ := evaluate_bind ..

variable {answer Lost}

theorem bench_among (desks : ∀ i, Bench (answer i) fun log l => ∃ y ∈ l, Lost i y.1 log y.2.1 y.2.2) (j) :
    Bench (fun c => answerAny answer fun _ => c) fun log l => ∃ y ∈ l, LostAt Lost j (fun _ => y.1) log y.2.1 y.2.2 := by
  choose b Fine plain mild rare each caught using desks
  refine ⟨b j, Fine j, fun c => answerAny plain fun _ => c, mild j, rare j, fun c x => ⟨fun h k => ?_, ?_, (each x.1 c x.2).2.2.map _⟩, fun h log q H sent ended fine logged ⟨y, m, lost⟩ => ?_⟩
  · rw [evaluate_answerAny, evaluate_answerAny, (each x.1 c x.2).1 h k]
  · exact FewAlg.bind (each x.1 c x.2).2.1 (fun _ _ => trivial) le_rfl
  obtain ⟨⟨c, i, x⟩, mem, rfl⟩ := List.mem_map.1 m
  obtain ⟨rfl, lost⟩ : i = j ∧ _ := lost
  have lg := logged _ mem
  dsimp only [answerAny] at lg; rw [asks_bind, asks_pure, List.append_nil] at lg
  exact caught i h log q H [(c, x)] ended fine (List.forall_mem_singleton.2 lg) ⟨_, .head _, lost _ (evaluate_answerAny ..)⟩

/-- The form of the implementation's games. -/
def SrcHard {C X R : Type} (answer : C → X → DeterministicOracleAlgorithm R) (Won : C → QueryLog → List (X × R) → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (n n' k : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm (C × State)), committer.QueryBound n →
    ∀ party : State → AdaptiveParty X R, (∀ s, (party s).Bound n' k) →
      Prob (committer.withQueryLog.bind fun a => ((party a.1.2).interact (answer a.1.1)).bind fun r => .done (Won a.1.1 a.2 r)) {p | p} ≤ ε (n + n') k

theorem hard_among (desks : ∀ i, Bench (answer i) fun log l => ∃ y ∈ l, Lost i y.1 log y.2.1 y.2.2) (j) {a b}
    (stays : ∀ (c : Ids) log later x s, Stays [a, b] c.1 log later → Stays [a, b] c.2 log later → Lost j c log x s → Lost j c later x s) :
    SrcHard (answerAny answer) (fun c log l => ∃ y ∈ l, LostAt Lost j c log y.1 y.2) errorInTurns := fun _ _ _ _ _ hc _ hp => by
  refine le_of_le_of_eq (under_le (ι := Unit) (fun _ => bench_among desks j) (X := Σ i, Sent i) (fun _ => ()) (fun (c : ι → Ids) x => c x.1) (fun x => x) (fun _ s => s) (all := answerAny answer)
    (fun h c x => (evaluate_answerAny ..).trans (evaluate_answerAny answer h (fun _ => c x.1) x).symm) (fun c => [(c j).1, (c j).2]) [a, b] (t := 2) (more := 0) rfl
    (fun _ => ⟨List.cons_ne_nil _ _, le_rfl⟩) (by simp) (Won := fun c log l => ∃ y ∈ l, LostAt Lost j c log y.1 y.2) (fun c log later sent seen stay fine ⟨y, m, lost⟩ => ?_) hc hp (fun a r => ∃ y ∈ r, LostAt Lost j a.1.1 a.2 y.1 y.2) (E := {p | p}) fun _ _ => id) (by simp)
  obtain ⟨⟨i, x⟩, mem, rfl⟩ := List.mem_map.1 m
  obtain ⟨rfl, lost⟩ : i = j ∧ _ := lost
  exact fine () [(c i, ⟨i, x⟩)] (List.forall_mem_singleton.2 ⟨⟨i, x⟩, mem, rfl⟩) ⟨_, .head _, rfl, fun s e => stays _ _ _ _ _ (stay _ (.head _)) (stay _ (.tail _ (.head _))) (lost s e)⟩

/-- Each message names its kind of check and a commitment. -/
theorem hard_turns [Fintype ι] {C : Type} (desks : ∀ i, Bench (answer i) fun log l => ∃ y ∈ l, Lost i y.1 log y.2.1 y.2.2) (second : C → ι → Commitment)
    (told : C → List Commitment) (at' : List ℕ) {t more} (card : Fintype.card ι = more + 1) (few : ∀ c, told c ≠ [] ∧ (told c).length ≤ t) (room : at'.length + t + 11 ≤ 16 * (more + 1))
    {Won : C → QueryLog → List ((Σ i, Commitment × Sent i) × Σ i, Seen i) → Prop}
    (caught : ∀ c log later l, (∀ d ∈ told c, Stays at' d log later) → (∀ i own x s, (⟨i, own, x⟩, ⟨i, s⟩) ∈ l → ¬ Lost i (own, second c i) later x s) → ¬ Won c log l) :
    SrcHard (fun c x => do pure ⟨x.1, ← answer x.1 (x.2.1, second c x.1) x.2.2⟩) Won fun n k => (more + 1 : ℕ) * errorInTurns n k := fun _ _ _ _ _ hc _ hp => by
  refine under_le desks (X := Σ i, Commitment × Sent i) (·.1) (fun c x => (x.2.1, second c x.1)) (·.2.2) (fun x s => (⟨x.1, s⟩ : Σ i, Seen i))
    (all := fun c x => do pure ⟨x.1, ← answer x.1 (x.2.1, second c x.1) x.2.2⟩) (fun _ _ _ => evaluate_bind ..) told at' card few room
    (Won := Won) (fun c log later sent seen stay fine => caught c log later _ stay fun i own x s m lost => ?_) hc hp (fun a r => Won a.1.1 a.2 r) (E := {p | p}) fun _ _ => id
  obtain ⟨_, mem, e⟩ := List.mem_map.1 m
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  obtain rfl : seen i (own, second c i) x = s := eq_of_heq (Sigma.mk.inj e).2
  exact fine i [((own, second c i), x)] (List.forall_mem_singleton.2 ⟨_, mem, rfl⟩) ⟨_, .head _, lost⟩

theorem bench_done {S R : Type} (f : Ids → S → R) {Lost : QueryLog → List (Ids × S × R) → Prop} (never : ∀ log (l : List (Ids × S)), ¬ Lost log (l.map fun x => (x.1, x.2, f x.1 x.2))) :
    Bench (fun c x => .done (f c x)) Lost :=
  ⟨marks [], fun _ => True, _, ⟨fun _ => Nat.zero_le _, zero_le, fun _ _ k h H a b c => (k.free h H a b c).trans zero_le⟩, by simp,
    fun _ _ => ⟨fun _ _ => rfl, trivial, fun _ => [], fun _ _ _ _ _ _ _ _ _ _ => zero_le⟩, fun _ _ _ _ _ _ _ _ y => (never _ _ y).elim⟩
end

variable {kinds : ℕ → Bool} (rooms : Rooms kinds) (formed : rooms.FormedOnce) {variants : List Token → List (List Token)} (few : ∀ prompt, (variants prompt).length ≤ 42)

attribute [local irreducible] PublicFiles.outer Rooms.outer

theorem steady : ∃ a b, ∀ c log later, Stays [a, b] c log later → (∀ x ∈ rooms.extractor c later, x ∈ rooms.extractor c log) ∧
    ∀ x ∈ rooms.safeguardExtractor c later, x ∈ rooms.safeguardExtractor c log :=
  ⟨_, _, fun _ _ _ k => ⟨k (rooms.setup 0).protocols.model _ trivial (.head _), k (rooms.setup 0).safeguardPart _ trivial (.tail _ (.head _))⟩⟩

open Rooms.Once in
include formed few in
/-- After the proof of KL.Final.Rooms.Once.underRootInTurns. -/
theorem benches (prover) : Bench (fun c (x : _ × _ × rooms.KeyedProof) => checkEach ((rooms.onceSystem prover).verify c.1 · x.2.1 x.2.2) (variants x.1))
      (fun log l => ∃ y ∈ l, Replies (rooms.onceSystem prover) rooms.extractor rooms.ValidOutput y.1.1 log y.2.1 y.2.2) ∧
    Bench (rooms.onceBitCheckSome.answer variants) fun log l => ∃ y ∈ l, Readings rooms.onceBitCheckSome rooms.extractor rooms.safeguardExtractor (OnRequests.Proof.BothIn rooms) y.1 log y.2.1 y.2.2 := by
  have alike a b : (rooms.setup a).schedules.model = (rooms.setup b).schedules.model ∧ (rooms.setup a).schedules.guard = (rooms.setup b).schedules.guard :=
    ⟨(rooms.alike a).programs.1.trans (rooms.alike b).programs.1.symm, (rooms.alike a).programs.2.1.trans (rooms.alike b).programs.2.1.symm⟩
  have k := Final.Once.Proof.benches (Proof.kin rooms formed) ⟨0⟩ alike few
  let pick (π : rooms.KeyedProof) : Final.Keyed.Proof.Brought rooms.setup := ⟨π.1.1.1, (π.1.1.2, π.1.2), π.2⟩
  have check c p o (π : rooms.KeyedProof) : rooms.outer.check false c p o π = (rooms.setup _).outer.check false c p o (pick π).2 := congrArg (· >>= _) (Proof.batch_eq rooms formed ..)
  have some c (π : rooms.KeyedProof) y : rooms.outer.readSome c π y = (rooms.setup _).outer.readSome c (pick π).2 y := congrArg (· >>= _) (Proof.batch_eq rooms formed ..)
  have checks h (ruled : endRule.on h = h) c (π : rooms.KeyedProof) p o : (rooms.onceBitCheck.check c p o π).evaluate h = (((rooms.setup _).outer.bitCheck false).check c p o (pick π).2).evaluate h :=
    (evaluate_underRule ..).trans (by rw [ruled]; exact (evaluate_bind ..).trans (.trans (by rw [check]) (evaluate_bind ..).symm))
  refine ⟨k.1 (rooms.onceSystem prover) pick (fun h ruled _ _ _ _ => (evaluate_underRule ..).trans (by rw [ruled]; exact (evaluate_bind ..).trans (congrArg (Option.isSome <| Check.at _ ·) (check ..)))) _ _ fun c log j p o w a b => by
      obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Rooms.Proof.finds rooms j c log).1.symm.trans a); exact ⟨w, a', Rooms.Proof.valid b⟩, ?_⟩
  exact OnRequests.Proof.bench (Proof.kin rooms formed) ⟨0⟩ alike few rooms.onceBitCheckSome pick id (fun m x => (m, x)) (fun h ruled c π => ⟨checks h ruled c π, fun y => (evaluate_underRule ..).trans (by
      rw [ruled]; exact (evaluate_bind ..).trans (funext fun _ => congrArg (Option.map _ <| Option.bind · _) ((congrArg (Check.at _) (some ..)).trans (Final.Keyed.Proof.all_kept _))))⟩) (fun _ => rfl) _ _ _ (OnRequests.Proof.found rooms)

end Proofs.Among
