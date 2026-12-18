-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlpTop.lean: the honest side from texts: plans, their check, and what its yes gives. -/
import KL.PublicKeys
import KL.KlvLink
import KL.ScoredBound
namespace KL.Klv
open KL.Word HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

/-- The plans of one program and attempt, by branch. -/
structure Scroll where
  (slots size : ℕ)
  promised : List Props
  view : View
  pin : Claim × List Step
  drafts : List Draft
/-- All plans. -/
structure Scrolls where
  (model guard batch link guardLink : Tries Scroll)
  fills : List Fill := []
/-- Two more than the places at which the rows may be opened. -/
def Half.reach (h : Half) : ℕ := h.code.reach h.tail
namespace Scrolls
variable (X : Scrolls) (S : Pair)
def once (guard second : Bool) (d : ℕ) : Draft := ((if guard then X.guard else X.model).at second).drafts.getD d {}
def online (second : Bool) (d : ℕ) : Draft := (X.batch.at second).drafts.getD d {}
def offline (guard second : Bool) : List Plan := (((if guard then X.guard else X.model).at second).drafts).map (·.plan ((S.side guard).cfg false) (Plans.start (S.side guard) false second))
def most (f : Scroll → ℕ) (l : List (Tries Scroll)) : ℕ := KL.most (l.flatMap fun t => [f (t.at false), f (t.at true)])
/-- At how many places a batch reads a copy and a link a word; how many batches a copy serves, and how many places the tails leave for links. -/
def opens : ℕ := KL.most (S.begin.oracles.map (asked (S.online false)))
def reads : ℕ := KL.most ([false, true].map fun g => asked ((S.side g).link false).moves given)
def room (t : Tries Scroll) (P : Programs) (ms : List Move) (f : ℕ) : ℕ := P.code.reach P.tail - t.1.view.points (queried ms) f
def serves : ℕ := min (min (room X.model S.toPrograms (S.offline false).moves copy) (room X.guard S.guard (S.guard.offline false).moves copy))
  (min (room X.link S.toPrograms (S.link false).moves copy) (room X.guardLink S.guard (S.guard.link false).moves copy)) / opens S
def spare : ℕ := min (room X.model S.toPrograms (S.offline false).moves given) (room X.guard S.guard (S.guard.offline false).moves given)
def core : PairPlans where
  offline := X.offline S false
  online second := (X.batch.at second).drafts.map (·.plan S.config (PairPlans.begin S second))
  promisedOnce := X.model.1.promised
  promised := X.batch.1.promised
  viewOnce := X.model.1.view
  view := X.batch.1.view
  slots := most (·.slots) [X.model, X.batch, X.link]
  size := most (·.size) [X.model, X.batch, X.link]
  opens := opens S
  serves := X.serves S
  spare := X.spare S
  guard := ⟨X.offline S true, fun _ => [], X.guard.1.promised, [], X.guard.1.view, X.guard.1.view, most (·.slots) [X.guard, X.guardLink], most (·.size) [X.guard, X.guardLink], 0, 0, 0⟩
  pin second := (X.batch.at second).pin
def plans : PairPlans := (X.core S).filled S X.fills
def tails : PairTails := ⟨fun batch => (if batch then X.batch else X.model).1.drafts.map (·.tails), X.guard.1.drafts.map (·.tails)⟩
def certs : List TailCert := (([X.model, X.guard, X.batch, X.link, X.guardLink].flatMap fun t => t.1.drafts ++ (t.at true).drafts).flatMap (·.tails.filterMap (·.tail.map (·.cert)))).dedup
/-- The links in the place of the one-time programs. -/
def renewed : Scrolls := { X with model := X.link, guard := X.guardLink }
def links : PairLinks := ⟨⟨X.renewed.offline S.atLink false, X.link.1.view, reads S⟩, ⟨X.renewed.offline S.atLink true, X.guardLink.1.view, reads S⟩, reads S⟩
end Scrolls
def light (ms : List Move) : Bool := ms.all fun | .draw work .. => work ≤ 32 | _ => true
theorem light_ok {cfg ms z} (h : light ms) : ∀ q ∈ tosses cfg ms z, q.1 ≤ 32 := by
  induction ms generalizing z with
  | nil => nofun
  | cons m ms ih =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    unfold tosses; split; · nofun
    refine List.forall_mem_append.2 ⟨?_, ih b⟩
    cases m <;> simp_all
def efforts (S : Pair) (X : Scrolls) (most : ℕ) : Bool := 0 < S.classes ∧ 0 < X.serves S ∧ S.batchEffort ≤ 4 * most ∧ 2 ^ 48 ≤ most
def measured (S : Pair) (X : Scrolls) (most : ℕ) : Bool := (0 < S.slots ∧ ∀ b, light (S.online b) ∧ ∀ g, light ((S.side g).offline b).moves) ∧ X.tails.count ≤ 1 / 2 ^ 180 ∧
    ((madeIn (S.online false)).all fun m => match m.2.2.two with | .far g => g = 3 | _ => true) ∧ S.widest ≤ 2 ^ 24 ∧ S.slots ≤ 2 ^ 24 ∧ S.sizes.start ≤ 2 ^ 48 ∧ S.sizes.batch ≤ most
/-- **The check of the honest side**: plans, views, tails, and the sizes that the error reads. -/
def honest (T : Papers) (X : Scrolls) (proofs : Run.Proofs) (most : ℕ := 2 ^ 48) : Bool := let S := T.pair; let a := Task.spawn fun _ => T.kinds.tailed proofs X.certs && (X.plans S).unkeyed
  S.batch.door.or ((X.plans S).passes S ∧ (X.plans S).hopeful S X.certs X.tails ∧ (X.plans S).shut S 3) ((X.plans S).swift S X.certs X.once X.online 3) && a.get && efforts S X most && measured S X most
/-- The bound on a batch's hashes: 2^48, or else 2^51. -/
def tier (S : Pair) : ℕ := if S.sizes.batch ≤ 2 ^ 48 ∧ S.batchEffort ≤ 2 ^ 50 then 2 ^ 48 else 2 ^ 51
/-- The same for links. -/
def honestLinks (T : Papers) (X : Scrolls) : Bool := let S := T.pair
  S.batch.door.or ((X.links S).passes S (X.plans S) ∧ ((X.plans S).atLink S (X.links S)).hopeful S.atLink X.certs X.renewed.tails) ((X.plans S).linked S (X.links S) X.certs X.renewed.once) && decide ((∀ b g, light ((S.side g).link b).moves) ∧ X.renewed.tails.count ≤ 1 / 2 ^ 180 ∧
    S.atLink.widest ≤ 2 ^ 24 ∧ S.atLink.sizes.start ≤ 2 ^ 48)

theorem point_square {i} (h : i < 2 ^ 31) : IsSquare (point i) := by
  have : Even (HashCore.bitrev 32 i) := by rw [HashCore.bitrev, List.range_succ, List.foldl_append]; simp [show i / 2147483648 = 0 from Nat.div_eq_of_lt h]
  rw [point, Nat.div_eq_of_lt (by omega), pow_zero, one_mul, Nat.mod_eq_of_lt (by omega)]
  exact this.isSquare_pow _
theorem up_small : up (1 / 2 ^ 180) = 1 / 2 ^ 180 := by
  have := up_div 1 (2 ^ 180) (by positivity); rwa [Nat.cast_one, Nat.cast_one, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at this
theorem three_far : ¬IsSquare (3 : ZMod p128) := fun h => absurd ((three_pow_half.symm.trans ((ZMod.euler_criterion p128 (by decide +kernel)).1 h)) : (-1 : ZMod p128) = 1) (by decide +kernel)
variable {T : Papers} {X : Scrolls} {proofs : Run.Proofs} {S : Guarded p128} {W : S.Witnesses} {most : ℕ}
theorem honest_unkeyed (h : honest T X proofs most) : (X.plans T.pair).unkeyed := by
  simp only [honest, Task.spawn, Bool.and_eq_true] at h; exact h.1.1.2.2
theorem honest_plain (h : honest T X proofs most) (same : S.toPair = T.pair) (pt : S.pt = point) (gen : S.gen = T.kinds.gen p128) : let H := X.plans T.pair
    (H.passes S.toPair ∧ H.hopeful S.toPair X.certs X.tails ∧ (∀ second, S.toils second 32) ∧ Tailed S.toGround X.certs) ∧ up X.tails.count ≤ 1 / 2 ^ 180 ∧ S.guess H ≤ 1 / 2 ^ 381 ∧
      S.widest ≤ 2 ^ 24 ∧ S.slots ≤ 2 ^ 24 ∧ S.toPair.sizes.start ≤ 2 ^ 48 ∧ S.toPair.sizes.batch ≤ most := by
  simp only [honest, efforts, measured, Task.spawn, Bool.and_eq_true, decide_eq_true_eq, ← same] at h ⊢
  obtain ⟨⟨⟨a, b⟩, -⟩, ⟨c, d⟩, rare, far, sizes⟩ := h
  have getD {α : Type} (F : Draft → α) (l : List Draft) (n) : (l.map F).getD n (F {}) = F (l.getD n {}) := List.getD_map ..
  obtain ⟨x, y, shut⟩ := Door.or_ok a fun a => PairPlans.swift_ok (tails := X.tails) a (fun g s n => by cases g <;> exact getD _ _ n) (fun s n => getD _ _ n) (fun g n => by cases g <;> exact getD _ _ n) fun n => getD _ _ n
  refine ⟨⟨x, y, fun s => decide_eq_true ⟨fun g => decide_eq_true (light_ok ((d s).2 g)), light_ok (d s).1⟩, Run.Kinds.tailed_ok _ gen b.1⟩, (up_mono rare).trans_eq up_small, ?_, sizes⟩
  have away : S.Away := System.away_of_squares _ (fun i h => pt ▸ point_square h) fun q m g e => by have := List.all_eq_true.1 far _ m; rw [e] at this; rw [of_decide_eq_true this]; exact three_far
  have low : (2 : ℝ≥0∞) ^ 127 ≤ p128 := by exact_mod_cast (Nat.le_add_right _ 2).trans (Big.low (p := p128)).le
  unfold Guarded.guess
  split; · exact zero_le
  rw [show 381 = 127 * 3 from rfl, pow_mul]
  exact ENNReal.div_le_div_left ((pow_le_pow_left' low 3).trans (pow_le_pow_right₀ ((one_le_pow₀ one_le_two).trans low) (Nat.le_findGreatest (by norm_num) shut))) _
set_option exponentiation.threshold 600 in
theorem guess_le : (1 / 2 ^ 381 + 1 / 2 ^ 512 : ℝ≥0∞) ≤ 1 / 2 ^ 380 := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num
theorem leak_closed {opens serves spare n slots start : ℕ} (none : overload 1 serves n = 0) (f : slots ≤ 2 ^ 24) (g : start ≤ most) (q) {ε guess : ℝ≥0∞} {w b : ℕ} (rare : ε ≤ 1 / 2 ^ 180 := by exact le_rfl) (small : guess ≤ 1 / 2 ^ 381 := by exact le_rfl)
    (e : w ≤ 2 ^ 24 := by exact le_rfl) (i : b ≤ most := by exact le_rfl) : Compiler.hidingError ⟨opens, serves, spare, ε, guess⟩ ⟨2 * w + 1, 4 * w + 2, w, slots, start, b⟩ 1 n q ≤ closedError (1 / 2 ^ 180) (2 ^ 24) most n q := by
  simp only [Compiler.hidingError, none]
  grw [(add_le_add_left small _).trans guess_le, rare, e, f, g, i]
  refine le_of_eq ?_
  simp only [closedError, div_eq_mul_inv]
  generalize ((2 : ℝ≥0∞) ^ 256)⁻¹ = x, ((2 : ℝ≥0∞) ^ 380)⁻¹ = y, ((2 : ℝ≥0∞) ^ 369)⁻¹ = z
  push_cast
  ring
/-- The error with l links, at 2^24 moves and slots, 2^48 hashes at the start and so many a batch. -/
noncomputable def linkBound (l b q : ℕ) (most : ℕ := 2 ^ 48) : ℝ≥0∞ := let all : ℝ≥0∞ := q + (l + 1) * (2 ^ 49 + 2 ^ 26 + 11) + b * (most + 2 ^ 27 + 4); let each : ℝ≥0∞ := 3 * (2 ^ 24 + 1) * (2 ^ 48 + most + 2 ^ 27)
  2 * ((b + (l + 1)) / 2 ^ 180 + all * ((b + 5 + 8 * l) * (2 ^ 27 + 4) + (4 + 10 * l) * 3) / 2 ^ 256 + (b + 4 * (l + 1)) * each * (all + each) / 2 ^ 380 + (b + 2 * (l + 1)) * (2 ^ 26 + 2) / 2 ^ 369)
theorem links_plain (h : honest T X proofs most) (more : honestLinks T X) (same : S.toPair = T.pair) (pt : S.pt = point) (gen : S.gen = T.kinds.gen p128) {budget : LinkBudget} (few : budget.batches ≤ X.serves T.pair) (turns queries) :
    let H := X.plans T.pair; let K := X.links T.pair
    (0 < S.classes ∧ K.passes S.toPair H ∧ (S.after H K).hopeful S.atLink.toPair X.certs X.renewed.tails ∧ (∀ second, S.atLink.toils second 32) ∧ up X.tails.count ≤ 1 / 2 ^ 180 ∧ up X.renewed.tails.count ≤ 1 / 2 ^ 180) ∧
      S.linkError H (1 / 2 ^ 180) budget turns queries ≤ linkBound budget.links turns queries most := by
  obtain ⟨⟨plans, hopes, toils, -⟩, rare, guess, -⟩ := honest_plain h same pt gen
  replace guess := (add_le_add_left guess _).trans guess_le
  simp only [honest, efforts, measured, honestLinks, Task.spawn, Bool.and_eq_true, decide_eq_true_eq] at h more
  rw [← same] at *
  obtain ⟨a, light, count, wide, start⟩ := more
  obtain ⟨⟨-, some, -⟩, -, -, -, wide', slots, start', batch⟩ := h
  have getD {α : Type} (F : Draft → α) (l : List Draft) (n) : (l.map F).getD n (F {}) = F (l.getD n {}) := List.getD_map ..
  obtain ⟨links, hopes⟩ := Door.or_ok a fun a => PairPlans.linked_ok (tails' := X.renewed.tails) a plans hopes rfl (fun g s n => by cases g <;> exact getD _ _ n) fun g n => by cases g <;> exact getD _ _ n
  refine ⟨⟨some, links, hopes, (fun s => decide_eq_true ⟨fun g => decide_eq_true (light_ok (by cases g; exacts [light s false, light s true])),
    (of_decide_eq_true (toils s)).2⟩), rare, (up_mono count).trans_eq up_small⟩, ?_⟩
  let z := sup S.toPair.sizes S.toPair.atLink.sizes
  have sizes : z.states ≤ 2 ^ 26 + 2 ∧ z.oracles ≤ 2 ^ 24 ∧ z.slots ≤ 2 ^ 24 ∧ z.start ≤ 2 ^ 48 ∧ z.batch ≤ most :=
    ⟨max_le (show 4 * _ + 2 ≤ _ by omega) (show 4 * _ + 2 ≤ _ by omega), max_le wide' wide, max_le slots slots, max_le start' start, max_le batch batch⟩
  change hidingErrorWithLinks _ z _ _ _ _ ≤ _
  simp only [hidingErrorWithLinks, System.overload_links (H := (X.plans S.toPair).toPlans) few]
  grw [guess, sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2.1, sizes.2.2.2.2]
  refine le_of_eq ?_
  simp only [linkBound, div_eq_mul_inv]
  generalize ((2 : ℝ≥0∞) ^ 256)⁻¹ = x, ((2 : ℝ≥0∞) ^ 380)⁻¹ = y, ((2 : ℝ≥0∞) ^ 369)⁻¹ = z, ((2 : ℝ≥0∞) ^ 180)⁻¹ = u
  push_cast
  ring
variable (T proofs) in
/-- The program is the verifier and the bit check of the honest service. -/
def Answers (round total : ℚ≥0) (rest : Unit → Bool) (M : Meaning) (H : PairPlans) (W : (T.guarded M).Witnesses) (batches queries bitChecks : ℕ) : Prop := ∀ log c c' f all evidence x,
  let said := program T true round total proofs rest log c c' f all evidence; let service := ruledBitCheck ((T.guarded M).bitCheckedService H W batches queries bitChecks); let A := service.bitCheck () false
  said.1 = all.map (fun x => (service.verify () c x.1 x.2.1 (f.files c' x.2.2)).evaluate blake2b) ∧
  (fun slot => said.2.bind (·.lookup slot)) = (A.read (c, c') (A.shared (f.files c' x)) (evidence.map Quick.Run.L)).evaluate blake2b
variable (T proofs) in
/-- The program with links is the client's check and the bit check of the honest links. -/
def AnswersLinked (round total : ℚ≥0) (rest : Unit → Bool) (M : Meaning) (H : PairPlans) (W : (T.guarded M).Witnesses) (K : PairLinks) : Prop := ∀ trees log c c' f later all evidence x,
  let said := programLinked T round total proofs rest log c c' f later all evidence; let links := (later.1.map Quick.Run.L, later.2.map Quick.Run.L); let hash := endRule.on blake2b
  let protocol : LinkedProtocol (T.guarded M).model.Weights (T.guarded M).safe.Weights ℕ := ⟨(T.guarded M).firstAt H (), ((T.guarded M).later H W K () trees).links ()⟩
  said.1 = all.map (fun x => ((protocol.check false c x.1 x.2.1 (f.files c' x.2.2, links)).run.evaluate hash).isSome) ∧
  (fun slot => said.2.bind (·.lookup slot)) = fun slot => (Check.at hash (protocol.bitCheckLinked protocol.links (c, c') { f.files c' x with client := [] } links (evidence.map Quick.Run.L))).bind (·.lookup slot)
end KL.Klv
