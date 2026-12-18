-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsSigns.lean: card 8 for tables that are drawn at random, such as secret signs; and the hash queries of the simulators. -/
import KL.CardsToldHide
import KL.IndexSigns
import KL.IndexAsks
namespace KL
open KL.Klv KL.Bridge KL.Ends KL.File FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat
theorem Spun.drawn {T : Papers} {proofs X} {S : Spun p128} {round all : ℚ≥0} {most} (c : S.Vouched round all) (h : honest T X proofs most) (same : S.toPair = T.pair) (pt : S.pt = Word.point) (gen : S.gen = T.kinds.gen p128)
    {n} {W : Fin (n + 1) → S.Witnesses} (meets : ∀ i, S.Meets (X.plans T.pair) (W i)) (alike : ∀ i, (W i).admits = (W 0).admits ∧ (W i).verdict = (W 0).verdict) (first) :
    (∀ batches queries bitChecks, S.OffersSigned (X.plans T.pair) W first (up X.tails.count) batches queries bitChecks) ∧ (honestLinks T X → ∀ budget : LinkBudget, budget.links * Scrolls.reads T.pair ≤ X.spare T.pair →
      budget.batches ≤ X.serves T.pair → ∀ turns queries bitChecks, S.SignedLinks (X.plans T.pair) W first (1 / 2 ^ 180) turns queries bitChecks (X.links T.pair) budget) := by
  obtain ⟨⟨a, b, d, e⟩, -⟩ := honest_plain h same pt gen
  have k := h; simp only [honest, KL.Klv.efforts, KL.Klv.measured, Bool.and_eq_true, decide_eq_true_eq, ← same] at k
  have plan i : S.Planned (X.plans T.pair) (W i) X.certs X.tails := ⟨a, b, ⟨k.2.1.1, d⟩, meets i, e⟩
  have right : S.Rights := ⟨fun s => (c.forces s).2.2, c.blind⟩
  exact ⟨fun _ _ _ => Spun.offersSigned first _ _ _ c.passes (Spun.settled c) right plan alike k.1.2.1, fun more _ room few turns queries bitChecks =>
    let ⟨⟨a, b, d, e, f⟩, _⟩ := links_plain h more same pt gen few turns queries; Spun.signedLinks first turns queries bitChecks c.passes (Spun.settled c) right plan alike a b d e f room⟩
/-- The simulators answer the hash queries from a table and run the honest side's programs on blank secrets. These ask at most 2^48 times at the start and for a link, and for a batch as the service does. -/
def Spun.AsksFew {p} [Big p] (S : Spun p) (P : PairPlans) (W : S.Witnesses) (K : PairLinks) (first : S.Mode) (most : ℕ) (links : Prop) : Prop :=
  Asks (S.kernel P W first).drafter (2 ^ 48) (4 * most) ∧ (reporting S.Mode ℕ).AsksAtMost 1 ∧ (links → ∀ trees,
    let d := (S.dressed P W first trees).linkingDrafter (S.later P W K first trees); Asks d.toDrafter (2 ^ 48) (4 * most + 2 ^ 48) ∧ ∀ kept n, (d.link kept n).QueryBound (2 ^ 48))
/-- Some index meets the fill of W's branch, and every such index has an honest side that takes the same batches and gives the same verdicts. -/
def Spun.AnyIndex {p} [Big p] (S : Spun p) (H : PairPlans) (F : List Fill) (W : S.Witnesses) : Prop := let Fit string (x : S.Secrets) := S.Fills (F.getD (W.model.branch x.1) {}) string x.2
  (∀ string x, Fit string x (W.index string x)) ∧ ∀ index, (∀ string x, Fit string x (index string x)) → ∃ W', S.Meets H W' ∧ W'.index = index ∧ W'.admits = W.admits ∧ W'.verdict = W.verdict
theorem Spun.anyIndex {p} [Big p] {S : Spun p} {H F} {branch admits} {verdict : S.Mode → S.Secrets → Texts → ℕ → ℕ}
    (k : (∀ string (x : S.Secrets), ∃ index, S.Fills (F.getD (branch x.1) {}) string x.2 index) ∧ ∀ index, (∀ string (x : S.Secrets), S.Fills (F.getD (branch x.1) {}) string x.2 (index string x)) →
      ∃ W : S.Witnesses, (S.Meets H W ∧ W.admits = admits ∧ ∀ mode x, W.verdict mode x = verdict mode x) ∧ W.index = index ∧ W.model.branch = branch) :
    ∃ W, S.Meets H W ∧ W.admits = admits ∧ (∀ mode x, W.verdict mode x = verdict mode x) ∧ S.AnyIndex H F W := by
  choose index held using k.1
  obtain ⟨W, ⟨a, b, c⟩, rfl, rfl⟩ := k.2 index held
  exact ⟨W, a, b, c, held, fun i h => let ⟨W', ⟨x, y, z⟩, u, _⟩ := k.2 i h; ⟨W', x, u, y.trans b.symm, funext₂ fun m s => (z m s).trans (c m s).symm⟩⟩
namespace Cards.Thin
variable (T : Papers) (proofs : Run.Proofs) (laid : Bridge.Setup) (once batch : List Named) (X : Scrolls)
local notation "H" => Scrolls.plans X (Papers.pair T)
section
local notation "S" => spunOf T laid
/-- **8 with secret signs.** The honest side for all valid batches exists at every index that meets the fill. If the provider draws one of any such sides at the start,
by a fair draw or from its keys, clients are served and bit checks answered, and show their leaks alone, at the errors of card 8; also with links. -/
theorem signs {most} (yes : Taken T proofs laid once batch) (ok : planned T proofs laid once batch X most) :
    (∃ W, (S).Meets H W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ ∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) ∧
      (∀ mode x texts slot, ∃ h ∈ (honests T laid)[laid.branch x.1.1]?, W.verdict mode x texts slot = h.verdict (laid.at .weight x.1.1 x.1.1) (laid.at .guard x.1.1 x.2.1) (texts.getD slot ([], []))) ∧ (S).AnyIndex H X.fills W) ∧
    ∀ n (W : Fin (n + 1) → (S).Witnesses), (∀ i, (S).Meets H (W i)) → (∀ i, (W i).admits = (W 0).admits ∧ (W i).verdict = (W 0).verdict) →
      (∀ batches queries bitChecks, (S).OffersSigned H W () (up X.tails.count) batches queries bitChecks) ∧ (honestLinks T X → ∀ budget : LinkBudget, budget.links * Scrolls.reads T.pair ≤ X.spare T.pair →
        budget.batches ≤ X.serves T.pair → ∀ turns queries bitChecks, (S).SignedLinks H W () (1 / 2 ^ 180) turns queries bitChecks (X.links T.pair) budget) := by
  simp only [planned, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok
  obtain ⟨a, ⟨fills, -⟩, b, blank⟩ := ok
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨few, r⟩ := Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2
  have c := yes.checked.1
  refine ⟨?_, fun n W meets alike => Spun.drawn c a rfl rfl rfl meets alike ()⟩
  obtain ⟨some, -⟩ := pair_blank T _ blank 0 Lineup.length_members.1
  obtain ⟨V, meets, takes, tells⟩ := (pair_total T.unfed laid (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 r).1) b).2 some
  obtain ⟨W, u, v, w, z⟩ := Spun.anyIndex (Spun.meets_of_index («S» := S) c.passes (Spun.settled c) c.granted c.blind () fills (of_decide_eq_true (honest_plain («S» := S) a rfl rfl rfl).1.1).2.1
    (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch) (D := (pairOf T.unfed laid).batchData) (D' := (pairOf T.unfed laid).guardData) (I := {}) (V := V) meets
    (fun i n => ⟨(unfed_base n).imp_right fun e _ => e _, (unfed_base n).imp_right (· _)⟩) fun m w r r' e => funext₂ fun texts slot => by
      obtain ⟨_, x, y⟩ := tells m (w, r) texts slot; obtain ⟨_, x', y'⟩ := tells m (w, r') texts slot
      cases Option.mem_unique x x'
      exact y.trans (.trans (congrArg (Spec.Branch.Honest.verdict _ _ · _) ((guard_clip (of_decide_eq_true few).2.2 _ _ r.2.1).symm.trans (congrArg _ e))) y'.symm))
  exact ⟨W, u, by rw [v]; exact takes, fun m x => by rw [w]; exact tells m (x.1, (S).pad x.2), z⟩
end
namespace Packed
local notation "S" => spunOf T laid
theorem signs {most} (yes : taken T proofs laid once batch) (ok : planned T proofs laid once batch X most) :
    (∃ W, (S).Meets H W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ roomy T mode (System.texts requests)) ∧
      (∀ mode x, ∃ said ∈ (verdicts T laid mode)[laid.branch x.1.1]?, W.verdict mode x = said (laid.at .weight x.1.1 x.1.1) (laid.at .guard x.1.1 x.2.1)) ∧ (S).AnyIndex H X.fills W) ∧
    ∀ n (W : Fin (n + 1) → (S).Witnesses), (∀ i, (S).Meets H (W i)) → (∀ i, (W i).admits = (W 0).admits ∧ (W i).verdict = (W 0).verdict) → ∀ first,
      (∀ batches queries bitChecks, (S).OffersSigned H W first (up X.tails.count) batches queries bitChecks) ∧ (honestLinks T X → ∀ budget : LinkBudget, budget.links * Scrolls.reads T.pair ≤ X.spare T.pair →
        budget.batches ≤ X.serves T.pair → ∀ turns queries bitChecks, (S).SignedLinks H W first (1 / 2 ^ 180) turns queries bitChecks (X.links T.pair) budget) := by
  simp only [planned, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok
  obtain ⟨a, ⟨fills, -⟩, b, blank⟩ := ok
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨few, r⟩ := Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2
  replace few := (of_decide_eq_true few).2.2
  have c := (checked yes).1
  refine ⟨?_, fun n W meets alike => Spun.drawn c a rfl rfl rfl meets alike⟩
  obtain ⟨some, -⟩ := pair_blank T _ blank 0 Lineup.length_members.1
  obtain ⟨⟨first, -⟩, -, back⟩ := shared_total T.unfed laid (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 r).1) b
  obtain ⟨V, meets, takes, tells⟩ := back some
  obtain ⟨W, u, v, w, z⟩ := Spun.anyIndex (Spun.meets_of_index («S» := S) c.passes (Spun.settled c) c.granted c.blind first fills (of_decide_eq_true (honest_plain («S» := S) a rfl rfl rfl).1.1).2.1
    (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch) (D := (spunOf T.unfed laid).batchData) (D' := (pairOf T.unfed laid).guardData) (I := {}) (V := V) meets
    (fun i n => ⟨(unfed_base n).imp_right fun k _ => (k _).trans rfl, (unfed_base n).imp_right (· _)⟩) fun m w r r' e => by
      obtain ⟨_, x, y⟩ := tells m (w, r); obtain ⟨_, x', y'⟩ := tells m (w, r')
      cases Option.mem_unique x x'
      exact y.trans (.trans (congrArg _ ((guard_clip few _ _ r.2.1).symm.trans (congrArg _ e))) y'.symm))
  exact ⟨W, u, by rw [v]; exact takes, fun m x => by rw [w]; exact tells m (x.1, (S).pad x.2), z⟩
end Packed
end Cards.Thin
namespace Says.Further
open KL.Cards.Thin
variable {F : Says.Further} {T laid once batch whole proofs X most}
theorem anyIndex (yes : F.taken T laid once batch whole proofs false) (ok : F.planned T laid once batch proofs X false most) : let S := F.spunOf T laid; let H := Scrolls.plans X (Papers.pair T); ∀ _ : S.Secrets, ∃ W, S.Meets H W ∧
    (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ ∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) ∧
    (∀ mode x texts slot, ∃ h ∈ (honests T laid)[laid.branch x.1.1]?, W.verdict mode x texts slot = F.share F.place (h.verdict (laid.at .weight x.1.1 x.1.1) (laid.at .guard x.1.1 x.2.1) (texts.getD slot ([], [])))) ∧ S.AnyIndex H X.fills W := by
  intro S H y
  simp only [planned, back, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok
  obtain ⟨a, ⟨fills, -⟩, ⟨b, -⟩, -⟩ := ok
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
  have r := (before_ok h).2.2.2.2; simp only [rest, thin_faults, Bool.and_eq_true, List.isEmpty_iff] at r; obtain ⟨⟨few, -⟩, r, -⟩ := r
  have c : S.Vouched _ _ := (checked yes).1.1
  have way := total (T := T.unfed) r b; rw [unfed_meaning] at way
  obtain ⟨V, meets, takes, tells⟩ := way (y.1, S.pad y.2)
  obtain ⟨W, u, v, w, z⟩ := Spun.anyIndex (Spun.meets_of_index (S := S) c.passes (Spun.settled c) c.granted c.blind () fills (of_decide_eq_true (honest_plain (S := S) a rfl rfl rfl).1.1).2.1
    (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch) (D := (Klv.pairOf T.unfed laid).batchData) (D' := (Klv.pairOf T.unfed laid).guardData) (I := {}) (V := V) meets
    (fun i n => ⟨(unfed_base n).imp_right fun e _ => e _, (unfed_base n).imp_right (· _)⟩) fun m w r r' e => funext₂ fun texts slot => by
      obtain ⟨_, x, y⟩ := tells m (w, r) texts slot; obtain ⟨_, x', y'⟩ := tells m (w, r') texts slot
      cases Option.mem_unique x x'
      exact y.trans (.trans (congrArg (F.share F.place <| Spec.Branch.Honest.verdict _ _ · _) ((guard_clip (of_decide_eq_true few).2.2 _ _ r.2.1).symm.trans (congrArg _ e))) y'.symm))
  exact ⟨W, u, by rw [v]; exact takes, fun m x => by rw [w]; exact tells m (x.1, S.pad x.2), z⟩
theorem anyIndex_shared (yes : F.taken T laid once batch whole proofs true) (ok : F.planned T laid once batch proofs X true most) : let S : Spun p128 := F.sharedOf T laid; let H := Scrolls.plans X (Papers.pair T); ∀ (_ : S.Secrets) (_ : S.Mode), ∃ W, S.Meets H W ∧
    (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ placed T mode (System.texts requests)) ∧
    (∀ mode x, ∃ said ∈ (wholes T laid mode)[laid.branch x.1.1]?, W.verdict mode x = fun texts i => F.shownAt T i (said (laid.at .weight x.1.1 x.1.1) (laid.at .guard x.1.1 x.2.1) texts i)) ∧ S.AnyIndex H X.fills W := by
  intro S H y first
  simp only [planned, back, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok
  obtain ⟨a, ⟨fills, -⟩, ⟨b, -⟩, -⟩ := ok
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
  have r := (before_ok h).2.2.2.2; simp only [rest, thin_faults, Bool.and_eq_true, List.isEmpty_iff] at r; obtain ⟨⟨few, -⟩, r, -⟩ := r
  replace few := (of_decide_eq_true few).2.2
  have c : S.Vouched _ _ := (checked yes).1.1
  have way := shared_total (T := T.unfed) r b; rw [unfed_meaning] at way
  obtain ⟨V, meets, takes, tells⟩ := way (y.1, S.pad y.2)
  obtain ⟨W, u, v, w, z⟩ := Spun.anyIndex (Spun.meets_of_index (S := S) c.passes (Spun.settled c) c.granted c.blind first fills (of_decide_eq_true (honest_plain (S := S) a rfl rfl rfl).1.1).2.1
    (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch) (D := (Packed.spunOf T.unfed laid).batchData) (D' := (Klv.pairOf T.unfed laid).guardData) (I := {}) (V := V) meets
    (fun i n => ⟨(unfed_base n).imp_right fun k _ => (k _).trans rfl, (unfed_base n).imp_right (· _)⟩) fun m w r r' e => by
      obtain ⟨s, x, y⟩ := tells m (w, r); obtain ⟨_, x', y'⟩ := tells m (w, r')
      cases Option.mem_unique x x'
      exact y.trans (.trans (congrArg (fun g texts i => F.shownAt T i (s _ g texts i)) ((guard_clip few _ _ r.2.1).symm.trans (congrArg _ e))) y'.symm))
  exact ⟨W, u, by rw [v]; exact takes, fun m x => by rw [w]; exact tells m (x.1, S.pad x.2), z⟩
end Says.Further
end KL
