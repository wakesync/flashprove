-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsThinHide.lean: cards 8, 9, 11 and 12 for texts with an index: plain, with links, and with shared slots. The texts, plans and fills are untrusted. -/
import KL.CardsThinPacked
import KL.CardsVeil
namespace KL
open KL.Klv KL.Bridge KL.Ends KL.File FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Quick.Run (L)
open scoped ENNReal NNRat
section
variable {T : Papers} {proofs : Run.Proofs} {laid : Bridge.Setup} {X : Scrolls} {S : Spun p128} {round all : ℚ≥0} {most : ℕ} (c : S.Vouched round all) (h : honest T X proofs most)
  (same : S.toPair = T.pair) (pt : S.pt = Word.point) (gen : S.gen = T.kinds.gen p128)
theorem Bridge.guard_clip (c : indexed T laid) (w rows : List ℕ → ZMod p128) (k : clip T.pair.guard.shape rows = rows) : laid.at .guard w (clip T.pair.bare rows) = laid.at .guard w rows := by
  rcases (of_decide_eq_true c).2.2 with z | z
  · rw [show T.pair.bare = T.pair.guard.shape from congrArg ([_, _ - · - 1]) z, k]
  exact tensors_clip (fun x m => by
    rw [List.getD_eq_getElem?_getD] at m; cases g : laid.laid[laid.branch w]? <;> rw [g] at m; exacts [absurd m List.not_mem_nil, z _ (List.mem_of_getElem? g) x m]) rows
theorem Bridge.unfed_base {I : Index} {part : Part} {i} (h : i ∉ I.made.map Prod.fst) : (i ∈ (unfed I part).data.map (·.1) ↔ i ∈ part.book.base) ∧ ∀ D : Klv.Data, D.leaves (unfed I part) i = D.leaves part i :=
  ⟨⟨fun m => List.map_subset _ (List.filter_subset_self _) m, fun m => let ⟨_, a, e⟩ := List.mem_map.1 m; e ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true (e ▸ h)⟩)⟩,
    fun D => by simp only [Data.leaves, Data.rep, unfed_shape h]⟩
include c
theorem Spun.settled : S.Settled := fun s => ⟨c.settled s, ⟨Guarded.fed c.passes c.granted s⟩⟩
def Spun.strip (x : Guarded.Secrets S) : S.Secrets := (x.1, ⟨_, clip_clip _ _, (c.blind _ x.2.2.1).1.2 x.2.2.2⟩)
include h same pt gen
theorem Spun.offered {W : S.Witnesses} (meets : S.Meets (X.plans T.pair) W) (first) {whole : S.Mode → Prop} (alone : ∀ mode, whole mode → ∀ w prompt output, S.relation w mode prompt output → W.admits mode [⟨0, prompt, output⟩]) :
    (∀ batches ≤ X.serves T.pair, ∀ queries bitChecks, S.Offers (X.plans T.pair) W first (up X.tails.count) batches queries bitChecks whole ∧
      ∀ q, S.leakError (X.plans T.pair) (up X.tails.count) batches q ≤ closedError (1 / 2 ^ 180) (2 ^ 24) most batches q) ∧
    (honestLinks T X → ∀ budget : LinkBudget, budget.links * Scrolls.reads T.pair ≤ X.spare T.pair → budget.batches ≤ X.serves T.pair → ∀ turns queries bitChecks,
      S.OffersLinks (X.plans T.pair) W first (1 / 2 ^ 180) turns queries bitChecks (X.links T.pair) budget ∧ S.linkError (X.plans T.pair) (1 / 2 ^ 180) budget turns queries ≤ linkBound budget.links turns queries most) := by
  obtain ⟨⟨a, b, d, e⟩, rare, guess, u, v, x, y⟩ := honest_plain h same pt gen
  have k := h; simp only [honest, KL.Klv.efforts, KL.Klv.measured, Bool.and_eq_true, decide_eq_true_eq, ← same] at k
  have plan : S.Planned (X.plans T.pair) W X.certs X.tails := ⟨a, b, ⟨k.2.1.1, d⟩, meets, e⟩
  have right : S.Rights := ⟨fun s => (c.forces s).2.2, c.blind⟩
  exact ⟨fun n few _ _ => ⟨Spun.offers first _ _ _ c.passes (Spun.settled c) right plan k.1.2.1 alone, fun q => leak_closed (System.overload_zero (H := (X.plans T.pair).toPlans) n few) v (x.trans k.1.2.2.2.2) q rare guess u y⟩,
    fun more _ room few turns queries bitChecks => (links_plain h more same pt gen few turns queries).imp_left fun ⟨a, b, d, e, f⟩ => Spun.offersLinks first turns queries bitChecks c.passes (Spun.settled c) right plan a b d e f room⟩
end

namespace Cards.Thin
variable (T : Papers) (proofs : Run.Proofs) (laid : Bridge.Setup) (once batch : List Named) (X : Scrolls)
local notation "H" => Scrolls.plans X (Papers.pair T)
section
noncomputable abbrev spunOf : Spun p128 := pairOf T laid
local notation "S" => spunOf T laid
/-- The plans pass, each branch has a fill, the pair's tables meet what the plans ask, and each branch has weights. -/
def planned (most : ℕ := 2 ^ 48) : Bool := honest T X proofs most && (((X.core T.pair).fills T.pair X.fills && 2 ^ 13 ≤ X.serves T.pair) && (pairBack T.unfed laid (X.core T.pair) once batch ++ pairBlank T laid).isEmpty)
variable {T laid once batch proofs X} in
theorem floor {most} (ok : planned T proofs laid once batch X most) : 2 ^ 13 ≤ X.serves T.pair := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).1).2
/-- The programs are the service's verifier and bit check, and those of the honest links. -/
def Answers (W : (S).Witnesses) : Prop := ∀ log c c' f all evidence x,
  (∀ batches queries bitChecks, let said := verifier T proofs laid once batch log c c' f all evidence; let service := ruledBitCheck ((S).bitCheckedService H W batches queries bitChecks); let A := service.bitCheck () false
    said.1 = all.map (fun x => (service.verify () c x.1 x.2.1 (f.files c' x.2.2)).evaluate blake2b) ∧
    (fun slot => said.2.bind (·.lookup slot)) = (A.read (c, c') (A.shared (f.files c' x)) (evidence.map L)).evaluate blake2b) ∧
  ∀ trees later, let said := Linked.verifier T proofs laid once batch log c c' f later all evidence; let links := (later.1.map L, later.2.map L); let hash := endRule.on blake2b
    let protocol : LinkedProtocol (S).model.Weights (S).Bare ℕ := ⟨(S).firstAt H (), ((S).later H W (X.links T.pair) () trees).links ()⟩
    said.1 = all.map (fun x => ((protocol.check false c x.1 x.2.1 (f.files c' x.2.2, links)).run.evaluate hash).isSome) ∧
    (fun slot => said.2.bind (·.lookup slot)) = fun slot => (Check.at hash (protocol.bitCheckLinked protocol.links (c, c') { f.files c' x with client := [] } links (evidence.map L))).bind (·.lookup slot)
theorem runs (yes : Taken T proofs laid once batch) (W) : Answers T proofs laid once batch X W := fun log c c' f all evidence x => by
  refine ⟨fun batches queries bitChecks => ?_, fun trees later => ?_⟩
  · have := answers T proofs laid once batch ((S).bitCheckKinds H) id ((S).staff H W) ((S).lots H) (fun _ _ _ => none) ((S).terms H W batches queries bitChecks) ((S).papers H W) W.blank ((S).bitChecking H W) log c c' f all evidence x
    unfold spunSystem spunBitCheck at this; rw [show Option.isSome _ = true from yes] at this
    exact ⟨this.1, this.2.2⟩
  · have := Linked.answers T proofs laid once batch ((S).bitCheckKinds H) id ((S).staff H W) ((S).lots H) (fun _ _ _ => none) ((S).terms H W 0 0 0) ((S).papers H W) W.blank log c c' f later all evidence x
    unfold relinkedSystem relinkedBitCheck at this; rw [show Option.isSome _ = true from yes] at this
    exact ⟨this.1.trans (List.map_congr_left fun x _ => (evaluate_underRule ..).trans (some_eq ..)), this.2.2.trans ((evaluate_underRule ..).trans (read_linked ..))⟩
/-- **8.** Whatever tables and index meet the rules at every string, the honest side that they make has the program as its verifier and serves clients and answers bit checks in every run; each shows only its leak (to colluding clients their scores, at a bit check a verdict for every slot), and what tells the same looks alike; also with links, if their plans pass.
Each branch has weights that the one-time proof takes, and for all of these there are such tables and such an index for all batches of valid requests, with the safeguard's verdicts. -/
theorem serves {most} (yes : Taken T proofs laid once batch) (ok : planned T proofs laid once batch X most) :
    (∀ W, (S).Meets H W → Answers T proofs laid once batch X W ∧
      (∀ batches ≤ X.serves T.pair, ∀ queries bitChecks, (S).Offers H W () (up X.tails.count) batches queries bitChecks (fun _ => ∀ r : ClientRequest, (request r.prompt r.output).Valid T.terms → W.admits () [r]) ∧
        ∀ q, (S).leakError H (up X.tails.count) batches q ≤ closedError (1 / 2 ^ 180) (2 ^ 24) most batches q) ∧
      (honestLinks T X → ∀ budget : LinkBudget, budget.links * Scrolls.reads T.pair ≤ X.spare T.pair → budget.batches ≤ X.serves T.pair → ∀ turns queries bitChecks,
        (S).OffersLinks H W () (1 / 2 ^ 180) turns queries bitChecks (X.links T.pair) budget ∧ (S).linkError H (1 / 2 ^ 180) budget turns queries ≤ linkBound budget.links turns queries most)) ∧
    0 < X.serves T.pair ∧ (∀ d < (pair T laid).length, ∃ x : (S).Secrets, laid.branch x.1.1 = d) ∧ ∃ W, (S).Meets H W ∧
      (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ ∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) ∧
      ∀ mode x texts slot, ∃ h ∈ (honests T laid)[laid.branch x.1.1]?, W.verdict mode x texts slot = h.verdict (laid.at .weight x.1.1 x.1.1) (laid.at .guard x.1.1 x.2.1) (texts.getD slot ([], [])) := by
  simp only [planned, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok
  obtain ⟨a, ⟨fills, -⟩, b, blank⟩ := ok
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨few, r⟩ := Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2
  have c := yes.checked.1
  replace blank := pair_blank T _ blank
  obtain ⟨some, -⟩ := blank 0 Lineup.length_members.1
  obtain ⟨V, meets, takes, tells⟩ := (pair_total T.unfed laid (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 r).1) b).2 some
  obtain ⟨W, u, v, w⟩ := Spun.meets_of_plain («S» := S) c.passes (Spun.settled c) c.granted c.blind () fills (of_decide_eq_true (honest_plain («S» := S) a rfl rfl rfl).1.1).2.1
    (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch) (D := (pairOf T.unfed laid).batchData) (D' := (pairOf T.unfed laid).guardData) (I := {}) (V := V) meets
    (fun i n => ⟨(unfed_base n).imp_right fun e _ => e _, (unfed_base n).imp_right (· _)⟩) fun m w r r' e => funext₂ fun texts slot => by
      obtain ⟨_, x, y⟩ := tells m (w, r) texts slot; obtain ⟨_, x', y'⟩ := tells m (w, r') texts slot
      cases Option.mem_unique x x'
      exact y.trans (.trans (congrArg (Spec.Branch.Honest.verdict _ _ · _) ((guard_clip (of_decide_eq_true few).2.2 _ _ r.2.1).symm.trans (congrArg _ e))) y'.symm)
  have sizes := Bool.and_eq_true_iff.1 a
  refine ⟨fun W meets => ⟨runs T proofs laid once batch X yes W, Spun.offered c a rfl rfl rfl meets () fun _ all w p o rel => all _ (by_contra fun n => ?_)⟩, (of_decide_eq_true (Bool.and_eq_true_iff.1 sizes.1).2).2.1,
    fun d lt => let ⟨x, e⟩ := blank d lt; ⟨Spun.strip c x, e⟩, W, u, by rw [v]; exact takes, fun m x => by rw [w]; exact tells m (x.1, (S).pad x.2)⟩
  have : ((T.terms.inputs T.own p o : Option (ℕ → Leaves (ZMod p128))).map (· 0)).isSome := rel.2.2 0 (of_decide_eq_true sizes.2).1.1
  simp [Terms.inputs, n] at this
/-- **10 for key schedules**: their price at 2^64 queries and 2^51 hashes a batch, for 2^15 batches and, with links, for 2^24 turns. -/
theorem keys {queries start effort turns : ℕ} (asked : queries ≤ 2 ^ 64) (first : start ≤ 2 ^ 48) (each : effort ≤ 4 * 2 ^ 51 + 2 ^ 48) : let price := KeyPlan.price (queries + start + turns * effort) turns
    (turns ≤ 2 ^ 15 → price ≤ 1 / 2 ^ 165) ∧ (turns ≤ 2 ^ 24 → price ≤ 1 / 2 ^ 147) :=
  ⟨fun few => have := Nat.mul_le_mul few each; KeyPlan.price_le 69 21 (by omega) (by omega) _ rfl, fun few => have := Nat.mul_le_mul few each; KeyPlan.price_le 78 30 (by omega) (by omega) _ rfl⟩
end

/-! ## Shared slots. The layout is told. -/
namespace Packed
noncomputable abbrev spunOf : Spun p128 := Cards.Packed.sharedOf T laid
local notation "S" => spunOf T laid
def planned (most : ℕ := 2 ^ 48) : Bool := honest T X proofs most && (((X.core T.pair).fills T.pair X.fills && 2 ^ 13 ≤ X.serves T.pair) && (sharedBack T.unfed laid (X.core T.pair) once batch ++ pairBlank T laid).isEmpty)
variable {T laid once batch proofs X} in
theorem floor {most} (ok : planned T proofs laid once batch X most) : 2 ^ 13 ≤ X.serves T.pair := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).2).1).2
/-- At each layout the program is the service's verifier and bit check; with links, those of the honest links. -/
def Answers (W : (S).Witnesses) : Prop := ∀ (mode : (S).Mode) log c c' f all evidence x, let said later := verifier T proofs laid once batch log c c' mode.1 f later all evidence
  (∀ batches queries bitChecks, let service := ruledBitCheck ((S).bitCheckedService H W batches queries bitChecks); let A := service.bitCheck mode false
    (said (none, none)).1 = all.map (fun x => (service.verify mode c x.1 x.2.1 (f.files c' x.2.2)).evaluate blake2b) ∧
    (fun slot => (said (none, none)).2.bind (·.lookup slot)) = (A.read (c, c') (A.shared (f.files c' x)) (evidence.map L)).evaluate blake2b) ∧
  ∀ first trees later, let links := (later.1.map L, later.2.map L); let hash := endRule.on blake2b
    let protocol : LinkedProtocol (S).model.Weights (S).Bare ℕ := ⟨(S).firstAt H mode, ((S).later H W (X.links T.pair) first trees).links mode⟩
    (said later).1 = all.map (fun x => (Check.at hash (protocol.check false c x.1 x.2.1 (f.files c' x.2.2, links))).isSome) ∧
    (said later).2 = Check.at hash (protocol.bitCheckLinked protocol.links (c, c') { f.files c' x with client := [] } links (evidence.map L))
theorem runs (yes : taken T proofs laid once batch) (W) : Answers T proofs laid once batch X W := fun m log c c' f all evidence x => by
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
  simp only [verifier, packedOn, linked_light, if_pos m.2, show ahead T proofs laid once batch () = _ from h, Option.bind_some]
  refine ⟨fun _ _ _ => ?_, fun _ _ later => ?_⟩
  · rw [show checkedLinked (T.under m.1) log true R c c' f (none, none) = Klv.checked (T.under m.1) true log true R c c' f by
      simp only [checkedLinked, Klv.checked, Cards.Packed.unlinked (q := Klv.once _ log _ _ _) fun _ k => if_neg k]; rfl]
    have := spun_eq ((S).bitCheckKinds H) id (T := T.under m.1) (M := pairMeaning T laid) rfl log true c c' f (before_ok h).1 all evidence .empty
    exact ⟨this.1.trans (List.map_congr_left fun _ _ => (evaluate_underRule ..).symm), (congrArg (fun v slot => Option.bind v (·.lookup slot)) this.2).trans
      ((evaluate_underRule ..).trans (read_eq (spun ((S).bitCheckKinds H) id (S) m) ..)).symm⟩
  · obtain ⟨a, b⟩ := relinked_eq ((S).bitCheckKinds H) id (T := T.under m.1) (M := pairMeaning T laid) rfl log true c c' f (before_ok h).1 later
    exact ⟨List.map_map.trans (List.map_congr_left fun x _ => (congrArg Option.isSome (a x)).symm), (b evidence .empty).symm⟩
/-- **5.** Each branch has weights that the one-time proof takes. For all of these, some tables and index meet the plans for all batches whose requests have room at their numbers, with the verdicts of their runs; some layout takes any one request.
Any tables and index that meet the plans make an honest side whose verifier is the program, which serves clients, answers bit checks and shows only their leaks and the layouts; also with links, if their plans pass. -/
theorem serves {most} (yes : taken T proofs laid once batch) (ok : planned T proofs laid once batch X most) : (0 < X.serves T.pair ∧ ∀ d < (pair T laid).length, ∃ x : (S).Secrets, laid.branch x.1.1 = d) ∧
    (∃ W, (∃ mode, ∀ w prompt output, (S).relation w mode prompt output → W.admits mode [⟨0, prompt, output⟩]) ∧ (S).Meets H W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ roomy T mode (System.texts requests)) ∧
      ∀ mode x, ∃ said ∈ (verdicts T laid mode)[laid.branch x.1.1]?, W.verdict mode x = said (laid.at .weight x.1.1 x.1.1) (laid.at .guard x.1.1 x.2.1)) ∧
    ∀ W, (S).Meets H W → Answers T proofs laid once batch X W ∧ ∀ first,
      (∀ batches ≤ X.serves T.pair, ∀ queries bitChecks, (S).Offers H W first (up X.tails.count) batches queries bitChecks (fun mode => ∀ w prompt output, (S).relation w mode prompt output → W.admits mode [⟨0, prompt, output⟩]) ∧
        ∀ q, (S).leakError H (up X.tails.count) batches q ≤ closedError (1 / 2 ^ 180) (2 ^ 24) most batches q) ∧
      (honestLinks T X → ∀ budget : LinkBudget, budget.links * Scrolls.reads T.pair ≤ X.spare T.pair → budget.batches ≤ X.serves T.pair → ∀ turns queries bitChecks,
        (S).OffersLinks H W first (1 / 2 ^ 180) turns queries bitChecks (X.links T.pair) budget ∧ (S).linkError H (1 / 2 ^ 180) budget turns queries ≤ linkBound budget.links turns queries most) := by
  simp only [planned, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok
  obtain ⟨a, ⟨fills, -⟩, b, blank⟩ := ok
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨few, r⟩ := Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2
  replace few := (of_decide_eq_true few).2.2
  have c := (checked yes).1
  replace blank := pair_blank T _ blank
  obtain ⟨some, -⟩ := blank 0 Lineup.length_members.1
  obtain ⟨⟨first, room⟩, -, back⟩ := shared_total T.unfed laid (List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 r).1) b
  obtain ⟨V, meets, takes, tells⟩ := back some
  obtain ⟨W, u, v, w⟩ := Spun.meets_of_plain («S» := S) c.passes (Spun.settled c) c.granted c.blind first fills (of_decide_eq_true (honest_plain («S» := S) a rfl rfl rfl).1.1).2.1
    (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch) (D := (spunOf T.unfed laid).batchData) (D' := (pairOf T.unfed laid).guardData) (I := {}) (V := V) meets
    (fun i n => ⟨(unfed_base n).imp_right fun k _ => (k _).trans rfl, (unfed_base n).imp_right (· _)⟩) fun m w r r' e => by
      obtain ⟨_, x, y⟩ := tells m (w, r); obtain ⟨_, x', y'⟩ := tells m (w, r')
      cases Option.mem_unique x x'
      exact y.trans (.trans (congrArg _ ((guard_clip few _ _ r.2.1).symm.trans (congrArg _ e))) y'.symm)
  have sizes := Bool.and_eq_true_iff.1 a
  exact ⟨⟨(of_decide_eq_true (Bool.and_eq_true_iff.1 sizes.1).2).2.1, fun d lt => let ⟨x, e⟩ := blank d lt; ⟨Spun.strip c x, e⟩⟩,
    ⟨W, ⟨first, fun _ p o rel => by rw [v]; exact (takes ..).2 ⟨(of_decide_eq_true sizes.2).1.1, room _ p o rel.1⟩⟩, u, by rw [v]; exact takes, fun m x => by rw [w]; exact tells m (x.1, (S).pad x.2)⟩,
    fun W meets => ⟨runs T proofs laid once batch X yes W, fun first => Spun.offered c a rfl rfl rfl meets first fun _ => id⟩⟩
end Packed
end Cards.Thin
end KL
