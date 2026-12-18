-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsToldHide.lean: cards 8, 9 and 12 for the programs of card 14. The texts, plans and fills are untrusted. -/
import KL.CardsThinHide
import KL.SaysToldBlank
namespace KL.Says.Further
open KL.Klv KL.Bridge KL.Ends KL.File KL.Cards KL.Cards.Thin FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Quick.Run (L)
variable (F : Further) (T : Papers) (laid : Bridge.Setup) (once batch : List Bridge.Named) (whole : String) (proofs : Run.Proofs) (X : Scrolls)
local notation "H" => Scrolls.plans X (Papers.pair T)
def back (shared : Bool) (T laid P once batch) := F.backBy T laid P once batch shared ++ F.blankFaults T laid P once
/-- The plans pass, each branch has a fill, the tables meet what the plans ask, and there is a safeguard. -/
def planned (shared : Bool) (most : ℕ := 2 ^ 48) : Bool := honest T X proofs most && (((X.core T.pair).fills T.pair X.fills && 2 ^ 13 ≤ X.serves T.pair) && (F.back shared T.unfed laid (X.core T.pair) once batch ++ pairBlank T laid).isEmpty)
variable {F T laid} in
theorem loose {w} (b : (pairMeaning T laid).Format w) (_ : (F.fixesAt (laid.branch w)).idle) : (F.meaning T laid).Format w := by
  refine ⟨b, ?_⟩
  unfold Fixed; rcases k : laid.lineup.whole oneSlot 0 with _ | W; · trivial
  obtain ⟨_, m, f⟩ := b.1.1; refine ⟨trivial, ?_⟩
  replace m := List.mem_of_getElem? m; revert k m; unfold pair pairAt Setup.members unshared; cases laid.lineup <;> rintro ⟨⟩ (_ | ⟨_, ⟨⟩⟩) <;> exact f.2
theorem blank (c : pairBlank T laid = []) : ∀ d < (pair T laid).length, (F.fixesAt d).idle → ∃ w : (T.guarded (F.meaning T laid)).model.Weights, laid.branch w.1 = d := fun d lt free =>
  let ⟨x, e⟩ := pair_blank T laid c d lt; ⟨⟨_, x.1.2.1, loose x.1.2.2 (e ▸ free)⟩, e⟩
variable {F T laid once batch} in
theorem formed {P} (c : F.allFaults T laid once batch = []) (c' : F.backBy T laid P once batch false = []) : Formed T laid :=
  flat_format (full T) laid (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).1 (back_sizes (T := T) c')
section
noncomputable abbrev spunOf : Spun p128 := T.guarded (F.meaning T laid)
local notation "S" => spunOf F T laid
/-- The programs are the service's verifier and bit check, and those of the honest links. -/
def Answers (W : (S).Witnesses) : Prop := ∀ log c c' f all evidence x,
  (∀ batches queries bitChecks, let said := F.verifier T laid once batch whole proofs log c c' f all evidence; let service := ruledBitCheck ((S).bitCheckedService H W batches queries bitChecks); let A := service.bitCheck () false
    said.1 = all.map (fun x => (service.verify () c x.1 x.2.1 (f.files c' x.2.2)).evaluate blake2b) ∧
    (fun slot => said.2.bind (·.lookup slot)) = (A.read (c, c') (A.shared (f.files c' x)) (evidence.map L)).evaluate blake2b) ∧
  ∀ trees later, let said := F.linked T laid once batch whole proofs log c c' f later all evidence; let links := (later.1.map L, later.2.map L); let hash := endRule.on blake2b
    let protocol : LinkedProtocol (S).model.Weights (S).Bare ℕ := ⟨(S).firstAt H (), ((S).later H W (X.links T.pair) () trees).links ()⟩
    said.1 = all.map (fun x => ((protocol.check false c x.1 x.2.1 (f.files c' x.2.2, links)).run.evaluate hash).isSome) ∧
    (fun slot => said.2.bind (·.lookup slot)) = fun slot => (Check.at hash (protocol.bitCheckLinked protocol.links (c, c') { f.files c' x with client := [] } links (evidence.map L))).bind (·.lookup slot)
theorem runs (yes : F.taken T laid once batch whole proofs false) (W) : F.Answers T laid once batch whole proofs X W := fun log c c' f all evidence x => by
  have k a b d later := F.answers T laid once batch whole proofs ((S).bitCheckKinds H) id ((S).staff H W) ((S).lots H) (fun _ _ _ => none) ((S).terms H W a b d) ((S).papers H W) W.blank ((S).bitChecking H W) log c c' f later all evidence x
  unfold spunSystem spunBitCheck relinkedSystem relinkedBitCheck at k; rw [show Option.isSome _ = true from yes] at k
  exact ⟨fun a b d => (k a b d (none, none)).1.imp_right (·.2), fun _ later => have := (k 0 0 0 later).2.1
    ⟨this.1.trans (List.map_congr_left fun x _ => (evaluate_underRule ..).trans (some_eq ..)), this.2.2.trans ((evaluate_underRule ..).trans (read_linked ..))⟩⟩
/-- **8 and 9.** As in KL/CardsThinHide, for all weights and safeguards whose one-time rules have advice: the bit check's leak is the told part of each verdict. There is such a safeguard, and each branch has weights. -/
theorem serves {most} (yes : F.taken T laid once batch whole proofs false) (ok : F.planned T laid once batch proofs X false most) :
    (∀ W, (S).Meets H W → F.Answers T laid once batch whole proofs X W ∧
      (∀ batches ≤ X.serves T.pair, ∀ queries bitChecks, let all _ := ∀ r : ClientRequest, (request r.prompt r.output).Valid T.terms → W.admits () [r]
        ((S).Offers H W () (up X.tails.count) batches queries bitChecks all ∧ ∀ q, (S).leakError H (up X.tails.count) batches q ≤ closedError (1 / 2 ^ 180) (2 ^ 24) most batches q) ∧
        (S).Secure H W () (up X.tails.count) batches queries bitChecks (1 / 2 ^ 128) perCheck all) ∧
      (honestLinks T X → ∀ budget : LinkBudget, budget.links * Scrolls.reads T.pair ≤ X.spare T.pair → budget.batches ≤ X.serves T.pair → ∀ turns queries bitChecks,
        (S).OffersLinks H W () (1 / 2 ^ 180) turns queries bitChecks (X.links T.pair) budget ∧ (S).linkError H (1 / 2 ^ 180) budget turns queries ≤ linkBound budget.links turns queries most)) ∧
    0 < X.serves T.pair ∧ Nonempty (S).Bare ∧ (∀ d < (pair T laid).length, (F.fixesAt d).idle → ∃ w : (S).model.Weights, laid.branch w.1 = d) ∧ ∀ _ : (S).Secrets, ∃ W, (S).Meets H W ∧
      (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ ∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) ∧
      ∀ mode x texts slot, ∃ h ∈ (honests T laid)[laid.branch x.1.1]?, W.verdict mode x texts slot = F.share F.place (h.verdict (laid.at .weight x.1.1 x.1.1) (laid.at .guard x.1.1 x.2.1) (texts.getD slot ([], []))) := by
  simp only [planned, back, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok
  obtain ⟨a, ⟨fills, -⟩, ⟨b, some⟩, blank⟩ := ok
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
  have r := (before_ok h).2.2.2.2; simp only [rest, thin_faults, Bool.and_eq_true, List.isEmpty_iff] at r; obtain ⟨⟨few, -⟩, r, -⟩ := r
  have c : (S).Vouched _ _ := (checked yes).1.1
  have sizes := Bool.and_eq_true_iff.1 a; have more := of_decide_eq_true (Bool.and_eq_true_iff.1 sizes.1).2
  refine ⟨fun W meets => ⟨F.runs T laid once batch whole proofs X yes W, And.imp_left (fun k n le q u => ⟨k n le q u, (k n le q u).1.closed () _ _ _ c more.1 fun _ => id⟩)
    (Spun.offered c a rfl rfl rfl meets () (whole := fun _ => ∀ r : ClientRequest, (request r.prompt r.output).Valid T.terms → W.admits () [r]) fun _ all w p o rel => all _ (by_contra fun n => ?_))⟩, more.2.1, (unfed_meaning ▸ exists_guard (T := T.unfed) (batch := batch) (shared := false) r some :).map fun s => ⟨_, clip_clip _ _, (c.blind _ s.2.1).1.2 s.2.2⟩, F.blank T laid blank, fun y => ?_⟩
  · have : ((T.terms.inputs T.own p o : Option (ℕ → Leaves (ZMod p128))).map (· 0)).isSome := rel.2.2 0 (of_decide_eq_true sizes.2).1.1
    simp [Terms.inputs, n] at this
  have way := total (T := T.unfed) r b; rw [unfed_meaning] at way
  obtain ⟨V, meets, takes, tells⟩ := way (y.1, (S).pad y.2)
  obtain ⟨W, u, v, w⟩ := Spun.meets_of_plain («S» := S) c.passes (Spun.settled c) c.granted c.blind () fills (of_decide_eq_true (honest_plain («S» := S) a rfl rfl rfl).1.1).2.1
    (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch) (D := (Klv.pairOf T.unfed laid).batchData) (D' := (Klv.pairOf T.unfed laid).guardData) (I := {}) (V := V) meets
    (fun i n => ⟨(unfed_base n).imp_right fun e _ => e _, (unfed_base n).imp_right (· _)⟩) fun m w r r' e => funext₂ fun texts slot => by
      obtain ⟨_, x, y⟩ := tells m (w, r) texts slot; obtain ⟨_, x', y'⟩ := tells m (w, r') texts slot
      cases Option.mem_unique x x'
      exact y.trans (.trans (congrArg (F.share F.place <| Spec.Branch.Honest.verdict _ _ · _) ((guard_clip (of_decide_eq_true few).2.2 _ _ r.2.1).symm.trans (congrArg _ e))) y'.symm)
  exact ⟨W, u, by rw [v]; exact takes, fun m x => by rw [w]; exact tells m (x.1, (S).pad x.2)⟩
end

/-! ## Shared slots. The layout is told. -/
noncomputable abbrev sharedOf : Spun p128 := T.packed (F.meaning T laid)
local notation "S" => sharedOf F T laid
def AnswersShared (W : (S).Witnesses) : Prop := ∀ (mode : (S).Mode) log c c' f all evidence x, let said later := F.packed T laid once batch whole proofs log c c' mode.1 f later all evidence
  (∀ batches queries bitChecks, let service := ruledBitCheck ((S).bitCheckedService H W batches queries bitChecks); let A := service.bitCheck mode false
    (said (none, none)).1 = all.map (fun x => (service.verify mode c x.1 x.2.1 (f.files c' x.2.2)).evaluate blake2b) ∧
    (fun slot => (said (none, none)).2.bind (·.lookup slot)) = (A.read (c, c') (A.shared (f.files c' x)) (evidence.map L)).evaluate blake2b) ∧
  ∀ first trees later, let links := (later.1.map L, later.2.map L); let hash := endRule.on blake2b
    let protocol : LinkedProtocol (S).model.Weights (S).Bare ℕ := ⟨(S).firstAt H mode, ((S).later H W (X.links T.pair) first trees).links mode⟩
    (said later).1 = all.map (fun x => (Check.at hash (protocol.check false c x.1 x.2.1 (f.files c' x.2.2, links))).isSome) ∧
    (said later).2 = Check.at hash (protocol.bitCheckLinked protocol.links (c, c') { f.files c' x with client := [] } links (evidence.map L))
theorem runs_shared (yes : F.taken T laid once batch whole proofs true) (W) : F.AnswersShared T laid once batch whole proofs X W := fun m log c c' f all evidence x => by
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
  simp only [packed, packedOn, linked_light, if_pos m.2, show F.ahead T laid once batch whole proofs true () = _ from h, Option.bind_some]
  refine ⟨fun _ _ _ => ?_, fun _ _ later => ?_⟩
  · rw [show checkedLinked (T.under m.1) log true R c c' f (none, none) = Klv.checked (T.under m.1) true log true R c c' f by
      simp only [checkedLinked, Klv.checked, Cards.Packed.unlinked (q := Klv.once _ log _ _ _) fun _ k => if_neg k]; rfl]
    have := spun_eq ((S).bitCheckKinds H) id (T := T.under m.1) (M := F.meaning T laid) rfl log true c c' f (before_ok h).1 all evidence .empty
    exact ⟨this.1.trans (List.map_congr_left fun _ _ => (evaluate_underRule ..).symm), (congrArg (fun v slot => Option.bind v (·.lookup slot)) this.2).trans
      ((evaluate_underRule ..).trans (read_eq (spun ((S).bitCheckKinds H) id (S) m) ..)).symm⟩
  · obtain ⟨a, b⟩ := relinked_eq ((S).bitCheckKinds H) id (T := T.under m.1) (M := F.meaning T laid) rfl log true c c' f (before_ok h).1 later
    exact ⟨List.map_map.trans (List.map_congr_left fun x _ => (congrArg Option.isSome (a x)).symm), (b evidence .empty).symm⟩
/-- **The same at every layout**; some layout takes any one request. -/
theorem serves_shared {most} (yes : F.taken T laid once batch whole proofs true) (ok : F.planned T laid once batch proofs X true most) :
    (0 < X.serves T.pair ∧ Nonempty (S).Bare ∧ (∀ d < (pair T laid).length, (F.fixesAt d).idle → ∃ w : (S).model.Weights, laid.branch w.1 = d)) ∧
    (∀ _ : (S).Secrets, ∃ W, (∃ mode, ∀ w prompt output, (S).relation w mode prompt output → W.admits mode [⟨0, prompt, output⟩]) ∧ (S).Meets H W ∧
      (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ placed T mode (System.texts requests)) ∧
      ∀ mode x, ∃ said ∈ (wholes T laid mode)[laid.branch x.1.1]?, W.verdict mode x = fun texts i => F.shownAt T i (said (laid.at .weight x.1.1 x.1.1) (laid.at .guard x.1.1 x.2.1) texts i)) ∧
    ∀ W, (S).Meets H W → F.AnswersShared T laid once batch whole proofs X W ∧ ∀ first,
      (∀ batches ≤ X.serves T.pair, ∀ queries bitChecks, let all mode := ∀ w prompt output, (S).relation w mode prompt output → W.admits mode [⟨0, prompt, output⟩]
        ((S).Offers H W first (up X.tails.count) batches queries bitChecks all ∧ ∀ q, (S).leakError H (up X.tails.count) batches q ≤ closedError (1 / 2 ^ 180) (2 ^ 24) most batches q) ∧
        (S).Secure H W first (up X.tails.count) batches queries bitChecks (1 / 2 ^ 128) perCheck all) ∧
      (honestLinks T X → ∀ budget : LinkBudget, budget.links * Scrolls.reads T.pair ≤ X.spare T.pair → budget.batches ≤ X.serves T.pair → ∀ turns queries bitChecks,
        (S).OffersLinks H W first (1 / 2 ^ 180) turns queries bitChecks (X.links T.pair) budget ∧ (S).linkError H (1 / 2 ^ 180) budget turns queries ≤ linkBound budget.links turns queries most) := by
  simp only [planned, back, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok
  obtain ⟨a, ⟨fills, -⟩, ⟨b, some⟩, blank⟩ := ok
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes
  have r := (before_ok h).2.2.2.2; simp only [rest, thin_faults, Bool.and_eq_true, List.isEmpty_iff] at r; obtain ⟨⟨few, -⟩, r, -⟩ := r
  replace r : F.sharedFaults T.unfed laid once batch = [] := r
  replace few := (of_decide_eq_true few).2.2
  have c : (S).Vouched _ _ := (checked yes).1.1
  have sizes := Bool.and_eq_true_iff.1 a; have more := of_decide_eq_true (Bool.and_eq_true_iff.1 sizes.1).2
  refine ⟨⟨more.2.1, (unfed_meaning ▸ exists_guard (T := T.unfed) (batch := batch) (shared := true) r some :).map fun s => ⟨_, clip_clip _ _, (c.blind _ s.2.1).1.2 s.2.2⟩, F.blank T laid blank⟩, fun y => ?_, fun W meets => ⟨F.runs_shared T laid once batch whole proofs X yes W, fun first => (Spun.offered c a rfl rfl rfl meets first fun _ => id).imp_left
    fun k n le q u => ⟨k n le q u, (k n le q u).1.closed first _ _ _ c more.1 fun _ => id⟩⟩⟩
  obtain ⟨first, room⟩ := shared_room (T := T.unfed) r
  have way := shared_total (T := T.unfed) r b; rw [unfed_meaning] at way
  obtain ⟨V, meets, takes, tells⟩ := way (y.1, (S).pad y.2)
  obtain ⟨W, u, v, w⟩ := Spun.meets_of_plain («S» := S) c.passes (Spun.settled c) c.granted c.blind first fills (of_decide_eq_true (honest_plain («S» := S) a rfl rfl rfl).1.1).2.1
    (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch) (D := (Packed.spunOf T.unfed laid).batchData) (D' := (Klv.pairOf T.unfed laid).guardData) (I := {}) (V := V) meets
    (fun i n => ⟨(unfed_base n).imp_right fun k _ => (k _).trans rfl, (unfed_base n).imp_right (· _)⟩) fun m w r r' e => by
      obtain ⟨s, x, y⟩ := tells m (w, r); obtain ⟨_, x', y'⟩ := tells m (w, r')
      cases Option.mem_unique x x'
      exact y.trans (.trans (congrArg (fun g texts i => F.shownAt T i (s _ g texts i)) ((guard_clip few _ _ r.2.1).symm.trans (congrArg _ e))) y'.symm)
  exact ⟨W, ⟨first, fun _ p o rel => by rw [v]; exact (takes ..).2 ⟨(of_decide_eq_true sizes.2).1.1, room _ p o rel.1⟩⟩, u, by rw [v]; exact takes, fun m x => by rw [w]; exact tells m (x.1, (S).pad x.2)⟩
end KL.Says.Further
