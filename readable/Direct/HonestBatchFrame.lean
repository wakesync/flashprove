-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Start and end of a batch, for the honest prover. -/
import Direct.HonestStages
import Direct.HonestFloor
import Direct.HonestLast
import Direct.HonestCircuit
import Direct.IndexStartHonest
import Direct.Readers
import Direct.BatchDraw
import Direct.Take
import Direct.Rerun
import Direct.Played
import Direct.Twins.Batch
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL hiding State
variable [Setting] {A : Aim} {L : Ledger} {s : State}
/-- All layers at their start, with a true claim. -/
structure Opens (i : IndexState.V) (o : Oracles.V) (s : State) (L : Ledger) : Prop where
  (sure : o.Sure s L) (holds : ∀ h (D : Decoding) μ, L.Allows h D μ → o.Holds μ s 0 ∧ i.Laid o)
  (fine : i.Fine s) (signs : i.signs = none) (blank : L.mind.get "table" = 0 ∧ L.mind.get "stage" = 0)
variable (A) in
/-- A true claim, and checks that please all whom the prover serves. -/
def Completed (bits : Own) (o : Oracles.V) (L : Ledger) (cs : List OwnCheck.V) (d : Descent.V) (w : All × Ledger) : Prop :=
  (∀ h, w.2.good h → ∀ mine, A.serves h mine → Pleased bits cs mine) ∧ (∀ h (D : Decoding) μ, w.2.Allows h D μ → L.Allows h D μ ∧
    w.1.2.o.stack.map (fun z => (z.oracle, z.width, z.limbs)) = o.stack.map fun z => (z.oracle, z.width, z.limbs)) ∧
    ∃ ν g, let a : Spot' := ⟨w.1, w.2, ν⟩; Descent.empty.V d → Stages.empty.V w.1.1 → a.Steady g ∧ a.Claim 0
variable (A) in
def Completes (m : FV (List OwnCheck.V)) (bits : Own) (o : Oracles.V) (L : Ledger) (base := 0) : Prop := ∀ least spare widest lastMasks i s,
  Opens i o s L → base ≤ s.count →
  @Goes A.walk _ m (Descent.start.V least) (({ Stages.start.V spare with widest, lastMasks }, (All.start spare i o s).2), L) (Completed A bits o L)
/-- The prover keeps the word, whose rows behind the random coefficients are the array secret. -/
structure Ledger.Stores (L : Ledger) (f : Frame) (word source secret : ℕ) : Prop where
  (kept : f.kept word 0 source ∈ L.words word) (some : 0 < f.length)
  right : ∀ h, L.path h → let rows := f.cards * f.rows.sum
    clip [1, rows - 1] (Setting.start (word + 1)) = (f.kept word 0 source).answers h (Setting.start (word + 2)) ∧
    clip [f.length - 1, rows - 1] (h.leaves secret) = h.leaves secret ∧
    ∀ a ≤ f.length - 1, ∀ b ≤ rows - 1, h.leaves secret [a, b] = h.leaves source [f.randomness + a, b]
def Ledger.Reads (L : Ledger) (z : Stack.V) (length secret : ℕ) (limbs := 1) : Prop := z.limbs = limbs ∧ z.oracle.code.length = length ∧
  ∀ h (D : Decoding) μ, L.Allows h D μ → ∀ a b, stackRows z [a, b] = h.leaves secret [a, b]
def _root_.Readable.Frame.Stored (f : Frame) (word width : ℕ) (z : Stack.V) : Prop := ((z.limbs = 1 ∧ z.width = width) ∧ z.oracle.rows = f.cards * f.rows.sum) ∧
  ∀ (L : Ledger) source secret, L.Fresh → L.Stores f word source secret → L.Stands z ∧ L.Reads z f.length secret
theorem wp_stored [Judge] {f : Frame} {word width} : wp (f.stackV word width) s fun z s' => s' = s ∧ f.Stored word width z := by
  let _ : Decoding := ⟨0, ⊤, False⟩
  refine wp_mono (wp_newStack rfl nofun) ?_
  rintro _ _ ⟨rfl, ⟨a, b, -⟩, k, t, rfl⟩
  refine ⟨rfl, ⟨⟨rfl, rfl⟩, rfl⟩, fun L source secret fresh h => ⟨⟨⟨rfl, rfl, rfl⟩, fun r => ?_⟩, rfl, rfl, fun x D μ u a b => ?_⟩⟩
  · obtain ⟨_, d, e, g, i⟩ := (k 0 none .start).oracle r
    exact ⟨fresh.keeps h.kept r (Nat.zero_le _) rfl ⟨(dvd_mul_of_dvd_left (dvd_mul_right ..) _).trans e, g⟩ (fun _ n => ⟨a, b, (n · |>.elim), (n · |>.elim)⟩)
      fun x p _ e => by cases h.kept.symm.trans e; exact (h.right x p).1, d, e, i⟩
  · obtain ⟨-, p, q⟩ := h.right x u.path; have := h.some
    rw [stackRows, Oracle.V.value, u.rows _ (.inl (Option.isSome_of_mem h.kept)), (fresh.rows _ _ h.kept).1, ← p]
    simp only [Rows.value, Frame.kept, keptRows, clip, In, List.forall₂_cons, List.headD_cons, List.tail_cons, List.Forall₂.nil, and_true]
    exact if_ctx_congr (and_congr_left' (by omega)) (fun k => by simp [q a k.1 b k.2]) fun _ => rfl
/-- The index has begun. -/
def Ledger.Indexed (L L' : Ledger) (x : Stack.V × IndexState.V) : Prop := (∃ v, L' = L.think (·.index v)) ∧
  x.2.signs = none ∧ x.2.deferred = #[] ∧ x.1.Begins x.2.kept ∧ L'.Keeps x.1.oracle ∧
  ∀ (o : Oracles.V) h (D : Decoding) μ, x.1 ∈ o.stack[2]? → L'.Allows h D μ → x.2.Laid o
variable [Outline] {f f' : Frame} {width width' limbs file : ℕ} {seating stages} {Seated : Seating.V → Prop} (cut : limbs = 1 ∨ cardCount * limbs * width ∣ f.length) (fresh : L.Fresh)
  (blank : L.mind.get "table" = 0 ∧ L.mind.get "stage" = 0) (a : L.Stores f 1 givenVal wts) (a' : L.Stores f' 8 guardVal guardWts)
  (sizes : 0 < cardCount ∧ Setting.parameters.folds ∈ [1, 2])
include cut fresh blank a a' sizes
theorem hp_proveBatch {n L₀ index words first second} (some : ∃ h, L.path h) : let s := { State.start with count := n }
    (∀ [Judge], wp first s fun z s' => s' = s ∧ f.Stored 1 width z) → (∀ [Judge], wp second s fun z s' => s' = s ∧ f'.Stored 8 width' z) →
    hp A index s L₀ (fun x s' L' => s' = s ∧ L.Indexed L' x) → Makes seating Seated →
    (∀ Q, Seated Q → ∀ (o : Oracles.V) v, let L' := L.think v; L'.Reads o.stack[0]! f.length wts limbs → L'.Reads o.stack[1]! f'.length guardWts →
      Completes A (stages Q fun k => ((ownArrays.V Q).lookup k).get!) ((ownArrays.V Q).map (·.2)).getLast! o L' n) →
    (∀ q ∈ words, ∀ (o : Oracles.V) h (_ : Decoding), L.path h → (∃ z ∈ o.stack[0]?, z.limbs = limbs ∧ z.oracle.code.length = f.length ∧
      z.oracle.rows = f.cards * f.rows.sum ∧ ∀ a b, stackRows z [a, b] = h.leaves wts [a, b]) → HasWords o q.2 q.1) →
    hp A (proveBatch.V first second index seating stages file words limbs) s L₀ fun y s L => hp A (checkedByReaders.V (pure y)) s L fun _ _ L' => L'.Closed := by
  intro s one two start seat done has; let _ := A.judge
  unfold checkedByReaders.V proveBatch.V
  refine hp_bind (hp_of one ?_); rintro x _ ⟨rfl, ⟨one, rows⟩, kx⟩
  refine hp_bind (hp_of two ?_); rintro y _ ⟨rfl, -, ky⟩
  refine hp_then start ?_; rintro ⟨z, i⟩ _ _ ⟨rfl, ⟨v, rfl⟩, signs, none, begins, keeps, laid⟩
  refine hp_bind (hp_wp ((seat _).wp fun Q n le seated => ?_))
  obtain ⟨sx, rx⟩ := kx _ _ _ (fresh.index v) { a with }; obtain ⟨sy, ry⟩ := ky _ _ _ (fresh.index v) { a' with }
  have start o := sure_start (o := o) (stack := #[{ x with limbs }, y].push z) (s := { State.start with count := n }) (fresh.index v) some ⟨rfl, rfl, rfl⟩ sizes
    (by simpa using ⟨sx.imp_right fun k r => (k r).imp_right (.imp_right (.imp_left fun u => cut.elim (· ▸ one.1 ▸ u) (rx.2.1 ▸ one.2 ▸ ·))),
      sy, begins.idle.1, fun _ => ⟨keeps, begins.idle.2⟩⟩)
  refine hp_run' (hp_run' (hp_bind (hp_toDelegation (hp_mono (done Q seated _ _ (by exact ⟨rfl, rx.2⟩) (by exact ry) _ _ _ _ i _ ⟨(start _ rfl).1, fun h D μ u =>
    ⟨(start _ rfl).2 h D μ u, laid _ h D μ rfl u⟩, (fine_unsigned signs none).1, signs, blank.imp (Mind.get_set_ne (by decide)).trans (Mind.get_set_ne (by decide)).trans⟩ le) ?_))))
  rintro ⟨cs, d⟩ w L₁ ⟨pleased, since, ν, g, k⟩ e₁ e₂; obtain ⟨steady, claim⟩ := k e₁ e₂.1; rw [Spot'.claim_empty e₂] at claim
  refine hp_then (hp_delegate steady.sure steady.i.2 fun h D μ u q m => has q m _ h D (since h D μ u).1.path ?_) fun _ ⟨_, _, _⟩ L₂ ⟨_, _, came⟩ =>
    hp_bind (hp_lift (hp_mono (hp_openAll came.sure fun h u =>
    ⟨ν h, fun D μ b c => by simpa using came.holds h D μ b u.2 0 (claim h D μ ⟨(came.after.allows h D μ b).1, fun k e _ => c k e⟩ (came.after.le.good h u).2)⟩)
      fun _ _ _ ⟨le, closed, _⟩ => hp_pure (hp_bind (hp_pure (hp_bind (hp_checkReaders (fun _ h u => pleased h (came.after.le.good h (le.good h u))) ?_))))))
  · have := congrArg (·[0]?) (since h D μ u).2; simp only [Array.getElem?_map] at this
    obtain ⟨y, k, e⟩ := Option.map_eq_some_iff.1 this; have e₁ : y.oracle = x.oracle := congrArg (·.1) e
    exact ⟨y, k, congrArg (·.2.2) e, e₁ ▸ rx.2.1, e₁ ▸ rows, fun a b => by rw [← rx.2.2 h D μ (since h D μ u).1, stackRows, e₁, stackRows]⟩
  hp_step; exact closed
/-- **The batch.** -/
theorem hp_batch {points} (fits : ∀ A ∈ matrices, A.Fits cardCount) (index : points.entry = Setting.start indexZ ∧ Setting.start indexErrors = 0)
    (seat : Makes seating Seated)
    (done : ∀ Q, Seated Q → ∀ (o : Oracles.V) v, let L' := L.think v; L'.Reads o.stack[0]! f.length wts limbs → L'.Reads o.stack[1]! f'.length guardWts →
      Completes A (stages Q fun k => ((ownArrays.V Q).lookup k).get!) ((ownArrays.V Q).map (·.2)).getLast! o L') :
    hp A (checkedByReaders.V (proveBatch.V (f.stackV 1 width) (f'.stackV 8 width') (startIndex.V file points) seating stages file none limbs))
      .start L fun _ _ L' => L'.Closed := hp_some fun h p => letI := A.judge; hp_bind <| hp_proveBatch cut fresh blank a a' sizes ⟨h, p⟩ wp_stored wp_stored (hp_startIndex fits index.1 index.2) seat
        (fun Q s o v a b _ _ _ _ _ _ O _ => done Q s o v a b _ _ _ _ _ _ O zero_le) nofun
end Readable.Direct
