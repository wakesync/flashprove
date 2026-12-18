-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexSound.lean: round-by-round soundness with the string and the index. -/
import KL.SetupError
import KL.GuardCompile
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
variable {p : ℕ} [Big p]
namespace Guarded
variable {S : Guarded p} {round all : ℚ≥0}
theorem bare_in {l} (h : In l S.bare) : In l S.guard.shape := by
  obtain ⟨c, hc, r, hr, rfl⟩ := h.two
  exact In.pair hc (hr.trans (Nat.sub_le_sub_right (Nat.sub_le _ _) 1))
theorem bare_full (s : S.Bare) (index) : clip S.bare (S.full s.1 index) = s.1 :=
  (clip_congr fun l h => by rw [full, clip_in _ (bare_in h), if_pos h]).trans s.2.1
/-- The facts that hold at every string. -/
theorem fed (yes : S.passes) (granted : S.Granted) (string mode) : ∀ f ∈ S.index.sure, f.Says S.toGround ((S.at string).batchData mode) 0 :=
  have k := of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2
  List.forall_mem_append.2 ⟨fun f m => by
    obtain ⟨q, a, e⟩ := List.mem_filterMap.1 m
    split at e <;> cases e
    exact (congrArg (∀ l, sizes · _ l ≤ _) (make_new k.2.1 a)).mpr (matrix_narrow _ _ _ _ _), (granted mode).1 string⟩
theorem carries_batch (granted : S.Granted) {string rows} (mode) (h : (S.at string).Shaped rows) : S.Carries ((S.at string).batchData mode) rows := fun c m =>
  (c.holds_congr fun i a => by
    by_cases e : i = wts; · simp [e]
    rw [update_of_ne e, update_of_ne e]
    exact congrArg (Option.elim _ · _) ((granted mode).2 i (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, m, a⟩, decide_eq_true e⟩))).2 (h.2 c m)
/-- The matrices that the string makes have their distance. -/
def Far (S : Guarded p) (string : List Bytes) : Prop := ∀ f ∈ S.index.far, ∀ data, f.Says S.toGround (S.feed string data) 0
variable (c : S.Vouched round all)
include c
theorem Vouched.grounded {string} (far : S.Far string) : (S.at string).Grounded :=
  ⟨c.distance.1, ⟨c.distance.2.1.1, fun mode => ⟨List.forall_mem_append.2 ⟨fed c.passes c.granted string mode, fun f m => far f m _⟩, fun _ => carries_batch c.granted mode⟩⟩, c.distance.2.2⟩
theorem Vouched.far : chance (List.range S.index.counts.sum) (¬ S.Far ·) ≤ up S.risk := by
  obtain ⟨named, -, fit, risk, told, -⟩ := of_decide_eq_true (of_decide_eq_true c.passes).2.2.2.1.2
  refine le_trans (b := Pr S.index.counts fun raw => ∃ f ∈ S.index.far, ¬ ∀ data, f.Says S.toGround (make S.toGround raw S.index.made data) 0) (le_of_eq (by simp only [Pr, Far, feed, not_forall, exists_prop])) ?_
  refine Pr_list _ _ _ fun f m => ?_
  obtain ⟨e, h⟩ := Option.isSome_iff_exists.1 (risk f m)
  rw [h]
  replace h := (Option.ite_none_right_eq_some.1 h).2
  refine (Pr_mono fun raw no yes => no fun data => (f.congr (fun i a => ?_) (by simp [(told f (List.mem_append_right _ m)).2])).2 yes).trans
    (watch_bound (σ := 0) (ρ := 0) S.prime c.distance.1 (of_decide_eq_true named).2.1 (fun q a => ⟨List.not_mem_nil, fit q a⟩) (List.forall_mem_nil _) h)
  obtain ⟨q, b, rfl⟩ := List.mem_map.1 (((watch_ids h).1 i a).resolve_right fun a => nomatch a.1)
  unfold make
  cases e : S.index.made.lookup q.1; swap; rfl
  simpa using List.lookup_eq_none_iff.1 e q b
omit c in
/-- The copy fixes rows that hold this safeguard and a true index. -/
def Holds (S : Guarded p) (string : List Bytes) (data : Bytes × Bytes) (word : Oracle) (found : Option S.Bare) : Prop :=
  ∃ s ∈ found, ∃ rows : (S.at string).safe.Weights, s.1 = clip S.bare rows.1 ∧ S.safe.Fixes data.1 word rows.1
theorem Vouched.ties (string) : S.indexScheme.Ties string S.chances.safeguard fun found data word => S.Holds string data word found := by
  obtain ⟨E, h⟩ := System.ties_copy (S := (S.at string).safe) (sides c.passes).2 (c.settled string).2 (c.forces string).2.1 c.distance.1 guardWord string
  refine ⟨E, fun word point answer copies second a b d e f => ?_⟩
  intro Tied
  have key index (k : _ → ∀ n (_ : Bytes), 1 ≤ n → n ≤ 1 → true → ∃ w ∈ (S.at string).safe.scheme.decode point answer word, (S.at string).safe.Fixes index (copies n) w.1) : Tied index := fun a n v b d e => by
    obtain ⟨rows, found, fixes⟩ := k a n v b d e
    obtain ⟨g, found⟩ := Option.dite_none_right_eq_some.1 found
    cases found
    exact ⟨⟨_, clip_clip _ _, (c.blind _ g.1).1.2 g.2.1⟩, dif_pos _, ⟨_, g⟩, rfl, fixes⟩
  exact ⟨Iop.Proof.enforces_mono (fun i k => ⟨k.1, key i k.2⟩) _ (h word point answer copies second a b d e f).1, Iop.Proof.enforces_mono (fun i k x => key i (k x)) _ (h word point answer copies second a b d e f).2⟩
theorem Vouched.batch {string} (far : S.Far string) (mode second) (data data' : Bytes × Bytes) (word word') (entries : ℕ → Sealed) {goal : S.model.Weights → Option S.Bare → System.Outcome p → ℕ → Sealed → Prop}
    (h : ∀ w s outcome slot entry, (∀ prompt : List Token, prompt.tail = entry.prompt → S.client mode outcome slot entry.masks prompt entry.output → S.claim mode w.1 prompt entry.output ∧
      ∀ v ∈ S.read mode outcome slot entry.verdictMasks, S.IsRight mode w.1 s.1 prompt entry.output v) → goal w (some s) outcome slot entry) :
    ((S.at string).proofBatch mode second data.1 data'.1).Enforces (fun outcome => ∀ w found, S.model.Fixes data.1 word w.1 → (true → S.Holds string data' word' found) → ∀ slot < S.slots, goal w found outcome slot (entries slot))
      [(given, word), (guardWord, word')] ((S.dues second).map (up ·.2)) :=
  batch_enforces (S := S.at string) c.passes (c.grounded far) (c.settled string) (c.forces string) mode _ data.1 data'.1 word word' entries fun _ k w found fixes holds slot lt => by
    obtain ⟨s, rfl, rows, e, f⟩ := holds rfl
    exact h _ _ _ _ _ (by rw [e, (c.blind _ rows.2.1).2]; exact k w rows fixes f slot lt)
theorem Vouched.samples : S.model.scheme.Samples (up S.sample) ∧ ∀ scheme ∈ some S.indexScheme, scheme.Samples (up S.sample) :=
  ⟨fun word _ => (sample_outside S.distinct ((of_decide_eq_true (sides c.passes).1).1 false) _ _).trans (up_mono (le_max_left _ _)), by
    rintro _ ⟨⟩ word -
    exact (sample_outside S.distinct ((of_decide_eq_true (sides c.passes).2).1 false) _ _).trans (up_mono (le_max_right _ _))⟩
theorem Vouched.model (string) : S.model.scheme.Ties string S.chances.model fun decoded data word => ∃ w ∈ decoded, S.model.Fixes data.1 word w.1 :=
  System.ties_copy (sides c.passes).1 ⟨(c.settled string).1.1, nofun⟩ ⟨(c.forces string).1.1, nofun⟩ c.distance.1 given _
variable (T : ServiceTypes) (proof : T.Package → ProofFiles) (mode : S.Mode)
omit c in
noncomputable abbrev spoken (S : Guarded p) (T : ServiceTypes) (proof : T.Package → ProofFiles) (mode : S.Mode) := Iop.Family.at (T := S.kinds T proof) S.strings mode
theorem Vouched.rounds {goal : (S.spoken T proof mode).Goal} (h : ∀ w s outcome slot entry, (∀ prompt : List Token, prompt.tail = entry.prompt →
      S.client mode outcome slot entry.masks prompt entry.output → S.claim mode w.1 prompt entry.output ∧
        ∀ v ∈ S.read mode outcome slot entry.verdictMasks, S.IsRight mode w.1 s.1 prompt entry.output v) → goal w (some s) outcome slot entry) :
    Nonempty ((S.spoken T proof mode).RoundByRound goal S.odds) :=
  ⟨⟨S.Far, fun _ data word w => S.model.Fixes data.1 word w.1, S.Holds, c.far, c.samples, fun string _ => c.model string, by rintro string - _ ⟨⟩; exact c.ties string,
    fun _ far _ data data' word word' entries _ _ => c.batch far mode _ data data' word word' entries h⟩⟩
/-- **Round-by-round knowledge soundness, for replies and for verdicts.** -/
theorem Vouched.replies : Nonempty ((S.spoken T proof mode).RoundByRound ((S.spoken T proof mode).replyGoal fun w => S.claim mode w.1) S.odds) :=
  c.rounds T proof mode fun _ _ _ _ _ h prompt a b => (h prompt a b).1
theorem Vouched.verdicts (textOnly) : Nonempty ((S.spoken T proof mode).RoundByRound ((S.spoken T proof mode).verdictGoal textOnly fun w s => S.IsRight mode w.1 s.1) S.odds) :=
  c.rounds T proof mode fun _ s _ _ _ h prompt _ a b v hv => ⟨s, rfl, (h prompt a b).2 v hv⟩
omit c in
theorem index_decodes (yes : S.passes) : S.indexScheme.Decodes := fun string s r => by
  obtain ⟨a, h⟩ := System.decodes' { S.safe with Format := fun _ => True } (sides yes).2 string ⟨S.full s.1 (r.2 string), clip_clip _ _, trivial⟩ r.1
  refine ⟨a, fun point b => ⟨(h point b).1, ?_⟩⟩
  obtain ⟨g, e⟩ := Option.dite_none_right_eq_some.1 (h point b).2
  have e := (congrArg (clip S.bare ·.1) (Option.some.inj e)).trans (bare_full s _)
  exact Option.dite_none_right_eq_some.2 ⟨⟨clip_clip _ _, (congrArg S.Shaped e).mpr s.2.2⟩, congrArg some (Subtype.ext e)⟩
omit c in
/-- The debts at every string follow from those of a system without the index's public leaves. -/
theorem debts_at {P P' Q B D D' I} (h : let S' : Guarded p := { S with batch := { S.batch with data := P }, guard := { S.guard with once := { S.guard.once with data := P', rules := Q }, batch := B }, batchData := D, guardData := D', index := I }
      S'.Settled ∧ S'.Forces)
    (base : ∀ q ∈ P, (q ∈ S.batch.data ∧ q.1 ∉ S.index.made.map (·.1)) ∧ ∀ mode, D mode q.1 = S.batchData mode q.1) (base' : ∀ q ∈ P', (q ∈ S.guard.once.data ∧ q.1 ∉ S.index.made.map (·.1)) ∧ D' q.1 = S.guardData q.1)
    (plain : ∀ L ∈ S.guard.once.laws, .format ∉ L.gives.debts) (shown : ∀ R ∈ S.guard.once.rules, S.index.carried ⊆ R.claims ∧ ∃ R' ∈ Q, R'.sub R) (reads : S.index.reads ⊆ S.guard.once.book.base) (string) :
    (S.at string).Settled ∧ (S.at string).Forces := by
  obtain ⟨⟨⟨a, b⟩, d, -⟩, ⟨e, f⟩, ⟨g, -⟩, h⟩ := h
  have up {mode} {σ : Leaves (ZMod p)} (k : ∀ i ∈ S.batch.book.base, σ i = (S.at string).batchData mode i) : ∀ i ∈ P.map (·.1), σ i = D mode i := List.forall_mem_map.2 fun q m =>
    (k _ (List.mem_map_of_mem (base q m).1.1)).trans ((make_old (base q m).1.2).trans ((base q m).2 mode).symm)
  have up' {σ : Leaves (ZMod p)} (k : ∀ i ∈ S.guard.once.book.base, σ i = (S.at string).guardData i) : ∀ i ∈ P'.map (·.1), σ i = D' i := List.forall_mem_map.2 fun q m =>
    (k _ (List.mem_map_of_mem (base' q m).1.1)).trans ((make_old (base' q m).1.2).trans (base' q m).2.symm)
  have down {σ} {R : Props} (k : R.Holds (S.at string).safe.toGround σ 0 0) : R.Holds S.safe.toGround σ 0 0 := ⟨k.1, fun x m => by have := k.2 x m; cases x <;> first | exact this | exact this.1⟩
  refine ⟨⟨⟨a, fun mode σ k => b mode σ (up k)⟩, fun σ k => ⟨fun t m r => (d σ (up' k)).1 t m (down r), fun L m r => ?_⟩, nofun⟩, ⟨e, fun mode s x y mine σ u v k => f mode s x y mine σ u v (up k)⟩,
    ⟨fun σ k R m r => ⟨let ⟨R', x, y⟩ := (shown R m).2; g σ (up' k) R' x ((down r).sub y), fun c n => (c.holds_congr fun i j => ?_).2 (r.1 c ((shown R m).1 n))⟩, nofun⟩,
    fun mode s x y mine v σ σ' l l' u k k' o F sh => h mode s x y mine v σ σ' l l' u (up k) k' o F sh.1⟩
  · have := (d σ (up' k)).2 L m (down r)
    exact ⟨this.1, fun x n => by have := this.2 x n; cases x <;> first | exact this | exact absurd n (plain L m)⟩
  · by_cases q : i = wts; · simp [q]
    rw [update_of_ne q]; exact (k i (reads (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, n, j⟩, decide_eq_true q⟩))).symm
end Guarded
end KL
