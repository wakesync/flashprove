-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootShow.lean: KL/JointSites, JointAhead and JointShow under a table of given answers. The text is that of these files. -/
import KL.JointSites
import KL.JointShow
import KL.AfterTop
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint.At
export Star.At (Given table size law stuck Below Under prob_le tree_near same_start)
open VerifiableInference Ride Star Kits Function Counted
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
local notation "DA" => DeterministicOracleAlgorithm
variable [Given]
section
open Sites (stepAt part_all)
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {S : Sites Report Tail} {x : ∀ i, (S.node i).Secrets} {y : S.Secrets} (L : S.Lives x y) {limits : Limits (nodes S.node).Mode}
include L
theorem feigned_below (Y : Program (S.face.also X) (Option (List Bool × List ℕ)) (Option (List Report))) : let told := leakOfAll fun e => (S.life e).node.tells (y e); let c := Y.layer told
    Below (((turns S X).on c).world ((turns S X).begin c (Y.begin told))) ((before (turns S X) Y).world (leakOfAll fun i => (S.node i).tells (x i))) limits 0 := .of_along fun h => by
  have told σ (b : VerifiableInference.Batch _) m (u : (turns S X).pass σ b.mode = .inl m) : leakOfAll (fun e => (S.life e).node.tells (y e)) ⟨m, b.members⟩ = leakOfAll (fun i => (S.node i).tells (x i)) b := by
    obtain ⟨⟨i, v⟩, l⟩ := b
    simp only [turns, Sites.turns] at u; split at u; swap; · cases u
    obtain _ | v := v <;> cases u
    generalize S.find i _ = e; obtain ⟨e, rfl⟩ := e
    exact congrArg (Prod.map some some) (((L.each e).2.1 v).2 l).symm
  refine ⟨fun _ _ _ σ σ' => σ'.1 = (σ.1, σ.2.1) ∧ σ'.2.length = σ.1.2.2.length ∧ σ.2.2.length = σ.1.2.2.count true ∧ ∀ t, ∀ i ∈ placed σ.1.2.2 t, σ.2.2[i]? = σ'.2[t]?, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
  · rintro _ _ _ σ ⟨_, l⟩ z ⟨rfl, r⟩
    simp only [World.at, Layer.world, run_ask]; exact .pure ⟨rfl, rfl, r⟩
  · rintro _ _ _ ⟨σ, s, l⟩ ⟨_, l'⟩ b - ⟨rfl, u, v, w⟩
    have step (p : Bool) (a) : let l₁ := if p then l ++ [a] else l; (l' ++ [a]).length = (σ.2.2 ++ [p]).length ∧ l₁.length = (σ.2.2 ++ [p]).count true ∧ ∀ t, ∀ i ∈ placed (σ.2.2 ++ [p]) t, l₁[i]? = (l' ++ [a])[t]? := by
      dsimp only at u v w ⊢
      refine ⟨by simp [u], by cases p <;> simp [v], fun t i m => ?_⟩
      obtain ⟨c, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m
      by_cases lt : t < σ.2.2.length
      · rw [List.getElem?_append_left lt] at c
        rw [List.take_append_of_le_length lt.le, List.getElem?_append_left (u ▸ lt), ← w t _ (if_pos c)]
        split; exacts [List.getElem?_append_left (v ▸ count_less c), rfl]
      obtain rfl : t = σ.2.2.length := by have := (List.getElem?_eq_some_iff.1 c).1; simp at this; omega
      obtain rfl : p = true := by simpa using c
      rw [List.take_left' rfl, ← v, ← u]; simp
    have n : ((turns S X).next σ b.mode).2.2 = σ.2.2 ++ [((turns S X).pass σ b.mode).isLeft] := rfl
    have t := told σ b
    simp only [World.at, Layer.world, Wrap.on, Program.layer, before]
    revert n t; cases (turns S X).pass σ b.mode <;> intro n t
    · simp only [Sum.elim_inl, t _ rfl, Ride.run_map, PMF.map_comp]
      exact .maps fun z _ => ⟨rfl, rfl, n ▸ step true _⟩
    · refine .pure ⟨Prod.ext rfl (Prod.ext rfl ?_), rfl, n ▸ step false _⟩
      dsimp only; conv_lhs => rw [← List.zipIdx_map_fst 0 b.corrupted, List.map_map]
      rfl
  · rintro _ _ _ ⟨σ, s, l⟩ ⟨_, l'⟩ t a ⟨rfl, u, v, w⟩
    have k : ∀ i ∈ (turns S X).place σ t, l[i]? = l'[t]? := w t
    simp only [World.at, Layer.world, Wrap.on, Program.layer, before]
    revert k; cases (turns S X).place σ t <;> intro k
    · cases l'[t]? <;> exact .pure ⟨rfl, rfl, u, v, w⟩
    simp only [Option.elim_some, k _ rfl]
    cases l'[t]?; · exact .pure ⟨rfl, rfl, u, v, w⟩
    simp only [Option.elim_some, Ride.run_map, PMF.map_comp]
    exact .maps fun _ _ => ⟨rfl, rfl, u, v, w⟩
  refine .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (.both fun _ _ => .pure ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩)
variable (more : (∀ i, (S.node i).T.Randomness) → RA X)
theorem real_below : let c := also (plainly (S.toKits.service y)) X
    Below (service S more x).world (((turns S X).on c).world ((turns S X).begin c (extended (real y) y (more ∘ draws S L.first)).start)) limits 0 := fun run E => prob_le fun h => Lift.event (E := E) <| by
  let C := also (plainly (S.toKits.service y)) X
  let W := ((turns S X).on C).world ((turns S X).begin C (extended (real y) y (more ∘ draws S L.first)).start)
  let D := (each fun e => (S.life e).honest.sample).run h
  let kept μ (f : ∀ e, _) e := ((S.life e).made (y e) (μ ∘ S.of e) (f e)).evaluate h
  let pub μ f e := ((kept μ f e).2.1.commitment, (kept μ f e).files)
  let σ₀ μ f : (S.service x).State := (fun i => ([], none, S.write i μ (Sites.drawn L (S.find i 0) f).1, []), [])
  let rest (s : World RA ((nodes S.node).also X)) μ f z := s.steps run.scheduler (run.adversary default (fun i => pub μ f (S.find i 0), z)) run.batchCount { commitment := default, published := (fun i => pub μ f (S.find i 0), z) }
  let M μ f := (more fun i => ((σ₀ μ f).1 i).2.2.1).run h
  have zero i := L.counts i 0 (Nat.zero_le _)
  have at' i f : (Sites.drawn L (S.find i 0) f).1 = (S.find i 0).2 ▸ L.first _ (f (S.find i 0)) := by generalize S.find i 0 = e; obtain ⟨e, rfl⟩ := e; rfl
  refine .of (a' := (S.masters.run h).bind fun μ => D.bind fun f => (M μ f).bind fun z => (rest ({ service S more x with batch := stepAt L f } : Service _).world μ f z (σ₀ μ f)).run h) ?_
    (b' := (S.masters.run h).bind fun μ => D.bind fun f => (M μ f).bind fun z => (rest W μ f z ((pub μ f, fun _ => [], []), fun e => (kept μ f e, [], none, f e, []), [])).run h) ?_ (.both fun μ _ => .both fun f _ => .both fun z _ => ?_)
  · refine ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans (Ride.assoc ..))).trans (Ride.run_bind ..)).trans (congrArg _ (funext fun μ => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_))
    let one i (e : {e // S.site e = i}) r : _ × _ × ((S.node i).service (x i)).State := let k := ((S.life e).made (y e) (μ ∘ S.of e) r).evaluate h; (k.2.1.commitment, k.files, [], none, S.write i μ (e.2 ▸ L.first e r), [])
    rw [each_map (h := h) (f := fun i => (S.life (S.find i 0)).honest.sample) (fun i => one i (S.find i 0)) fun i => ?_, ← Kits.each_sub (fun e => (S.life e).honest.sample) _ fun i j e => (S.find i 0).2.symm.trans ((congrArg S.site e).trans (S.find j 0).2)]
    · conv_rhs => rw [show D = _ from (each_mix _ fun e => S.number e ≤ 0).symm]
      simp only [PMF.bind_map, PMF.bind_bind, comp_def]
      refine congrArg _ (funext fun g => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ((congrArg _ (funext fun z => drawn_ahead L more h _ _ _ _ _ g)).trans ((PMF.bind_comm ..).trans (congrArg _ (funext fun f => ?_)))))
      have u i : mix (fun e => S.number e ≤ 0) g f (S.find i 0) = g (S.find i 0) := if_pos (zero i).le
      simp only [rest, M, pub, kept, σ₀, at', u]; rfl
    have := zero i
    generalize S.find i 0 = e at this ⊢; obtain ⟨e, rfl⟩ := e
    simp only [outset]; rw [Ride.run_bind, ((L.each e).2.2 h).1.1, PMF.bind_map]
    exact congrArg _ (funext fun r => (step_map ..).trans (by rw [((((L.each e).2.2 h).2 μ r).1 this).1]; rfl))
  · refine ((congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans ((Ride.assoc ..).trans (Ride.assoc ..)))).trans (Ride.run_bind ..)).trans (congrArg _ (funext fun μ => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_))
    refine (congrArg (PMF.bind · _) (each_map (h := h) (f := fun e => (S.life e).honest.sample) (fun e r => (r, ((S.life e).made (y e) (μ ∘ S.of e) r).evaluate h)) fun e => (Ride.run_bind ..).trans (congrArg _ (funext fun r => step_map ..)))).trans
      ((PMF.bind_map ..).trans (congrArg _ (funext fun f => ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans ?_)))
    simp only [M, σ₀, at']; rfl
  simp only [rest, World.steps_at]
  exact real_steps L more h μ f _ (run.bounded ..)
/-- **The services with links and more files hide as their copies do.** -/
theorem sites_below {more more' : _ → RA X} {b q p ε} (near : Below (extended (real y) y (more ∘ draws S L.first)) (extended (feigned y) S.toKits.blank (more' ∘ draws S L.first)) (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    Below (service S more x).world ((program S L.first more').world (leakOfAll fun i => (S.node i).tells (x i))) (Limits.all (fun i => (S.node i).takes) b q p) ε := by
  let Y := copies (K := S.toKits) (more' ∘ draws S L.first); let told := leakOfAll fun e => (S.life e).node.tells (y e)
  have e : extended (feigned y) S.toKits.blank (more' ∘ draws S L.first) = (Y.layer told).world (Y.begin told) := congrArg (Y.layer told).world (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun _ => Ride.assoc ..))))
  rw [e] at near
  have := ((real_below L more).trans (Star.At.Wrap.near (w := turns S X) (c := also (plainly (S.toKits.service y)) X) (cost := 0) (admits' := fun m => (S.node m.1).takes m.2) (seen := fun σ _ => σ.2.2.count true) (fun σ m _ => ?_) (fun _ _ _ _ _ e => ?_) near.near
    (fun _ _ _ => trivial) (fun _ => rfl) ⟨nofun, fun σ ⟨i, m⟩ _ l u k => ?_⟩)).trans (feigned_below L Y)
  · rwa [zero_add, add_zero] at this
  · show List.count true (_ ++ [(S.turns.pass σ m).isLeft]) = _ + (S.turns.pass σ m).isLeft.toNat; cases (S.turns.pass σ m).isLeft <;> simp
  · obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact count_less m
  simp only [turns, Sites.turns] at u; split at u; swap; · cases u
  obtain _ | m := m <;> cases u
  generalize S.find i _ = e; obtain ⟨e, rfl⟩ := e
  exact ((L.each e).2.1 m).1 l k
end
section
open Posting Extending
local notation "Batch" => VerifiableInference.Batch
variable {I : Interface} {M P ι Out : Type} [DecidableEq ι] {f : ι → I.Mode} {c : Star.Layer I} {w : Wrap I M P} {l : List ι} {v : ι → I.BatchFile} {start : I.Published → (ι → I.BatchFile) → RA (P × w.State)}
/-- As Wrap.near. -/
theorem behind_near {seen : w.State → ℕ → ℕ} (more : ∀ σ m s, seen (w.next σ m) (s + 1) = seen σ s + (w.pass σ m).isLeft.toNat) (low : ∀ σ s, ∀ j < s, ∀ i ∈ w.place σ j, i < seen σ s)
    {c' : Star.Layer I} {a a' b q p cost ε} {admits : I.Mode → List ClientRequest → Prop} {admits'} (near : (c.world a).NearAt (c'.world a') ⟨admits, b + l.length, q + cost, p⟩ ε) (few : ∀ y z, (start y z).QueryBound cost)
    (zero : ∀ σ, seen σ 0 = 0 + l.length) (fits : (∀ e, admits (f e) []) ∧ ∀ σ m m' r, w.pass σ m = .inl m' → admits' m r → admits m' r) : Below (behind f c w l v start a) (behind f c' w l v start a') ⟨admits', b, q, p⟩ ε := fun run E => by
  let rest x y z := lift (start y z) fun r => w.tree run.scheduler (run.adversary x r.1) run.batchCount { commitment := x, published := r.1 } r.2
  have out (c : Star.Layer I) a : (a.bind fun s => (firsts f (rest s.1 s.2.1) l v).out (c.world a) (run.batchCount + l.length) s.2.2) = (behind f c w l v start a).experiment run.scheduler run.adversary run.batchCount :=
    (congrArg _ (funext fun s => (firsts_out ..).trans (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun z => (Ride.assoc ..).trans (Eq.symm ((lift_out ..).trans (congrArg _ (funext fun r => w.tree_out c _ a _ _ _ _ _ _ _ le_rfl)))))))))).trans (Ride.assoc ..).symm
  rw [← out, ← out]
  refine tree_near near (fun x y => firsts f (rest x y) l v) (Nat.add_le_add_right run.few _) (fun x y => firsts_ok fits.1 _ _ _ fun z => ?_) E
  have u r v σ := zero σ ▸ Wrap.tree_ok more low (ok := fun b : Batch I.Mode => admits b.mode (b.members.map Prod.fst)) (fun v b m σ _ e => fits.2 _ _ _ _ e (run.fits v b m)) _ run.batchCount v σ _ _ _ (run.bounded x r)
  exact ⟨lift_batches (fun _ => (u ..).1) _, lift_bounded (fun _ => (u ..).2) _ _ (few ..)⟩
end
attribute [-simp] evaluate_hash
variable {Report Tail X : Type} {h : Hash} [Fintype Tail] [Nonempty Tail] (K : Kits Report Tail) (shows : Fin K.n → ℕ)
/-- Kits.error with more batches. -/
def aboveError (bounds : Fin K.n → HidingBounds) (sizes : ProverSizes) (moves once asks b q : ℕ) : ℝ≥0∞ := Kits.At.error (wide K shows fun _ _ _ => []) bounds (Node.more sizes 0) moves once asks (b + ∑ e, shows e) (q + K.n * (once + 4))
variable {K shows} {lists : Fin K.n → Bool → List (List ℕ)} {bounds sizes moves once asks} (good : K.Good bounds sizes moves once asks) {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : K.Tied x) (matched : K.Matched x)
  (room : ∀ e, (K.life e).batches + shows e ≤ (bounds e).serves) (inner : ∀ e g, ∀ place ∈ (lists e g).flatten, place < ((K.life e).part g).copy.2.leaves) (few : ∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens)
  {more : (Fin K.n → Seen) → RA (X × Entries)} {cost} (cheap : ∀ s, (more s).QueryBound cost)
include good valid tied matched room inner few cheap
attribute [local irreducible] DeterministicOracleAlgorithm.evaluate Life.gather sides in
/-- **Under the program, the copies are near their simulators.** -/
theorem above_below (asked : 1 ≤ asks) {b} (most : ∀ e, (K.life e).batches ≤ b) (q p) :
    Below (above (real x) x shows lists more) (above (feigned x) K.blank shows lists more) (Limits.all (fun e => (K.life e).node.takes) b q p) (aboveError K shows bounds sizes moves once asks b (q + cost)) := by
  let all e := Life.runs (lists e) (bounds e).opens; have facts e j g := (Life.runs_facts (lists e) 0 (bounds e).opens g).1 j
  let W := wide K shows all; let f (u : Fin K.n × ℕ) : W.face.Mode := ⟨u.1, some (.inr u.2)⟩
  obtain ⟨l, long, count, has⟩ : ∃ l : List (Fin K.n × ℕ), l.length = ∑ e, shows e ∧ (∀ e, shows e = (l.map (·.1)).count e) ∧ ∀ e, ∀ j < shows e, (e, j) ∈ l := by
    refine ⟨(List.ofFn fun e => (List.range (shows e)).map (e, ·)).flatten, by simp [List.sum_ofFn, comp_def], fun e => ?_, fun e j lt => List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨e, rfl⟩, List.mem_map_of_mem (List.mem_range.2 lt)⟩⟩
    simp [List.count_flatten, List.sum_ofFn, comp_def, List.count_replicate]
  let fine : W.Good bounds (Node.more sizes (Finset.univ.sup fun e => (bounds e).opens + (bounds e).opens)) moves once asks := ⟨fun e => Life.wideGood (good.life e) (fun j g p m => inner e g p ((facts e j g).1 m)) (fun j g => (facts e j g).2.2)
      (fun j => le_trans (by simpa [Node.asked] using add_le_add (facts e j false).2.1 (facts e j true).2.1) (Finset.le_sup (f := fun e => (bounds e).opens + (bounds e).opens) (Finset.mem_univ e))) (room e) asked,
    good.makes, good.two, good.same, fun | e, c, e', c', .inl m => good.labels e c e' c' m | e, c, e', c', .inr _ => good.labels e c e' c' _, good.tied⟩
  let w := passing (I := Ride.Linked Unit Report) (M' := fun e => Option (W.life e).T.Mode) (fun e (m : Option (K.life e).T.Mode) => m.map .inl) (lawOf (more default)).support_nonempty.some.1 (l.map (·.1))
  let start (y : W.face.Published) (v : Fin K.n × ℕ → W.face.BatchFile) : RA (_ × w.State) := (each fun e => ((K.life e).gather (lists e) (all e) (shows e) (y e).1 fun j => fileIn (v (e, j))).asExperimentStep).bind fun s => (more s).bind fun z => .done ((y, z.1), z.2)
  have mid := behind_near (f := f) (w := w) (l := l) (v := fun _ => none) (start := start) (c := plainly (W.service x)) (seen := fun _ s => s + (l.map (·.1)).length) (admits' := fun m => (K.life m.1).node.takes m.2) (fun _ _ _ => Nat.add_right_comm ..)
    (fun _ _ _ lt _ e => Option.some.inj e ▸ Nat.add_lt_add_right lt _) (Kits.At.below fine valid tied matched (b := b + l.length) (fun e => add_le_add (most e) ((count e).trans_le (List.count_le_length.trans_eq (List.length_map _)))) (q + (K.n * (once + 4) + cost)) p).near
    (fun _ _ => ManyProofsKit.qb_bind (qb_each fun e => FewAlg.queryBound (Q := Any) (by
      have := (good.life e).plain.2.1; unfold Life.gather
      exact step (m := DA) (a := once + 4) (P := Any) (step (few_statement ..) (fun _ _ => step (few_statement ..) (fun _ _ => step (few_strings _) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)) (fun _ _ => done trivial) le_rfl)) fun _ => qb_done (cheap _) _)
    (fun _ => congrArg _ (List.length_map _)) ⟨fun _ => rfl, by rintro _ ⟨e, _ | m⟩ _ _ ⟨⟩ k <;> exact k⟩
  have first {σ : Type} {S : Fin K.n → Type} h y (g : ∀ e, _ → S e) (k : _ → σ) : (K.masters.bind fun μ => (each fun e => ((K.life e).begin (y e) (μ ∘ K.of e)).bind fun a => .done (g e a)).bind fun a => .done (k a)).run h = ((begun y).run h).map fun u => k fun e => g e (u.2 e) := by
    simp only [begun, Ride.run_bind h _ K.masters, PMF.map_bind, Ride.run_map, PMF.map_comp, each_map (h := h) g fun _ => Ride.run_map ..]; rfl
  let Shown h (u : Begun K) (l : List (Fin K.n × ℕ)) (v : _ → W.face.BatchFile) := ∀ a ∈ l, (K.life a.1).Shows (all a.1) (shows a.1) a.2 h (u.2 a.1).2 (v a)
  have read {β : Type} {h y u v T} (m : u ∈ ((begun y).run h).support) (k : Shown h u l v) (none : T = fun _ => none) (g : _ → β) : (((start (shown u) v).withValues T).bind fun z => .done (g z)).run h =
      ((more fun e => let s := (sides (K.life e).lengths (u.2 e).2).evaluate h; if shows e = 0 then default else (s.1, fun c => (s.2 c).cut (lists e c))).run h).map fun z => g ((shown u, z.1), z.2) := by
    rw [none, values_none, Ride.run_map, Ride.run_bind, each_sure, PMF.pure_bind, Ride.run_map, PMF.map_comp]
    exact congrArg (fun s => ((more s).run h).map _) (funext fun e => Life.gather_opens (good.life e) (inner e) ((mem_begun m).2 e).1 ((mem_begun m).2 e).2 (few e) fun j lt => k _ (has e j lt))
  let Q (l : List (Fin K.n × ℕ)) := ∀ e, (l.map (·.1)).count e ≤ shows e
  have up a b (k : Q (a ++ b)) : Q a := fun e => le_trans (by simp) (k e)
  have less {l : List (Fin K.n × ℕ)} {a : Fin K.n × ℕ} (k : Q (l ++ [a])) : (l.map (·.1)).count a.1 < shows a.1 := by simpa using k a.1
  have both {S : Fin K.n → Type} {R : ∀ e, ℕ → S e → Prop} {σ : ∀ e, S e} {h u v l} {a : Fin K.n × ℕ} {z y} (old : Shown h u l v ∧ ∀ e, R e ((l.map (·.1)).count e) (σ e))
      (new : (K.life a.1).Shows (all a.1) (shows a.1) a.2 h (u.2 a.1).2 y ∧ R a.1 ((l.map (·.1)).count a.1 + 1) z) : Shown h u (l ++ [a]) (update v a y) ∧ ∀ e, R e (((l ++ [a]).map (·.1)).count e) (update σ a.1 z e) := by
    refine ⟨fun c m => ?_, fun e => ?_⟩
    · by_cases k : c = a; exacts [by subst k; rw [update_self]; exact new.1, by rw [update_of_ne k]; exact old.1 c (by simpa [k] using m)]
    by_cases k : e = a.1; exacts [by subst k; simpa using new.2, by simpa [k, Ne.symm k] using old.2 e]
  rw [show Kits.At.error W .. = aboveError K shows bounds sizes moves once asks b (q + cost) by rw [long, add_comm _ cost, ← add_assoc]; rfl] at mid
  suffices k : ∀ limits, Below (above (real x) x shows lists more) (behind f (plainly (W.service x)) w l (fun _ => none) start (W.service x).start) limits 0 ∧
      Below (behind f (feigning (K := W) x) w l (fun _ => none) start (W.program.begin _)) (above (feigned x) K.blank shows lists more) limits 0 from
    Eq.mp (congrArg _ ((zero_add _).trans (add_zero _))) (((k _).1.trans mid).trans (k _).2)
  refine fun _ => ⟨.of_along fun h => ⟨_, shifted (I := Ride.Linked Unit Report) (s := fun e => (K.life e).service (x e) _) (s' := fun e => (W.life e).service (x e) _) _ _ _ (fun e => Life.serves_batch (count e)) fun _ => Life.serves_part, fun _ _ => ?_⟩,
    .of_along fun h => ⟨_, shifted' (I := Ride.Linked Unit Report) (s := fun e => (K.life e).program _) (s' := fun e => (W.life e).program _) _ _ _ (by rintro _ (_ | _) _ <;> rfl) (by rintro _ _ _ ⟨-, _, -, rfl⟩; rfl) (fun e => Life.drafts_batch (count e)) fun _ => Life.drafts_part, fun _ _ => ?_⟩⟩
  · refine .of (Ride.run_bind ..) ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (first h x _ _)).trans (PMF.bind_map ..))) (.both fun u m => .of
      ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_sure ..)).trans ((PMF.pure_bind ..).trans (Ride.run_map ..)))) (Ride.run_bind ..) (.skip fun z v => ?_))
    obtain ⟨who, k⟩ := ahead_keeps (c := plainly (W.service x)) (R := fun l v σ => σ.2 = l.map (·.1) ∧ Shown h u l v ∧ ∀ e, Life.Serves ((l.map (·.1)).count e) ((real x u.2).1 e) (σ.1 e)) up (by
      rintro _ v σ e new ⟨who, k⟩ y a
      obtain ⟨_, a', rfl⟩ := mem_map_run a; obtain ⟨y, a₀, rfl⟩ := mem_map_run a'
      exact ⟨(congrArg (· ++ _) who).trans (List.map_append (l₂ := [e])).symm, both (R := fun e k s => Life.Serves k ((real x u.2).1 e) s) k (Life.served (less new) (k.2 _) a₀)⟩) l [] _ _ (fun e => (count e).ge) ⟨rfl, nofun, fun _ => ⟨nofun, [], rfl, rfl⟩⟩ z v
    exact .of rfl (read m k.1 rfl _) (.maps fun _ _ => ⟨rfl, rfl, _, _, z.2.1, _, rfl, Prod.ext rfl (Prod.ext rfl (who.trans (List.append_nil _).symm)), k.2, rfl⟩)
  refine .of ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((Ride.run_map ..).trans ((congrArg _ (first h K.blank _ _)).trans (PMF.map_comp ..)))).trans (PMF.bind_map ..))) (Ride.run_bind ..) (.both fun u m => .of (Ride.run_bind ..)
    ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_sure ..)).trans ((PMF.pure_bind ..).trans (Ride.run_map ..)))) (.drop fun z v => ?_))
  obtain ⟨⟨who, many⟩, k⟩ := ahead_keeps (c := feigning (K := W) x) (R := fun l v σ => (σ.1.2 = l.map (·.1) ∧ σ.2.length = l.length) ∧ Shown h u l v ∧ ∀ e, Life.Drafts ((l.map (·.1)).count e) (σ.1.1 e) ((feigned x u.2).1.1 e)) up (by
    rintro _ v σ e new ⟨⟨who, many⟩, k⟩ y a
    obtain ⟨_, a', rfl⟩ := mem_map_run a; obtain ⟨y, a₀, rfl⟩ := mem_map_run a'
    exact ⟨⟨(congrArg (· ++ _) who).trans (List.map_append (l₂ := [e])).symm, by simp [many]⟩, both (R := fun e k s => Life.Drafts k s ((feigned x u.2).1.1 e)) k (Life.drafted (less new) (k.2 _) a₀)⟩) l [] _ _ (fun e => (count e).ge) ⟨⟨rfl, rfl⟩, nofun, fun _ => ⟨nofun, [], rfl, rfl⟩⟩ z v
  exact .of (read m k.1 (funext fun y => List.findSome?_eq_none_iff.2 fun e _ => let ⟨_, _, a⟩ := (k.2 e).2; congrArg (·.2.1 y) a) _) rfl
    (.maps fun _ _ => ⟨rfl, rfl, _, _, z.2.1.1, _, z.2.2, _, rfl, Prod.ext rfl (Prod.ext (Prod.ext rfl (who.trans (List.append_nil _).symm)) (List.append_nil _).symm), many.trans (List.length_map _).symm, k.2, rfl⟩)
end FlashProve.Compiler.Joint.At
