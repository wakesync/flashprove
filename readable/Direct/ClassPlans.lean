-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sound schedules and plans of a class's key, from its texts' theorems. -/
import Direct.ClassKeyed
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Roll Function
variable {K : Key} {N : Labels} {L : Setup} {J : Roll.Job} {M : Meaning} {passes : Program → Bool}
theorem Key.ShowsWorded.shows (h : K.ShowsWorded N L J M) (w : K.batch.Worded K.start) (met : J.met = fun _ => True) : K.blinded.Shows N L J M :=
  let ⟨p, future, a, h⟩ := h
  ⟨{ p with share := 0 }, future, ⟨a.1, rfl⟩, fun G hs m b few lay f t => let ⟨_, k⟩ := h G hs m b few lay fun g => ⟨f g, t g⟩
    by simp only [met, servesIf_true]; exact w.enforces (by unfold Given.Old Key.batchGiven; dsimp only; cases Program.index _ <;> dsimp only [Option.elim, List.map] <;> unfold Numbered <;> decide) b nofun k⟩
/-- A promise doesn't read the words. -/
theorem Direct.Vow.words {R P V mine X aim} (v : Vow R P V mine X aim) (off : wordsNumber ∉ P.data.map (·.1) ++ R.cfg.own) {σ τ l}
    (e : ∀ i ≠ wordsNumber, σ i = τ i) : aim (R.blend σ l) → aim (R.blend τ l) := v.reads _ _ fun q m _ _ => by
  unfold Rig.blend; split; · rfl
  rename_i n; rw [e]; intro u
  rcases v.lies q m with ⟨a, -⟩ | a | a | ⟨-, a, -⟩
  exacts [n (List.mem_map_of_mem (List.mem_append_left _ a)), n (List.mem_map_of_mem (List.mem_append_right _ a)),
    off (List.mem_append_left _ (u ▸ a)), off (List.mem_append_right _ (u ▸ a))]
theorem Direct.Blinds.voiced {x y c role P X share first wit whom wit₀ whom₀ B words} {R : Rig} (b : Blinds x y) (named : Role.Words role words) {z : Program.Spoken P (Given.worded X share) R.P first wit whom}
    (h : z.Of y c role) {p w o r s} : (z.blinded (words <| · wts) (B := B) (wit₀ := wit₀) (whom₀ := whom₀) p w o r s).Of x c role :=
  fun _ ⟨g, n⟩ => .inr ⟨P, share, words, wit, whom, z, g, y.run, ⟨rfl, b.1 ▸ ⟨rfl, h⟩⟩, named, r, n⟩
variable (witnessed : ∀ P, passes P → ∀ c ∈ P.circuit, c.compiles (P.handed c) P.data (N.files c.file))
include witnessed
theorem Text.Gives.expands {y : Text} {choices P} (h : y.Gives choices passes P) (i : P.kinds = [] ∧ (y.parameters.delegates → P.near.map (·.2) = some indexRule)) :
    Expands y N.files P := ⟨h.elim (fun k => ⟨_, choices, k.1, fun c m => .inr (witnessed P k.2 c m)⟩) fun k => ⟨true, choices, k, fun _ _ => .inl rfl⟩, i⟩
theorem WordedProved.voiced {y role f secret choices H A} (h : WordedProved y role f secret) : let C := K.weights; let B := K.blinded
    y.Gives choices passes C.commit → C.commit.Worded C.start → C = f.committed C.commit C.link → C.Sized → C.commit.kinds = [] → C.commit.index.isSome →
    ∃ p future, p.owns = 0 ∧ ∃ v : C.commit.blinded.Voiced (B.onceGiven N p future false false) [(givenAns, .answers KL.given givenZ)]
      (fun _ w => secret (w wts) ∧ clip ((B.slim N).pair.side false).shape (w wts) = w wts) ⊤ (B.onceRig N H A false false) C.start, v.Of y choices role := by
  intro C B gives worded is sized kinds index
  obtain ⟨⟨p, _⟩, m, words, ⟨blinds, named⟩, a, rfl, h⟩ := h
  obtain ⟨gives, test⟩ := blinds.gives gives
  obtain ⟨z, u, e, law⟩ := gives.law witnessed
  have shape : ((B.slim N).pair.side false).shape = [C.columns + C.tails - C.tails - 1, C.rows + C.spare - 1] := rfl
  have kept : (B.onceRig N H A false false).P.kept = let row id n := keptRows id n (C.rows + C.spare) (C.columns + C.tails) C.tails C.skipped wts
    [row KL.given C.symbols, row KL.copy C.copySymbols] := rfl
  have pos := sized.2.2.2.1
  let X := B.onceGiven N { z.parameters with share := 0 } (z.future choices) false false
  have given : X.words = [(1, C.symbols, C.rows + C.spare)] := rfl
  rw [is] at shape kept pos given; rw [shape, Nat.add_sub_cancel]
  obtain ⟨_, i⟩ := Option.isSome_iff_exists.1 index
  have k := @h C.commit (X.worded z.parameters.share) _ C.commit.notes.toList (List.mem_map_of_mem (f := (·.parameters)) u)
    ⟨given ▸ .head _, by simp [X, Given.worded, Key.onceGiven, show ((B.side false).program false).index = _ from i]⟩ pos.ne'
    (kept.trans (by simp only [Frame.kept, Frame.committed, Frame.copy, add_comm f.length]; rfl))
  refine ⟨X.parameters, z.future choices, ?_⟩
  rcases u with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact ⟨a.1, Program.Spoken.blinded (words <| · wts)
    ⟨_, m, fun (t : Tie) y => { y with result := (t.points.id, t.answers.id) }, choices, _, _, ⟨⟨_, e, .refl _⟩, fun _ _ => { Program.Within.refl _ with }, rfl⟩,
      Key.once_plain.worded, (absurd kinds ·), law, fun _ _ _ => ⟨0, trivial⟩, @k⟩ (Key.once_bound rfl) worded test.2.2 (fun _ _ => (⟨·, update_self ..⟩)) fun _ _ _ => id,
    blinds.voiced named ⟨⟨rfl, rfl⟩, by first | exact .head _ | exact .tail _ (.head _)⟩⟩
theorem BatchWorded.voiced {y role mask choices} (h : BatchWorded K N L J M mask y role choices) (gives : y.Gives choices passes K.batch)
    (worded : K.listing.batch.Worded K.start) (kinds : K.kinds = K.batch.kinds) : let B := K.listing.blinded; let H := listing B N; let A := B.asides N L J M
    B.Tidy → (∀ m, (B.promise N L J M m).Kept B N H A) → K.batch.Pins ∧ ∃ p future, let W := B.promise N L J M (mask future); let R := B.batchRig N H A W
      B.batch.own.map (·.id) = (List.range' 1 (Parameters.owns p)).map ownNumber ∧
      ∃ v : B.batch.Voiced (B.batchGiven N p future J.Fits) [] (batchWitness R W.aim (B.papers N H A).pair) (R.whom W.held) R B.start, v.Of y choices role := by
  intro B H A t kept
  obtain ⟨y, proof, words, ⟨blinds, named⟩, advice, is, c⟩ := h
  obtain ⟨gives, test⟩ := blinds.gives gives
  obtain ⟨z, u, ran, law⟩ := gives.law witnessed
  obtain ⟨acts, some, c⟩ := c z u ran
  obtain ⟨q, rfl, advice⟩ : ∃ q, z = ⟨q, checkedByReaders proof >>= finishBatch⟩ ∧ q.advice = false := by
    rcases u with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact ⟨_, congrArg (Text.mk _) is, advice⟩
  let ahead := Text.future ⟨q, checkedByReaders proof >>= finishBatch⟩ choices
  let X := B.batchGiven N { q with share := 0 } ahead J.Fits
  let _ := blankSetting (X := X.worded q.share) ⟨Key.batch_plain.worded, .tail _ (.head _)⟩
  obtain ⟨v, acts⟩ := acts ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨own, s, Q, run, last, same⟩ := expand_ok ran
  obtain ⟨_, _, _, whole, -⟩ := c ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, -, means⟩ := means_last whole run
  have k := (kept (mask ahead)).batch
  have off : wordsNumber ∉ B.batch.data.map (·.1) ++ B.batch.brought := fun m => by
    have := List.forall_mem_map.2 t.batch.1.listed.2 wordsNumber; have := t.owns wordsNumber
    simp only [Program.brought, List.mem_append, List.mem_cons, IsListed, wordsNumber, KL.mask] at *; grind
  have own' := (Key.batch_ids (K := B) (N := N) (A := A)).2.2.2
  refine ⟨batch_pins (s := s) (choices := choices) (fun n (m : _ ∈ (X.worded q.share).shown) => by
      have : ownNumber n ∈ [wordsNumber, 0, 2, 3, 9, 10, indexZ] := by
        revert m; simp only [X, Given.worded, Key.batchGiven]; cases B.batch.index <;> simp +contextual [or_imp]
      revert this; unfold ownNumber; split <;> simp [indexZ, wordsNumber]; omega) acts (by simp only [bind, EStateM.bind, run, finishBatch, last, same]; rfl),
    X.parameters, ahead, ?_, Program.Spoken.blinded (words <| · wts)
      ⟨_, _, _, _, _, _, ⟨⟨_, ran, { Program.Within.refl _ with drawn := List.subset_append_right .. }⟩, fun _ _ => { Program.Within.refl _ with }, rfl⟩,
        Key.batch_plain.worded, fun _ => congrArg (listedKinds ++ ·) kinds, law, fun _ _ h => some _ _ h.1, @c⟩ (Key.batch_bound rfl) worded test.2.2
      (fun σ l h => ⟨⟨k.1.words (own' ▸ off) (fun _ e => (update_of_ne e ..).symm) h.1, h.2⟩, update_self ..⟩) fun σ g a h => ?_, blinds.voiced named ⟨⟨rfl, rfl⟩, by exact u⟩⟩
  · show K.batch.own.map _ = (List.range' 1 q.owns).map _
    rw [same, List.map_map, show q.owns = s.owns from (congrArg (·.owns) means.parameters).symm, ← (readers_own run).1, List.map_map]; rfl
  have mix {Y : Play} i (e : i ≠ wordsNumber) : Y.mix σ a i = Y.mix (update σ wordsNumber (words (g.leaves wts))) a i := by rw [Play.mix, Play.mix, update_of_ne e]
  refine ⟨k.2.words (own' ▸ off) mix h.1, fun l u => (h.2 l u).trans ?_⟩
  refine congrArg (Rig.maskOf _ _ · l) (funext₂ fun i _ => ?_)
  unfold Ken.cut; split; swap; · rfl
  obtain ⟨_, m, -⟩ := ‹∃ _, _›; rw [mix]; rintro rfl
  exact off <| List.mem_append.2 ((List.mem_append.1 m).imp (by simpa [Program.shapes] using List.mem_map_of_mem (f := (·.1)) ·) fun m =>
    List.mem_cons_of_mem _ (by simpa [Key.slim, Key.papersBy] using List.mem_map_of_mem (f := (·.1)) (List.mem_of_mem_filter m)))
end Readable
