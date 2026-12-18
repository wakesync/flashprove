-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartMisfit.lean: the start's file fits the table and is dark, but for the error.
-/
import Hide.Twin2.StartOthers
import Hide.Twin2.StartHits

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler FlashProve.Compiler.Twin2 Addr FlashProve.Compiler.Twin

variable {V T A Ω X : Type}

/-! ## 1. A file that is laid out asks no input of the seals' uses -/

theorem quiet_of_owner {x : BitString} (own : owner x ≠ none) : Quiet4 x := fun ⟨u, m, b, e⟩ => by
  refine own ?_
  rw [show x = bits (tagged u b) from e]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  exact owner_other (by omega) (by simp only [stateUses, List.mem_cons, List.not_mem_nil, or_false]; omega) _

theorem laid_quiet {g : Grove V T A} {p : PMF V} {l : List (T × ℕ)} {S : Finset A} {trees : List T} {pos : Finset (T × ℕ × ℕ)} {N n : ℕ} {δ : ℝ≥0∞} {L : Layout g}
    (ok : g.Ok p l trees pos N δ) {inputs : List BitString} {z : Drawn V T A} (nz : drawn p l S z ≠ 0) (laid : L.At trees S N n inputs z)
    (others : ∀ x ∈ L.others z, Quiet4 x) : ∀ x ∈ inputs, Quiet4 x := by
  intro x m
  have m := laid.perm.subset m
  simp only [List.mem_append] at m
  rcases m with ((m | m) | m) | m
  · exact others x m
  · obtain ⟨k, -, -, -, o⟩ := laid.owned x m
    exact quiet_of_owner (by rw [o]; nofun)
  · rcases fixed_form ok nz laid.kept m with ⟨b, ev, rfl⟩ | ⟨u, hu, b, rfl⟩
    · exact quiet_even ev
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      exact quiet_tagged (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
    obtain ⟨b, ev, e | e⟩ := y.2.input_form y.1.1 (tl fun l => z.2.2 (y.1.2 l))
    · rw [jointIn, e]; exact quiet_even ev
    · rw [jointIn, e]; exact quiet_tagged (by omega) (by simp) _

theorem startOthers_quiet {Weights Safeguard Verdict : Type} (ω : At → Digest) (protocol : Protocol Weights Safeguard Verdict) (hashes : Bytes × Bytes) (options : ℕ → Bytes) :
    ∀ x ∈ startOthers ω protocol hashes options, Quiet4 x := by
  have one : ∀ {Secret : Type} (secret : ℕ) (part : Committed protocol.Name Secret) (hashes options : Bytes), ∀ x ∈ othersAt ω secret part hashes options, Quiet4 x :=
    fun secret part hashes options x m => by
      rcases List.mem_append.1 m with m | m
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
        exact quiet_tagged (by omega) (by simp) _
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl <;> exact quiet_tagged (by omega) (by simp) _
  intro x m
  rcases List.mem_append.1 m with m | m
  · exact one _ _ _ _ x m
  · cases h : protocol.safeguard with
    | none => rw [h] at m; cases m
    | some part => rw [h] at m; exact one _ _ _ _ x m

/-! ## 2. From «new» and «apart» to «fits» -/

/-- **Entries fit a table of at most m inputs** but for m times the chance of a given string and the chance that two meet. -/
theorem misfit_le (p : PMF Ω) (ok : Ω → Prop) (entries : Ω → Entries) {t : VerifiableInference.Table} {m : ℕ} (sparse : Sparse m t) {ε δ : ℝ≥0∞}
    (new : ∀ y, eventProbability p {ω | ok ω ∧ y ∈ (entries ω).map (·.1)} ≤ ε) (apart : eventProbability p {ω | ok ω ∧ ¬ ((entries ω).map (·.1)).Nodup} ≤ δ) :
    eventProbability p {ω | ok ω ∧ ¬ FlashProve.Compiler.Twin2.Fits (entries ω) t} ≤ m * ε + δ := by
  obtain ⟨l, len, all⟩ := sparse
  refine (event_or p (E := {ω | ok ω ∧ ∃ y ∈ l, y ∈ (entries ω).map (·.1)}) (E' := {ω | ok ω ∧ ¬ ((entries ω).map (·.1)).Nodup}) fun ω h _ => ?_).trans (add_le_add ?_ apart)
  · by_cases nd : ((entries ω).map (·.1)).Nodup
    · refine .inl ⟨h.1, ?_⟩
      by_contra no
      exact h.2 ⟨nd, fun e me => by_contra fun ne => no ⟨e.1, all _ ne, List.mem_map_of_mem me⟩⟩
    · exact .inr ⟨h.1, nd⟩
  · refine (event_finset p l.toFinset (fun y => {ω | ok ω ∧ y ∈ (entries ω).map (·.1)}) (fun ω h _ => ?_) fun y _ => new y).trans ?_
    · obtain ⟨y, my, h'⟩ := h.2
      exact ⟨y, List.mem_toFinset.2 my, h.1, h'⟩
    · gcongr
      exact_mod_cast (List.toFinset_card_le _).trans len

/-! ## 3. The premises of the others' bounds -/

section honest

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

theorem roomy_of_held {Name Secret : Type} {part : Committed Name Secret} {prover : part.Prover} {string : List Bytes} {coins : SetupCoins} {c N : ℕ} (big : 2 ^ 40 < N)
    (anchor : Salted (prover.held string coins).anchor) (count : (prover.held string coins).copies = c)
    (copies : ∀ copy, 1 ≤ copy → copy ≤ (prover.held string coins).copies → Salted ((prover.held string coins).copy copy)) : Roomy N c part :=
  ⟨le_of_eq count, ⟨anchor.2.1, anchor.2.2.2.1.trans_lt big⟩, fun pos => ⟨(copies 1 le_rfl pos).2.1, (copies 1 le_rfl pos).2.2.2.1.trans_lt big⟩⟩

/-- Anchors and copies of both secrets have room in the box. -/
theorem roomy_of_small {admits sizes} (small : honest.Small admits sizes) {secrets : Secrets} {string : List Bytes} (starts : honest.Starts secrets string) {N : ℕ} (big : 2 ^ 40 < N) :
    Roomy N (protocol honest.first).model.copies (protocol honest.first).model ∧
      ∀ part ∈ (protocol honest.first).safeguard, Roomy N (protocol honest.first).model.copies part := by
  obtain ⟨r, hr⟩ := (lawOf honest.sample).support_nonempty
  obtain ⟨-, each⟩ := small.offline secrets string (fun _ => ⟨default, default, default⟩) starts r hr
  refine ⟨?_, fun part mem => ?_⟩
  · obtain ⟨-, anchor, -, -, count, copies⟩ := each _ List.mem_cons_self
    exact roomy_of_held big anchor count copies
  · have list : honest.held honest.first secrets string (fun _ => ⟨default, default, default⟩) r =
        [(honest.committers honest.first secrets r).model.held string ⟨default, default, default⟩,
          ((honest.committers honest.first secrets r).safeguard part mem).held string ⟨default, default, default⟩] := by
      rw [Honest.held, Protocol.Committers.held]
      exact congrArg _ (pelim_of_eq mem)
    obtain ⟨-, anchor, -, -, count, copies⟩ := each _ (by rw [list]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    exact roomy_of_held big anchor count copies

/-- The coins don't read a seal's labels. -/
theorem coinsAt_seal {secret : ℕ} {y : Ad} {ω ω' : At → Digest} (same : ∀ b, b ≠ At.seal secret y → ω' b = ω b) : coinsAt honest ω' = coinsAt honest ω := by
  funext s
  simp only [coinsAt, FlashProve.Compiler.Twin2.coinsOf, of_same (ω := ω) (ω' := ω') (i := At.anchor s) 0 fun x => same _ nofun, fun a => same (At.sample s a) nofun,
    fun a => same (At.proof s false a) nofun]

end honest

/-! ## 4. New and apart for a layout whose others are the start's -/

/-- The chance that a given string is an input of the start: c copies, n states, so many trees and positions, N inputs. -/
def startNew (c n trees pos N : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ := (2 * (c + 3) : ℕ) / 2 ^ 256 + (n / 2 ^ 256 + ((trees / 2 ^ 256 + pos * δ) + N / 2 ^ 512))

/-- The chance that two inputs of the start meet. -/
def startApart (c n trees pos N : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ := (2 * (c + 3) * (2 * (c + 3)) : ℕ) / 2 ^ 256 + (n / 2 ^ 256 + (n * (n / 2 ^ 256) +
  ((N * trees / 2 ^ 256 + (pos.choose 2 : ℕ) * δ) + (N * (N / 2 ^ 512) + N * (N / 2 ^ 512)))))

section laid

variable {Weights Safeguard Verdict : Type} {g : Grove V T At} {p : PMF V} {l : List (T × ℕ)} {trees : List T} {pos : Finset (T × ℕ × ℕ)} {M c N n : ℕ} {δ : ℝ≥0∞}
  {protocol : Protocol Weights Safeguard Verdict} (L : Layout g) (inputs : Drawn V T At → List BitString) {E : Set (Drawn V T At)} (hashes : Bytes × Bytes)
  (options : ℕ → Drawn V T At → Bytes) (ok : g.Ok p l trees pos N δ) (laid : ∀ z ∈ E, drawn p l (box M) z ≠ 0 → L.At trees (box M) N n (inputs z) z)
  (others : ∀ z, L.others z = startOthers z.2.2 protocol hashes (options · z)) (room : c < M) (two : 1 < M) (model : Roomy M c protocol.model)
  (safeguard : ∀ part ∈ protocol.safeguard, Roomy M c part)

include ok laid others room two model safeguard

theorem laid_new (x : BitString) : eventProbability (drawn p l (box M)) {z | z ∈ E ∧ x ∈ inputs z} ≤ startNew c n trees.length pos.card N δ := by
  refine (file_new L inputs ok laid x).trans (add_le_add ?_ le_rfl)
  rw [drawn_assoc]
  refine (event_support _ fun z _ h => ?_).trans (startOthers_new hashes (fun s z => options s (z.1.1, z.1.2, z.2)) room two model safeguard x)
  have m := h.2
  rwa [others] at m

theorem laid_apart (blind : ∀ y v σ ω ω', (∀ b, b ≠ At.seal 1 y → ω' b = ω b) → options 0 (v, σ, ω') = options 0 (v, σ, ω)) :
    eventProbability (drawn p l (box M)) {z | z ∈ E ∧ ¬ (inputs z).Nodup} ≤ startApart c n trees.length pos.card N δ := by
  refine (file_apart L inputs ok laid).trans (add_le_add ?_ le_rfl)
  rw [drawn_assoc]
  refine (event_support _ fun z _ h => ?_).trans (startOthers_apart hashes (fun s z => options s (z.1.1, z.1.2, z.2)) room two model safeguard
    fun y g ω ω' same => blind y g.1 g.2 ω ω' same)
  have m := h.2
  rwa [others] at m

/-- **The file fits a table of at most m inputs and asks no input of the seals' uses**, but for the error. -/
theorem laid_misfit (blind : ∀ y v σ ω ω', (∀ b, b ≠ At.seal 1 y → ω' b = ω b) → options 0 (v, σ, ω') = options 0 (v, σ, ω))
    (entries : Drawn V T At → Entries) (same : ∀ z, (entries z).map (·.1) = inputs z) {t : VerifiableInference.Table} {m : ℕ} (sparse : Sparse m t) :
    eventProbability (drawn p l (box M)) {z | z ∈ E ∧ ¬ (FlashProve.Compiler.Twin2.Fits (entries z) t ∧ ∀ e ∈ entries z, Quiet4 e.1)} ≤
      m * startNew c n trees.length pos.card N δ + startApart c n trees.length pos.card N δ := by
  have quiet : ∀ z ∈ E, drawn p l (box M) z ≠ 0 → ∀ e ∈ entries z, Quiet4 e.1 := fun z m nz e me =>
    laid_quiet ok nz (laid z m nz) (fun x mx => startOthers_quiet _ _ _ _ x (by rwa [others] at mx)) _ (by rw [← same]; exact List.mem_map_of_mem me)
  refine (event_support _ (F := {z | z ∈ E ∧ ¬ FlashProve.Compiler.Twin2.Fits (entries z) t}) fun z nz h => ⟨h.1, fun fits => h.2 ⟨fits, quiet z h.1 nz⟩⟩).trans
    (misfit_le _ (· ∈ E) entries sparse (fun y => ?_) ?_)
  · simpa only [same] using laid_new L inputs hashes options ok laid others room two model safeguard y
  · simpa only [same] using laid_apart L inputs hashes options ok laid others room two model safeguard blind

end laid

end HashCore.Hide.Twin2
