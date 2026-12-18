-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FrontQ/CostCheck.lean: any run of the check of one committed secret, refused or accepted, costs at most its errors in a good log with
a bad moment.
-/
import FaceProof.FrontQ.CostRounds
import FaceProof.FrontQ.OtherForm

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {α β : Type} {h : Hash} {H : Log} {Name Secret : Type} [DecidableEq Name] {W : Bytes → ℝ≥0∞} {B B' : ℝ≥0∞} {file : Bytes}

theorem Reading.costs_silent (quiet : ∀ qs, Silent qs → (qs.map W).sum = 0) {x : DeterministicOracleAlgorithm α}
    {f : α → _root_.FlashProve.Compiler.Reading β} (s : Silent (asks h x))
    (hf : Logged h H (asks h x) → Reading.Costs h H W (f (x.evaluate h)) file B) : Reading.Costs h H W (liftM x >>= f) file B := by
  have := Reading.costs_lift (B := 0) (B' := B) (x := x) (f := f) (h := h) (H := H) (W := W) (file := file) (fun _ => (quiet _ s).le) hf
  rwa [zero_add] at this

theorem Reading.costs_last {x : _root_.FlashProve.Compiler.Reading α} {f : α → _root_.FlashProve.Compiler.Reading β} (hx : Reading.Costs h H W x file B)
    (hf : ∀ a mid, Reading.Does h x file a mid (Reading.asked h x file) → Reading.Costs h H W (f a) mid 0) : Reading.Costs h H W (x >>= f) file B := by
  have := Reading.costs_bind (B := B) (B' := 0) (f := f) hx fun a mid _ d => hf a mid d
  rwa [add_zero] at this

theorem Check.costs_last {x : Check α} {f : α → Check β} (hx : Check.Costs h H W x B)
    (hf : ∀ a, Check.Does h x a (Check.asked h x) → Check.Costs h H W (f a) 0) : Check.Costs h H W (x >>= f) B := by
  have := Check.costs_bind (B := B) (B' := 0) (f := f) hx fun a _ d => hf a d
  rwa [add_zero] at this

theorem Family.start_costs (Z : Family Name) (good : Good Z.X H) (bad : ¬ Z.Clean (short (fn h)) H) (a₀ : α) {rounds : Rounds Name α}
    {label : String} {statement : Bytes} {roots : List (Name × TreeShape × Bytes)} {claim : α → Prop}
    {errors : List ℝ≥0∞} (shapes : ∀ e ∈ roots, e.2.1.Regular) (regular : rounds.Regular Z.bound errors 0 0)
    (start : ∀ d L, (firstInput label statement, d) :: L <:+ H →
      Z.start (short (fn h)) ((firstInput label statement, d) :: L) = ⟨α, claim, rounds, oraclesAt H roots, errors⟩) :
    Reading.Costs h H (Family.weight (short (fn h)) Z H) (rounds.start label statement roots) file errors.sum := by
  intro lg
  unfold Rounds.start at lg ⊢
  rw [Reading.asked_lift, evaluate_chain, asks_chain] at lg ⊢
  rw [logged_append] at lg
  obtain ⟨here, step⟩ := born_spec (g := short (fn h)) (claim := claim) (o := oraclesAt H roots) good (lg.1 _ List.mem_cons_self) (use_chainIn ..) regular
    fun L sf => by
      have n : name (chainIn (littleEndian 32 0) label statement) = 0 := by rw [zero_bytes]; exact name_chainIn ..
      refine ⟨?_, if_pos n⟩
      rw [Family.born, birth, if_pos (use_chainIn ..), if_pos n]
      exact congrArg some (start _ L sf)
  have w := step _ _ (run_costs good bad a₀ rounds lg.2 shapes here)
  simpa using w.1

/-- The test of a seal costs at most the sample's error, accepted or refused. -/
theorem unseal_costs (Z : Family Name) (good : Good Z.X H) (bad : ¬ Z.Clean (short (fn h)) H) {part : Committed Name Secret}
    {string : List Bytes} {sampleError : ℝ≥0∞} {errors : Bytes → List ℝ≥0∞} {tied : Oracle → Bytes × Bytes → Oracle → Prop}
    (okA : part.anchor.2.Regular) (small : sampleError ≤ Z.bound)
    (start' : ∀ st d L, Z.start (short (fn h)) ((firstInput part.sampleLabel st, d) :: L) =
      part.sampleSpot string sampleError errors tied ((firstInput part.sampleLabel st, d) :: L) (firstInput part.sampleLabel st))
    (place' : ∀ st, digAt (firstInput part.sampleLabel st) part.pointAt ∈ Z.X (firstInput part.sampleLabel st)) (sealRoot : Bytes) :
    Reading.Costs h H (Family.weight (short (fn h)) Z H) (part.unseal sealRoot) file sampleError := by
  have quiet : ∀ qs, Silent qs → (qs.map (Family.weight (short (fn h)) Z H)).sum = 0 := fun _ => Family.weight_silent _ Z H
  unfold Committed.unseal
  refine (Reading.costs_bind (B := 0) (B' := sampleError) (fun _ => le_rfl) fun a mid _ d => ?_).mono (by simp)
  refine (Reading.costs_bind (B := 0) (B' := sampleError) (opening_costs good quiet (seal_regular part) _ _ _) fun found _ _ d => ?_).mono (by simp)
  obtain ⟨salt, content, -, lc, -, rfl, -, -⟩ := does_openSeal.1 d
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  have ltree : (content.take 32).length = 32 := by rw [List.length_take]; omega
  generalize content.take 32 = tree at ltree
  refine (Reading.costs_lift (B := sampleError) (B' := 0) (fun lg => ?_) fun _ => ?_).mono (by simp)
  swap
  · exact Reading.costs_guard fun _ _ => show (([] : List Bytes).map _).sum ≤ 0 from le_rfl
  have e : Reading.asked h ((sampling Name).start part.sampleLabel (tree ++ part.sampleFrame) []) [] = asks h (part.point tree) :=
    (does_sampling (part := part) tree []).2
  have := Z.start_costs good bad [] (rounds := sampling Name) (label := part.sampleLabel) (statement := tree ++ part.sampleFrame) (roots := [])
    (file := []) (errors := [sampleError]) (claim := part.TiesAt string errors tied (oracleAt H part.anchor.2 (Dig.ofBytes tree))) (by simp)
    ⟨by decide, by simpa using small, fun _ => trivial⟩ (fun d L s => by
      have xt : digAt (firstInput part.sampleLabel (tree ++ part.sampleFrame)) part.pointAt = Dig.ofBytes tree :=
        first_digAt _ [] _ _ rfl ltree
      rw [start', Committed.sampleSpot, ← oracleAt_stable good s (seen_place List.mem_cons_self (extra_mem (place' _))) okA, xt]
      rfl) (e ▸ lg)
  rw [e] at this
  simpa using this

/-- **The check's cost**, accepted or refused. -/
theorem check_costs (Z : Family Name) (good : Good Z.X H) (bad : ¬ Z.Clean (short (fn h)) H) {part : Committed Name Secret}
    {string : List Bytes} {sampleError : ℝ≥0∞} {errors : Bytes → List ℝ≥0∞} {tied : Oracle → Bytes × Bytes → Oracle → Prop}
    (regular : part.Regular Z.bound errors) (small : sampleError ≤ Z.bound)
    (start : ∀ st d L, Z.start (short (fn h)) ((firstInput part.label st, d) :: L) =
      part.spot string errors tied ((firstInput part.label st, d) :: L) (firstInput part.label st))
    (places : ∀ st, digAt (firstInput part.label st) (part.at + 2) ∈ Z.X (firstInput part.label st) ∧
      digAt (firstInput part.label st) (part.at + 34) ∈ Z.X (firstInput part.label st))
    (start' : ∀ st d L, Z.start (short (fn h)) ((firstInput part.sampleLabel st, d) :: L) =
      part.sampleSpot string sampleError errors tied ((firstInput part.sampleLabel st, d) :: L) (firstInput part.sampleLabel st))
    (place' : ∀ st, digAt (firstInput part.sampleLabel st) part.pointAt ∈ Z.X (firstInput part.sampleLabel st))
    (c : Commitment) (weights names : Bytes) (most : ∀ o, (errors o).sum ≤ B) :
    Check.Costs h H (Family.weight (short (fn h)) Z H) (part.check string c weights names none) (sampleError + B) := by
  have quiet : ∀ qs, Silent qs → (qs.map (Family.weight (short (fn h)) Z H)).sum = 0 := fun _ => Family.weight_silent _ Z H
  unfold Committed.check
  refine Check.costs_last (Check.costs_whole ?_) fun r _ => Check.costs_whole ?_
  · refine Reading.costs_read fun options _ lo _ => Reading.costs_read fun anchor _ la _ => Reading.costs_read fun copies _ lc _ =>
      Reading.costs_read fun index _ li _ => ?_
    refine Reading.costs_silent quiet ?_ fun _ => Reading.costs_guard fun _ => Reading.costs_silent quiet (silent_fileHashes part) fun _ => ?_
    · rw [asks_commitment]
      exact silent_append.2 ⟨silent_fileHashes part, silent_cons.2 ⟨by rw [Committed.input, use_tagged (by omega)]; omega, silent_nil⟩⟩
    simp only [if_true]
    refine Reading.costs_last (Reading.costs_bind (unseal_costs Z good bad regular.1 small start' place' anchor) fun tree _ l0 r0 => ?_)
      fun _ _ _ => Reading.costs_pure
    obtain ⟨salt, answer, -, -, ltree, lans, -, -, ea, eq⟩ := does_unseal.1 r0
    rw [eq] at l0
    have opened := openAt_seal good (logged_cons.1 l0).1 ltree (by rw [List.length_append, point_length, lans])
    rw [← Dig.ofBytes_bytes (fn h (part.sealInput _ _)), ← ea] at opened
    clear ea eq r0
    refine Reading.costs_last ?_ fun _ _ _ => ?_
    · generalize hfh : part.fileHashes.evaluate h = fh
      have lf : fh.length = 32 * part.publicFiles.length := hfh ▸ fileHashes_length part
      set st := part.configuration ++ fh ++ options ++ anchor ++ copies with hst
      have xo : ((firstInput part.label st).drop part.at).take 2 = options := by
        rw [show st = (part.configuration ++ fh) ++ (options ++ (anchor ++ copies)) by simp [hst]]
        exact first_take _ _ _ _ (by simp [Committed.at, lf]) lo
      have xa : digAt (firstInput part.label st) (part.at + 2) = Dig.ofBytes anchor := by
        rw [show st = (part.configuration ++ fh ++ options) ++ (anchor ++ copies) by simp [hst]]
        exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo]; omega) la
      have xc : digAt (firstInput part.label st) (part.at + 34) = Dig.ofBytes copies := by
        rw [show st = (part.configuration ++ fh ++ options ++ anchor) ++ (copies ++ []) by simp [hst]]
        exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo, la]; omega) lc
      obtain ⟨okA, okC, reg, -⟩ := regular
      refine (Z.start_costs good bad [] (claim := fun index => index.length = part.indexLength → ∀ copy values, 1 ≤ copy → copy ≤ part.copies →
        part.linked index copy values → tied (part.openAt H (Dig.ofBytes anchor)) (index, values)
          (part.copyAt H (Dig.ofBytes copies) copy)) (by simpa [seal_regular] using okA) (reg _ _) fun d L s => ?_).mono (most options)
      rw [start, spot_stable good s okA okC (seen_place List.mem_cons_self (extra_mem (places st).1))
        (seen_place List.mem_cons_self (extra_mem (places st).2)), Committed.spot, xo, xa, xc, opened]
      rfl
    · exact Reading.costs_hush (HushR.guard' _) quiet
  · obtain ⟨head, root', index'⟩ := r
    refine Reading.costs_hush (Q := fun _ => True) ?_ quiet
    refine HushR.bind' (HushR.read' _) fun copy _ => HushR.bind' (HushR.read' _) fun root _ => HushR.bind' (HushR.guard' _) fun _ _ => ?_
    refine HushR.bind' (HushR.lift' (HushA.hash' (by rw [use_tagged (by omega)]; omega))) fun d hd => ?_
    refine HushR.bind' (HushR.paths' (by simpa using hd)) fun _ _ => HushR.bind' (HushR.read' _) fun values _ =>
      HushR.bind' (HushR.guard' _) fun _ _ => ?_
    refine HushR.bind' (HushR.lift' (HushA.hash' (by rw [use_tagged (by omega)]; omega))) fun _ _ => ?_
    exact HushR.bind' (HushR.lift' (HushA.hash' (by rw [use_tagged (by omega)]; omega))) fun _ _ => HushR.pure' trivial

end FlashProve.Compiler
