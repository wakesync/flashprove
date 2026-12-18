-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyWalk.lean: the chains that a member's check of a batch walks, with or without a key. After KL/VisitWalk. -/
import KL.AnyFiles
import KL.VisitWalk
noncomputable section
namespace KL.AnyFiles
open KL.Visit FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game
open scoped Classical ENNReal
variable {N O V I : Type} [DecidableEq N]
theorem Key.walks (k : Option (Key N)) : Walks ["sample3"] (k.elim (pure ()) Key.check) := by
  rintro @⟨_, _, Z, T, caps⟩ g h H good; replace caps := caps g
  have quiet : ∀ qs, Silent qs → (qs.map (Z.weight g H)).sum = 0 := fun _ => Family.weight_silent _ _ H
  obtain _ | k := k; · exact fun _ => zero_le
  have hush {u} (a : u = 7 ∨ u = 9) (x) : Silent (Compiler.asks h (Compiler.hash (tagged u x))) := fun y m => by
    rw [asks_hash, List.mem_singleton] at m; rw [m, use_tagged (by omega)]; omega
  refine guard_costs' fun l => Check.costs_silent quiet (hush (.inr rfl) _) (Check.costs_silent quiet (hush (.inl rfl) _) (Check.costs_last (fun lg => ?_) fun _ _ _ => by unfold guard; split <;> exact le_rfl))
  have a : Reading.asked h ((sampling N).start "sample3" (k.root ++ k.frame) []) [] = Check.asked h (liftM (k.part.point k.root)) :=
    (does_sampling (part := k.part) k.root []).2.trans (Check.does_liftM.2 ⟨rfl, rfl⟩).2.symm
  rw [← a] at lg ⊢
  exact (start_left good caps (r := sampling N) (fun _ => trivial) (List.forall_mem_nil _) _ _ _ lg).trans (add_zero _).ge
theorem held_left {S : Type} {part : Committed N S} {link : LinkProof N} {A : Type} [DecidableEq A] {Z : Family A} {g T h H} (good : Game.Good Z.X H) (caps : Caps Z g T) (trees : part.RegularTrees) (trees' : (part.via link).RegularTrees) {K : Option (Key N)}
    (key : ∀ k ∈ K, k.shape.Regular) (s c setup later names) : ∃ x y, x + y ≤ T part.sampleLabel + T part.label + (T part.sampleLabel + T link.label) ∧ Check.Costs h H (Z.weight g H) (Paths.Once.resolve part link (heldBy part link K) s c setup later) x ∧
    ∀ {f kept q} s', Check.Does h (Paths.Once.resolve part link (heldBy part link K) s c setup later) (f, kept) q → Check.Costs h H (Z.weight g H) (part.check s' c f names kept) y := by
  have quiet : ∀ qs, Silent qs → (qs.map (Z.weight g H)).sum = 0 := fun _ => Family.weight_silent _ _ H
  rcases K with _ | k
  · have a := side_left (h := h) good caps trees trees' s c setup later names
    exact ⟨_, _, by cases later <;> simp, a.1, a.2⟩
  refine ⟨_, 0, (add_zero _).le, guard_costs (Check.costs_bind (B := T part.sampleLabel + T part.label) ?_ fun _ _ _ => ?_), fun s' r => ?_⟩
  · refine Check.costs_whole (Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ =>
      Reading.costs_silent quiet (silent_commitment _) fun _ => Reading.costs_guard fun _ => Reading.costs_silent quiet (silent_fileHashes part) fun _ => Reading.costs_last ?_ fun _ _ _ => Reading.costs_pure)
    exact Reading.costs_bind (unseal_left good caps _ _) fun _ _ _ _ => Reading.costs_last (start_left good caps (trees.2.2 ..)
      (List.forall_mem_cons.2 ⟨trees.1, List.forall_mem_cons.2 ⟨seal_regular part, List.forall_mem_singleton.2 (key k rfl)⟩⟩) _ _ _) fun _ _ _ => Reading.costs_hush (HushR.guard' _) quiet
  · have last (f) : Check.Costs h H (Z.weight g H) (liftM (part.keep c f) >>= fun d => pure (f, some d)) 0 := Check.costs_silent quiet (silent_keep _) fun _ => le_rfl
    cases later; · exact (last _).mono zero_le
    exact guard_costs (Check.costs_last (first_left good caps trees' _ _ _) fun _ _ => last _)
  · obtain ⟨_, rfl⟩ := under_kept (part := part) r; exact kept_costs (part := part) quiet _ _ _ _ _
theorem Member.walks (m : Member N O V) (trees : Leafy m.protocol) (key : ∀ s, ∀ k ∈ m.keyAt s, k.shape.Regular) {pre} (front : Walks pre m.front) (c files links) :
    Walks (pre ++ [m.model.sampleLabel, m.model.label, m.model.sampleLabel, m.link.label, m.guard.sampleLabel, m.guard.label, m.guard.sampleLabel, m.link'.label, "batch"]) (m.batch c files links) := by
  rw [Member.batch_eq]
  unfold Member.inner Member.resolve Paths.resolve
  simp only [bind_assoc, pure_bind]
  intro b g h H good
  refine (Check.costs_bind (B' := ([m.model.sampleLabel, m.model.label, m.model.sampleLabel, m.link.label, m.guard.sampleLabel, m.guard.label, m.guard.sampleLabel, m.link'.label, "batch"].map b.T).sum)
    (front b g h H good) fun _ _ _ => ?_).mono (by rw [List.map_append, List.sum_append])
  obtain @⟨_, _, Z, T, caps⟩ := b; replace caps := caps g
  have quiet : ∀ qs, Silent qs → (qs.map (Z.weight g H)).sum = 0 := fun _ => Family.weight_silent _ _ H
  have roots {S : Type} {part : Committed N S} (t : part.RegularTrees) {s c f names kept link q} (r : Check.Does h (part.check s c f names kept) link q) (l : Logged h H q) : ∀ e ∈ link.roots, e.2.1.Regular := by
    obtain ⟨_, _, _, _, -, e, -⟩ := (check_form ⟨Z.X, 0, fun _ _ => ⟨Unit, fun _ => True, .reject, [], []⟩, fun _ _ _ => rfl⟩ good r l).2
    rw [e]; exact List.forall_mem_singleton.2 t.2.1
  refine Check.costs_silent quiet (Protocol.RoundByRound.Regular.silent_string (protocol := m.protocol.toProtocol)) ?_
  generalize (drawString _).evaluate h = s
  obtain ⟨x, y, xy, a, a'⟩ := held_left (h := h) good caps trees.1.model trees.2.1 (key (some false)) s c.1 files.weights links.1 files.names
  obtain ⟨u, v, uv, b, b'⟩ := held_left (h := h) good caps (trees.1.safeguard _ rfl) (trees.2.2 _ rfl) (key (some true)) s c.2 files.safeguardWeights links.2 files.safeguardNames
  refine (Check.costs_bind a fun ⟨f, k⟩ _ ra => Check.costs_bind b fun ⟨g, k'⟩ _ rb => Check.costs_silent quiet (Protocol.RoundByRound.Regular.silent_string (protocol := m.protocol.toProtocol))
    (Check.costs_bind (a' _ ra) fun model l1 r1 => Check.costs_bind (B' := T "batch") (b' _ rb) fun guard l2 r2 => ?_)).mono ?_
  · refine Check.costs_whole (Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ => Reading.costs_silent quiet (silent_fileHashes _) fun _ => ?_)
    refine Reading.costs_last (start_left good caps (trees.1.batch ..) (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨roots trees.1.model r1 l1, roots (trees.1.safeguard _ rfl) r2 l2⟩, fun e me => ?_⟩) _ _ _) fun _ _ _ => Reading.costs_pure
    obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 me); exact key none k a
  · have two (a b c d e : ℝ≥0∞) : a + (b + (c + (d + e))) = a + c + (b + d) + e := by ring
    exact le_of_eq_of_le (two ..) ((add_le_add (add_le_add xy uv) le_rfl).trans_eq (by simp only [List.map, List.sum_cons, List.sum_nil, add_zero, add_assoc]))
theorem Member.front_walks (m : Member N O V) : Walks ["sample3", "sample3", "sample3"] m.front := fun b g h H good =>
  (Check.costs_bind (Key.walks _ b g h H good) fun _ _ _ => Check.costs_bind (Key.walks _ b g h H good) fun _ _ _ => Key.walks _ b g h H good).mono (by simp)
variable {M : I → Member N O V} {round total fine more Known} (R : Roster M round total fine more Known) {i} (trees : Leafy (M i).protocol)
include R trees
/-- On a roster the labels are the usual ones. -/
theorem Roster.walksAfter {pre} (front : Walks pre (M i).front) (c files links) :
    Walks (pre ++ ["sample", "weights", "sample", "link", "sample2", "safeguard", "sample2", "link2", "batch"]) ((M i).batch c files links) := by
  have a := R.labels i 0 false; have b := R.labels i 0 true
  have := (M i).walks trees (fun s k m => (R.keysAt i s k m).1.1) front c files links
  rwa [show (M i).model.sampleLabel = _ from a.2.1, show (M i).model.label = _ from a.1 false, show (M i).link.label = _ from a.1 true, show (M i).guard.sampleLabel = _ from b.2.1,
    show (M i).guard.label = _ from b.1 false, show (M i).link'.label = _ from b.1 true] at this
end KL.AnyFiles
