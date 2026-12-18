-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WalkNear.lean: the chains of a check, where one-time proof and link start on the same first bytes. After KL/VisitWalk and KL/AnyWalk. -/
import KL.AnyWalk
noncomputable section
namespace KL.Visit
open KL.AnyFiles FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {N M α β : Type} [DecidableEq N] [DecidableEq M] {g : Game.Fn} {h : Hash} {H : Game.Log} {Z : Family N} {T : String → ℝ≥0∞} {first : Bool → Bytes}
/-- A one-time proof or a link starts on these first bytes. -/
def On (first : Bool → Bytes) (l : String) (statement : Bytes) : Prop := ∀ b k, l = label (some (b, some k)) → ∃ r : Bytes, r.length = 66 ∧ statement = first b ++ r
/-- Caps, for such first steps in the log. -/
def CapsOn (Z : Family N) (g : Game.Fn) (H : Game.Log) (first : Bool → Bytes) (T : String → ℝ≥0∞) : Prop :=
  ∀ l statement d L, On first l statement → (firstInput l statement, d) :: L <:+ H → (Z.start g ((firstInput l statement, d) :: L)).errors.sum ≤ T l
def checkLabels := ["sample3", "sample3", "sample3", "sample", "weights", "sample", "link", "sample2", "safeguard", "sample2", "link2", "batch"]
/-- The queries walk the chains of one check. -/
def Paced (x : DeterministicOracleAlgorithm α) : Prop := ∃ first, ∀ (N : Type) [DecidableEq N] (Z : Family N) g h H T, Game.Good Z.X H → CapsOn Z g H first T → Logged h H (Compiler.asks h x) →
  ((Compiler.asks h x).map (Z.weight g H)).sum ≤ (checkLabels.map T).sum
theorem Paced.map {x : DeterministicOracleAlgorithm α} (u : Paced x) (f : α → β) : Paced (x >>= fun y => pure (f y)) := u.imp fun _ u N _ Z g h H T good caps lg => by
  rw [asks_bind, asks_pure, List.append_nil] at lg ⊢; exact u N Z g h H T good caps lg
theorem other {l st} (no : ∀ b k, l ≠ label (some (b, some k))) : On first l st := fun b k e => (no b k e).elim
local notation "W" => Z.weight g H
variable (good : Game.Good Z.X H) (caps : CapsOn Z g H first T)
include good caps
theorem start_on {r : Rounds M α} (trees : r.RegularTrees) {roots} (sh : ∀ x ∈ roots, x.2.1.Regular) {l statement} (on : On first l statement) (file) : Reading.Costs h H W (r.start l statement roots) file (T l) := fun lg => by
  unfold Rounds.start at lg ⊢
  rw [Reading.asked_lift, evaluate_chain, asks_chain] at lg ⊢
  obtain ⟨L, sf⟩ := moment (lg _ List.mem_cons_self)
  refine (add_le_add (zero_add _).ge (run_left good r trees sh rfl (place_eq (g := g) good sf).2.2 (logged_append.1 lg).2)).trans (born_left good sf (use_chainIn ..) (fun p m => ⟨?_, .inl rfl⟩) zero_le)
  rw [Family.born, birth, if_pos (use_chainIn ..), if_pos (by rw [zero_bytes]; exact name_chainIn ..)] at m
  cases m; exact caps _ _ _ _ on sf
variable {S : Type} {part : Committed M S} {b : Bool} (sample : part.sampleLabel = label (some (b, none)))
include sample
theorem unseal_on (root file) : Reading.Costs h H W (part.unseal root) file (T part.sampleLabel) := by
  unfold Committed.unseal
  refine (Reading.costs_bind (B := 0) (fun _ => le_rfl) fun a mid _ d => ?_).mono (zero_add _).le
  refine (Reading.costs_bind (opening_costs good (fun _ => Family.weight_silent _ _ H) (seal_regular part) _ _ _) fun found _ _ d => ?_).mono (zero_add _).le
  refine (Reading.costs_lift (B' := 0) (fun lg => ?_) fun _ => ?_).mono (add_zero _).le
  swap; · exact Reading.costs_guard fun _ _ => show (([] : List Bytes).map _).sum ≤ 0 from le_rfl
  generalize List.take 32 _ = tree at lg ⊢
  have e : Reading.asked h ((sampling M).start part.sampleLabel (tree ++ part.sampleFrame) []) [] = Compiler.asks h (part.point tree) := (does_sampling (part := part) tree []).2
  rw [← e] at lg ⊢; exact start_on good caps (r := sampling M) (fun _ => trivial) (List.forall_mem_nil _) (other (by rw [sample]; cases b <;> decide)) _ lg
theorem firstWith_on (trees : part.RegularTrees) {k} (named : part.label = label (some (b, some k)) ∧ part.configuration = first b ∧ part.publicFiles = []) {more} (sh : ∀ x ∈ more, x.2.1.Regular) (s c file) :
    Check.Costs h H W (Paths.firstWith part more s c file) (T part.sampleLabel + T part.label) := by
  have quiet : ∀ qs, Silent qs → (qs.map W).sum = 0 := fun _ => Family.weight_silent _ _ H
  refine Check.costs_whole (Reading.costs_read fun u _ x _ => Reading.costs_read fun v _ y _ => Reading.costs_read fun w _ z _ => Reading.costs_read fun _ _ _ _ =>
    Reading.costs_silent quiet (silent_commitment _) fun _ => Reading.costs_guard fun _ => Reading.costs_silent quiet (silent_fileHashes part) fun _ => Reading.costs_last ?_ fun _ _ _ => Reading.costs_pure)
  refine Reading.costs_bind (unseal_on good caps sample _ _) fun _ _ _ _ => Reading.costs_last (start_on good caps (trees.2.2 ..)
    (List.forall_mem_cons.2 ⟨trees.1, List.forall_mem_cons.2 ⟨seal_regular part, sh⟩⟩) (fun b' k' e => ?_) _) fun _ _ _ => Reading.costs_hush (HushR.guard' _) quiet
  obtain rfl : b' = b := by rw [named.1] at e; revert e; cases b <;> cases b' <;> cases k <;> cases k' <;> decide
  refine ⟨u ++ (v ++ w), ?_, by rw [named.2.1, List.length_eq_zero_iff.1 ((fileHashes_length part).trans (by rw [named.2.2]; rfl)), List.append_nil, List.append_assoc, List.append_assoc]⟩
  simp [x, y, z]
theorem held_on {link : LinkProof M} (trees : part.RegularTrees) (trees' : (part.via link).RegularTrees) (named : part.label = label (some (b, some false)) ∧ part.configuration = first b ∧ part.publicFiles = []) (named' : link.label = label (some (b, some true)))
    {K : Option (Key M)} (key : ∀ k ∈ K, k.shape.Regular) (s c setup later names) : ∃ x y, x + y ≤ T part.sampleLabel + T part.label + (T part.sampleLabel + T link.label) ∧ Check.Costs h H W (Paths.Once.resolve part link (heldBy part link K) s c setup later) x ∧
    ∀ {f kept q} s', Check.Does h (Paths.Once.resolve part link (heldBy part link K) s c setup later) (f, kept) q → Check.Costs h H W (part.check s' c f names kept) y := by
  have quiet : ∀ qs, Silent qs → (qs.map W).sum = 0 := fun _ => Family.weight_silent _ _ H
  have one s c f : Check.Costs h H W (part.first s c f none) (T part.sampleLabel + T part.label) := firstWith_on good caps sample trees named (List.forall_mem_nil _) s c f
  have two s c f : Check.Costs h H W ((part.via link).first s c f none) (T part.sampleLabel + T link.label) := firstWith_on (part := part.via link) good caps sample trees' ⟨named', named.2⟩ (List.forall_mem_nil _) s c f
  rcases K with _ | k
  · refine ⟨if later.isSome then T part.sampleLabel + T part.label + (T part.sampleLabel + T link.label) else 0, if later.isSome then 0 else T part.sampleLabel + T part.label, by cases later <;> simp, guard_costs ?_, fun {f kept q} s r => ?_⟩
    · cases later; · exact fun _ => le_rfl
      exact guard_costs (Check.costs_bind (one _ _ _) fun _ _ _ => Check.costs_last (two _ _ _) fun _ _ => Check.costs_silent quiet (silent_keep _) fun _ => le_rfl)
    obtain ⟨_, _, _, -, r, -⟩ := Check.does_bind.1 r
    cases later
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Check.does_pure.1 r).1
      exact Check.costs_last (one s c f) fun r _ => second_costs quiet c names r
    · simp only [Check.does_bind, Check.does_pure, Prod.mk.injEq] at r
      obtain ⟨_, _, _, -, ⟨_, _, _, -, ⟨_, _, _, -, ⟨_, _, _, -, ⟨⟨-, rfl⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := r
      exact kept_costs quiet s c f names _
  refine ⟨_, 0, (add_zero _).le, guard_costs (Check.costs_bind (B := T part.sampleLabel + T part.label) (firstWith_on good caps sample trees named (List.forall_mem_singleton.2 (key k rfl)) _ _ _) fun _ _ _ => ?_), fun s' r => ?_⟩
  · have last (f) : Check.Costs h H W (liftM (part.keep c f) >>= fun d => pure (f, some d)) 0 := Check.costs_silent quiet (silent_keep _) fun _ => le_rfl
    cases later; · exact (last _).mono zero_le
    exact guard_costs (Check.costs_last (two _ _ _) fun _ _ => last _)
  · obtain ⟨_, rfl⟩ := under_kept (part := part) r; exact kept_costs (part := part) quiet _ _ _ _ _
omit sample in
theorem key_on (k : Option (Key M)) : Check.Costs h H W (k.elim (pure ()) Key.check) (T "sample3") := by
  have quiet : ∀ qs, Silent qs → (qs.map W).sum = 0 := fun _ => Family.weight_silent _ _ H
  obtain _ | k := k; · exact fun _ => zero_le
  have hush {u} (a : u = 7 ∨ u = 9) (x) : Silent (Compiler.asks h (Compiler.hash (tagged u x))) := fun y m => by
    rw [asks_hash, List.mem_singleton] at m; rw [m, use_tagged (by omega)]; omega
  refine guard_costs' fun l => Check.costs_silent quiet (hush (.inr rfl) _) (Check.costs_silent quiet (hush (.inl rfl) _) (Check.costs_last (fun lg => ?_) fun _ _ _ => by unfold guard; split <;> exact le_rfl))
  have a : Reading.asked h ((sampling M).start "sample3" (k.root ++ k.frame) []) [] = Check.asked h (liftM (k.part.point k.root)) :=
    (does_sampling (part := k.part) k.root []).2.trans (Check.does_liftM.2 ⟨rfl, rfl⟩).2.symm
  rw [← a] at lg ⊢
  exact start_on good caps (r := sampling M) (fun _ => trivial) (List.forall_mem_nil _) (other (by decide)) _ lg
omit good caps sample
/-- **A member's check** walks one chain for each label, on its own first bytes. -/
theorem walks_on {O V I : Type} {A : I → AnyFiles.Member M O V} {round total fine more Known} (R : Roster A round total fine more Known) {i} (trees : Leafy (A i).protocol) (c files links) (good : Game.Good Z.X H)
    (caps : CapsOn Z g H (bif · then (A i).guard.configuration else (A i).model.configuration) T) : Check.Costs h H W ((A i).batch c files links) (checkLabels.map T).sum := by
  have p := R.labels i 0 false; have q := R.labels i 0 true; have key s k m := (R.keysAt i s k m).1.1
  rw [AnyFiles.Member.batch_eq]
  unfold AnyFiles.Member.inner AnyFiles.Member.resolve Paths.resolve
  simp only [bind_assoc, pure_bind]
  refine (Check.costs_bind (B' := (checkLabels.drop 3 |>.map T).sum) (Check.costs_bind (key_on good caps _) fun _ _ _ => Check.costs_bind (key_on good caps _) fun _ _ _ => key_on good caps _) fun _ _ _ => ?_).mono (by simp [checkLabels, add_assoc])
  have quiet : ∀ qs, Silent qs → (qs.map W).sum = 0 := fun _ => Family.weight_silent _ _ H
  have roots {S : Type} {part : Committed M S} (t : part.RegularTrees) {s c f names kept link q} (r : Check.Does h (part.check s c f names kept) link q) (l : Logged h H q) : ∀ e ∈ link.roots, e.2.1.Regular := by
    obtain ⟨_, _, _, _, -, e, -⟩ := (check_form ⟨Z.X, 0, fun _ _ => ⟨Unit, fun _ => True, .reject, [], []⟩, fun _ _ _ => rfl⟩ good r l).2
    rw [e]; exact List.forall_mem_singleton.2 t.2.1
  refine Check.costs_silent quiet (Protocol.RoundByRound.Regular.silent_string (protocol := (A i).protocol.toProtocol)) ?_
  generalize (drawString _).evaluate h = s
  obtain ⟨x, y, xy, a, a'⟩ := held_on (h := h) (b := false) (part := (A i).model) (link := (A i).link) good caps p.2.1 trees.1.model trees.2.1 ⟨p.1 false, rfl, p.2.2⟩ (p.1 true) (key (some false)) s c.1 files.weights links.1 files.names
  obtain ⟨u, v, uv, b, b'⟩ := held_on (h := h) (b := true) (part := (A i).guard) (link := (A i).link') good caps q.2.1 (trees.1.safeguard _ rfl) (trees.2.2 _ rfl) ⟨q.1 false, rfl, q.2.2⟩ (q.1 true) (key (some true)) s c.2 files.safeguardWeights links.2 files.safeguardNames
  rw [show (A i).model.sampleLabel = _ from p.2.1, show (A i).model.label = _ from p.1 false, show (A i).link.label = _ from p.1 true] at xy
  rw [show (A i).guard.sampleLabel = _ from q.2.1, show (A i).guard.label = _ from q.1 false, show (A i).link'.label = _ from q.1 true] at uv
  refine (Check.costs_bind a fun ⟨f, k⟩ _ ra => Check.costs_bind b fun ⟨g, k'⟩ _ rb => Check.costs_silent quiet (Protocol.RoundByRound.Regular.silent_string (protocol := (A i).protocol.toProtocol))
    (Check.costs_bind (a' _ ra) fun model l1 r1 => Check.costs_bind (B' := T "batch") (b' _ rb) fun guard l2 r2 => ?_)).mono ?_
  · refine Check.costs_whole (Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ => Reading.costs_silent quiet (silent_fileHashes _) fun _ => ?_)
    refine Reading.costs_last (start_on good caps (trees.1.batch ..) (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨roots trees.1.model r1 l1, roots (trees.1.safeguard _ rfl) r2 l2⟩, fun e me => ?_⟩) (other (by decide)) _) fun _ _ _ => Reading.costs_pure
    obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 me); exact key none k a
  · have two (a b c d e : ℝ≥0∞) : a + (b + (c + (d + e))) = a + c + (b + d) + e := by ring
    exact le_of_eq_of_le (two ..) ((add_le_add (add_le_add xy uv) le_rfl).trans_eq (by simp only [checkLabels, label, List.drop, List.map, List.sum_cons, List.sum_nil, add_zero, add_assoc]))
end KL.Visit
