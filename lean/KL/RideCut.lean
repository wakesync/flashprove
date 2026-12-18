-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideCut.lean: one rider at a hash function: its files, and those cut from the wider proof, are those of one program with three marked steps. -/
import KL.RideHides
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Ride
open VerifiableInference Counted
attribute [-simp] evaluate_hash
section
variable {Name Name' Secret β γ : Type} [DecidableEq Name] [DecidableEq Name'] (h : Hash)
/-- Under other names, among more trees and behind another file, an attempt is dropped in both or writes the same bytes. -/
theorem tidy_piece {f : Name → Name'} (inj : Function.Injective f) {bad : γ → Prop} {k : β × Bool → Strategy Name' γ} (drops : ∀ r, ¬ r.2 → (k r).Always bad) {name} {s : Strategy Name (β × Bool)} :
    s.Tidy name → ∀ (t trees) (trees' : List (Name' × Tree)) (file file'), (∀ a ∉ name, trees'.lookup (f a) = trees.lookup a) →
    let w := (s.walk t trees file).evaluate h
    let w' := (((s.rename f).andThen k).walk t trees' file').evaluate h
    (¬ w.2.1.2 ∧ bad w'.2.1) ∨ ∃ more sent, w.1 = file ++ more ∧ (∀ e ∈ sent, ∃ a, e.1 = f a) ∧ w' = ((k w.2.1).walk w.2.2 (sent ++ trees') (file' ++ more)).evaluate h := by
  induction s with
  | done result => exact fun _ t _ _ file file' _ => .inr ⟨[], [], (List.append_nil _).symm, nofun, by rw [List.append_nil]; rfl⟩
  | message bytes next ih =>
    exact fun a t trees trees' file file' same => (ih a _ trees trees' _ _ same).imp_right fun ⟨w, sent, e, new, r⟩ => ⟨bytes ++ w, sent, e.trans (List.append_assoc ..), new, r.trans (by rw [List.append_assoc]; rfl)⟩
  | oracle n shape leaves next ih =>
    intro a t trees trees' file file' same
    simp only [Strategy.rename, Strategy.andThen, Strategy.walk, evaluate_bind]
    generalize (shape.build leaves).evaluate h = tree
    refine (ih a _ ((n, tree) :: trees) ((f n, tree) :: trees') _ _ fun x m => ?_).imp_right fun ⟨w, sent, e, new, r⟩ =>
      ⟨tree.root ++ w, sent ++ [(f n, tree)], e.trans (List.append_assoc ..), List.forall_mem_append.2 ⟨new, List.forall_mem_singleton.2 ⟨n, rfl⟩⟩, r.trans (by simp only [List.append_assoc, List.singleton_append])⟩
    by_cases c : x = n
    · subst c; simp
    · rw [List.lookup_cons, List.lookup_cons, beq_eq_false_iff_ne.2 c, beq_eq_false_iff_ne.2 (inj.ne c)]
      exact same x m
  | coins _ _ ih | draw _ _ ih =>
    intro a t trees trees' file file' same
    simp only [Strategy.rename, Strategy.andThen, Strategy.walk, evaluate_bind]
    exact ih _ (a _) _ trees trees' _ _ same
  | answer names places marked next ih =>
    intro a t trees trees' file file' same
    have e : (names.map f).filterMap (trees'.lookup ·) = names.filterMap (trees.lookup ·) := by
      rw [List.filterMap_map]
      exact List.filterMap_congr fun x m => same x fun e => a.1 x e m
    simp only [Strategy.rename, Strategy.andThen, Strategy.walk, evaluate_bind, e]
    exact (ih a.2 _ trees trees' _ _ same).imp_right fun ⟨w, sent, e, new, r⟩ => ⟨_ ++ w, sent, e.trans (List.append_assoc ..), new, r.trans (by rw [List.append_assoc])⟩
  | work bits next ih =>
    intro a t trees trees' file file' same
    simp only [Strategy.rename, Strategy.andThen, Strategy.walk, evaluate_bind]
    generalize t.flush.evaluate h = t
    cases e : (search bits t.state (2 ^ (bits + 9)) 0).evaluate h with
    | none => exact .inl ⟨always_walk h a.1 _ _ _, always_walk h (always_then drops a.1) ..⟩
    | some v =>
      simp only [Option.getD_some, Option.isSome_some, reduceCtorEq, false_and, if_false, List.append_nil]
      exact (ih true a.2 _ trees trees' _ _ same).imp_right fun ⟨w, sent, e, new, r⟩ => ⟨_ ++ w, sent, e.trans (List.append_assoc ..), new, r.trans (by rw [List.append_assoc])⟩
theorem tidy_at {f : Name → Name'} {k : β × Bool → Strategy Name' (γ × Bool)} {name} {s : Strategy Name (β × Bool)} {t trees trees' file file' w y}
    (hy : (((s.rename f).andThen k).walk t trees' file').evaluate h = y) (hw : (s.walk t trees file).evaluate h = w) (inj : Function.Injective f) (drops : ∀ r, ¬ r.2 → (k r).Always (¬ ·.2)) (tidy : s.Tidy name)
    (same : ∀ a ∉ name, trees'.lookup (f a) = trees.lookup a) :
    (¬ w.2.1.2 ∧ ¬ y.2.1.2) ∨ ∃ more sent, w.1 = file ++ more ∧ (∀ e ∈ sent, ∃ a, e.1 = f a) ∧ ((k w.2.1).walk w.2.2 (sent ++ trees') (file' ++ more)).evaluate h = y :=
  hy ▸ hw ▸ (tidy_piece h inj drops tidy t trees trees' file file' same).imp_right fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e.symm⟩
theorem seal_built (part : Committed Name Secret) {salt content : Bytes} (ls : salt.length = 32) : let tree := (part.sealShape.build fun _ => (salt, content)).evaluate h
    tree.opening [0] = salt ++ content ∧ tree.root = (part.sealShape.rule.hash 0 salt content).evaluate h := by
  have c : ¬part.sealShape.InFours := fun c => by simpa [Committed.sealShape] using c.1
  have one : part.sealShape.leaves = 1 := rfl
  have s : part.sealShape.rule.saltLength = 32 := rfl
  simp [TreeShape.build, c, one, s, levels, levelsAbove, top, neighbours, List.take_of_length_le ls.le]
theorem levels_one (d : Bytes) : levels [d] = pure [[d]] := by simp [levels, levelsAbove]
/-- A release of one copy. -/
theorem release_one (part : Committed Name Secret) (one : part.copies = 1) (s prover) : let a := (part.release s prover).evaluate h
    a.statement 1 = statementOf part.indexLength a.commitment a.weightsFile (a.namesFile 1) ∧ ∃ tree, a.trees 1 = [(part.copy.1, tree)] := by
  simp only [Committed.release, one, List.range_one, List.mapM_cons, List.mapM_nil, evaluate_bind, evaluate_pure, levels_one, neighbours, List.append_nil]
  exact ⟨rfl, _, rfl⟩
theorem few_of_then {α : Type} {f : α → DeterministicOracleAlgorithm β} {Q} : ∀ {x : DeterministicOracleAlgorithm α} {q : ℕ}, FewAlg (x.bind f) q Q → FewAlg x q Any
  | .done _, _, _ => trivial
  | .query _ _, _, b => ⟨b.1, fun d => few_of_then (b.2 d)⟩
theorem few_walk {r : Rounds Name β} {t roots} {q : ℕ} (b : Few (r.run t roots) q Any) : Few (r.walk t roots) q Any := fun file => by
  have := b file
  rw [Rounds.run_eq_walk] at this
  exact FewAlg.mono (fun _ _ _ _ => trivial) (few_of_then this) le_rfl
theorem few_salted {s : Strategy Name β} {n} (b : ∀ t trees file, Few (s.run t trees file) n Any) (σ t trees file) : Few ((s.salted σ).walk t trees file) n Any := by
  have := (SameQueries.run s σ t trees trees file file).few (b ..)
  rw [Strategy.run_eq_walk] at this
  exact few_of_then this
theorem few_sealing (a b s) : Few (sealing a b s) 5 Any :=
  step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
theorem few_statement (a b c d) : Few (statementOf a b c d) 2 Any := step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => done trivial) (by omega)) (by omega)
theorem few_commitment (part : Committed Name Secret) (none : part.publicFiles = []) (root) : Few (part.commitment root) 1 Any := by
  simp only [Committed.commitment, Committed.fileHashes, none, List.mapM_nil, pure_bind]; exact few_digest _
theorem few_seal (part : Committed Name Secret) (leaf) : Few (part.sealShape.build leaf) 1 Any := by
  have c : ¬part.sealShape.InFours := fun c => by simpa [Committed.sealShape] using c.1
  simp only [TreeShape.build, c, show part.sealShape.leaves = 1 from rfl, List.range_one, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, if_false, levels_one]
  exact step (few_hash _) (fun _ _ => done trivial) le_rfl
variable {h} {ok} (lets : Lets ok)
include lets
theorem only_sealing (a b s) : Only h ok (sealing a b s) :=
  (only_tagged lets 23 _).bind ((only_tagged lets 6 _).bind ((only_tagged lets 26 _).bind ((only_tagged lets 24 _).bind ((only_tagged lets 22 _).bind (only_pure _)))))
theorem only_statement (a b c d) : Only h ok (statementOf a b c d) := (only_tagged lets 9 _).bind ((only_tagged lets 9 _).bind (only_pure _))
theorem only_files (files : List Bytes) : Only h ok (do pure (← files.mapM fun file => hash (tagged 9 file)).flatten : DeterministicOracleAlgorithm Bytes) :=
  (only_mapM fun _ _ => only_tagged lets 9 _).bind (only_pure _)
theorem only_string (pieces) : Only h ok (drawString pieces) := only_mapM fun _ _ => only_tagged lets 11 _
theorem only_commitment (part : Committed Name Secret) (root) : Only h ok (part.commitment root) :=
  (only_files lets _).bind fun _ m => List.mem_singleton.1 m ▸ lets.use 7 (by decide) (by decide) _
omit lets in
theorem even_salted {shape : TreeShape} (salted : shape.rule.saltLength ≠ 0) (leaves) : shape.EvenAt leaves := fun e => absurd (by rw [e]; rfl) salted
end
namespace Rider
variable {N Secrets Randomness : Type} [DecidableEq N] (R : Rider N Secrets Randomness) (x : Secrets) (r : Randomness) (w : R.Own) (s : List Bytes)
/-- First attempts alone, with the steps of the wider proof between them. -/
def plan (data : Bytes × Bytes) (said : Bytes) (tree : List (N × Tree)) (start : Transcript) : Marked (Made × Bool) := do
  let anchor ← R.part.anchor.2.build (R.anchor x w s)
  let before ← start.absorb "root" anchor.root
  let after ← newState ⟨chainInput zeros R.part.sampleLabel (anchor.root ++ R.part.sampleFrame), before.state, []⟩
  let point ← (Cell.coin 0).value after.state
  let copy ← R.part.copy.2.build ((R.root x w).copy (R.pick s) 1)
  let before' ← after.absorb "root" copy.root
  let sealed ← R.part.sealShape.build fun _ => ((R.answer x w s point).1, anchor.root ++ point ++ (R.answer x w s point).2)
  let c ← R.part.commitment sealed.root
  let above ← hash (tagged 21 copy.root)
  let after' ← newState ⟨chainInput zeros R.part.label (R.part.configuration ++ ([0, 0] ++ sealed.root ++ above)), before'.state, (R.answer x w s point).1 ++ (R.answer x w s point).2⟩
  let one ← (Strategy.answer [R.part.sealName] [0] false (R.first x w s point)).walk after' [(R.part.anchor.1, anchor), (R.part.sealName, sealed)] []
  let weights := [0, 0] ++ sealed.root ++ above ++ one.2.1.1.1 ++ one.1
  let names := littleEndian 4 1 ++ copy.root ++ one.2.1.1.2 1
  let slot ← sealing R.head R.text (R.seat x w)
  let own ← statementOf R.part.indexLength c weights names
  let next := R.tries x r w s (one.2.1.1.1, one.2.1.1.2 1) data false
  let last ← newState ⟨chainInput zeros R.label (R.stated own said slot.1 next.1), one.2.2.state, one.2.2.pending ++ (told (R.seat x w) ++ next.1)⟩
  let trees := R.order [(R.part.copy.1, copy)] tree
  let two ← next.2.walk last (trees.1 ++ trees.2) []
  pure ((c, [weights, names, next.1 ++ slot.1 ++ zeros ++ two.1, slot.2.1, slot.2.2]), one.2.1.2 && two.2.1.2)
variable {R} {Valid copies moves asks} (form : R.Form Valid copies moves asks) (h : Hash)
include form
theorem plan_real (shared : Release N) (start i) : let o := ((R.plan x r w s (shared.data 1) ((shared.statement 1).evaluate h) (shared.trees 1) start).asking realInput i).evaluate h
    o.1.2 → (R.make x r w s shared).evaluate h = o.1.1 := by
  simp only [plan, asking_lift, asking_state, asking_pure, evaluate_bind, evaluate_pure, evaluate_query, Bool.and_eq_true]
  rintro ⟨a, b⟩
  simp only [make, Committed.release, Committed.point, Committed.fileHashes, form.plain.1, form.plain.2.1, List.range_one, List.mapM_cons, List.mapM_nil, evaluate_bind, evaluate_pure, levels_one, neighbours,
    Attempts.write, Strategy.evaluate_run, evaluate_chain', List.flatten_nil, List.append_nil, top, List.getLastD, List.getLast_singleton, List.headD_cons, statementOf] at a b ⊢
  simp only [← List.append_assoc] at a b ⊢
  erw [if_neg fun c => c.2 a]
  simp only [evaluate_pure]
  erw [if_neg fun c => c.2 b]
  rfl
theorem plan_marks {ok} (lets : Lets ok) (data said tree start labels i) (l : start.state.length = 32) : let p := (R.plan x r w s data said tree start).given labels i
    Only h ok p ∧ ∃ a b c, (p.evaluate h).2 = [a, b, c] ∧ R.Opens 0 a.real ∧ R.Opens 1 b.real ∧ R.Opens 2 c.real := by
  obtain ⟨_, _, _, -, one⟩ := form.once; obtain ⟨_, -, two⟩ := form.batch
  simp only [plan, given_lift, given_state, given_pure, only_bind, evaluate_bind, evaluate_pure]
  have d := fun z => length_digestBytes (labels z)
  refine ⟨⟨only_build lets (even_salted (form.words x w.1.1.1 s).1.1 _), (only_absorb lets l _ _).1, ⟨only_value lets _ _, only_build lets (even_salted (form.words x w.1.1.1 s).2.1 _), (only_absorb lets (d _) _ _).1,
    only_build lets (even_salted (by simp [Committed.sealShape, LeafRule.saltLength]) _), only_commitment lets _ _, only_tagged lets 21 _,
    ⟨(only_walk lets _ (by exact (one ..).1.even.salted _) _ _ _ (d _)).1, only_sealing lets _ _ _, only_statement lets _ _ _ _, ⟨(only_walk lets _ (by exact (two ..).2.even.salted _) _ _ _ (d _)).1, only_pure _⟩, only_pure _⟩, only_pure _⟩, only_pure _⟩,
    _, _, _, rfl, ⟨_, TreeShape.length_root .., rfl⟩, ⟨_, rfl⟩, _, rfl⟩
theorem plan_few (data said tree start labels i) : Few ((R.plan x r w s data said tree start).given labels i) (4 * asks + 16) Any := by
  obtain ⟨_, _, _, -, one⟩ := form.once; obtain ⟨_, -, two⟩ := form.batch
  simp only [plan, given_lift, given_state, given_pure, bind_assoc, pure_bind, Strategy.walk, Bool.false_eq_true, if_false]
  refine step (form.builds _).1 (fun _ _ => step (few_absorb ..) (fun _ _ => step (few_cell ..) (fun _ _ => step (form.builds _).2 (fun _ _ => step (few_absorb ..) (fun _ _ => step (few_seal ..) (fun _ _ =>
    step (few_commitment _ form.plain.2.1 _) (fun _ _ => step (few_hash _) (fun _ _ => step (few_flush _) (fun _ _ => step (few_salted (one ..).1.asks ..) (fun _ _ => step (few_sealing ..) (fun _ _ =>
    step (few_statement ..) (fun _ _ => step (few_salted (two ..).2.asks ..) (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals omega
theorem cut_few (said start) : Few (R.cut s said start) (asks + 18) Any := by
  have get : Few (get : Reading Bytes) 0 Any := fun _ => done (m := Check) trivial
  have put (b : Bytes) : Few (set b : Reading PUnit) 0 Any := fun _ => done (m := Check) trivial
  refine step (few_read _) (fun _ _ => step (liftR (few_absorb ..)) (fun _ _ => step (few_read _) (fun _ _ => step (liftR (few_chain ..)) (fun _ _ => step (liftR (few_cell ..)) (fun _ _ =>
    step (few_read _) (fun _ _ => step (liftR (few_absorb ..)) (fun _ _ => step (few_read _) (fun _ _ => step (few_read _) (fun _ _ => step (few_read _) (fun _ _ => step (liftR (few_chain ..)) (fun _ _ =>
    step (liftR (few_hash _)) (fun _ _ => step (liftR (few_commitment _ form.plain.2.1 _)) (fun _ _ => step (liftR (few_hash _)) (fun _ _ => step get (fun _ _ => step (put _) (fun _ _ =>
    step (few_walk (form.check _ _ _ _)) (fun _ _ => step get (fun _ _ => step (few_read _) (fun _ _ => step (few_read _) (fun _ _ => step (few_read _) (fun _ _ => step (few_read _) (fun _ _ =>
    step (few_read _) (fun _ _ => step (few_read _) (fun _ _ => step (few_read _) (fun _ _ => step (few_read _) (fun _ _ => step (few_read _) (fun _ _ => step (liftR (few_sealing ..)) (fun _ _ =>
    step (liftR (few_statement ..)) (fun _ _ => step get (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals omega
theorem plan_wide (valid : Valid x) (σ : ∀ i, (w.1.2 i).length = 32) (σ' : ∀ i, (w.2 i).length = if i.1 = 0 then 40 else 32) {G g : ℕ → Bytes} {i} (same : ∀ c < 3, G (i + c) = g c ∧ (g c).length = 32)
    (data said start A B) : let o := ((R.plan x r w s data said [R.shared ((copies.1.1, A), (copies.2.1, B))] start).asking (hiddenAt G) i).evaluate h
    let y := ((R.wide x r w s g data).run start [(copies.1.1, A), (copies.2.1, B)] []).evaluate h
    o.2.length = 3 ∧ (¬ o.1.2 ∧ ¬ y.2.2 ∨ o.1.2 ∧ y.2.2 ∧ ∃ rest, Reading.at h (R.cut s said start) y.1 = some ((o.1.1, redirects G o.2 i), rest)) := by
  obtain ⟨_, _, _, -, one⟩ := form.once; obtain ⟨_, -, two⟩ := form.batch
  obtain ⟨e₀, l₀⟩ := same 0 (by omega); obtain ⟨e₁, l₁⟩ := same 1 (by omega); obtain ⟨e₂, l₂⟩ := same 2 (by omega)
  have some (a : Bytes) {b : Bytes} (l : b.length = 32) : a ++ b ≠ [] := fun e => by have := congrArg List.length e; simp [l] at this
  simp only [plan, asking_lift, asking_state, asking_pure, evaluate_bind, evaluate_pure, evaluate_query, Strategy.evaluate_run, redirects, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    Mark.hidden, Nat.add_assoc, Nat.reduceAdd, e₁, e₂, show G i = g 0 from e₀]
  refine ⟨rfl, ?_⟩
  generalize hy : ((R.wide x r w s g data).walk start [(copies.1.1, A), (copies.2.1, B)] []).evaluate h = y
  simp only [wide, Strategy.walk, evaluate_bind, absorb_pending, flush_pending h ⟨_, _, _⟩ (some _ l₀), flush_pending h ⟨_, _, _⟩ (some _ l₁), Bool.false_eq_true, if_false, ← List.append_assoc,
    List.range_one, List.mapM_cons, List.mapM_nil, evaluate_pure, List.headD_cons, Nat.add_zero, List.filterMap_nil, List.flatMap_nil, List.append_nil] at hy
  simp only [List.nil_append, show ∀ a b c, Transcript.absorb ⟨a, 0 + 1, []⟩ b c = Transcript.absorb ⟨a, 0, []⟩ b c from fun _ _ _ => rfl] at hy ⊢
  generalize ha : (R.part.anchor.2.build (R.anchor x w s)).evaluate h = anchor at hy ⊢
  have la : anchor.root.length = 32 := ha ▸ TreeShape.length_root ..
  generalize hb : (start.absorb "root" anchor.root).evaluate h = b at hy ⊢
  generalize hs : digestBytes (h (chainInput b.state "m" (g 0))) = state at hy ⊢
  generalize hp : ((Cell.coin 0).value state).evaluate h = point at hy ⊢
  have lp : point.length = 32 := hp ▸ length_hash h _
  obtain ⟨lw, accepts⟩ := form.accepts x w s anchor.root point valid σ la lp
  have ls : (R.answer x w s point).1.length = 32 := σ _
  generalize R.answer x w s point = answer at hy lw ls accepts ⊢
  obtain ⟨opens, root⟩ := seal_built h R.part (content := anchor.root ++ point ++ answer.2) ls
  have lc := TreeShape.length_root h R.part.copy.2 ((R.root x w).copy (R.pick s) 1)
  generalize (R.part.copy.2.build ((R.root x w).copy (R.pick s) 1)).evaluate h = copy at hy lc ⊢
  generalize hb' : (Transcript.absorb { state } "root" copy.root).evaluate h = b' at hy ⊢
  generalize hs' : digestBytes (h (chainInput b'.state "m" (answer.1 ++ answer.2 ++ g 1))) = state' at hy ⊢
  have whole := accepts.walk_after h { state := state' }
  simp only [treesOf, rootsOf, List.map_cons, List.map_nil, ha] at whole
  generalize (R.part.sealShape.build fun _ => (answer.1, anchor.root ++ point ++ answer.2)).evaluate h = sealed at whole opens root ⊢
  have behind : (Strategy.answer [R.part.sealName] [0] false (R.first x w s point)).walk { state := state' } [(R.part.anchor.1, anchor), (R.part.sealName, sealed)] [] =
      (R.first x w s point).walk { state := state' } [(R.part.anchor.1, anchor), (R.part.sealName, sealed)] (answer.1 ++ (anchor.root ++ point ++ answer.2)) := by
    simp [Strategy.walk, Transcript.flush, List.lookup, beq_false_of_ne form.plain.2.2, opens]
  generalize hu : ((Strategy.answer [R.part.sealName] [0] false (R.first x w s point)).walk { state := state' } [(R.part.anchor.1, anchor), (R.part.sealName, sealed)] []).evaluate h = u
  obtain ⟨no, bad⟩ | ⟨more, sent, wrote, new, hy⟩ := tidy_at h hy (behind ▸ hu) form.names.1 (fun z no => by exact always_then' (fun _ => by simp [Strategy.Always, no]) _)
    ((one ..).1.tidy.salted _) fun a ne => (look_once form copy anchor A B a).trans (by simp [List.lookup_cons, beq_false_of_ne fun e : a = R.part.sealName => ne (e ▸ rfl)])
  · exact .inl ⟨by simp [no], bad⟩
  simp only [Strategy.walk, evaluate_bind, flush_pending h ⟨_, _, _⟩ (some _ l₂), Bool.false_eq_true, if_false, ← List.append_assoc, List.filterMap_nil, List.flatMap_nil, List.append_nil] at hy
  have lo : (R.tries x r w s (u.2.1.1.1, u.2.1.1.2 1) data false).1.length = 2 := (two ..).1
  have tidy : (R.tries x r w s (u.2.1.1.1, u.2.1.1.2 1) data false).2.Tidy none := (two ..).2.tidy.salted _
  generalize R.tries x r w s (u.2.1.1.1, u.2.1.1.2 1) data false = next at hy lo tidy ⊢
  rw [List.append_assoc u.2.2.pending] at hy
  generalize hv : (next.2.walk _ _ []).evaluate h = v
  obtain ⟨no, bad⟩ | ⟨more', _, wrote', -, rfl⟩ := tidy_at h hy hv form.names.2.1 (fun z no => by simp [Strategy.Always, no]) tidy fun a _ =>
    (lookup_past fun e m q => by obtain ⟨z, e'⟩ := new e m; exact form.names.2.2.1 _ _ (e'.symm.trans q)).trans ((look_later form copy anchor A B a).trans (by simp only [order]; cases R.front <;> rfl))
  · exact .inl ⟨by simp [no], bad⟩
  refine (em' _).imp (fun no => ⟨no, no⟩) fun yes => ⟨yes, yes, more', ?_⟩
  obtain drop | ⟨index, all, result, last, ⟨e, li, none⟩, walked, reads⟩ := whole
  · exact absurd (Bool.and_eq_true_iff.1 yes).1 (hu ▸ drop [])
  obtain rfl : u = (all, result, last) := hu.symm.trans (walked [])
  obtain rfl : all = _ := wrote
  have get {α : Type} (f : Bytes → Reading α) (file) : Reading.at h (get >>= f) file = Reading.at h (f file) file := rfl
  have set {α : Type} (f : PUnit → Reading α) (b file : Bytes) : Reading.at h (set b >>= f) file = Reading.at h (f ⟨⟩) b := rfl
  have rd {α : Type} {n} {a : Bytes} (l : a.length = n) (f : Bytes → Reading α) (rest) : Reading.at h (read n >>= f) (a ++ rest) = Reading.at h (f a) rest := by
    rw [Reading.at_bind, Reading.at_read_append h l]; rfl
  have lf {α β : Type} (a : DeterministicOracleAlgorithm β) (f : β → Reading α) (file) : Reading.at h (liftM a >>= f) file = Reading.at h (f (a.evaluate h)) file := by
    rw [Reading.at_bind, Reading.at_liftM]; rfl
  have take (a b : Bytes) : (a ++ b).take ((a ++ b).length - b.length) = a := List.take_left' (by simp)
  have take := take (answer.1 ++ (anchor.root ++ point ++ answer.2) ++ more)
  obtain ⟨m₀, m₁, m₂⟩ := form.lengths x w.1.1.2
  simp only [List.append_assoc] at reads take root hs'
  simp only [Strategy.walk, evaluate_pure, told, seat, List.append_assoc]
  as_aux_lemma =>
  rw [cut, rd la, lf, hb, rd l₀, lf, evaluate_chain', hs, lf, hp, rd lc, lf, hb', rd ls, rd lw, rd l₁, lf, evaluate_chain', lf, lf, lf, get]
  simp only [List.append_assoc, hs', ← root]
  rw [set, Reading.at_bind, reads, Option.bind_some]
  dsimp only
  rw [get, take, rd (n := 40) (σ' (0, _)), rd (n := 40) (σ' (0, _)), rd (n := 32) (σ' (1, _)), rd (n := 32) (σ' (1, _)), rd m₀, rd m₁, rd m₂, rd lo, rd l₂, lf, lf, get, Reading.at_pure]
  simp only [told, e, none, wrote', List.append_nil, List.nil_append, List.append_assoc]
end Rider
end FlashProve.Compiler.Ride
