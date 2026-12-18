-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideTop.lean: the service with roots has zero knowledge. -/
import KL.RideCut
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Ride
open VerifiableInference Counted Prob HashCore HashCore.ZK
open HashCore.Hide.Twin2 (drawList_fresh lawOf_then)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
section
variable {Name Secret W S V α : Type} [DecidableEq Name] {h : Hash} {ok} (lets : Lets ok)
include lets
theorem only_write {attempts : Attempts Name α} (even : ∀ second, (attempts second).2.EvenLeaves) {label} {statement : Bytes → Bytes} (first : ∀ o, ok (chainInput zeros label (statement o))) (trees) :
    Only h ok (attempts.write true label statement trees) := by
  have one (second : Bool) : Only h ok (chain zeros label (statement (attempts second).1) >>= fun t => (attempts second).2.run t trees [] >>= fun r => pure ((attempts second).1, r)) := by
    refine (only_chain (first _)).1.bind (Only.bind ?_ (only_pure _))
    rw [Strategy.run_eq_walk]
    exact (only_walk lets _ (even _) _ _ _ (only_chain (first _)).2).1.bind (only_pure _)
  refine (one false).bind ?_
  split
  exacts [one true, only_pure _]
def Calm (h : Hash) (ok : BitString → Prop) (x : DA (Release Name)) : Prop := Only h ok x ∧ ∀ copy, Only h ok ((x.evaluate h).statement copy)
theorem only_release (part : Committed Name Secret) (s) (prover : part.Prover) (a : part.anchor.2.rule.saltLength ≠ 0) (b : part.copy.2.rule.saltLength ≠ 0) (even : ∀ a b second, (prover.attempts s a b second).2.EvenLeaves)
    (first : ∀ d, ok (chainInput zeros part.label (part.configuration ++ d)) ∧ (d.length = 32 → ok (chainInput zeros part.sampleLabel (d ++ part.sampleFrame)))) : Calm h ok (part.release s prover) := by
  refine ⟨(only_build lets (even_salted a _)).bind ((only_mapM fun _ _ => only_build lets (even_salted b _)).bind ((only_mapM fun _ _ => only_tagged lets 21 _).bind
    ((only_levelsAbove lets _ _ (by simp)).bind (((only_chain ((first _).2 (TreeShape.length_root ..))).1.bind (only_value lets _ _)).bind ((only_build lets (even_salted (by simp [Committed.sealShape, LeafRule.saltLength]) _)).bind
    ((only_commitment lets part _).bind ((only_files lets _).bind ((only_write lets (even _ _) (fun _ => by simp only [List.append_assoc]; exact (first _).1) _).bind (only_pure _))))))))), fun copy => ?_⟩
  simp only [Committed.release, evaluate_bind, evaluate_pure]
  exact only_statement lets _ _ _ _
theorem only_seals (p : Protocol W S V) (seat name) : Only h ok (p.seals seat name) := by
  refine (only_tagged lets 23 _).bind ((only_tagged lets 6 _).bind ((only_tagged lets 26 _).bind (only_bind.2 ⟨?_, nofun⟩)))
  split
  exacts [only_tagged lets 24 _, only_pure _]
theorem only_prove (p : Protocol W S V) (c : p.Committers) (model : ∀ s, Calm h ok (p.model.release s c.model)) (guard : ∀ s part e, Calm h ok (Committed.release part s (c.safeguard part e))) :
    Only h ok (p.release c) ∧ ∀ (prover : p.Prover) names, (∀ s a b second, (prover.attempts s a b second).2.EvenLeaves) → (∀ d, ok (chainInput zeros p.label (p.configuration ++ d))) → Only h ok (p.prove c prover names) := by
  have any (s) : ∀ (o : Option (Committed p.Name S)) (k : ∀ part, o = some part → part.Prover), (∀ part e, Calm h ok (Committed.release part s (k part e))) → Calm h ok (o.pelim (pure {}) fun part e => part.release s (k part e))
    | none, _, _ => ⟨only_pure _, fun _ => only_pure _⟩
    | some part, _, yes => yes part rfl
  have two s := any s _ c.safeguard (guard s)
  have all : Only h ok (p.release c) := (only_string lets _).bind ((model _).1.bind ((two _).1.bind (only_pure _)))
  refine ⟨all, fun prover names even first => (only_mapM fun _ _ => only_seals lets _ _ _).bind (Only.bind (all.bind ?_) (only_pure _))⟩
  simp only [Protocol.release, evaluate_bind, evaluate_pure]
  exact (only_mapM fun _ _ => only_tagged lets 22 _).bind ((only_levelsAbove lets _ _ (by simp)).bind ((only_files lets _).bind (((model _).2 _).bind (((two _).2 _).bind
    ((only_string lets _).bind ((only_write lets (even _ _ _) (fun _ => by simp only [List.append_assoc]; exact first _) _).bind (only_pure _)))))))
end
theorem length_zeros : zeros.length = 32 := length_of_littleEndian _ _
/-- Three strings for each rider. -/
def ghosts : ℕ → ROA (ℕ → Bytes)
  | 0 => .done fun _ => []
  | n + 1 => ((drawList 3 32).bind fun g => (ghosts n).bind fun G => .done (g, G)).bind fun z => .done fun m => if m < 3 then z.1 m else z.2 (m - 3)
theorem law_ghosts (n) : lawOf (ghosts (n + 1)) = (Twin.both (lawOf (drawList 3 32)) (lawOf (ghosts n))).map fun z m => if m < 3 then z.1 m else z.2 (m - 3) := by
  rw [ghosts, lawOf_then, law_pair]; rfl
theorem ghosts_facts : ∀ n, (ghosts n).QueryBound 0 ∧ Fresh (lawOf (ghosts n)) (3 * n) ∧ ∀ G ∈ (lawOf (ghosts n)).support, ∀ m < 3 * n, (G m).length = 32
  | 0 => ⟨trivial, nofun, fun _ _ => nofun⟩
  | n + 1 => by
    obtain ⟨a, b, c⟩ := ghosts_facts n
    refine ⟨qb_done (quiet_pair (Twin2.drawList_quiet ..) a) _, fun m lt E one => ?_, fun G mem m lt => ?_⟩
    · rw [law_ghosts, event_map']
      by_cases low : m < 3
      · refine le_fst fun G => drawList_fresh low fun d s s' l l' u v => one (fun j => if j < 3 then d j else G (j - 3)) s s' l l' (Set.mem_of_eq_of_mem ?_ u) (Set.mem_of_eq_of_mem ?_ v) <;>
          (funext j; simp only [Function.update_apply]; split_ifs <;> first | rfl | omega)
      · refine le_snd fun g => b (m - 3) (by omega) _ fun d s s' l l' u v => one (fun j => if j < 3 then g j else d (j - 3)) s s' l l' (Set.mem_of_eq_of_mem ?_ u) (Set.mem_of_eq_of_mem ?_ v) <;>
          (funext j; simp only [Function.update_apply]; split_ifs <;> first | rfl | omega)
    · rw [law_ghosts] at mem
      obtain ⟨z, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 mem
      dsimp only
      split
      exacts [ghost_length (mem_both u).1 m ‹_›, c _ (mem_both u).2 _ (by omega)]

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report ι : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (R : ι → Rider (protocol honest.first).Name Secrets T.Randomness) (x : Secrets) (r : T.Randomness)
local notation "𝐩" => protocol (Honest.first honest)
abbrev Item : Type := Σ i, (R i).Own × Salts
def opening (said : Bytes × Bytes) (ρ : Salts) : DA (Bytes × Transcript) := do
  let seals ← (𝐩).seals (blankSeat ρ 0) zeros
  let slot ← hash (tagged 22 (seals.1 ++ seals.2.1 ++ seals.2.2))
  pure (slot, ← chain zeros (𝐩).label ((𝐩).configuration ++ (said.1 ++ ([0, 0] ++ slot ++ zeros) ++ said.2)))
def planList (both : Release (𝐩).Name × Release (𝐩).Name) (s : List Bytes) (said : Bytes × Bytes) : List (Item honest R) → Marked (List Made × Bool)
  | [] => pure ([], true)
  | z :: rest => do
    let start ← opening honest said z.2.2
    let a ← (R z.1).plan x r z.2.1 s (((R z.1).shared both).data 1) ((R z.1).shared said) (((R z.1).shared both).trees 1) start.2
    let b ← planList both s said rest
    pure (a.1 :: b.1, a.2 && b.2)
def saidOf (both : Release (𝐩).Name × Release (𝐩).Name) : DA (Bytes × Bytes) := do
  pure (← statementOf (𝐩).model.indexLength both.1.commitment both.1.weightsFile (both.1.namesFile 1), ← statementOf ((𝐩).safeguard.elim 0 (·.indexLength)) both.2.commitment both.2.weightsFile (both.2.namesFile 1))
def planAll (items : List (Item honest R)) : Marked ((Commitment × List ProofFiles) × List Made × Bool) := do
  let both ← released honest x r
  let s ← drawString (𝐩).randomString
  let said ← saidOf honest both
  let all ← planList honest R x r both s said items
  pure ((both.1.commitment, (List.range' 1 (𝐩).model.copies).map fun copy => ⟨both.1.weightsFile, both.1.namesFile copy, [], [], both.2.commitment, both.2.weightsFile, both.2.namesFile copy⟩), all)
/-- The wider batches. -/
def wideAll : List (Item honest R) → (ℕ → Bytes) → DA (List (ℕ → ProofFiles × Bytes))
  | [], _ => pure []
  | z :: rest, G => do pure ((← (wider honest R).prove (.inr z.1) x r ((z.2.1, G), z.2.2) [] fun _ => zeros) :: (← wideAll rest fun m => G (m + 3)))
def Fine (z : Item honest R) : Prop := (∀ i, (z.2.1.1.2 i).length = 32) ∧ ∀ i, (z.2.1.2 i).length = if i.1 = 0 then 40 else 32
variable {honest R x r} {G has leak admits bounds sizes abort moves asks} (g : Given honest R G has leak admits bounds sizes abort moves asks) (h : Hash)
include g
theorem both_at : let both := (released honest x r).evaluate h
    (saidOf honest both).evaluate h = ((both.1.statement 1).evaluate h, (both.2.statement 1).evaluate h) ∧ ∃ A B, both.1.trees 1 = [((𝐩).model.copy.1, A)] ∧ both.2.trees 1 = [(G.copy.1, B)] := by
  simp only [released, Protocol.release, Iop.Proof.pelim_of_some has, evaluate_bind, evaluate_pure, saidOf, (release_one h _ g.one.1 ..).1, (release_one h _ g.one.2.1 ..).1]
  obtain ⟨A, a⟩ := (release_one h _ g.one.1 ((drawString (𝐩).randomString).evaluate h) (honest.committers honest.first x r).model).2
  obtain ⟨B, b⟩ := (release_one h _ g.one.2.1 ((drawString (𝐩).randomString).evaluate h) ((honest.committers honest.first x r).safeguard G has)).2
  exact ⟨by simp only [has]; rfl, A, B, a, b⟩
theorem list_real (both s) : ∀ items i, let o := ((planList honest R x r both s ((both.1.statement 1).evaluate h, (both.2.statement 1).evaluate h) items).asking realInput i).evaluate h
    o.1.2 → (items.map fun z => ((R z.1).make x r z.2.1 s ((R z.1).shared both)).evaluate h) = o.1.1
  | [], _ => fun _ => rfl
  | z :: rest, i => by
    simp only [planList, asking_lift]
    simp only [asking_bind, asking_pure, evaluate_bind, evaluate_pure, Bool.and_eq_true, List.map_cons,
      show (R z.1).shared ((both.1.statement 1).evaluate h, (both.2.statement 1).evaluate h) = (((R z.1).shared both).statement 1).evaluate h by simp only [Rider.shared]; cases (R z.1).front <;> rfl]
    exact fun k => congrArg₂ _ (Rider.plan_real x r _ s (g.shape _) h _ _ _ k.1) (list_real both s rest _ k.2)
theorem lets : Lets (¬ Foreign honest R ·) := by
  have form {y} (f : Foreign honest R y) : ∃ label d, (Fit label ∧ label ∉ innerLabels) ∧ y = chainInput zeros label d := by
    obtain ⟨i, k, d, e⟩ := f
    match k with
    | 0 => exact ⟨_, _, (g.shape i).labels _ (by simp), e.2⟩
    | 1 | 2 => exact ⟨_, _, (g.shape i).labels _ (by simp), e⟩
  refine ⟨fun b even f => ?_, fun u small other y f => ?_, fun state l label inner data f => ?_⟩ <;> obtain ⟨label', d, fit, e⟩ := form f
  · exact HashCore.Hide.Twin2.tagged_even even (bitsOfBytes_injective e).symm
  · exact other (HashCore.Hide.Twin2.tagged_use small (by norm_num) (bitsOfBytes_injective e)).1
  · exact fit.2 ((chainInput_inj l length_zeros ((by simp [Fit, innerLabels] <;> decide : ∀ a ∈ innerLabels, Fit a) _ inner) fit.1 e).2.1 ▸ inner)
theorem quiet (m) : Only h (¬ Foreign honest R ·) ((protocol m).release (honest.committers m x r)) ∧ ∀ t texts names, Only h (¬ Foreign honest R ·) (honest.prove m x r t texts names) :=
  have ⟨a, b, c⟩ := g.unlike m; have ⟨d, e, f⟩ := g.even m x r
  (only_prove (lets g) _ _ (fun s => only_release (lets g) _ s _ a.1 a.2.1 (d s) a.2.2.2) fun s part k => only_release (lets g) _ s _ (b part k).1 (b part k).2.1 (e part k s) (b part k).2.2.2).imp_right
    fun k t texts names => k _ names (f t texts) c
theorem list_marks (both s said labels) : ∀ (items : List (Item honest R)) i, (items.map (·.1)).Nodup → let p := (planList honest R x r both s said items).given labels i; let ms := (p.evaluate h).2
    Only h (¬ Foreign honest R ·) p ∧ ms.length = 3 * items.length ∧ (ms.map (·.real)).Nodup ∧ ∀ m ∈ ms, ∃ z ∈ items, ∃ k, (R z.1).Opens k m.real
  | [], _, _ => ⟨only_pure _, rfl, .nil, nofun⟩
  | z :: rest, i, nd => by
    have first d := only_chain (h := h) (ok := (¬ Foreign honest R ·)) ((g.unlike honest.first).2.2 d)
    simp only [planList, given_lift]
    simp only [given_bind, given_pure, evaluate_bind, evaluate_pure, only_bind, List.append_nil]
    obtain ⟨q, a, b, c, e, u, v, w⟩ := Rider.plan_marks x r z.2.1 s (g.shape _) h (lets g) (((R z.1).shared both).data 1) ((R z.1).shared said) (((R z.1).shared both).trees 1) ((opening honest said z.2.2).evaluate h).2 labels i
      (by simp only [opening, evaluate_bind, evaluate_pure]; exact (first _).2)
    rw [e]
    obtain ⟨q', len, nd', each⟩ := list_marks both s said labels rest (i + 3) (List.nodup_cons.1 nd).2
    have new {k y} (o : (R z.1).Opens k y) : y ∉ List.map (·.real) (((planList honest R x r both s said rest).given labels (i + 3)).evaluate h).2 := fun mem => by
      obtain ⟨m, u, rfl⟩ := List.mem_map.1 mem
      obtain ⟨z', v, k', o'⟩ := each m u
      exact (List.nodup_cons.1 nd).1 (List.mem_map.2 ⟨z', v, (g.apart _ _ _ _ _ o o').1.symm⟩)
    have ne {k k' y y'} (o : (R z.1).Opens k y) (o' : (R z.1).Opens k' y') (ne : k ≠ k') : y ≠ y' := fun e => ne (g.apart _ _ _ _ _ o (e ▸ o')).2
    refine ⟨⟨(only_seals (lets g) _ _ _).bind ((only_tagged (lets g) 22 _).bind ((first _).1.bind (only_pure _))), q, ⟨q', only_pure _, only_pure _⟩, only_pure _⟩, ?_, ?_, ?_⟩
    · exact (congrArg (· + 3) len).trans (Nat.mul_succ ..).symm
    · simp only [List.cons_append, List.nil_append, List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨ne u v nofun, ne u w nofun, new u⟩, ⟨ne v w nofun, new v⟩, new w, nd'⟩
    · simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
      exact ⟨⟨z, .head _, _, u⟩, ⟨z, .head _, _, v⟩, ⟨z, .head _, _, w⟩, fun m mem => (each m mem).imp fun _ k => ⟨.tail _ k.1, k.2⟩⟩
omit h in
theorem list_few (both s said labels) : ∀ (items : List (Item honest R)) i, Few ((planList honest R x r both s said items).given labels i) (items.length * (4 * asks + 22)) Any
  | [], _ => done trivial
  | z :: rest, i => by
    simp only [planList, given_lift]
    simp only [opening, Protocol.seals, given_bind, given_pure, bind_assoc, pure_bind, has, Option.isSome_some, if_true, List.length_cons, Nat.add_one_mul rest.length]
    refine step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => step (few_hash _) (fun _ _ => step (few_chain ..) (fun _ _ =>
      step (Rider.plan_few x r _ s (g.shape _) ..) (fun _ _ => step (list_few both s said labels rest _) (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> omega
theorem one_wide (i) (t : Reel honest R (.inr i)) : let both := (released honest x r).evaluate h; let o := (opening honest ((saidOf honest both).evaluate h) t.2).evaluate h
    let y := (((R i).wide x r t.1.1 ((drawString (𝐩).randomString).evaluate h) t.1.2 (((R i).shared both).data 1)).run o.2 (both.1.trees 1 ++ both.2.trees 1) []).evaluate h
    o.1.length = 32 ∧ ∃ client, (((wider honest R).prove (.inr i) x r t [] fun _ => zeros).evaluate h 0).1 =
      ⟨both.1.weightsFile, both.1.namesFile 1, if y.2.2 then [0, 0] ++ o.1 ++ zeros ++ y.1 else o.1 ++ zeros, client, both.2.commitment, both.2.weightsFile, both.2.namesFile 1⟩ := by
  intro both
  rw [(both_at g h).1, show ((R i).shared both).data 1 = (R i).shared (both.1.data 1, both.2.data 1) by simp only [Rider.shared]; cases (R i).front <;> rfl]
  simp only [opening, evaluate_bind, evaluate_pure]
  refine ⟨length_hash .., ?_⟩
  simp only [Strategies.prove, Protocol.prove, Protocol.writeBatch, wider, wideProver, List.range_one, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, evaluate_bind, evaluate_pure, levels_one, top, List.getLastD,
    List.getLast_singleton, List.headD_cons, Committed.fileHashes, (g.unlike honest.first).1.2.2.1, List.flatten_nil, List.append_nil, Attempts.write, Bool.false_eq_true, if_false, if_true, true_and, List.append_assoc]
  split <;> rename_i k
  · erw [if_neg k]; exact ⟨_, by simp only [evaluate_bind, evaluate_pure, Strategy.run, List.nil_append, List.append_nil]; rfl⟩
  · erw [if_pos (not_not.1 k)]; exact ⟨_, rfl⟩
omit g in
theorem cut_read {both i ρ y v more a b} : let said := (saidOf honest both).evaluate h; let o := (opening honest said ρ).evaluate h; o.1.length = 32 →
    Reading.at h ((R i).cut ((drawString (𝐩).randomString).evaluate h) ((R i).shared said) o.2) y = some (v, more) →
    (cutOne honest R both.1.commitment ⟨both.1.weightsFile, both.1.namesFile 1, a, b, both.2.commitment, both.2.weightsFile, both.2.namesFile 1⟩ i ([0, 0] ++ o.1 ++ zeros ++ y)).evaluate h = v := by
  intro said o ls read
  have l : ([0, 0] ++ o.1 ++ zeros).length = 66 := by simp [ls, length_zeros]
  simp only [cutOne, evaluate_bind, evaluate_pure, List.take_left' l, List.drop_left' l]
  simp only [o, said, opening, saidOf, evaluate_bind, evaluate_pure, List.append_assoc] at read ⊢
  exact congrArg (fun z : Option (_ × Bytes) => (z.map (·.1)).getD _) read
theorem list_wide (valid : honest.Valid x) {K : ℕ → Bytes} : ∀ (items : List (Item honest R)) i K', (∀ z ∈ items, Fine honest R z) → (∀ m, K (i + m) = K' m) → (∀ m < 3 * items.length, (K' m).length = 32) →
    let both := (released honest x r).evaluate h
    let o := ((planList honest R x r both ((drawString (𝐩).randomString).evaluate h) ((saidOf honest both).evaluate h) items).asking (hiddenAt K) i).evaluate h
    let y := (wideAll honest R x r items K').evaluate h
    let all := ((items.map (·.1)).zip y).map fun z => (cutOne honest R both.1.commitment (z.2 0).1 z.1 (z.2 0).1.batch).evaluate h
    y.length = items.length ∧ (o.1.2 → all.map (·.1) = o.1.1 ∧ all.flatMap (·.2) = redirects K o.2 i) ∧ (¬ o.1.2 → ∃ f ∈ y, (f 0).1.batch.length < 66)
  | [], _, _, _, _, _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun k => absurd rfl k⟩
  | z :: rest, i, K', fine, same, long => by
    intro both
    obtain ⟨len, yes, no⟩ := list_wide valid rest (i + 3) (fun m => K' (m + 3)) (fun y m => fine y (.tail _ m)) (fun m => by rw [← same]; congr 1; omega) fun m lt => long _ (by simp; omega)
    obtain ⟨ls, client, file⟩ := one_wide (x := x) (r := r) g h z.1 ((z.2.1, K'), z.2.2)
    obtain ⟨-, A, B, a, b⟩ := both_at (x := x) (r := r) g h
    obtain ⟨three, one⟩ := Rider.plan_wide x r z.2.1 ((drawString (𝐩).randomString).evaluate h) (g.shape _) h valid (fine z (.head _)).1 (fine z (.head _)).2 (G := K) (i := i)
      (fun c lt => ⟨same c, long c (by simp; omega)⟩) (((R z.1).shared both).data 1) ((R z.1).shared ((saidOf honest both).evaluate h)) ((opening honest ((saidOf honest both).evaluate h) z.2.2).evaluate h).2 A B
    rw [a, b] at file
    simp only [planList, asking_lift]
    simp only [wideAll, asking_bind, asking_pure, evaluate_bind, evaluate_pure, Bool.and_eq_true, List.map_cons, List.zip_cons_cons, List.flatMap_cons,
      List.append_nil, List.length_cons, len, List.mem_cons, exists_eq_or_imp, file, redirects, List.zipIdx_append, List.map_append,
      show ((R z.1).shared both).trees 1 = [(R z.1).shared (((𝐩).model.copy.1, A), (G.copy.1, B))] by simp only [Rider.shared]; cases (R z.1).front <;> assumption, three]
    obtain ⟨k, k'⟩ | ⟨k, k', more, read⟩ := one
    · refine ⟨trivial, fun c => absurd c.1 k, fun _ => .inl ?_⟩
      erw [if_neg k']; simp [ls, littleEndian]
    · refine ⟨trivial, fun c => ?_, fun c => .inr (no fun e => c ⟨k, e⟩)⟩
      erw [if_pos k', (yes c.2).1, (yes c.2).2, cut_read h ls read]
      exact ⟨rfl, rfl⟩
omit g h
variable (honest R) in
def drawItems : List ι → ROA (List (Item honest R))
  | [] => .done []
  | i :: l => ((withSalts (R i).own 2 2 40).bind fun z => (drawItems l).bind fun rest => .done (z, rest)).bind fun z => .done (⟨i, z.1⟩ :: z.2)
theorem law_items (i l) : lawOf (drawItems honest R (i :: l)) = (Twin.both (Twin.both (lawOf (R i).own) (saltLaw 2 2 40)) (lawOf (drawItems honest R l))).map fun z => ⟨i, z.1⟩ :: z.2 := by
  rw [drawItems, lawOf_then, law_pair, drawn_withSalts]; rfl
include g in
theorem items_facts : ∀ l, (drawItems honest R l).QueryBound 0 ∧ (∀ items ∈ (lawOf (drawItems honest R l)).support, items.map (·.1) = l ∧ ∀ z ∈ items, Fine honest R z) ∧
    ∀ h, (l.mapM fun i => (R i).own.bind fun o => .done (⟨i, o⟩ : Σ i, (R i).Own)).run h = (lawOf (drawItems honest R l)).map (List.map fun z => ⟨z.1, z.2.1⟩)
  | [] => ⟨trivial, fun _ m => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, nofun⟩, fun _ => (PMF.pure_map (List.map fun z : Item honest R => (⟨z.1, z.2.1⟩ : Σ i, (R i).Own)) []).symm⟩
  | i :: l => by
    obtain ⟨a, b, c⟩ := items_facts l
    refine ⟨qb_done (quiet_pair (withSalts_noQuery (quiet_own g i) ..) a) _, fun items m => ?_, fun h => ?_⟩
    · rw [law_items] at m
      obtain ⟨z, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      have k := mem_withSalts.1 (mem_both (mem_both u).1).1
      exact ⟨congrArg (i :: ·) (b _ (mem_both u).2).1, List.forall_mem_cons.2 ⟨⟨fun _ => (length_tableOver (mem_withSalts.1 k.1).2).trans (ite_self _), fun _ => length_tableOver k.2⟩, (b _ (mem_both u).2).2⟩⟩
    · rw [List.mapM_cons, law_items]
      simp only [bind, pure, run_bind, c, run_quiet h (fun _ _ => false) _ (quiet_own g i), RandomizedOracleAlgorithm.run, Twin.both, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const, List.map_cons]
      rfl
def shownOf (f : ℕ → ProofFiles × Bytes) : ProofFiles × Bytes × (ℕ → Digest × Digest × Digest) :=
  ({ (f 0).1 with client := [] }, ((f 0).1.batch.drop 2).take 32, fun slot => if slot < 1 then (digestIn (f slot).2 4, digestIn (f slot).2 36, digestIn (f slot).1.client 37) else default)
def bitCheckOf (f : ℕ → ProofFiles × Bytes) : ProofFiles × List Bytes × List Report := ({ (f 0).1 with client := [] }, [(f 0).2], [])
include g in
theorem turns (h : Hash) : ∀ (l : List ι) a, (inTurn (fun σ m => ((wider honest R).service x).batch σ m [] >>= fun y => pure (y.1, y.2.2)) (l.map Sum.inr) (r, a)).run h =
    (lawOf (drawItems honest R l)).bind fun items => (lawOf (ghosts l.length)).map fun K => let y := (wideAll honest R x r items K).evaluate h; (y.map shownOf, (r, a ++ y.map bitCheckOf))
  | [], a => by
    show PMF.pure _ = (PMF.pure []).bind fun _ => (PMF.pure _).map _
    simp [PMF.pure_map, wideAll]; rfl
  | i :: l, a => by
    have one : (((wider honest R).service x).batch (r, a) (.inr i) [] >>= fun y => pure (y.1, y.2.2)).run h = (lawOf ((wider honest R).seededTape (.inr i))).map fun t =>
        let f := ((wider honest R).prove (.inr i) x r t [] fun _ => zeros).evaluate h; (shownOf f, (r, a ++ [bitCheckOf f])) := by
      simp only [Honest.service, bind, pure, run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, run_quiet h (fun _ _ => false) _ ((widerForm g).draws.2 (.inr i))]
      rfl
    have law : lawOf ((wider honest R).seededTape (.inr i)) = Twin.both (Twin.both (lawOf (R i).own) (lawOf (drawList 3 32))) (saltLaw 2 2 40) := by simp only [wider, drawn_withSalts, law_pair]; rfl
    rw [List.map_cons, inTurn]
    rw [List.length_cons, law_ghosts, law_items]
    refine (run_bind ..).trans ?_
    rw [one, law]
    refine (PMF.bind_map ..).trans ?_
    generalize saltLaw 2 2 40 = L, lawOf (drawList 3 32) = Q
    simp only [Twin.both, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg _ (funext fun o => (PMF.bind_comm ..).trans (congrArg _ (funext fun ρ => Eq.trans (congrArg _ (funext fun k => ?_)) (PMF.bind_comm ..))))
    erw [run_bind, turns h l]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, wideAll, evaluate_bind, evaluate_pure, Nat.not_lt.2 (Nat.le_add_left 3 _), if_false, Nat.add_sub_cancel, List.map_cons, List.append_assoc]
    exact (PMF.bind_bind ..).trans (congrArg _ (funext fun _ => (PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_bind ..))))
variable (honest R x) (l : List ι)
abbrev realWorld := (service honest R l x).world
abbrev aheadOf := ((wider honest R).service x).ahead (l.map Sum.inr)
abbrev wideWorld := (aheadOf honest R x l).world.extend (cutting honest R l).remembering
variable (r) in
def begun (items : List (Item honest R)) (K : ℕ → Bytes) : DA (Commitment × (List ProofFiles × List (ProofFiles × Bytes × (ℕ → Digest × Digest × Digest))) × (aheadOf honest R x l).State) := do
  let made ← honest.release honest.first x r
  let y ← wideAll honest R x r items K
  pure (made.1, (made.2, y.map shownOf), r, y.map bitCheckOf)
variable {honest R x l}
theorem begun_at (h items K) : (begun honest R x r l items K).evaluate h = let made := (honest.release honest.first x r).evaluate h; let y := (wideAll honest R x r items K).evaluate h
    (made.1, (made.2, y.map shownOf), r, y.map bitCheckOf) := (eval_bind ..).trans (eval_bind ..)
include g
theorem prob_begun {V : Type} (k : _ → ROA V) (E) : VerifiableInference.Prob ((aheadOf honest R x l).start.bind k) E = expect (lawOf honest.sample) fun r => expect (lawOf (drawItems honest R l)) fun items =>
    expect (lawOf (ghosts l.length)) fun K => VerifiableInference.Prob ((begun honest R x r l items K).asExperimentStep.bind k) E := by
  simp only [← prob_quiet (ghosts_facts _).1, ← prob_quiet (items_facts g l).1, ← prob_quiet g.form.draws.1]
  refine MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · E) ?_
  have := fun r => turns (x := x) (r := r) g h l []
  simp only [Service.ahead, bind, pure, run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, run_quiet h (fun _ _ => false) _ (ghosts_facts _).1, run_quiet h (fun _ _ => false) _ (items_facts g l).1] at this ⊢
  erw [run_bind]
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun r => ?_))
  erw [run_bind, run_step, PMF.pure_bind, PMF.pure_bind, this]
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun items => (PMF.bind_map ..).trans (congrArg _ (funext fun K => ?_))))
  exact congrArg (fun z => (k z).run h) (begun_at h items K).symm
theorem sim_steps {hR hV S} {red : List Redirect} (query : ∀ y ∉ S, hV ((red.lookup y).getD y) = hR y) (rest : ∀ y ∉ S, ¬ Foreign honest R y → hV y = hR y) {e : List (ProofFiles × List Bytes × List Report)} (len : e.length = l.length) (scheduler adversary n view) :
    Sim hR hV S ((realWorld honest R x l).steps scheduler adversary n view (r, [])) ((wideWorld honest R x l).steps scheduler adversary n view (([], red), r, e)) Eq := by
  refine Sim.steps (ok := fun _ => True) (R := fun s s' => ∃ a log, s = (r, a) ∧ s' = ((log, red), r, e ++ a) ∧ ∀ q ∈ log, q.2 = hR q.1) (fun _ => ⟨rfl, rfl⟩) ?_ ?_ ?_ (fun _ _ _ => trivial) adversary n view _ _
    ⟨[], [], rfl, by rw [List.append_nil]; rfl, nofun⟩
  · rintro _ _ ⟨a, log, rfl, rfl, logged⟩ y
    cases c : List.lookup y log with
    | some d =>
      refine Sim.query (k := fun d => (d, r, a)) (y := (d, (log, red), r, e ++ a)) ?_ fun _ => ⟨(logged _ (Twin2.mem_of_lookup _ _ _ c)).symm, a, log, rfl, rfl, logged⟩
      simp only [World.extend, Extension.remembering, c]
      rfl
    | none =>
      refine Sim.query (k := fun d => (d, r, a)) (y := (hV ((red.lookup y).getD y), ((y, hV ((red.lookup y).getD y)) :: log, red), r, e ++ a)) ?_
        fun off => ⟨(query y off).symm, a, _, rfl, rfl, List.forall_mem_cons.2 ⟨query y off, logged⟩⟩
      simp only [World.extend, Extension.remembering, c]
      rfl
  · rintro _ _ ⟨a, log, rfl, rfl, logged⟩ ⟨m, members⟩ -
    refine Sim.assoc (Sim.bind (R := fun u v => u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ ∃ z, u.2.2 = (r, a ++ [z]) ∧ v.2.2 = (r, e ++ a ++ [z])) ((Sim.quiet (g.form.draws.2 m)).bind fun t _ ⟨e, _⟩ => ?_) ?_)
    · subst e
      refine (Sim.step (R := Eq) fun off => (same_of_inputs _ fun y u => rest y (off y u) ((quiet g hR m).2 _ _ _ y u)).1.symm).bind fun f _ e => Sim.done ?_
      subst e
      exact ⟨rfl, rfl, _, rfl, rfl⟩
    · rintro ⟨file, package, _⟩ ⟨_, _, _⟩ ⟨rfl, rfl, z, rfl, rfl⟩
      refine Sim.done ⟨Prod.ext rfl (Prod.ext rfl ?_), a ++ [z], log, rfl, by rw [← List.append_assoc]; rfl, logged⟩
      erw [corrupted_eq ⟨m, members⟩ package]
      refine List.ext_getElem (by simp) fun j u v => ?_
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem?_eq_getElem u]
      rfl
  · rintro _ _ ⟨a, log, rfl, rfl, logged⟩ j y
    refine Sim.done ⟨?_, a, log, rfl, rfl, logged⟩
    show a[j]? = (e ++ a)[j + (l.map Sum.inr).length]?
    rw [List.length_map, List.getElem?_append_right (by omega), len, Nat.add_sub_cancel]
theorem cut_one (c f i b) : Few (cutOne honest R c f i b) (2 * asks + 32) Any := by
    have := g.one.2.2
    refine step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => step (few_statement ..) (fun _ _ => step (few_statement ..) (fun _ _ => step (few_chain ..) (fun _ _ =>
      step (m := DA) (Rider.cut_few _ (g.shape _) _ _ _) (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_ <;> omega
theorem cut_asks : (cutting honest R l).AsksAtMost (l.length * (2 * asks + 32)) where
  start c p := qb_done (qb_mono _ (qb_mapM (fun _ => FewAlg.queryBound (cut_one g ..)) _) (Nat.mul_le_mul_right _ (by simp))) _
  query _ _ _ := trivial
  batch _ _ := trivial
  part _ _ _ _ := trivial
def Short (p : List ProofFiles × List (ProofFiles × Bytes × (ℕ → Digest × Digest × Digest))) : Prop := ∃ f ∈ p.2, f.1.batch.length < 66
variable {limits : Limits T.Mode} (run : Run (proofsOnly T.Mode (List ProofFiles × List Made) Report) limits)
section
omit g
variable (honest R x l r)
def restAt (c p) := (realWorld honest R x l).steps run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } (r, [])
def realAt (items : List (Item honest R)) := (honest.release honest.first x r).asExperimentStep.bind fun a => (makeAll honest R x r (items.map fun z => ⟨z.1, z.2.1⟩)).asExperimentStep.bind fun b => restAt honest R x r l run a.1 (a.2, b)
def wideRest (c p s) := (wideWorld honest R x l).steps run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } s
def afterStart (s : Commitment × _ × (aheadOf honest R x l).State) := ((cutting honest R l).remembering.start s.1 s.2.1).bind fun y => wideRest honest R x l run s.1 y.1 (y.2, s.2.2)
end
def stepsAt (valid : honest.Valid x) (items : List (Item honest R)) (nd : (items.map (·.1)).Nodup) (fine : ∀ z ∈ items, Fine honest R z) : let l := items.map (·.1)
    Steps (·.2.2) (planAll honest R x r items) (lawOf (ghosts l.length)) (Foreign honest R) (realAt honest R x r l run items) (fun K => (begun honest R x r l items K).asExperimentStep.bind (afterStart honest R x l run))
      (fun K => (begun honest R x r l items K).bind fun s => .done (Short s.2.1)) (3 * l.length) (2 * asks + 4 + l.length * (4 * asks + 22)) (limits.queries + limits.batches * asks) where
  rest o := restAt honest R x r (items.map (·.1)) run o.1.1 (o.1.2, o.2.1)
  Extra := {e : List (ProofFiles × List Bytes × List Report) // e.length = (items.map (·.1)).length}
  rest' e o red := wideRest honest R x (items.map (·.1)) run o.1.1 (o.1.2, o.2.1) (([], red), r, e.1)
  fresh := (ghosts_facts _).2.1
  sim _ _ _ o e _ a b := by unfold restAt wideRest; exact sim_steps g a b e.2 _ _ _ _
  real h := by
    simp only [planAll, asking_lift]
    simp only [asking_bind, asking_pure, evaluate_bind, evaluate_pure, (both_at g h).1, realAt, run_bind, run_step, PMF.pure_bind, makeAll, evaluate_mapM, List.map_map, Function.comp_def, Strategies.release]
    exact fun k => by rw [list_real g h _ _ items 0 k]
  wide h K m := by
    obtain ⟨len, yes, no⟩ := list_wide (r := r) (K := K) g h valid items 0 K fine (fun m => by rw [Nat.zero_add]) fun j lt => (ghosts_facts _).2.2 K m j (by simpa using lt)
    simp only [planAll, asking_lift]
    simp only [asking_bind, asking_pure, evaluate_bind, evaluate_pure, List.append_nil]
    refine ⟨fun k => ⟨⟨((wideAll honest R x r items K).evaluate h).map bitCheckOf, by simp [len]⟩, ?_⟩, fun k => ?_⟩
    · rw [← (yes k).1, ← (yes k).2, run_bind, run_step, PMF.pure_bind]
      simp only [begun_at, evaluate_bind, evaluate_pure, Strategies.release]
      simp only [afterStart, Extension.remembering, cutting, bind, pure, run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, evaluate_mapM, List.zip_map_right, List.map_map]
      rfl
    · obtain ⟨f, u, v⟩ := no k
      rw [eval_bind, begun_at]
      exact ⟨_, List.mem_map_of_mem u, v⟩
  marks h labels := by
    obtain ⟨q, len, nd', each⟩ := list_marks (x := x) (r := r) g h ((released honest x r).evaluate h) ((drawString (𝐩).randomString).evaluate h) ((saidOf honest ((released honest x r).evaluate h)).evaluate h) labels items 0 nd
    have all : Only h (¬ Foreign honest R ·) ((planAll honest R x r items).given labels 0) := by
      simp only [planAll, given_lift]
      simp only [given_bind, given_pure]
      exact (quiet g h _).1.bind ((only_string (lets g) _).bind (Only.bind (by unfold saidOf; exact (only_statement (lets g) _ _ _ _).bind ((only_statement (lets g) _ _ _ _).bind (only_pure _))) (q.bind (only_pure _))))
    revert all
    simp only [planAll, given_lift]
    simp only [given_bind, given_pure, evaluate_bind, evaluate_pure, List.append_nil, List.length_map]
    exact fun all => ⟨len, nd', fun m u => let ⟨z, _, k, o⟩ := each m u; ⟨⟨_, k, o⟩, fun v => all _ v ⟨_, k, o⟩⟩⟩
  few labels := by
    simp only [planAll, given_lift]
    simp only [given_bind, given_pure, saidOf, bind_assoc, pure_bind, List.length_map]
    have := g.one.2.2
    refine FewAlg.queryBound (Q := Any) (step (m := DA) (g.turn x r).1 (fun _ _ => step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => step (few_statement ..) (fun _ _ => step (few_statement ..) (fun _ _ =>
      step (list_few g ..) (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_) <;> omega
  cost h o := by
    refine (steps_cost (W := realWorld honest R x _) (ok := fun _ => True) (P := fun _ => True) (turn := asks) (fun _ => rfl) (fun _ _ _ => ⟨by simp [Service.world, cost], fun _ _ => trivial⟩)
      (fun s _ b _ => ⟨cost_le h _ _ (qb_done (Nat.zero_add asks ▸ ManyProofsKit.qb_bind (g.form.draws.2 _) fun _ => qb_done (FewAlg.queryBound ((g.turn x _).2 ..)) _) _), fun _ _ => trivial⟩)
      (fun _ _ _ _ => ⟨zero_le, fun _ _ => trivial⟩) (fun _ _ _ => trivial) _ _ _ _ _ _ 0 trivial (run.bounded ..)).trans (Nat.cast_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ run.few) _))
omit run
omit g in
theorem run_of_table {α : Type} : ∀ (a : ROA α) (T : VerifiableInference.Table) (r : α × VerifiableInference.Table), r ∈ (a.answeredBy VerifiableInference.Table.answer T).support → Twin2.Within T r.2 ∧ ∀ U, Twin2.Within r.2 U → r.1 ∈ (a.run (Twin2.asHash U)).support
  | .done _, _, _, m => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨.refl _, fun _ _ => (PMF.mem_support_pure_iff ..).2 rfl⟩
  | .query x k, T, r, m => by
    obtain ⟨z, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨a, b⟩ := run_of_table (k z.1) z.2 r m
    refine ⟨(Twin2.answer_support u).1.trans a, fun U w => ?_⟩
    have e : Twin2.asHash U x = z.1 := by simp [Twin2.asHash, w x _ (a x _ (Twin2.answer_support u).2)]
    show r.1 ∈ ((k (Twin2.asHash U x)).run _).support
    exact e ▸ b U w
  | .sample b k, T, r, m => by
    obtain ⟨i, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (run_of_table (k i) T r m).imp_right fun a U w => (PMF.mem_support_bind_iff ..).2 ⟨i, u, a U w⟩
omit g in
theorem ideal_long : ∀ (l : List ι) σ, ∀ y ∈ (inTurn (fun σ m => (wider honest R).simulator.batch σ m [] ([], []) >>= fun y => pure (y.1, y.2.2)) (l.map Sum.inr) σ).support, ∀ f ∈ y.1, 66 ≤ f.1.batch.length
  | [], _, _, m => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact nofun
  | i :: l, σ, _, m => by
    obtain ⟨a, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨b, v, e⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 e
    refine List.forall_mem_cons.2 ⟨?_, ideal_long l _ b v⟩
    obtain ⟨c, w, e⟩ := (PMF.mem_support_bind_iff ..).1 u
    obtain rfl := (PMF.mem_support_pure_iff ..).1 e
    obtain ⟨d, w', e⟩ := (PMF.mem_support_bind_iff ..).1 w
    obtain rfl := (PMF.mem_support_pure_iff ..).1 e
    obtain ⟨t, -, k⟩ := mem_bind (run_withValues _ _ ▸ (run_of_table _ _ _ w').2 _ (.refl _))
    obtain ⟨_, -, k'⟩ := mem_bind k
    obtain ⟨z, n, e⟩ := mem_map_run k'
    rw [run_step] at n
    obtain rfl := (PMF.mem_support_pure_iff ..).1 n
    show 66 ≤ d.1.files.batch.length
    rw [e]
    simp [Protocol.writeBatch, Attempts.write, wider, wideProver, levels_one, top, length_zeros]
    omega
end FlashProve.Compiler.Ride
