-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyOnce.lean: a member's check under keys for its one-time files: its queries, and that first bytes of skipped proofs don't count. -/
import KL.AnyAt
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Counted
variable {N A O V W G β : Type} [DecidableEq N] {h : Hash}
namespace Paths
/-- The check of one commitment's files. -/
def Once.whole (part : Committed N A) (link : LinkProof N) (K : Option (Once N)) (s : List Bytes) (c : Commitment) (setup : Bytes) (later : Option Bytes) (names : Bytes) : Check (Link N) :=
  Once.resolve part link K s c setup later >>= fun r => part.check s c r.1 names r.2
theorem check_own (part : Committed N A) (x r s c file names) : let other : Committed N A := { part with configuration := x, rounds := r }
    Check.at h (part.check s c file names (some ((part.keep c file).evaluate h))) = Check.at h (other.check s c file names (some ((other.keep c file).evaluate h))) := by
  simp only [Committed.check, Check.at_bind, Reading.at_whole, Reading.at_bind, Reading.at_liftM, Option.bind_some, reduceCtorEq, if_false, Reading.at_guard, if_true]; rfl
/-- Under a key, the commitment's own first bytes and rounds are not read. -/
theorem Once.whole_keyed (K : Once N) (part : Committed N A) (link s c setup later names) :
    Check.at h (whole part link (some K) s c setup later names) = Check.at h (whole (K.keyed part) ⟨link.label, K.link⟩ (some K) s c setup later names) := by
  cases later <;> simp only [whole, resolve, under, Check.at_bind, Option.bind_assoc, Check.at_liftM, Check.at_pure, Option.bind_some, check_own part K.configuration K.rounds] <;> rfl
theorem Once.whole_congr {K K' : Once N} {part : Committed N A} {link s c setup later names} (e : (K.name, K.shape, K.root, K.configuration, K.rounds s, K.link s) = (K'.name, K'.shape, K'.root, K'.configuration, K'.rounds s, K'.link s)) :
    whole part link (some K) s c setup later names = whole part link (some K') s c setup later names := by
  simp only [Prod.mk.injEq] at e
  simp only [whole, resolve, under, first, firstWith, Committed.first, Committed.via, Committed.commitment, Committed.fileHashes, Committed.unseal, Committed.point, Committed.sealShape, e, if_true]
theorem firstWith_reject {part : Committed N A} {more s c file} (e : ∀ o, part.rounds s o = .reject) : Check.at h (firstWith part more s c file) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun x a => ?_
  have run := Check.does_of_at a; generalize Compiler.asks h _ = qs at run
  simp only [firstWith, Reading.does_whole, Reading.does_bind, e, Rounds.start] at run
  obtain ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨_, _, _, _, ⟨_, _, _, _, -, ⟨_, _, _, _, ⟨_, _, _, _, -, ⟨d, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := run
  cases d
theorem Once.whole_reject {K : Once N} {part : Committed N A} {link s c setup later names} (e : ∀ o, K.rounds s o = .reject) : Check.at h (whole part link (some K) s c setup later names) = none := by
  simp only [whole, resolve, under, first, Check.at_bind, firstWith_reject (part := K.keyed part) e, Option.bind_none, Option.bind_fun_none]
/-- The batch's own file. -/
def rest (P : Protocol W G V) (go : Going P β) (s : List Bytes) (a b : Link P.Name) (file : Bytes) : Check (Bytes × Bytes × β) := Reading.whole file do
  let options ← read 2
  let slotsRoot ← read 32
  let free ← read 32
  let first ← opened P a b options slotsRoot free
  pure (options ++ slotsRoot ++ free, slotsRoot, ← go s options a.data b.data first (a.roots ++ b.roots))
def restWith (configuration : Bytes) (files : List Bytes) (label : String) (go : Bytes → Bytes × Bytes → Bytes × Bytes → Transcript → List (N × TreeShape × Bytes) → Reading β) (a b : Link N) (file : Bytes) : Check (Bytes × Bytes × β) := Reading.whole file do
  let options ← read 2
  let slotsRoot ← read 32
  let free ← read 32
  let first ← (do chain (littleEndian 32 0) label (configuration ++ (← (do pure (← files.mapM fun file => hash (tagged 9 file)).flatten)) ++ a.statement ++ options ++ slotsRoot ++ free ++ b.statement) : DeterministicOracleAlgorithm Transcript)
  pure (options ++ slotsRoot ++ free, slotsRoot, ← go options a.data b.data first (a.roots ++ b.roots))
theorem rest_eq (P : Protocol W G V) (go : Going P β) (s a b file) : rest P go s a b file = restWith P.configuration P.model.publicFiles P.label (go s) a b file := rfl
theorem rest_reject {P : Protocol W G V} {go : Going P β} {s a b file} (e : ∀ o t roots, go s o a.data b.data t roots = failure) : Check.at h (rest P go s a b file) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun x y => ?_
  have run := Check.does_of_at y; generalize Compiler.asks h _ = qs at run
  simp only [rest, Reading.does_whole, Reading.does_bind, e] at run
  obtain ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨_, _, _, _, ⟨d, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := run
  cases d
theorem resolved_at (P : Protocol W G V) {part} (e : P.safeguard = some part) (links K cs files later) (key : Key P) : let s := (drawString P.randomString).evaluate h
    Check.at h (resolve P links K cs files later >>= fun r => key.batch cs r.1 r.2) = (Check.at h (Once.whole P.model links.model K.1 s cs.1 files.weights later.1 files.names)).bind fun a =>
      (Check.at h (Once.whole part links.safeguard K.2 s cs.2 files.safeguardWeights later.2 files.safeguardNames)).bind fun b =>
        (Check.at h (rest P (fun s o d d' t roots => (key.rounds s o d d').run t (roots ++ [(key.name, key.shape, key.root)])) s a b files.batch)).map Prod.snd := by
  simp only [resolve, Key.batch, at_map, batchBy, front, e, Once.whole, Check.at_bind, Check.at_liftM, Check.at_pure, Option.bind_some, Option.bind_assoc, Option.map_bind, Function.comp_def]
  refine Option.bind_congr fun _ _ => ?_
  rw [Option.bind_comm]; rfl
end Paths
namespace AnyFiles
/-- The commitment without its one-time proof, if that lies under a key. -/
abbrev strip {S : Type} (K : Option (Key N)) (part : Committed N S) : Committed N S := { part with rounds := K.elim part.rounds fun _ _ _ => .reject }
theorem few_key (K : Option (Key N)) : Few (K.elim (pure ()) Key.check) 4 Any := by
  cases K; · exact done trivial
  exact Counted.step (guardC _) (fun _ _ => Counted.step (liftC (few_hash _)) (fun _ _ => Counted.step (liftC (few_hash _)) (fun _ _ => Counted.step (liftC (few_point ..)) (fun _ _ => few_le (guardC _) (Nat.zero_le _)) (by omega)) (by omega)) (by omega)) (Nat.zero_le _)
section
variable {S : Type} {part : Committed N S} {link : LinkProof N} {K : Option (Key N)} {a l k : ℕ} (plain : Cheap (strip K part) a)
  (keyed : ∀ x ∈ K, ∀ s o r r' t, Few ((part.rounds s o).run t ([(part.anchor.1, part.anchor.2, r), (part.sealName, part.sealShape, r')] ++ [(x.name, x.shape, x.root)])) k Any)
include plain keyed
theorem few_firstWith (s c file) : Few (Paths.firstWith part (rootOf K).toList s c file) (10 + a + k) Any := by
  rcases K with _ | x; · exact few_le (Compiler.few_first (part := part) plain s c file none) (by omega)
  refine few_whole ?_
  iterate 4 refine Counted.step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
  refine Counted.step (a := 3) (P := Any) (liftR (Counted.step (few_files part plain.1) (fun _ _ => few_digest _) (by omega))) (fun _ _ => Counted.step (guardR _) (fun _ _ => Counted.step (liftR (few_files part plain.1)) (fun _ _ => ?_) (by omega)) (Nat.zero_le _)) (by omega)
  exact Counted.step (a := 5 + k) (P := Any) (Counted.step (few_unseal _ _) (fun _ _ => Counted.step (few_start (keyed x rfl _ _ _ _) _ _) (fun _ _ => few_le (guardR _) (Nat.zero_le _)) (by omega)) (by omega)) (fun _ _ => done trivial) (by omega)
theorem few_lone (pieces c file) : Few (loneBy K part pieces c file) (14 + pieces.length + a + k) Any :=
  Counted.step (few_key K) (fun _ _ => Counted.step (liftC (few_mapM (c := 1) fun _ _ => few_hash _)) (fun _ _ => few_le (few_firstWith plain keyed ..) (by omega)) (by omega)) (by omega)
theorem few_held (linked : Cheap (part.via link) l) (s c setup later) : Few (Paths.Once.resolve part link (heldBy part link K) s c setup later) (22 + a + l + k) fun r => ∀ s' names,
    Few (part.check s' c r.1 names r.2) (13 + a + Nat.clog 2 part.copies) fun link => ∀ e ∈ link.roots, e.2.1 = part.copy.2 := by
  have first := few_firstWith plain keyed s c setup
  rcases K with _ | x; · exact Counted.mono (few_resolve (part := part) plain linked ..) (fun _ _ _ _ => few_check (part := part) plain ..) (by omega)
  have last f : Few (liftM (part.keep c f) >>= fun d => pure (f, some d) : Check _) 2 fun r => ∀ s' names,
      Few (part.check s' c r.1 names r.2) (13 + a + Nat.clog 2 part.copies) fun link => ∀ e ∈ link.roots, e.2.1 = part.copy.2 :=
    Counted.step (a := 2) (P := Any) (liftC (Counted.step (few_hash _) (fun _ _ => few_digest _) (by omega))) (fun d _ => done fun s' names => few_check plain s' c f names (some d)) le_rfl
  refine Counted.step (guardC _) (fun _ _ => Counted.step first (fun _ _ => ?_) (by omega)) (Nat.zero_le _)
  cases later; · exact few_le (last _) (by omega)
  exact Counted.step (guardC _) (fun _ _ => Counted.step (Compiler.few_first linked ..) (fun _ _ => few_le (last _) (by omega)) (by omega)) (Nat.zero_le _)
end
namespace Member
theorem batch_some {m : Member N O V} {k} (e : m.key = some k) (c files links) : m.batch c files links = m.front >>= fun _ => m.resolve c files links >>= fun r =>
    Paths.Key.batch (P := m.protocol.toProtocol) ⟨k.name, k.shape, k.root, m.rounds⟩ c r.1 r.2 := by simp only [batch, e]
variable (m : Member N O V)
/-- What the rounds ask: k each one-time proof under a key, c the batch's, n all else. -/
def Brief (n k c : ℕ) : Prop := ∃ a b l, (Cheap (strip (m.onceKey false) m.model) a ∧ Cheap (strip (m.onceKey true) m.guard) b) ∧ (Cheap (m.model.via m.link) l ∧ Cheap (m.guard.via m.link') l) ∧
  (Small 35 m.model.copy.2 ∧ Small 35 m.guard.copy.2) ∧
  ((∀ x ∈ m.onceKey false, ∀ s o r r' t, Few ((m.model.rounds s o).run t ([(m.model.anchor.1, m.model.anchor.2, r), (m.model.sealName, m.model.sealShape, r')] ++ [(x.name, x.shape, x.root)])) k Any) ∧
    ∀ x ∈ m.onceKey true, ∀ s o r r' t, Few ((m.guard.rounds s o).run t ([(m.guard.anchor.1, m.guard.anchor.2, r), (m.guard.sealName, m.guard.sealShape, r')] ++ [(x.name, x.shape, x.root)])) k Any) ∧
  (∀ s o d d' t roots, (∀ e ∈ roots, Small 35 e.2.1) → Few ((m.rounds s o d d').run t (roots ++ m.roots)) c Any) ∧
  2 * (32 + m.pieces.length + a + b + Nat.clog 2 m.model.copies + Nat.clog 2 m.guard.copies) + 2 * l + 12 ≤ n
variable {m} {n k c : ℕ} (B : m.Brief n k c)
include B
theorem Brief.at (σ) : (m.at σ).Brief n k c := by
  obtain ⟨a, b, l, x, y, z, u, v, le⟩ := B
  have one {S} {K : Option (Key N)} {part : Committed N S} {a} (x : Cheap (strip K part) a) : Cheap (strip K (part.withString (m.string σ))) a := by cases K; exacts [⟨x.1, fun _ => x.2 _⟩, ⟨x.1, x.2⟩]
  exact ⟨a, b, l, ⟨one x.1, one x.2⟩, ⟨⟨y.1.1, fun _ => y.1.2 _⟩, y.2.1, fun _ => y.2.2 _⟩, z, ⟨fun k e _ => u.1 k e _, fun k e _ => u.2 k e _⟩, fun _ => v _, le_trans (by show 2 * (32 + 0 + _ + _ + Nat.clog 2 m.model.copies + Nat.clog 2 m.guard.copies) + _ + _ ≤ _; omega) le⟩
theorem Brief.few (cs files links) : Few (m.batch cs files links) (n + 2 * k + c + 9) Any := by
  obtain ⟨a, b, l, x, y, z, u, v, le⟩ := B
  rw [batch_eq]
  refine Counted.step (a := 12) (P := Any) (Counted.step (few_key _) (fun _ _ => Counted.step (few_key _) (fun _ _ => few_le (few_key _) (by omega)) (by omega)) (by omega)) (fun _ _ => ?_) (by omega)
  unfold resolve Paths.resolve inner; simp only [bind_assoc, pure_bind]
  refine Counted.step (liftC (few_mapM (c := 1) fun _ _ => few_hash _)) (fun _ _ => Counted.step (few_held x.1 u.1 y.1 ..) (fun _ p => Counted.step (few_held x.2 u.2 y.2 ..) (fun _ q => ?_) (by omega)) (by omega)) (by omega)
  refine Counted.step (liftC (few_mapM (c := 1) fun _ _ => few_hash _)) (fun _ _ => Counted.step (p ..) (fun _ p => Counted.step (q ..) (fun _ q => few_whole ?_) (by omega)) (by omega)) (by omega)
  iterate 3 refine Counted.step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
  refine Counted.step (liftR (few_files _ x.1.1)) (fun _ _ => Counted.step (a := 1 + c) (few_start (fun t => v _ _ _ _ t _ ?_) _ _) (fun _ _ => done trivial) (by omega)) (by omega)
  exact List.forall_mem_append.2 ⟨fun e m => p e m ▸ z.1, fun e m => q e m ▸ z.2⟩
theorem Brief.lone (cs file) : Few (loneBy (m.onceKey false) m.model m.pieces cs file) (n / 2 + k) Any ∧ Few (loneBy (m.onceKey true) m.guard m.pieces cs file) (n / 2 + k) Any := by
  obtain ⟨a, b, l, x, y, z, u, v, le⟩ := B
  exact ⟨few_le (few_lone x.1 u.1 ..) (by omega), few_le (few_lone x.2 u.2 ..) (by omega)⟩
end Member
end AnyFiles
end KL
