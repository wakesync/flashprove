-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RenderHeld.lean: the release as a program over a Held and the public part of the commitment.
- heldA; release_held: at labels the release is heldA at the coins that the labels give (coinsOf).
- held_replay: as release_replay, for any Held with the names and shapes of the part (Like).
- release_trim: at a regular, kept first attempt the files and the log (in some order) are those of the trimmed Held. The trees of the copies differ outside their leaves.
-/
import Hide.Twin2.RenderRelease

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler FlashProve.Compiler.Twin2 Addr
export FlashProve.Compiler (Held)

variable {Name Secret α : Type} [DecidableEq Name] (ω : At → Digest) (secret : ℕ) (part : Committed Name Secret) (hashes : Bytes)

/-- releaseA with leaves and attempts from a Held. -/
def heldA (held : Held Name) : Addr At (Release Name) := do
  let anchor ← buildA (At.anchor secret) 0 part.anchor.2 held.anchor.2.2
  let copies ← (List.range part.copies).mapM fun i => buildA (At.copy secret (i + 1)) 0 part.copy.2 (held.copy (i + 1)).2.2
  let roots ← copies.zipIdx.mapM fun tree => ask (At.root secret (tree.2 + 1)) (tagged 21 tree.1.root)
  let levels ← levelsA (At.roots secret) 0 1 (Nat.clog 2 roots.length) roots
  let _ ← pointA secret part anchor.root
  let sealed ← buildA (At.seal secret) 0 part.sealShape held.sealed.2.2
  let commitment ← (Addr.query (At.commitment secret) (bits (tagged 7 (part.frame ++ hashes ++ sealed.root))) Addr.done : Addr At Commitment)
  let start := part.configuration ++ hashes
  let (options, proof, (index, values), _) ← writeA (At.proof secret) held.attempts (retry := true) part.label
    (start ++ · ++ sealed.root ++ top levels) [(part.anchor.1, anchor), (part.sealName, sealed)]
  let weightsFile := options ++ sealed.root ++ top levels ++ index ++ proof
  let tree (copy : ℕ) := copies.getD (copy - 1) default
  pure
    { commitment, weightsFile
      namesFile copy := littleEndian 4 copy ++ (tree copy).root ++ neighbours levels [copy - 1] ++ values copy
      statement copy := do
        pure (digestBytes commitment ++ (← hash (tagged 9 (weightsFile.take (66 + part.indexLength)))) ++
          (← hash (tagged 9 (littleEndian 4 copy ++ (tree copy).root ++ values copy))))
      trees copy := [(part.copy.1, tree copy)]
      data copy := (index, values copy) }

omit [DecidableEq Name] in
theorem digest_in {b : Bytes} (long : b.length = 32) : digestBytes (digestIn b 0) = b := by
  have lt : number b < 2 ^ 256 := by have := HashCore.Game.ofLE_lt b; rw [long] at this; exact this.trans_le (by norm_num)
  have e : digestIn b 0 = fun bit : Fin 256 => (number b).testBit bit := by unfold digestIn; rw [List.drop_zero, List.take_of_length_le long.le]
  rw [digestBytes, e, Nat.ofBits_testBit, Nat.mod_eq_of_lt lt, ← long]
  exact le_ofLE_self b

omit [DecidableEq Name] in
theorem root_length (t : TL) (shape : TreeShape) : (t.root shape).length = 32 := by
  have val : ∀ h j, (valAt (t.low shape) t.node (lowWidth shape) h j).length = 32 := fun h => by
    induction h with
    | zero => exact fun _ => length_digestBytes _
    | succ h ih => intro j; rw [valAt]; split_ifs; exacts [length_digestBytes _, ih _]
  rw [TL.root, TL.levels, top, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat, levelAt]
  cases width (lowWidth shape) (Nat.clog 2 (lowWidth shape)) with
  | zero => simp [littleEndian]
  | succ n => rw [List.range_succ_eq_map]; exact val _ _

/-- **At labels the release reads its prover through the Held.** -/
theorem release_held (string : List Bytes) (prover : part.Prover) {shape : ℕ → TreeShape} (e : shape secret = part.anchor.2) :
    labRun ω (releaseA secret part string hashes prover) = labRun ω (heldA secret part hashes (prover.held string (FlashProve.Compiler.Twin2.coinsOf shape ω secret))) := by
  have a : (labRun ω (buildA (At.anchor secret) 0 part.anchor.2 (part.leaf string prover.secret prover.randomness))).1.root = rootAt ω secret part := by rw [labRun_build]; rfl
  have p : ∀ r, (labRun ω (pointA secret part r)).1 = pointAt ω secret := fun _ => rfl
  have r : digestBytes (FlashProve.Compiler.Twin2.coinsOf shape ω secret).root = rootAt ω secret part := by rw [rootAt, ← e]; exact digest_in (root_length ..)
  simp only [releaseA, heldA, Committed.Prover.held, labRun_bind, a, p, r]
  rfl

/-- The names, shapes and number of copies are the part's. -/
structure Like (held : Held Name) : Prop where
  anchor : held.anchor = (part.anchor.1, part.anchor.2, held.anchor.2.2)
  sealed : held.sealed = (part.sealName, part.sealShape, held.sealed.2.2)
  copies : held.copies = part.copies
  copy : ∀ copy, 1 ≤ copy → copy ≤ part.copies → held.copy copy = (part.copy.1, part.copy.2, (held.copy copy).2.2)

omit [DecidableEq Name] in
theorem like_held (string : List Bytes) (prover : part.Prover) (coins : SetupCoins) : Like part (prover.held string coins) := ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

variable (held : Held Name)

def heldPlay := held.play (tossesAt ω (At.proof secret false))

/-- The one-time proof of a Held, replayed. -/
def heldProof : Out At Bytes :=
  proofAt ω secret part hashes (held.attempts false).1 (heldPlay ω secret held).moves (saltsOf (heldPlay ω secret held).sent) (fun place => (held.anchor.2.2 place).1)
    fun place => (held.sealed.2.2 place).1

/-- The log of the release, by kind. -/
def heldLog : List (Entry At) :=
  lift (At.anchor secret) 0 ((TL.of ω (At.anchor secret) 0).log part.anchor.2 held.anchor.2.2) ++
    ((List.range part.copies).flatMap fun j => lift (At.copy secret (j + 1)) 0 ((TL.of ω (At.copy secret (j + 1)) 0).log part.copy.2 (held.copy (j + 1)).2.2)) ++
    (upperAt ω secret part).2 ++ (labRun ω (pointA secret part (rootAt ω secret part))).2 ++
    lift (At.seal secret) 0 ((TL.of ω (At.seal secret) 0).log part.sealShape held.sealed.2.2) ++
    [(.commitment secret, bits (tagged 7 (part.frame ++ hashes ++ sealAt ω secret part)), ω (.commitment secret))] ++
    ((heldProof ω secret part hashes held).2 ++ treeLogs ω (At.proof secret false) (heldPlay ω secret held).sent 0)

/-- The files of a release from the labels, the options, the index, the values and the proof. -/
structure Gives (made : Release Name) (options index : Bytes) (values : ℕ → Bytes) (proof : Bytes) : Prop where
  commitment : made.commitment = ω (.commitment secret)
  weights : made.weightsFile = options ++ sealAt ω secret part ++ top (upperAt ω secret part).1 ++ index ++ proof
  names : ∀ copy, made.namesFile copy = littleEndian 4 copy ++ copyRootAt ω secret part copy ++ neighbours (upperAt ω secret part).1 [copy - 1] ++ values copy
  data : ∀ copy, made.data copy = (index, values copy)
  statement : ∀ copy, made.statement copy = do
    pure (digestBytes (ω (.commitment secret)) ++ (← hash (tagged 9 (made.weightsFile.take (66 + part.indexLength)))) ++
      (← hash (tagged 9 (littleEndian 4 copy ++ copyRootAt ω secret part copy ++ values copy))))

variable {part held} in
/-- **heldA at labels.** -/
theorem held_replay (like : Like part held) (finds : Finds ω (At.proof secret false) (heldPlay ω secret held).moves 0) (kept : (heldPlay ω secret held).result.2 = true) :
    Gives ω secret part (labRun ω (heldA secret part hashes held)).1 (held.attempts false).1 (heldPlay ω secret held).result.1.1 (heldPlay ω secret held).result.1.2
      (heldProof ω secret part hashes held).1 ∧ (labRun ω (heldA secret part hashes held)).2.Perm (heldLog ω secret part hashes held) := by
  have given : heldPlay ω secret held = (held.attempts false).2.play (tossesAt ω (At.proof secret false))
      [(part.anchor.1, part.anchor.2, held.anchor.2.2), (part.sealName, part.sealShape, held.sealed.2.2)] [] [] := by rw [← like.anchor, ← like.sealed]; rfl
  have roots : (List.range part.copies).map (fun j => (TL.of ω (At.copy secret (j + 1)) 0).root part.copy.2) = (List.range part.copies).map fun j => copyRootAt ω secret part (j + 1) :=
    List.map_congr_left fun j m => by simp [copyRootAt, List.mem_range.1 m]
  have upper : ∀ (trees : List Tree) {β : Type} (k : List (List Bytes) → Addr At β),
      ((trees.zipIdx.mapM fun tree => ask (At.root secret (tree.2 + 1)) (tagged 21 tree.1.root)) >>= fun hashed =>
        levelsA (At.roots secret) 0 1 (Nat.clog 2 hashed.length) hashed >>= k) = upperA secret (trees.map (·.root)) >>= k := fun trees _ k => by
    rw [upperA, LawfulMonad.bind_assoc, List.zipIdx_map, List.mapM_map]; rfl
  have tree : ∀ copy, (((List.range part.copies).map fun j => (labRun ω (buildA (At.copy secret (j + 1)) 0 part.copy.2 (held.copy (j + 1)).2.2)).1).getD (copy - 1) default).root =
      copyRootAt ω secret part copy := fun copy => by
    rw [copyRootAt]
    split_ifs with h
    · simp [List.getD_eq_getElem?_getD, h, labRun_build]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (List.range part.copies).length ≤ copy - 1 by simpa using h)]
  have write := write_replay ω (At.proof secret) held.attempts true part.label
    (part.configuration ++ hashes ++ · ++ sealAt ω secret part ++ top (upperAt ω secret part).1)
    (.cons (shown_of ω (At.anchor secret) 0 part.anchor.2 held.anchor.2.2)
      (.cons (shown_of ω (At.seal secret) 0 part.sealShape held.sealed.2.2) .nil)) (given ▸ finds) fun _ => given ▸ kept
  have a : (labRun ω (buildA (At.anchor secret) 0 part.anchor.2 held.anchor.2.2)).1.root = rootAt ω secret part := by rw [labRun_build]; rfl
  have s : ∀ l, (labRun ω (buildA (At.seal secret) 0 part.sealShape l)).1.root = sealAt ω secret part := fun _ => by rw [labRun_build]; rfl
  have u : labRun ω (upperA secret (((List.range part.copies).map fun j => (labRun ω (buildA (At.copy secret (j + 1)) 0 part.copy.2 (held.copy (j + 1)).2.2)).1).map (·.root))) =
      upperAt ω secret part := by simp only [List.map_map, Function.comp_def, labRun_build, roots, upperAt]
  simp only [heldA, upper, heldProof, heldLog, given]
  simp only [labRun_bind, labRun_pure, labRun_mapM, a, s, u]
  erw [write.1]
  refine ⟨⟨rfl, rfl, fun copy => by rw [← tree copy], fun _ => rfl, fun copy => by rw [← tree copy]; rfl⟩, ?_⟩
  simp only [labRun_build, List.append_nil]
  generalize hw : (labRun ω (writeA (Name := Name) _ _ _ _ _ _)).2 = w
  simp only [List.append_assoc]
  subst hw
  refine .append_left _ (.append_left _ (.append_left _ (.append_left _ (.append_left _ (.append_left _ ?_)))))
  have last := write.2
  simp only [labRun_build] at last
  exact last

/-! ## Inside the trees -/

/-- Oracles with the same names and shapes and the same leaves inside the trees. -/
def Inside' (a b : Oracles Name) : Prop := List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ ∀ place < x.2.1.leaves, x.2.2 place = y.2.2 place) a b

omit ω secret part hashes held in
/-- A regular strategy reads the given oracles inside their trees only. -/
theorem play_inside (τ : Tosses) {given given' : Oracles Name} (same : Inside' given given') : ∀ (s : Strategy Name α) (taken : ℕ) (moves : List (Move Name)) (sent : Oracles Name),
    s.Regular ((sent.reverse ++ given).map fun o => (o.1, o.2.1)) taken → s.play τ given moves sent = s.play τ given' moves sent := by
  intro s
  induction s with
  | done _ => intros; rfl
  | message _ _ ih => exact fun _ _ _ r => ih _ _ _ r
  | oracle _ _ _ _ ih => exact fun _ _ _ r => ih 0 _ _ (by simpa using r.2.2)
  | coins _ _ ih => exact fun _ _ _ r => ih _ _ _ _ (r.2 _ (coins_values ..))
  | draw _ _ ih => exact fun _ _ _ r => ih _ _ _ _ (r.2.2 _ (coins_values ..))
  | work _ _ ih => exact fun _ _ _ r => ih _ _ _ _ r.2
  | answer names places marked next ih =>
    intro taken moves sent r
    have all : Inside' (sent.reverse ++ given) (sent.reverse ++ given') := List.rel_append (List.forall₂_same.2 fun _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩) same
    have one : ∀ {a b : Oracles Name}, Inside' a b → ∀ name, (∃ shape ∈ (a.map fun o => (o.1, o.2.1)).lookup name, ∀ place ∈ places, place < shape.leaves) →
        (a.lookup name).map (fun o => places.map fun place => (o.2 place).2) = (b.lookup name).map fun o => places.map fun place => (o.2 place).2 := fun h name => by
      induction h with
      | nil => exact fun _ => rfl
      | @cons x y _ _ xy _ ih =>
        obtain ⟨n, sh, l⟩ := x
        obtain ⟨_, _, l'⟩ := y
        obtain ⟨rfl, rfl, e⟩ := xy
        simp only [List.map_cons, List.lookup_cons]
        cases name == n
        · exact ih
        · rintro ⟨_, ⟨⟩, h⟩
          exact congrArg some (List.map_congr_left fun p m => by rw [e p (h p m)])
    simp only [Strategy.play, List.map_filterMap, List.filterMap_congr fun name m => one all name (r.1 name m)]
    exact ih _ _ _ r.2

omit [DecidableEq Name] ω secret part hashes held in
theorem TL.log_inside (t : TL) (shape : TreeShape) {a b : Leaves} (same : ∀ place < shape.leaves, a place = b place) : t.log shape a = t.log shape b := by
  unfold TL.log
  rw [List.flatMap_congr fun p m => by rw [same p (List.mem_range.1 m)]]

omit [DecidableEq Name] ω secret hashes in
variable {part held} in
theorem Like.trim (like : Like part held) : Like part held.trim := by
  refine ⟨?_, like.sealed, like.copies, fun copy one le => ?_⟩
  · simp only [Held.trim]; rw [like.anchor]
  · simp only [Held.trim, if_pos (And.intro one (like.copies ▸ le))]; rw [like.copy copy one le]

omit part hashes in
variable {held} in
theorem heldPlay_trim (regular : (held.attempts false).2.Regular ([held.anchor, held.sealed].map fun o => (o.1, o.2.1)) 0) : heldPlay ω secret held.trim = heldPlay ω secret held :=
  (play_inside _ (given := [held.anchor, held.sealed]) (given' := [held.trim.anchor, held.trim.sealed]) (.cons ⟨rfl, rfl, fun _ h => (if_pos h).symm⟩ (.cons ⟨rfl, rfl, fun _ _ => rfl⟩ .nil)) _ 0 [] [] regular).symm

omit ω secret part hashes held in
/-- The answers of a regular strategy stay inside a given tree. -/
theorem regular_inside (τ : Tosses) (given : Oracles Name) {name : Name} {shape : TreeShape} : ∀ (s : Strategy Name α) (trees taken) (moves : List (Move Name)) (sent : Oracles Name),
    s.Regular trees taken → trees.lookup name = some shape → (∀ place ∈ opened moves name, place < shape.leaves) →
    ∀ place ∈ opened (s.play τ given moves sent).moves name, place < shape.leaves := by
  intro s
  induction s with
  | done _ => exact fun _ _ _ _ _ _ h => h
  | message _ _ ih => exact fun _ _ _ _ r e h => ih _ _ _ _ r e (by simpa [opened] using h)
  | oracle n _ _ _ ih =>
    intro trees _ _ _ r e h
    have ne : (name == n) = false := beq_false_of_ne fun q => by rw [q, r.1] at e; cases e
    exact ih _ _ _ _ r.2.2 (by rw [List.lookup_cons, ne, e]) (by simpa [opened] using h)
  | coins _ _ ih => exact fun _ _ _ _ r e h => ih _ _ _ _ _ (r.2 _ (coins_values ..)) e (by simpa [opened] using h)
  | draw _ _ ih => exact fun _ _ _ _ r e h => ih _ _ _ _ _ (r.2.2 _ (coins_values ..)) e (by simpa [opened] using h)
  | work _ _ ih => exact fun _ _ _ _ r e h => ih _ _ _ _ _ r.2 e (by simpa [opened] using h)
  | answer names places marked next ih =>
    intro trees _ moves _ r e h
    refine ih _ _ _ _ r.2 e fun place m => ?_
    simp only [opened, List.flatMap_append, List.toFinset_append, Finset.mem_union, List.flatMap_singleton] at m
    rcases m with m | m
    · exact h place m
    · split_ifs at m with n
      · obtain ⟨_, q, inside⟩ := r.1 name n
        obtain rfl := Option.some.inj (e.symm.trans q)
        exact inside place (List.mem_toFinset.1 m)
      · simp at m

variable {part held}

theorem heldProof_trim (like : Like part held) (regular : (held.attempts false).2.Regular ([held.anchor, held.sealed].map fun o => (o.1, o.2.1)) 0) :
    heldProof ω secret part hashes held.trim = heldProof ω secret part hashes held := by
  have inside := regular_inside (tossesAt ω (At.proof secret false)) [held.anchor, held.sealed] (name := held.anchor.1) (shape := held.anchor.2.1) _ _ _ [] [] regular (by simp) (by simp [opened])
  simp only [heldProof, heldPlay_trim ω secret regular, proofAt, attemptA, labRun_bind]
  rw [replay_congr ω _ _ _ (heldPlay ω secret held).moves _ _ (seenAt ω secret part (fun place => (held.trim.anchor.2.2 place).1) fun place => (held.trim.sealed.2.2 place).1)
    (seenAt ω secret part (fun place => (held.anchor.2.2 place).1) fun place => (held.sealed.2.2 place).1) _ _ (fun _ => id)
    (.cons ⟨rfl, .of_salts rfl fun place m => ?_⟩ (.cons ⟨rfl, fun _ _ _ _ _ _ => rfl⟩ .nil)) fun _ _ => ⟨rfl, fun _ _ _ _ _ _ => rfl⟩]
  · rfl
  · have := inside place ((congrArg (·.1) like.anchor : held.anchor.1 = part.anchor.1) ▸ m)
    simp only [TL.shown, Held.trim, if_pos this]

theorem heldLog_trim (like : Like part held) (regular : (held.attempts false).2.Regular ([held.anchor, held.sealed].map fun o => (o.1, o.2.1)) 0) :
    heldLog ω secret part hashes held.trim = heldLog ω secret part hashes held := by
  simp only [heldLog, heldProof_trim ω secret hashes like regular, heldPlay_trim ω secret regular]
  rw [TL.log_inside _ part.anchor.2 (a := held.trim.anchor.2.2) (b := held.anchor.2.2) fun place h => if_pos (by rw [like.anchor]; exact h),
    List.flatMap_congr fun j m => by
      rw [TL.log_inside _ part.copy.2 (a := (held.trim.copy (j + 1)).2.2) (b := (held.copy (j + 1)).2.2) fun place h => by
        have le : j + 1 ≤ part.copies := List.mem_range.1 m
        simp only [Held.trim, if_pos (And.intro (Nat.le_add_left 1 j) (like.copies ▸ le))]
        exact if_pos (by rw [like.copy _ (Nat.le_add_left ..) le]; exact h)]]
  rfl

/-- **The release at a kept, regular first attempt, from the trimmed Held.** -/
theorem release_trim (string : List Bytes) (prover : part.Prover) {shape : ℕ → TreeShape} (e : shape secret = part.anchor.2) :
    let held := prover.held string (FlashProve.Compiler.Twin2.coinsOf shape ω secret)
    (held.attempts false).2.Regular ([held.anchor, held.sealed].map fun o => (o.1, o.2.1)) 0 →
    Finds ω (At.proof secret false) (heldPlay ω secret held.trim).moves 0 → (heldPlay ω secret held.trim).result.2 = true →
    Gives ω secret part (labRun ω (releaseA secret part string hashes prover)).1 (held.trim.attempts false).1 (heldPlay ω secret held.trim).result.1.1
      (heldPlay ω secret held.trim).result.1.2 (heldProof ω secret part hashes held.trim).1 ∧
    (labRun ω (releaseA secret part string hashes prover)).2.Perm (heldLog ω secret part hashes held.trim) := by
  intro held regular
  rw [heldPlay_trim ω secret regular, heldProof_trim ω secret hashes (like_held ..) regular, heldLog_trim ω secret hashes (like_held ..) regular, release_held ω secret part hashes string prover e]
  exact held_replay ω secret hashes (like_held ..)

end HashCore.Hide.Twin2
