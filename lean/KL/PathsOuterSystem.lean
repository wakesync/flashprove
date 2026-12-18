-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsOuterSystem.lean: the seals of one-time programs, packed behind the batch's, and the verifier that takes them. -/
import KL.PathsOuter
import KL.OnceSame
namespace KL.Guarded
open Function FlashProve FlashProve.Compiler VerifiableInference Paths
variable {p : ℕ} [Big p] (S : Guarded p) (frames : Bool → Bytes)
/-- The one-time program of model or safeguard has an index. -/
def hasIndex (guard : Bool) : Bool := (S.stack guard).once.near.isSome
/-- Tag and seal take so many bytes. -/
def stampLength (guard : Bool) : ℕ := if S.hasIndex guard then 128 + 32 * (S.stack guard).onceSizes.2.2 else 0
/-- Tag and seal of a one-time program, behind n bytes of the batch's seal. -/
def stampAt (n : ℕ) (guard : Bool) (sealed : Bytes) : Tag × Bytes := let own := (sealed.drop (n + bif guard then S.stampLength false else 0)).take (S.stampLength guard)
  (⟨own.takeD 64 0, List.takeD_length ..⟩, own.drop 64)
noncomputable def onceKey (guard : Bool) (stamp : Tag × Bytes) : Option (Once ℕ) := if S.hasIndex guard then some ((S.stack guard).onceKey (S.stackAt guard) stamp.1.1 stamp.2) else none
noncomputable def takeOnce (guard : Bool) (stamp : Tag × Bytes) : Check Unit := if S.hasIndex guard then (S.stack guard).unsealsOnce (frames guard) stamp.1 stamp.2 else pure ()
noncomputable def makeOne (guard : Bool) : DeterministicOracleAlgorithm (Paths.Indexed Tag) :=
  if S.hasIndex guard then (S.stack guard).indexerOnce (frames guard) else pure ⟨⟨List.replicate 64 0, List.length_replicate⟩, [], default, default⟩
/-- **The indexers of both one-time programs.** -/
noncomputable def makeOnce : DeterministicOracleAlgorithm (Bool → Paths.Indexed Tag) := do
  let model ← S.makeOne frames false
  let safeguard ← S.makeOne frames true
  pure fun guard => bif guard then safeguard else model
/-- The bytes that proofs and links hash, and those that are packed. -/
def tagsOf (made : Bool → Paths.Indexed Tag) (guard : Bool) : Bytes := if S.hasIndex guard then (made guard).tag.1 else []
def stampsOf (made : Bool → Paths.Indexed Tag) (guard : Bool) : Bytes := if S.hasIndex guard then (made guard).tag.1 ++ (made guard).sealed else []
noncomputable def keysOf (made : Bool → Paths.Indexed Tag) := (S.onceKey false ((made false).tag, (made false).sealed), S.onceKey true ((made true).tag, (made true).sealed))
noncomputable def directOf (made : Bool → Paths.Indexed Tag) (guard : Bool) : Option (Direct ℕ) := if S.hasIndex guard then some ((S.stack guard).onceDirect (S.stackAt guard) (made guard).tag.1) else none
noncomputable def onceAtPacked (n : ℕ) (sealed : Bytes) := (S.onceKey false (S.stampAt n false sealed), S.onceKey true (S.stampAt n true sealed))
noncomputable def takePacked (n : ℕ) (sealed : Bytes) : Check Unit := do
  _root_.guard (sealed.length = n + S.stampLength false + S.stampLength true)
  S.takeOnce frames false (S.stampAt n false sealed)
  S.takeOnce frames true (S.stampAt n true sealed)
def ownLength : ℕ := 64 + 32 * S.indexSizes.2.2
variable (front : ℕ) (frame : Bytes) (U : ServiceTypes) (proof : U.Package → ProofFiles)
/-- **The verifier under keys for the batch and for the one-time files.** -/
noncomputable def outer : Outer (S.taggedModes front U proof) where
  inner := S.sealing front frame U proof
  own _ sealed := sealed.take S.ownLength
  once _ := S.onceAtPacked S.ownLength
  take _ := S.takePacked frames S.ownLength
  make := S.makeOnce frames
  pack _ sealed made := sealed ++ S.stampsOf made false ++ S.stampsOf made true
  keys := S.keysOf
  direct := S.directOf
theorem guard_rounds (l s) : S.indexScheme.rounds S.guardLayout l s = (S.stackAt true s).scheme.rounds (S.stackAt true s).schemeLayout l s := funext fun o => by
  unfold Iop.Scheme.rounds; simp only [index_proof]; cases l <;> rfl
theorem held_all (tags : Bool → Bytes) : held (S.taggedModes front U proof) (fun g => some ((S.stack g).onceDirect (S.stackAt g) (tags g))) = (S.onceTagged tags).taggedModes front U proof := by
  let T := (S.onceTagged tags).tagged front
  have e l : (fun s => let A := (S.stackAt true s).tagged (tags true); A.scheme.rounds A.schemeLayout l s) = T.indexScheme.rounds T.guardLayout l := funext fun s => (T.guard_rounds l s).symm
  have a : Direct.links (some ((S.stack true).onceDirect (S.stackAt true) (tags true))) (S.taggedModes front U proof).safeguardLink = ((S.onceTagged tags).taggedModes front U proof).safeguardLink := congrArg (LinkProof.mk _) (e true)
  have b : (S.taggedModes front U proof).safeguard.map (Direct.part (some ((S.stack true).onceDirect (S.stackAt true) (tags true)))) = ((S.onceTagged tags).taggedModes front U proof).safeguard := by
    let part (c : Bytes) (r : List Bytes → Bytes → Rounds ℕ Bytes) : Committed ℕ S.Bare := { ((S.tagged front).indexScheme.dress (S.tagged front).guardLayout).salted with configuration := c, rounds := fun s o => if o.getD 0 0 = 0 then r s o else .reject }
    refine (congrArg (some <| part (S.guard.bound ++ tags true ++ S.guardFrame) ·) (e false)).trans (congrArg some ?_)
    show part _ _ = (T.indexScheme.dress T.guardLayout).salted
    unfold Committed.salted Iop.Scheme.dress; rfl
  exact congrArg₂ (fun x y => ({ (S.onceTagged tags).taggedModes front U proof with safeguard := x, safeguardLink := y } : Modes _ _ _ _)) b a
/-- **The verifier that holds the one-time words is that of the system with the tags in its first bytes.** -/
theorem held_eq (made) : held (S.taggedModes front U proof) (S.directOf made) = (S.onceTagged (S.tagsOf made)).taggedModes front U proof := by
  let M := S.taggedModes front U proof; let T := S.tagged front
  have non (A : System p) (R) : A.onceDirect R [] = ⟨A.bound ++ A.frame, fun s => ((R s).scheme.dress (R s).schemeLayout).rounds s, fun s => (R s).scheme.rounds (R s).schemeLayout true s⟩ := by
    have (A : System p) : A.tagged [] = A := by rw [System.tagged, List.append_nil]
    rw [System.onceDirect, List.append_nil]; congr 1 <;> funext s <;> rw [this]
  have e l : T.indexScheme.rounds T.guardLayout l = fun s => (S.stackAt true s).scheme.rounds (S.stackAt true s).schemeLayout l s := funext fun s => T.guard_rounds l s
  have a : Direct.part none M.model = Direct.part (some ((S.stack false).onceDirect (S.stackAt false) [])) M.model ∧ Direct.links none M.modelLink = Direct.links (some ((S.stack false).onceDirect (S.stackAt false) [])) M.modelLink := by
    rw [non]; exact ⟨rfl, rfl⟩
  have b : M.safeguard.map (Direct.part none) = M.safeguard.map (Direct.part (some ((S.stack true).onceDirect (S.stackAt true) []))) ∧ Direct.links none M.safeguardLink = Direct.links (some ((S.stack true).onceDirect (S.stackAt true) [])) M.safeguardLink := by
    rw [non]; exact ⟨congrArg (fun r : List Bytes → Bytes → Rounds ℕ Bytes => some ({ (T.indexScheme.dress T.guardLayout).salted with rounds := fun s o => if o.getD 0 0 = 0 then r s o else .reject } : Committed ℕ S.Bare)) (e false), congrArg (LinkProof.mk _) (e true)⟩
  have k guard {A : Type 1} {B : Type} (f : Option (Direct ℕ) → A) (g : Option (Direct ℕ) → B) (e : f none = f (some ((S.stack guard).onceDirect (S.stackAt guard) [])) ∧ g none = g (some ((S.stack guard).onceDirect (S.stackAt guard) []))) :
      (f (S.directOf made guard), g (S.directOf made guard)) = (f (some ((S.stack guard).onceDirect (S.stackAt guard) (S.tagsOf made guard))), g (some ((S.stack guard).onceDirect (S.stackAt guard) (S.tagsOf made guard)))) := by
    unfold directOf tagsOf; split; exacts [rfl, Prod.ext e.1 e.2]
  rw [← held_all]
  exact congrArg₂ (fun (x : _ × _) (y : _ × _) => ({ M with model := x.1, modelLink := x.2, safeguard := y.1, safeguardLink := y.2 } : Modes _ _ _ _))
    (k false (Direct.part · M.model) (Direct.links · M.modelLink) a) (k true (fun D => M.safeguard.map (Direct.part D)) (Direct.links · M.safeguardLink) b)
variable {S} in
/-- What the indexers make has the lengths that are packed. -/
theorem packed {made : Bool → Paths.Indexed Tag} (long : ∀ guard, S.hasIndex guard → (made guard).sealed.length = 64 + 32 * (S.stack guard).onceSizes.2.2) {sealed : Bytes} {n} (own : sealed.length = n) :
    let all := sealed ++ S.stampsOf made false ++ S.stampsOf made true
    all.take n = sealed ∧ all.length = n + S.stampLength false + S.stampLength true ∧ ∀ guard, S.hasIndex guard → S.stampAt n guard all = ((made guard).tag, (made guard).sealed) := by
  have l guard : (S.stampsOf made guard).length = S.stampLength guard := by
    unfold stampsOf stampLength; split; swap; · rfl
    rw [List.length_append, (made guard).tag.2, long _ ‹_›]; omega
  refine ⟨by rw [List.append_assoc, List.take_left' own], by simp only [List.length_append, own, l], fun guard has => ?_⟩
  have e : ((sealed ++ S.stampsOf made false ++ S.stampsOf made true).drop (n + bif guard then S.stampLength false else 0)).take (S.stampLength guard) = (made guard).tag.1 ++ (made guard).sealed := by
    refine .trans ?_ (show S.stampsOf made guard = _ from if_pos has)
    cases guard
    · rw [List.append_assoc, cond_false, Nat.add_zero, List.drop_left' own, List.take_left' (l _)]
    · rw [cond_true, List.drop_left' (by rw [List.length_append, own, l]), List.take_of_length_le (l _).le]
  simp only [stampAt, e, List.drop_left' (made guard).tag.2]
  exact congrArg (·, _) (Subtype.ext ((List.takeD_eq_take _ (by simp [(made guard).tag.2])).trans (List.take_left' (made guard).tag.2)))
variable {S frames} in
theorem made_eq {guard} (has : S.hasIndex guard) (h : Hash) : (S.makeOnce frames).evaluate h guard = ((S.stack guard).indexerOnce (frames guard)).evaluate h := by
  cases guard <;> simp only [makeOnce, makeOne, evaluate_bind, evaluate_pure, cond_true, cond_false, if_pos has]
variable {S frame} in
theorem unseals_length {h m sealed} (taken : Check.at h (S.unseals frame m sealed) = some ()) : sealed.length = S.ownLength := by
  simp only [unseals, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at taken
  obtain ⟨_, -, _, -, ⟨-, a, -⟩, -⟩ := taken; exact a
variable {S} in
theorem FormedOnce.packs (F : S.FormedOnce) (h : Hash) {n} {sealed : Bytes} (own : sealed.length = n) : let made := (S.makeOnce frames).evaluate h; let all := sealed ++ S.stampsOf made false ++ S.stampsOf made true
    all.take n = sealed ∧ S.onceAtPacked n all = S.keysOf made ∧ Check.at h (S.takePacked frames n all) = some () := by
  intro made all
  obtain ⟨a, b, c⟩ := packed (S := S) (made := made) (fun guard has => by rw [show made guard = _ from made_eq has h]; exact ((F.1 guard has).honest _ h).1) own
  have key guard : S.onceKey guard (S.stampAt n guard all) = S.onceKey guard ((made guard).tag, (made guard).sealed) := by unfold onceKey; split; exacts [by rw [c _ ‹_›], rfl]
  have took guard : Check.at h (S.takeOnce frames guard (S.stampAt n guard all)) = some () := by
    unfold takeOnce; split; swap; · rfl
    rw [c _ ‹_›, show made guard = _ from made_eq ‹_› h]; exact ((F.1 guard ‹_›).honest _ h).2.1
  exact ⟨a, Prod.ext (key false) (key true), by simp only [takePacked, Check.at_bind, Check.at_guard, if_pos (show all.length = _ from b), Option.bind_some, took]⟩
variable {S} in
/-- **The indexers' seals are taken, and their keys fit.** -/
theorem FormedOnce.honest (F : S.FormedOnce) (h : Hash) : (S.outer frames front frame U proof).Honest h ((S.makeOnce frames).evaluate h) := by
  have k guard {A} (part : Committed ℕ A) (a : part.anchor.1 = given) (b : part.sealName = dom) : let made := (S.makeOnce frames).evaluate h guard
      Once.Honest part h ((drawString S.index.pieces).evaluate h) (S.onceKey guard (made.tag, made.sealed)) (S.directOf ((S.makeOnce frames).evaluate h) guard) made.word made.tree := by
    unfold onceKey directOf; split; swap; · rfl
    have := stackAt_same F guard ((drawString S.index.pieces).evaluate h)
    rw [made_eq ‹_›]; exact ((F.1 guard ‹_›).honest (frames guard) h).2.2 _ _ this.1 this.2.1 this.2.2 part a b
  exact ⟨fun _ _ taken => F.packs frames h (unseals_length taken), k false _ rfl rfl, by rintro _ ⟨⟩; exact k true _ rfl rfl⟩
variable {S}
theorem FormedOnce.few_make (F : S.FormedOnce) : Counted.Few (S.makeOnce frames) (2 ^ 42) Any :=
  have k guard : Counted.Few (S.makeOne frames guard) (41 * 2 ^ 35 + 4) Any := by unfold makeOne; split; exacts [(F.1 guard ‹_›).few_indexer _, Counted.done trivial]
  Counted.step (k false) (fun _ _ => Counted.step (k true) (fun _ _ => Counted.done trivial) (by omega)) (by omega)
open Counted in
theorem FormedOnce.few_one (F : S.FormedOnce) (guard) (has : S.hasIndex guard) {A} (part : Committed ℕ A) (free : part.publicFiles = []) (a : Small 35 part.anchor.2) (t z s c f w r) :
    Few (m := DeterministicOracleAlgorithm) (((S.stack guard).onceKey (S.stackAt guard) t z).paste part s c f w r) (2 ^ 45 + 100) Any := by
  have b : Small 35 part.sealShape := ⟨by simp [Committed.sealShape], nofun⟩
  refine few_le (m := DeterministicOracleAlgorithm) (Once.paste_few (n := 53) (m := 47 + 2 ^ 45) ?_ fun o u roots small => ?_) (by omega)
  · iterate 4 refine Counted.step (few_read _) (fun _ _ => ?_) (Nat.zero_le _)
    refine Counted.step (a := 1) (P := Any) (liftR (by simp only [Committed.commitment, Committed.fileHashes, free, List.mapM_nil, pure_bind]; exact few_digest _)) (fun _ _ => Counted.step (guardR _) (fun _ _ => Counted.step (liftR (few_files _ (by rw [show _ = _ from free]; decide))) (fun _ _ => Counted.step (a := 48) (P := Any) ?_ (fun _ _ =>
      Counted.step (liftR (few_chain ..)) (fun _ _ => done (List.forall_mem_cons.2 ⟨a, List.forall_mem_singleton.2 b⟩)) (by omega)) (by omega)) (by omega)) (Nat.zero_le _)) (by omega)
    refine Counted.step (a := 0) (P := Any) (fun _ => done trivial) (fun _ _ => Counted.step (few_opening b _ _) (fun _ _ => Counted.step (a := 2) (P := Any) (liftR (Counted.step (few_chain ..) (fun _ _ => few_cell _ _) (by omega))) (fun _ _ =>
      Counted.step (guardR _) (fun _ _ => Counted.step (a := 0) (P := Any) (fun _ => done trivial) (fun _ _ => done trivial) (Nat.zero_le _)) (Nat.zero_le _)) (by decide)) (by decide)) (Nat.zero_le _)
  · show Few (recode indexWord _ (System.onceRounds _ z o) u roots) _ _
    unfold System.onceRounds; split; swap; · exact failR
    unfold recode; rw [if_neg (by decide)]
    refine Counted.step (few_spent (n := 46) (mono (few_mapM (c := 46) fun name _ => ?_) (fun _ _ => trivial) le_rfl)) (fun _ _ => Counted.step (liftR (few_flush u)) (fun _ _ => Counted.step (a := 2 ^ 45) (P := Any) ?_ (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)
    · split; swap; · exact failR
      rename_i shape root known
      obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 known
      exact few_opening (small (name, shape, root) (by simp)) _ _
    · obtain ⟨v, e, costs, -⟩ := (((F.at guard s has).1.tagged t).calm z (Iop.isSecond o) _).2
      dsimp only; rw [e]; exact few_recode (cards := fun _ => 0) (fun _ => done trivial) costs small
open Counted in
theorem FormedOnce.few_paste (F : S.FormedOnce) (yes : S.passes) (made cs files) : Few ((S.outer frames front frame U proof).paste made cs files) (S.index.pieces.length + 2 * (2 ^ 45 + 100)) Any := by
  have k := @F.few_one
  refine Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => Counted.step (a := 2 ^ 45 + 100) (P := Any) ?_ (fun _ _ => Counted.step (a := 2 ^ 45 + 100) (P := Any) ?_ (fun _ _ => done trivial) ?_) ?_) ?_
  · show Few (Option.elim (S.onceKey false _) _ _) _ _
    unfold onceKey; split; exacts [k false ‹_› _ rfl (small_salted (S.model.sizes (sides yes).1).1) .., done trivial]
  · show Few (Option.elim (Option.bind (S.onceKey true _) _) _ _) _ _
    unfold onceKey; split; exacts [k true ‹_› _ rfl (small_salted (S.safe.sizes (sides yes).2).1) .., done trivial]
  all_goals rw [show (S.taggedModes front U proof).randomString = S.index.pieces from rfl]; omega
end KL.Guarded
