-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceMember.lean: systems that are fixed ahead, under any tags and seals of batch and one-time programs, are members of one family, whose checks are those of KL/PathsOuter. After KL/PathsMember. -/
import KL.OnceRoster
import KL.AnyOnce
import KL.PathsMember
import KL.PathsOuterSystem
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Guarded
open Function FlashProve FlashProve.Compiler VerifiableInference AnyFiles Counted
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]
abbrev Seals : Type := Bool → Tag × Bytes
/-- The bytes that the one-time proofs hash, and their seals. -/
def tagsBy (A : Guarded p) (t : Seals) (b : Bool) : Bytes := if A.hasIndex b then (t b).1.1 else []
def stampBy (A : Guarded p) (frames : Bool → Bytes) (t : Seals) (b : Bool) : Option Stamp := if A.hasIndex b then some ⟨frames b, (t b).1.1, (t b).2⟩ else none
/-- The seals in a proof's bytes. -/
def unpacked (A : Guarded p) (sealed : Bytes) : Seals × Bytes :=
  ((A.stampAt A.ownLength · sealed), if sealed.length = A.ownLength + A.stampLength false + A.stampLength true then sealed.take A.ownLength else [])
theorem Vouched.onceTagged {A : Guarded p} {round total} (c : A.Vouched round total) (tags) : (A.onceTagged tags).Vouched round total := c.renamed _ _ A.frame A.guardFrame A.describe
theorem Formed.onceTagged {A : Guarded p} (F : A.Formed) (tags) : (A.onceTagged tags).Formed := ⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, F.8⟩
variable {I : Type} (S : I → Guarded p) (m : ∀ i, (S i).Mode) (wide : I → List Token → List Token → Option (ℕ → Leaves (ZMod p))) (front : ℕ) (frame : I → Bytes) (frames : I → Bool → Bytes)
abbrev taggedBy (q : I × Seals) : Guarded p := (S q.1).onceTagged ((S q.1).tagsBy q.2)
/-- A system with all tags and seals. -/
abbrev underAll : (I × Seals) × Tag × Bytes → AnyFiles.Member ℕ (System.Outcome p) ℕ :=
  sealedOnce (fun q => (taggedBy S q.1).tagged front) (fun q => (m q.1.1, q.2.1)) (wide ·.1.1) (fun q => some ⟨frame q.1.1, q.2.1.1, q.2.2⟩) (fun _ _ => True) (fun q => (S q.1.1).stampBy (frames q.1.1) q.1.2) fun _ _ _ => True
/-- Where an ID stands in a first input. -/
def placeOf (fronts : Bool → ℕ) (x : Bytes) : ℕ :=
  if e : ∃ q : Bool × Bool, ∃ st, x = firstInput (label (some (q.1, some q.2))) st then 36 + (labelBytes (label (some (e.choose.1, some e.choose.2)))).length + fronts e.choose.1 else 41 + front
def allPlace (fronts : Bool → ℕ) (x : Bytes) : List HashCore.Dig := [HashCore.Game.digAt x (placeOf front fronts x)]
theorem placeOf_batch (fronts st) : placeOf front fronts (firstInput "batch" st) = 41 + front := dif_neg fun ⟨_, _, e⟩ => nomatch (first_inj (k := none) e).1
theorem placeOf_once (fronts b l st) : placeOf front fronts (firstInput (label (some (b, some l))) st) = 36 + (labelBytes (label (some (b, some l)))).length + fronts b := by
  have e : ∃ q : Bool × Bool, ∃ r, firstInput (label (some (b, some l))) st = firstInput (label (some (q.1, some q.2))) r := ⟨(b, l), st, rfl⟩
  obtain ⟨_, a⟩ := e.choose_spec; have := (first_inj a).1; simp only [Option.some.injEq, Prod.mk.injEq] at this
  rw [placeOf, dif_pos e, ← this.1, ← this.2]
/-- The one-time programs of a side all have an index or none, first bytes of one length, and one index for a frame. -/
structure OnceKin (fronts : Bool → ℕ) : Prop where
  formed : ∀ i, (S i).FormedOnce
  has : ∀ i j b, (S i).hasIndex b = (S j).hasIndex b
  long : ∀ i b, (S i).hasIndex b → ((S i).stack b).bound.length = fronts b
  index : ∀ i j b b', (S i).hasIndex b → (S j).hasIndex b' → frames i b = frames j b' → (((S i).stack b).once.near, (S i).pt) = (((S j).stack b').once.near, (S j).pt) ∧ ((S i).stack b).onceRows = ((S j).stack b').onceRows
  apart : ∀ i j b, (S i).hasIndex b → frames i b ≠ frame j
variable {S m wide front frame frames} {fronts : Bool → ℕ} {round total : ℚ≥0} (T : ServiceTypes) (proof : T.Package → ProofFiles) (c : ∀ i, (S i).Vouched round total) (F : ∀ i, (S i).Formed) (K : OnceKin S frame frames fronts)
theorem half_tagged {A : I → Guarded p} {tags : I → Bool → Bytes} (i σ b) : half (fun i => (A i).onceTagged (tags i)) i σ b = (half A i σ b).tagged (tags i b) := by cases b <;> rfl
theorem masked_once {A : System p} (G : A.FormedOnce) : A.masked.onceRounds = A.onceRounds ∧ A.masked.onceRows = A.onceRows := by
  have e : A.masked.seen false A.masked.onceData = A.seen false A.onceData := by
    funext z a i; simp only [System.seen, System.masked, Programs.part, Bool.false_eq_true, if_false]; split_ifs <;> rfl
  exact ⟨funext₂ fun _ _ => by simp only [System.onceRounds, e]; rfl, by rw [System.onceRows, e]; rfl⟩
theorem halfAt_once {A : Guarded p} (G : A.FormedOnce) {b} (has : A.hasIndex b) (s) : (A.halfAt b s).onceRounds = (A.stackAt b s).onceRounds ∧ (A.halfAt b s).onceRows = (A.stack b).onceRows := by
  have k := G.at b s has
  cases b; exacts [⟨rfl, rfl⟩, ⟨(masked_once k.1).1, (masked_once k.1).2.trans k.2⟩]
include K in
theorem OnceKin.cut {i j : I × Seals} {b} (e : ((taggedBy S i).stack b).bound ++ ((S i.1).stack b).frame = ((taggedBy S j).stack b).bound ++ ((S j.1).stack b).frame) :
    ((S i.1).stack b).bound ++ ((S i.1).stack b).frame = ((S j.1).stack b).bound ++ ((S j.1).stack b).frame ∧ (S i.1).tagsBy i.2 b = (S j.1).tagsBy j.2 b := by
  rw [stack_tagged, stack_tagged] at e
  change _ ++ (S i.1).tagsBy i.2 b ++ _ = _ ++ (S j.1).tagsBy j.2 b ++ _ at e
  unfold tagsBy at e ⊢; rw [← K.has i.1 j.1 b] at e ⊢
  split <;> rename_i has; swap; · exact ⟨by simpa [has] using e, rfl⟩
  simp only [if_pos has] at e
  obtain ⟨x, y⟩ := List.append_inj e (by simp [K.long _ _ has, K.long _ _ (K.has i.1 j.1 b ▸ has), (i.2 b).1.2, (j.2 b).1.2])
  obtain ⟨x, z⟩ := List.append_inj' x ((i.2 b).1.2.trans (j.2 b).1.2.symm)
  exact ⟨congrArg₂ _ x y, z⟩
include K in
theorem Alike.onceTagged (k : Alike S m wide (fun _ => []) fun _ _ _ => True) : Alike (taggedBy S) (m ·.1) (wide ·.1) (fun _ => []) fun _ _ _ => True := by
  refine ⟨(k.wider ·.1), fun _ _ _ _ _ _ _ _ _ => id, fun i j σ b l _ _ _ _ e => ?_, fun i j σ b _ _ _ _ => ?_, fun i j σ _ _ _ _ x y z => ?_⟩
  · obtain ⟨x, y⟩ := K.cut (i := i) (j := j) (b := b) (by cases b <;> exact e)
    have q := k.once i.1 j.1 σ b l [] trivial trivial trivial (by cases b <;> exact x)
    have t := q.texts; simp only [Prod.mk.injEq] at t
    rw [half_tagged (A := fun q : I × Seals => S q.1), half_tagged (A := fun q : I × Seals => S q.1), y]
    exact ⟨q.1, by simp only [Prod.mk.injEq]; exact ⟨t.1, t.2.1, t.2.2.1, congrArg (· ++ _) t.2.2.2.1, t.2.2.2.2⟩, q.3, q.4, q.5⟩
  · have := k.point i.1 j.1 σ b [] trivial trivial trivial; cases b <;> exact this
  · have q := k.batch i.1 j.1 σ [] trivial trivial trivial x y z; exact ⟨q.1, q.2, q.3, q.4, q.5, q.6⟩
variable (long : ∀ i, front ≤ ((S i).describe (m i)).length) (k : Alike S m wide (fun _ => []) fun _ _ _ => True)
  (one : ∀ i j, frame i = frame j → ((S i).indexSizes, (S i).index.words, (S i).pt) = ((S j).indexSizes, (S j).index.words, (S j).pt) ∧ ∀ σ, (strungAt S i σ).trueRows (m i) = (strungAt S j σ).trueRows (m j))
include c F K long k one in
/-- What the rosters ask. -/
theorem all_parts : let A := fun q : (I × Seals) × Tag × Bytes => (taggedBy S q.1).tagged front; let z (q : (I × Seals) × Tag × Bytes) : Option Stamp := some ⟨frame q.1.1, q.2.1.1, q.2.2⟩; let more := allPlace front fronts
    (∀ q, (A q).Vouched round total) ∧ Alike A (fun q => (m q.1.1, q.2.1)) (wide ·.1.1) more (fun _ _ _ => True) ∧ Stamps A (fun q => (m q.1.1, q.2.1)) z (fun _ _ => True) more (fun _ _ _ => True) ∧
    OnceStamps A z (fun _ _ => True) (fun q => (S q.1.1).stampBy (frames q.1.1) q.1.2) (fun _ _ _ => True) more (fun _ _ _ => True) ∧
    ∀ (q : (I × Seals) × Tag × Bytes) σ, (∀ F, let B := strungAt S (q.1.1 : I) σ; ∀ f ∈ B.index.sure ++ B.index.far, f.Says { B.toGround with Format := F } (B.batchData (m q.1.1)) 0) →
      ∀ F, let B := strungAt A q σ; ∀ f ∈ B.index.sure ++ B.index.far, f.Says { B.toGround with Format := F } (B.batchData (m q.1.1, q.2.1)) 0 := by
  intro A z more
  have G (q : I × Seals) : (taggedBy S q).Formed := (F q.1).onceTagged _
  obtain ⟨a, tags⟩ := (k.onceTagged K).tagged (front := front) G (long ·.1)
  have stamp {q : (I × Seals) × Tag × Bytes} {b t} (e : t ∈ (S q.1.1).stampBy (frames q.1.1) q.1.2 b) : (S q.1.1).hasIndex b ∧ t = ⟨frames q.1.1 b, (q.1.2 b).1.1, (q.1.2 b).2⟩ := by
    unfold stampBy at e; split at e; exacts [⟨‹_›, (Option.some.inj e).symm⟩, nomatch e]
  have stack (q : (I × Seals) × Tag × Bytes) b : (A q).stack b = ((S q.1.1).stack b).tagged ((S q.1.1).tagsBy q.1.2 b) := by cases b <;> rfl
  refine ⟨fun q => ((c q.1.1).onceTagged _).pointed (G _).free (G _).none, ⟨a.wider, fun _ _ _ _ _ _ _ _ _ => id, fun i j σ b l _ _ _ _ => a.once i j σ b l [] trivial trivial trivial, fun i j σ b _ _ _ _ => a.point i j σ b [] trivial trivial trivial,
    fun i j σ _ _ _ _ => a.batch i j σ [] trivial trivial trivial⟩, ⟨fun q => ⟨(G _).free, (G _).none.pointed⟩, ?_, fun _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ => trivial, fun i j _ _ _ _ e _ _ => congrArg (fun t : Tag => some t.1) (tags i j e), ?_⟩,
    ⟨fun q b t e => ?_, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial, fun i j b l _ _ _ _ e => ?_, fun i j b b' _ _ _ _ t e t' e' f => ?_, fun i j b _ _ _ _ t e t' e' => ?_⟩, fun q σ told B => ?_⟩
  · rintro q _ ⟨⟩
    refine ⟨(G _).pointed, update_self indexZ _ ((S q.1.1).batchData (m q.1.1)), fun r => HashCore.Game.extra_mem (List.mem_append_right _ (List.mem_singleton.2 (.symm ?_)))⟩
    rw [placeOf_batch]
    show HashCore.Game.digAt (firstInput "batch" (_ ++ q.2.1.1 ++ _ ++ r)) _ = _
    rw [← List.take_append_drop 32 q.2.1.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    exact first_digAt _ _ _ _ (by rw [List.length_take_of_le (long _)]; rfl) (List.length_take_of_le (by rw [q.2.1.2]; decide))
  · rintro i j _ _ _ _ _ ⟨⟩ _ ⟨⟩ e
    exact ⟨(one _ _ e).1, fun σ => ((G i.1).rows_pointed _ (m i.1.1, i.2.1)).trans (((one _ _ e).2 σ).trans ((G j.1).rows_pointed _ (m j.1.1, j.2.1)).symm)⟩
  · obtain ⟨has, rfl⟩ := stamp e
    rw [stack, tagsBy, if_pos has]
    refine ⟨(K.formed _).1 b has, System.points_tagged _ (q.1.2 b).1.2, fun l r _ => HashCore.Game.extra_mem (List.mem_append_right _ (List.mem_singleton.2 (.symm ?_)))⟩
    rw [placeOf_once]
    show HashCore.Game.digAt (firstInput _ (_ ++ (q.1.2 b).1.1 ++ _ ++ r)) _ = _
    rw [← List.take_append_drop 32 (q.1.2 b).1.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    exact first_digAt _ _ _ _ (by rw [K.long _ _ has]) (List.length_take_of_le (by rw [(q.1.2 b).1.2]; decide))
  · have := (K.cut (i := i.1) (j := j.1) (b := b) (by cases b <;> exact e)).2
    unfold tagsBy at this; unfold stampBy; rw [← K.has i.1.1 j.1.1 b] at this ⊢
    split <;> rename_i has; exacts [by simpa [has] using this, rfl]
  · obtain ⟨has, rfl⟩ := stamp e; obtain ⟨has', rfl⟩ := stamp e'
    have q := K.index _ _ _ _ has has' f
    have rows (q : (I × Seals) × Tag × Bytes) b (has : (S q.1.1).hasIndex b) σ : (half A q σ b).onceRows = ((S q.1.1).stack b).onceRows := by
      have u := (halfAt_once (((K.formed q.1.1).onceTagged ((S q.1.1).tagsBy q.1.2))) (b := b) (by cases b <;> exact has) ((S q.1.1).index.pieces.map (σ · |>.bytes))).2
      rw [stack_tagged, ((K.formed _).1 b has).rows_tagged] at u; cases b <;> exact u
    exact ⟨by cases b <;> cases b' <;> exact q.1, fun σ => (rows i b has σ).trans (q.2.trans (rows j b' has' σ).symm)⟩
  · obtain ⟨has, rfl⟩ := stamp e; cases e'; exact K.apart _ _ _ has
  have made := (of_decide_eq_true (F q.1.1).free).1
  refine told_moved (c _).passes (F _).free (fun i n => ?_) ⟨?_, ?_⟩ (told B)
  · exact (congrFun (fed_update (F _).free _ (.head _) ..) i).trans (update_of_ne (fun e => n (by simp [e])) ..)
  all_goals refine (make_old fun n => made _ (List.mem_append_left _ (List.mem_append_left _ n)) (by decide)).trans ?_
  exacts [((G _).none.pointed _).2, ((G _).none.pointed _).1]
include T proof c F K long k one in
/-- **One family, under any tags and seals.** -/
theorem underAll_roster {fine} (told : ∀ i σ, fine σ → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0) (small : 1 / 2 ^ 140 ≤ round) :
    Roster (underAll S m wide front frame frames) (up round) (up (total + 3 / 2 ^ 140)) fine (allPlace front fronts) fun _ _ _ => True :=
  let ⟨a, b, d, e, f⟩ := all_parts c F K long k one; once_roster T proof a b d e (fun q σ ok => f q σ (told _ σ ok)) small
/-- One side of a member against the same side of the verifier. -/
theorem side_at {A : Guarded p} (G : A.FormedOnce) (b) {X : Type} (part part' : Committed ℕ X) (link link' : LinkProof ℕ) (f : Bool → Bytes) (t : Seals) (h s) (K : Option (Key ℕ))
    (key : K = (A.stampBy f t b).map fun t => ⟨indexWord, indexShape (A.stack b).onceSizes.1 (A.stack b).onceSizes.2.2, t.frame, t.tag.take 32, t.sealed, up (1 / 2 ^ 140)⟩)
    (base : part.configuration = (A.stack b).bound ++ (A.stack b).frame ∧ part.rounds = (fun s => let B := A.stackAt b s; (B.scheme.dress B.schemeLayout).rounds s) ∧ link.rounds = fun s => let B := A.stackAt b s; B.scheme.rounds B.schemeLayout true s)
    (tagged : part' = { part with configuration := (A.stack b).bound ++ A.tagsBy t b ++ (A.stack b).frame, rounds := roundsBy ((A.onceTagged (A.tagsBy t)).halfAt b) (A.stampBy f t b) fun s => let B := (A.stackAt b s).tagged (A.tagsBy t b); (B.scheme.dress B.schemeLayout).rounds s } ∧
      link' = ⟨link.label, fun s => let B := (A.stackAt b s).tagged (A.tagsBy t b); B.scheme.rounds B.schemeLayout true s⟩) :
    ∃ P : Prop, Check.at h (A.takeOnce f b (t b)) = (Check.at h (K.elim (pure ()) Key.check)).bind (fun _ => if P then some () else none) ∧
      (∀ c setup later names, Check.at h (Paths.Once.whole part' link' (heldBy part' link' K) s c setup later names) = if P then Check.at h (Paths.Once.whole part link (A.onceKey b (t b)) s c setup later names) else none) ∧
      ∀ c file, P → Check.at h (Paths.firstWith part' (rootOf K).toList s c file) = Check.at h ((A.onceKey b (t b)).elim (part.first s c file none) (·.first part s c file)) := by
  subst key; unfold stampBy at tagged ⊢; unfold takeOnce onceKey
  by_cases has : A.hasIndex b; swap
  · have non (A : System p) : A.tagged [] = A := by rw [System.tagged, List.append_nil]
    rw [show A.tagsBy t b = [] from if_neg has, if_neg has] at tagged
    rw [show (fun s => let B := (A.stackAt b s).tagged []; (B.scheme.dress B.schemeLayout).rounds s) = part.rounds from (funext fun s => congrArg (fun B : System p => (B.scheme.dress B.schemeLayout).rounds s) (non _)).trans base.2.1.symm,
      show (fun s => let B := (A.stackAt b s).tagged []; B.scheme.rounds B.schemeLayout true s) = link.rounds from (funext fun s => congrArg (fun B : System p => B.scheme.rounds B.schemeLayout true s) (non _)).trans base.2.2.symm] at tagged
    simp only [List.append_nil, roundsBy, Option.elim_none, ← base.1] at tagged
    obtain ⟨rfl, rfl⟩ : part' = part ∧ link' = link := tagged
    simp only [if_neg has]; exact ⟨True, by simp, by simp [heldBy], fun _ _ _ => rfl⟩
  have F := G.1 b has; have tag : A.tagsBy t b = (t b).1.1 := if_pos has
  rw [tag, if_pos has] at tagged; simp only [roundsBy, Option.elim_some] at tagged; obtain ⟨rfl, rfl⟩ := tagged; simp only [if_pos has]
  have u := halfAt_once (G.onceTagged (A.tagsBy t)) (b := b) (by cases b <;> exact has) s
  rw [stack_tagged, stackAt_tagged, tag, F.rows_tagged] at u
  have sz : ((A.onceTagged (A.tagsBy t)).halfAt b s).onceSizes = (A.stack b).onceSizes := by cases b <;> rfl
  have e (takes : ((A.onceTagged (A.tagsBy t)).halfAt b s).TakesSeal (t b).1.1 (t b).2) : ((A.onceTagged (A.tagsBy t)).halfAt b s).onceUnder (t b).1.1 (t b).2 = ((A.stackAt b s).tagged (t b).1.1).onceRounds (t b).2 :=
    funext fun _ => (if_pos takes).trans (congrFun₂ u.1 ..)
  refine ⟨((A.onceTagged (A.tagsBy t)).halfAt b s).TakesSeal (t b).1.1 (t b).2, ?_, fun c setup later names => ?_, fun c file takes => ?_⟩
  · simp only [System.unsealsOnce, System.TakesSeal, System.onceAnswers, sz, u.2, (F.onceAt _).2, Option.map_some, Option.elim_some, Key.check, Check.at_bind, Check.at_liftM, Check.at_guard, Option.bind_some, Option.bind_assoc, idOf, evaluate_bind]
    rfl
  · split <;> rename_i takes; swap
    · exact Paths.Once.whole_reject fun _ => if_neg takes
    rw [Option.map_some, heldBy, Option.map_some, Paths.Once.whole_congr (K' := (A.stack b).onceKey (A.stackAt b) (t b).1.1 (t b).2) (by simp only [e takes]; rfl), Paths.Once.whole_keyed, Paths.Once.whole_keyed _ part]
  · simp only [Option.elim_some, Paths.Once.first, Paths.firstWith, e takes]; rfl
theorem guard_parts (A : Guarded p) : ((A.indexScheme.dress A.guardLayout).rounds = fun s => let B := A.stackAt true s; (B.scheme.dress B.schemeLayout).rounds s) ∧
    A.indexScheme.rounds A.guardLayout true = fun s => let B := A.stackAt true s; B.scheme.rounds B.schemeLayout true s :=
  ⟨congrArg (fun (r : List Bytes → Bytes → Rounds ℕ Bytes) s (o : Bytes) => if o.getD 0 0 = 0 then r s o else .reject) (funext (A.guard_rounds false)), funext (A.guard_rounds true)⟩
theorem parts_tagged (A : Guarded p) (tags front) : let B := (A.onceTagged tags).tagged front; let C := A.tagged front
    (∀ r, ({ (B.model.scheme.dress B.model.schemeLayout).salted with rounds := r } : Committed ℕ C.model.Weights) = { (C.model.scheme.dress C.model.schemeLayout).salted with configuration := (A.stack false).bound ++ tags false ++ (A.stack false).frame, rounds := r }) ∧
    ∀ r, ({ (B.indexScheme.dress B.guardLayout).salted with rounds := r } : Committed ℕ C.Bare) = { (C.indexScheme.dress C.guardLayout).salted with configuration := (A.stack true).bound ++ tags true ++ (A.stack true).frame, rounds := r } := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> (unfold Committed.salted Iop.Scheme.dress; rfl)
section
variable (h : Hash) (i : I) (t : Seals) (tag : Tag) (own : Bytes) {G : (S i).FormedOnce}
include G
theorem model_at : let M := underAll S m wide front frame frames ((i, t), tag, own); let A := ((S i).tagged front).model; let part := (A.scheme.dress A.schemeLayout).salted; let s := (drawString (S i).index.pieces).evaluate h
    ∃ P : Prop, Check.at h ((S i).takeOnce (frames i) false (t false)) = (Check.at h (M.takes (some false))).bind (fun _ => if P then some () else none) ∧
      (∀ c setup later names, Check.at h (Paths.Once.whole M.model M.link (heldBy M.model M.link (M.onceKey false)) s c setup later names) =
        if P then Check.at h (Paths.Once.whole part ⟨"link", A.scheme.rounds A.schemeLayout true⟩ ((S i).onceKey false (t false)) s c setup later names) else none) ∧
      ∀ c file, P → Check.at h (Paths.firstWith M.model (rootOf (M.onceKey false)).toList s c file) = Check.at h (((S i).onceKey false (t false)).elim (part.first s c file none) (·.first part s c file)) :=
  by
  intro M A part s
  exact side_at G false part M.model _ M.link (frames i) t h s _ rfl ⟨rfl, rfl, rfl⟩ ⟨(parts_tagged (S i) ((S i).tagsBy t) front).1 _, rfl⟩
theorem guard_at : let M := underAll S m wide front frame frames ((i, t), tag, own); let A := (S i).tagged front; let part := (A.indexScheme.dress A.guardLayout).salted; let s := (drawString (S i).index.pieces).evaluate h
    ∃ P : Prop, Check.at h ((S i).takeOnce (frames i) true (t true)) = (Check.at h (M.takes (some true))).bind (fun _ => if P then some () else none) ∧
      (∀ c setup later names, Check.at h (Paths.Once.whole M.guard M.link' (heldBy M.guard M.link' (M.onceKey true)) s c setup later names) =
        if P then Check.at h (Paths.Once.whole part ⟨"link2", A.indexScheme.rounds A.guardLayout true⟩ ((S i).onceKey true (t true)) s c setup later names) else none) ∧
      ∀ c file, P → Check.at h (Paths.firstWith M.guard (rootOf (M.onceKey true)).toList s c file) = Check.at h (((S i).onceKey true (t true)).elim (part.first s c file none) (·.first part s c file)) := by
  intro M A part s
  let B := (taggedBy S (i, t)).tagged front
  refine side_at G true part M.guard _ M.link' (frames i) t h s _ rfl ⟨rfl, (guard_parts A).1, (guard_parts A).2⟩ ⟨((parts_tagged (S i) ((S i).tagsBy t) front).2 _).trans ?_, congrArg (LinkProof.mk _) (guard_parts B).2⟩
  exact congrArg (fun r => ({ part with configuration := ((S i).stack true).bound ++ (S i).tagsBy t true ++ ((S i).stack true).frame, rounds := roundsBy (((S i).onceTagged ((S i).tagsBy t)).halfAt true) ((S i).stampBy (frames i) t true) r } : Committed ℕ _)) (guard_parts B).1
end
theorem shuffle {α β γ : Type} {R P Q : Prop} [Decidable R] {x y : Option Unit} {u u' : Option α} {v v' : Option β} {f f' : α → β → Option γ} (a : u' = if P then u else none) (b : v' = if Q then v else none) (c : ∀ a b, f' a b = if R then f a b else none) :
    ((if R then some () else none).bind fun _ => x.bind fun _ => (if P then some () else none).bind fun _ => y.bind fun _ => (if Q then some () else none).bind fun _ => u.bind fun a => v.bind (f a)) =
      x.bind fun _ => y.bind fun _ => u'.bind fun a => v'.bind (f' a) := by
  obtain rfl : f' = fun a b => if R then f a b else none := funext₂ c
  subst a b; by_cases R <;> by_cases P <;> by_cases Q <;> simp [*]
include F K
/-- The member's check of a batch is that of the verifier under all keys. -/
theorem underAll_batch (h i tag sealed cs files links) : let u := (S i).unpacked sealed
    Check.at h ((underAll S m wide front frame frames ((i, u.1), tag, u.2)).batch cs files links) = Check.at h (((S i).outer (frames i) front (frame i) T proof).batch cs ((m i, tag), sealed, files, links)) := by
  intro u
  obtain ⟨P, a, a', -⟩ := model_at (m := m) (wide := wide) (front := front) (frame := frame) (frames := frames) h i u.1 tag u.2 (G := K.formed i)
  obtain ⟨Q, b, b', -⟩ := guard_at (m := m) (wide := wide) (front := front) (frame := frame) (frames := frames) h i u.1 tag u.2 (G := K.formed i)
  let s := (drawString (S i).index.pieces).evaluate h
  have takes (own) : (((taggedBy S (i, u.1)).tagged front).at s).Takes (m i, tag) tag.1 own ↔ tag.1.drop 32 = (own.drop 32).take 32 ∧ own.length = 64 + 32 * (S i).indexSizes.2.2 ∧
      readLeaf [1, (S i).indexSizes.2.2 - 1] (own.drop 64) = (S i).indexAt s (m i) ((own.drop 32).take 32) indexAns := by
    rw [((F i).indexAt ..).2, Takes, trueAnswers, ((F i).onceTagged _).rows_pointed]; rfl
  let M := underAll S m wide front frame frames ((i, u.1), tag, u.2); let Y := (S i).outer (frames i) front (frame i) T proof; let Z := ((S i).taggedModes front T proof).at (m i, tag)
  have x := Paths.resolved_at (h := h) M.protocol.toProtocol rfl M.protocol.links (heldBy M.model M.link (M.onceKey false), heldBy M.guard M.link' (M.onceKey true)) cs files links ⟨indexWord, indexShape (S i).indexSizes.1 (S i).indexSizes.2.2, u.2.take 32, M.rounds⟩
  have y := Paths.resolved_at (h := h) Z rfl (((S i).taggedModes front T proof).linked (m i, tag)).links (Y.once (m i) sealed) cs files links (Y.inner.key (m i, tag) (Y.own (m i) sealed))
  refine ((congrArg _ (AnyFiles.Member.batch_some (m := M) rfl ..)).trans ((Check.at_bind ..).trans (congrArg (Option.bind _) (funext fun _ => x)))).trans (.symm ?_)
  rw [Paths.Outer.batch, Paths.Outer.front, bind_assoc, Check.at_bind]; simp only [bind_assoc]
  refine (congrArg (Option.bind _) (funext fun _ => (Check.at_bind ..).trans (congrArg (Option.bind _) (funext fun _ => y)))).trans ?_
  clear x y
  show (Check.at h ((S i).unseals (frame i) (m i, tag) (sealed.take (S i).ownLength))).bind (fun _ => (Check.at h ((S i).takePacked (frames i) (S i).ownLength sealed)).bind _) = (Check.at h M.front).bind _
  rw [takePacked, Check.at_bind, Check.at_guard, AnyFiles.Member.front, Check.at_bind, show M.takes none = Key.check ⟨indexWord, indexShape (S i).indexSizes.1 (S i).indexSizes.2.2, frame i, tag.1.take 32, u.2, up (1 / 2 ^ 140)⟩ from rfl]
  by_cases long : sealed.length = (S i).ownLength + (S i).stampLength false + (S i).stampLength true; swap
  · rw [if_neg long, show u.2 = [] from if_neg long]; simp [Key.check, Check.at_bind, Check.at_guard]
  have own : u.2 = sealed.take (S i).ownLength := if_pos long
  rw [if_pos long, Option.bind_some, Check.at_bind, ← own]
  erw [a, b]
  simp only [a', b', unseals, Key.check, Check.at_bind, Check.at_liftM, Check.at_guard, Option.bind_some, Option.bind_assoc, idOf, evaluate_bind]
  refine Option.bind_congr fun _ _ => Option.bind_congr fun _ _ => shuffle (a' ..) (b' ..) fun x y => ?_
  split <;> rename_i z
  · have e o d d' : M.rounds s o d d' = (Y.inner.key (m i, tag) u.2).rounds s o d d' := if_pos ((takes _).2 z)
    rw [show Y.own (m i) sealed = u.2 from own.symm]
    rw [Paths.rest_eq, Paths.rest_eq]
    exact congrArg (fun r : Bytes → Bytes × Bytes → Bytes × Bytes → Rounds ℕ (System.Outcome p) => Option.map Prod.snd (Check.at h (Paths.restWith M.configuration [] "batch"
      (fun o d d' t (roots : List (ℕ × TreeShape × Bytes)) => (r o d d').run t (roots ++ [(indexWord, indexShape (S i).indexSizes.1 (S i).indexSizes.2.2, u.2.take 32)])) x y files.batch))) (funext₃ e)
  · have e o d d' : M.rounds s o d d' = .reject := if_neg fun k => z ((takes _).1 k)
    exact (congrArg _ (Paths.rest_reject fun o _ _ => congrArg (Rounds.run · _ _) (e ..))).trans rfl
theorem underAll_checks (h i tag sealed files links) : let Y := (S i).outer (frames i) front (frame i) T proof; let u := (S i).unpacked sealed; let M := underAll S m wide front frame frames ((i, u.1), tag, u.2)
    (∀ c p o, Check.at h (M.client c p o (files, links)) = Check.at h (Y.check false c p o ((m i, tag), sealed, files, links))) ∧
    ∀ cs y, (M.unveil cs (files, links) y).evaluate h = fun slot => (Check.at h (Y.read cs ((m i, tag), sealed, { files with client := [] }, links) y)).bind (·.lookup slot) := by
  refine ⟨fun c p o => ?_, fun cs y => ?_⟩
  · rw [AnyFiles.Member.client, Paths.Outer.check, Check.at_bind, Check.at_bind, underAll_batch T proof F K]; rfl
  · rw [AnyFiles.Member.unveil, evaluate_bind, evaluate_pure, Paths.Outer.read, Check.at_bind, ← underAll_batch (wide := wide) T proof F K, AnyFiles.Member.batch_client]
    exact funext fun _ => congrArg (Option.bind · _) (Check.at_bind ..)
omit F K in
/-- What a member with seals asks. -/
theorem sealedOnce_few {A : I → Guarded p} {m wide z Knows y Sees} {i : I} (yes : (A i).passes) (batch : ∀ t ∈ z i, (A i).Formed) (some : (z i).isSome ∨ (A i).calls ≤ 2 ^ 48) (once : ∀ b, ∀ t ∈ y i b, ((A i).stack b).FormedOnce) :
    (sealedOnce A m wide z Knows y Sees i).Brief (A i).calls (47 + 2 ^ 45) (2 ^ 47) := by
  obtain ⟨n, l, ⟨a, b, _, d, _, model, -, guard, -, le⟩, links, le'⟩ := spun_sized (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (m i) yes
  have keyed b (t) (e : t ∈ y i b) s o u roots (small : ∀ e ∈ roots, Small 35 (e : ℕ × TreeShape × Bytes).2.1) : Few ((((A i).halfAt b s).onceUnder t.tag t.sealed o).run u (roots ++ [(indexWord, indexShape ((A i).stack b).onceSizes.1 ((A i).stack b).onceSizes.2.2, t.sealed.take 32)])) (47 + 2 ^ 45) Any := by
    have G := once b t e
    unfold System.onceUnder; split; swap; · exact failR
    exact Programs.FormedOnce.few_rounds (S := (A i).halfAt b s) (by cases b <;> exact G) _ _ _ _ (List.forall_mem_append.2 ⟨small, List.forall_mem_singleton.2 ⟨Nat.clog_le_of_le_pow G.positive.2.1, nofun⟩⟩)
  refine ⟨a, b, l, ⟨?_, ?_⟩, ⟨links.1, (links.2 _ rfl :)⟩, ⟨small_salted ((A i).model.sizes (sides yes).1 true).1, small_salted ((A i).safe.sizes (sides yes).2 true).1⟩, ⟨fun x m s o r r' u => ?_, fun x m s o r r' u => ?_⟩, fun s o d d' u roots small => ?_, ?_⟩
  · simp only [sealedOnce, roundsBy]; cases y i false; exacts [model, ⟨model.1, fun _ _ _ _ _ => failR⟩]
  · simp only [sealedOnce, roundsBy]; cases y i true; exacts [(guard _ rfl).1, ⟨(guard _ rfl).1.1, fun _ _ _ _ _ => failR⟩]
  · obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 m
    simp only [sealedOnce, roundsBy, e]; exact keyed false t e s o u _ ((A i).model.small_roots (sides yes).1 _ _)
  · obtain ⟨t, e, rfl⟩ := Option.map_eq_some_iff.1 m
    simp only [sealedOnce, roundsBy, e]; exact keyed true t e s o u _ ((A i).safe.small_roots (sides yes).2 _ _)
  · rcases e : z i with _ | t
    · simp only [sealedOnce, stamped, AnyFiles.Member.roots, e, Option.elim_none, Option.map_none, Option.toList_none, List.append_nil]
      have := (A i).le_asks; have le := some.resolve_left (by simp [e]); change (A i).asks + _ ≤ _ at le
      exact few_le (((verifier_costs ..).mono (le_queriesOf (A i).online _)).few' small) (by omega)
    simp only [sealedOnce, stamped, AnyFiles.Member.roots, e, Option.elim_some, Option.map_some, Option.toList_some]
    split; swap; · exact failR
    obtain ⟨-, v, q, k, -⟩ := (batch t e).calm t.sealed (Iop.isSecond o) _
    rw [q]; exact k.few' (List.forall_mem_append.2 ⟨small, List.forall_mem_singleton.2 ⟨Nat.clog_le_of_le_pow (batch t e).positive.2.1, nofun⟩⟩)
  · have := (guard _ rfl).2.1
    replace le : 32 + (A i).index.pieces.length + a + b + d + Nat.clog 2 1 ≤ n := le_trans (by show _ ≤ 32 + (A i).index.pieces.length + a + b + _ + d + Nat.clog 2 1 + _; omega) le
    show 2 * (32 + (A i).index.pieces.length + a + b + Nat.clog 2 1 + Nat.clog 2 1) + 2 * l + 12 ≤ _
    change Nat.clog 2 1 ≤ d at this; change _ ≤ (A i).calls at le'; omega
omit F K in
theorem sealedOnce_brief {A : I → Guarded p} {m wide z Knows y Sees} {i : I} (yes : (A i).passes) (batch : ∀ t ∈ z i, (A i).Formed) (some : (z i).isSome) (once : ∀ b, ∀ t ∈ y i b, ((A i).stack b).FormedOnce) :
    (sealedOnce A m wide z Knows y Sees i).Brief (A i).calls (47 + 2 ^ 45) (2 ^ 47) := sealedOnce_few yes batch (.inl some) once
include c in
theorem underAll_brief (q) : (underAll S m wide front frame frames q).Brief (S q.1.1).calls (47 + 2 ^ 45) (2 ^ 47) :=
  sealedOnce_brief (A := fun q : (I × Seals) × Tag × Bytes => (taggedBy S q.1).tagged front) ((c q.1.1).onceTagged _).passes (fun _ _ => ((F _).onceTagged _).pointed) rfl fun b t e => by
    unfold stampBy at e; split at e; swap; · cases e
    have := (K.formed _).1 b ‹_›; cases b <;> exact this
end KL.Guarded
