-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OncePlain.lean: systems whose batch has no index, under any tags and seals of their one-time programs. After KL/OnceMember. -/
import KL.OnceMember
import KL.BondOnce
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference AnyFiles Counted
open scoped ENNReal NNRat Classical
namespace Paths
variable {W G V : Type} {h : Hash}
theorem checked_at (P : Protocol W G V) {part} (e : P.safeguard = some part) (links K cs files later) : let s := (drawString P.randomString).evaluate h
    Check.at h (resolve P links K cs files later >>= fun r => P.checkBatch cs r.1 r.2) = (Check.at h (Once.whole P.model links.model K.1 s cs.1 files.weights later.1 files.names)).bind fun a =>
      (Check.at h (Once.whole part links.safeguard K.2 s cs.2 files.safeguardWeights later.2 files.safeguardNames)).bind fun b =>
        (Check.at h (rest P (fun s o d d' t roots => (P.rounds s o d d').run t roots) s a b files.batch)).map Prod.snd := by
  simp only [resolve, batch_eq, batchBy, front, e, Once.whole, Check.at_bind, Check.at_liftM, Check.at_pure, Option.bind_some, Option.bind_assoc, Option.map_bind, Function.comp_def]
  refine Option.bind_congr fun _ _ => ?_
  rw [Option.bind_comm]; rfl
end Paths
namespace Guarded
variable {p : ℕ} [Big p] {I : Type} (S : I → Guarded p) (m : ∀ i, (S i).Mode) (wide : I → List Token → List Token → Option (ℕ → Leaves (ZMod p))) (frames : I → Bool → Bytes)
/-- A system with the tags and seals of its one-time programs. -/
abbrev underOnce : I × Seals → AnyFiles.Member ℕ (System.Outcome p) ℕ :=
  sealedOnce (taggedBy S) (m ·.1) (wide ·.1) (fun _ => none) (fun _ _ => True) (fun q => (S q.1).stampBy (frames q.1) q.2) fun _ _ _ => True
variable {S m wide frames} {frame : I → Bytes} {fronts : Bool → ℕ} {round total : ℚ≥0} (T : ServiceTypes) (proof : T.Package → ProofFiles) (c : ∀ i, (S i).Vouched round total) (K : OnceKin S frame frames fronts)
include T proof c K in
/-- **One family.** -/
theorem underOnce_roster (k : Alike S m wide (fun _ => []) fun _ _ _ => True) {fine} (told : ∀ i σ, fine σ → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0)
    (small : 1 / 2 ^ 140 ≤ round) : Roster (underOnce S m wide frames) (up round) (up (total + 3 / 2 ^ 140)) fine (allPlace 0 fronts) fun _ _ _ => True := by
  have a := k.onceTagged K
  have stamp {q : I × Seals} {b t} (e : t ∈ (S q.1).stampBy (frames q.1) q.2 b) : (S q.1).hasIndex b ∧ t = ⟨frames q.1 b, (q.2 b).1.1, (q.2 b).2⟩ := by
    unfold stampBy at e; split at e; exacts [⟨‹_›, (Option.some.inj e).symm⟩, nomatch e]
  refine plain_roster T proof (fun q => (c q.1).onceTagged _) ⟨a.wider, fun _ _ _ _ _ _ _ _ _ => id, fun i j σ b l _ _ _ _ => a.once i j σ b l [] trivial trivial trivial, fun i j σ b _ _ _ _ => a.point i j σ b [] trivial trivial trivial,
    fun i j σ _ _ _ _ => a.batch i j σ [] trivial trivial trivial⟩ ⟨fun q b t e => ?_, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial, fun i j b l _ _ _ _ e => ?_, fun i j b b' _ _ _ _ t e t' e' f => ?_, fun _ _ _ _ _ _ _ _ _ => nofun⟩
    (fun q σ ok => told q.1 σ ok) small
  · obtain ⟨has, rfl⟩ := stamp e
    rw [stack_tagged, tagsBy, if_pos has]
    refine ⟨(K.formed _).1 b has, System.points_tagged _ (q.2 b).1.2, fun l r _ => HashCore.Game.extra_mem (List.mem_append_right _ (List.mem_singleton.2 (.symm ?_)))⟩
    rw [placeOf_once]
    show HashCore.Game.digAt (firstInput _ (_ ++ (q.2 b).1.1 ++ _ ++ r)) _ = _
    rw [← List.take_append_drop 32 (q.2 b).1.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    exact first_digAt _ _ _ _ (by rw [K.long _ _ has]) (List.length_take_of_le (by rw [(q.2 b).1.2]; decide))
  · have := (K.cut (i := i) (j := j) (b := b) (by cases b <;> exact e)).2
    unfold tagsBy at this; unfold stampBy; rw [← K.has i.1 j.1 b] at this ⊢
    split <;> rename_i has; exacts [by simpa [has] using this, rfl]
  · obtain ⟨has, rfl⟩ := stamp e; obtain ⟨has', rfl⟩ := stamp e'
    have q := K.index _ _ _ _ has has' f
    have rows (q : I × Seals) b (has : (S q.1).hasIndex b) σ : (half (taggedBy S) q σ b).onceRows = ((S q.1).stack b).onceRows := by
      have u := (halfAt_once (((K.formed q.1).onceTagged ((S q.1).tagsBy q.2))) (b := b) (by cases b <;> exact has) ((S q.1).index.pieces.map (σ · |>.bytes))).2
      rw [stack_tagged, ((K.formed _).1 b has).rows_tagged] at u; cases b <;> exact u
    exact ⟨by cases b <;> cases b' <;> exact q.1, fun σ => (rows i b has σ).trans (q.2.trans (rows j b' has' σ).symm)⟩
theorem parts_once (A : Guarded p) (tags) : let B := A.onceTagged tags
    (∀ r, ({ (B.model.scheme.dress B.model.schemeLayout).salted with rounds := r } : Committed ℕ A.model.Weights) = { (A.model.scheme.dress A.model.schemeLayout).salted with configuration := (A.stack false).bound ++ tags false ++ (A.stack false).frame, rounds := r }) ∧
    ∀ r, ({ (B.indexScheme.dress B.guardLayout).salted with rounds := r } : Committed ℕ A.Bare) = { (A.indexScheme.dress A.guardLayout).salted with configuration := (A.stack true).bound ++ tags true ++ (A.stack true).frame, rounds := r } := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> (unfold Committed.salted Iop.Scheme.dress; rfl)
section
variable (h : Hash) (i : I) (t : Seals) {G : (S i).FormedOnce}
include G
theorem model_once : let M := underOnce S m wide frames (i, t); let A := (S i).model; let part := (A.scheme.dress A.schemeLayout).salted; let s := (drawString (S i).index.pieces).evaluate h
    ∃ P : Prop, Check.at h ((S i).takeOnce (frames i) false (t false)) = (Check.at h (M.takes (some false))).bind (fun _ => if P then some () else none) ∧
      (∀ c setup later names, Check.at h (Paths.Once.whole M.model M.link (heldBy M.model M.link (M.onceKey false)) s c setup later names) =
        if P then Check.at h (Paths.Once.whole part ⟨"link", A.scheme.rounds A.schemeLayout true⟩ ((S i).onceKey false (t false)) s c setup later names) else none) ∧
      ∀ c file, P → Check.at h (Paths.firstWith M.model (rootOf (M.onceKey false)).toList s c file) = Check.at h (((S i).onceKey false (t false)).elim (part.first s c file none) (·.first part s c file)) := by
  intro M A part s
  exact side_at G false part M.model _ M.link (frames i) t h s _ rfl ⟨rfl, rfl, rfl⟩ ⟨(parts_once (S i) ((S i).tagsBy t)).1 _, rfl⟩
theorem guard_once : let M := underOnce S m wide frames (i, t); let A := S i; let part := (A.indexScheme.dress A.guardLayout).salted; let s := (drawString (S i).index.pieces).evaluate h
    ∃ P : Prop, Check.at h ((S i).takeOnce (frames i) true (t true)) = (Check.at h (M.takes (some true))).bind (fun _ => if P then some () else none) ∧
      (∀ c setup later names, Check.at h (Paths.Once.whole M.guard M.link' (heldBy M.guard M.link' (M.onceKey true)) s c setup later names) =
        if P then Check.at h (Paths.Once.whole part ⟨"link2", A.indexScheme.rounds A.guardLayout true⟩ ((S i).onceKey true (t true)) s c setup later names) else none) ∧
      ∀ c file, P → Check.at h (Paths.firstWith M.guard (rootOf (M.onceKey true)).toList s c file) = Check.at h (((S i).onceKey true (t true)).elim (part.first s c file none) (·.first part s c file)) := by
  intro M A part s
  let B := taggedBy S (i, t)
  refine side_at G true part M.guard _ M.link' (frames i) t h s _ rfl ⟨rfl, (guard_parts A).1, (guard_parts A).2⟩ ⟨((parts_once (S i) ((S i).tagsBy t)).2 _).trans ?_, congrArg (LinkProof.mk _) (guard_parts B).2⟩
  exact congrArg (fun r => ({ part with configuration := ((S i).stack true).bound ++ (S i).tagsBy t true ++ ((S i).stack true).frame, rounds := roundsBy (((S i).onceTagged ((S i).tagsBy t)).halfAt true) ((S i).stampBy (frames i) t true) r } : Committed ℕ _)) (guard_parts B).1
/-- The member's check of a batch is that of KL/BondOnce. -/
theorem underOnce_batch (cs files links) : Check.at h ((underOnce S m wide frames (i, t)).batch cs files links) =
    Check.at h (Paths.batchOnce ((S i).relinked T proof (m i)) (fun t : Seals => (S i).takeOnce (frames i) false (t false) >>= fun _ => (S i).takeOnce (frames i) true (t true)) (fun t => ((S i).onceKey false (t false), (S i).onceKey true (t true))) cs (files, links) t) := by
  obtain ⟨P, a, a', -⟩ := model_once (m := m) (wide := wide) (frames := frames) h i t (G := G)
  obtain ⟨Q, b, b', -⟩ := guard_once (m := m) (wide := wide) (frames := frames) h i t (G := G)
  let M := underOnce S m wide frames (i, t); let Z := (S i).relinked T proof (m i)
  have x := Paths.checked_at (h := h) M.protocol.toProtocol rfl M.protocol.links (heldBy M.model M.link (M.onceKey false), heldBy M.guard M.link' (M.onceKey true)) cs files links
  have y := Paths.checked_at (h := h) Z.toProtocol rfl Z.links ((S i).onceKey false (t false), (S i).onceKey true (t true)) cs files links
  refine ((Check.at_bind ..).trans (congrArg (Option.bind _) (funext fun _ => x))).trans (.symm ((Check.at_bind ..).trans ((congrArg (Option.bind _) (funext fun _ => y)).trans ?_)))
  clear x y
  rw [Check.at_bind, a, b, AnyFiles.Member.front, Check.at_bind, show Check.at h (M.takes none) = some () from rfl, Option.bind_some, Check.at_bind]
  simp only [Option.bind_assoc]
  have lift {γ : Type} (L : Option γ) : L = (if True then some () else none : Option Unit).bind fun _ => L := by simp
  refine (lift _).trans (shuffle (a' ..) (b' ..) fun x y => ?_)
  rw [if_pos trivial, Paths.rest_eq, Paths.rest_eq]; rfl
end
include c K in
theorem underOnce_brief (few : ∀ i, (S i).calls ≤ 2 ^ 48) (q) : (underOnce S m wide frames q).Brief (S q.1).calls (47 + 2 ^ 45) (2 ^ 47) :=
  sealedOnce_few (A := taggedBy S) ((c q.1).onceTagged _).passes nofun (.inr (few _)) fun b t e => by
    unfold stampBy at e; split at e; swap; · cases e
    have := (K.formed _).1 b ‹_›; cases b <;> exact this
end Guarded
end KL
