-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceBare.lean: the family of systems under all seals, with no credit for work. After KL/PathsBare. -/
import KL.OnceMember
import KL.PathsBare
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Guarded
open Function FlashProve FlashProve.Compiler VerifiableInference AnyFiles
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] {I : Type} {S : I → Guarded p} {m : ∀ i, (S i).Mode} {wide : I → List Token → List Token → Option (ℕ → Leaves (ZMod p))} {round total round' total' : ℚ≥0} (c : ∀ i, (S i).Vouched round total)
section
variable {z : I → Option Stamp} {Knows y Sees more Known} (T : ServiceTypes) (proof : T.Package → ProofFiles) (k : Alike S m wide more Known) (s : Stamps S m z Knows more Known) (o : OnceStamps S z Knows y Sees more Known)
include c o
theorem side_underBare (i σ b fine) (small : (S i).Idly round' total') : let A := half S i σ b; let L := idleScheme (lay A.schemeLayout b)
    ∃ est, ((sealedOnce S m wide z Knows y Sees i).side σ b).marked.Sound (up round') fine (L.credit A.errors.model false, L.credit A.errors.model true, est) := by
  intro A L
  obtain ⟨est, r, r', sound⟩ := side_under (m := m) (wide := wide) c o i σ b fine
  obtain ⟨old, u, u', was⟩ := side_bare (m := m) (wide := wide) c i σ b fine small
  rw [side_eq] at u u' was; rw [side_once] at sound ⊢; unfold sealedOnce at sound ⊢; dsimp only at sound ⊢
  rcases e : y i b with _ | t
  · exact ⟨old, u, u', fun ok a q x v w => ⟨fun _ _ _ => (was ok a q x v w).1 [] nofun nofun, (was ok a q x v w).2⟩⟩
  rw [e] at sound
  have F : A.FormedOnce := by have := (o.formed i b t e).1; cases b <;> exact this
  have apart (l s) : ((lay A.schemeLayout b).proof l s).Distinct := by cases b <;> exact fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj
  have lay' (s) : (lay A.schemeLayout b).proof false s = A.layoutOf false (A.offline s).moves := by cases b <;> rfl
  refine ⟨est, ⟨u.1, u.2.1, fun _ x => ?_, u.2.2.2⟩, u', fun ok a q x v w => ⟨fun g n n' j root answer copies h₁ h₂ h₃ => ?_, fun j root answer copies h₁ h₂ h₃ found f => uncredited (apart _ _) ((sound ok a q x v w).2 j root answer copies h₁ h₂ h₃ found f)⟩⟩
  · show (A.onceUnder t.tag t.sealed x).marked.Regular _ (L.credit A.errors.model false x) 0 0
    unfold System.onceUnder System.onceRounds; split; swap; · trivial
    split; swap; · trivial
    refine marked_regular _ ⟨List.nodup_singleton _, fun found => ?_⟩ le_rfl le_rfl
    rw [if_neg Bool.false_ne_true]
    obtain ⟨-, v, q, a, -⟩ := F.calm t.sealed (Iop.isSecond x) _
    dsimp only; rw [q, dress_idle, show L.credit A.errors.model false x = (idleScheme A.schemeLayout).credit A.errors.model false x by cases b <;> rfl, A.bare_once]
    exact a.regular (work := fun _ => 0) (fun _ => Nat.zero_le _) (List.forall_mem_map.2 fun e k => up_mono (small.1.1 b false _ e (by cases b <;> exact k)))
  have := (sound ok a q x v w).1 g n n' j root answer copies h₁ h₂ h₃
  revert this
  show (A.onceUnder t.tag t.sealed j).Enforces _ _ (((lay A.schemeLayout b).proof false (Iop.isSecond j)).credit _) → (A.onceUnder t.tag t.sealed j).marked.Enforces _ _ ((idle ((lay A.schemeLayout b).proof false (Iop.isSecond j))).credit _)
  unfold System.onceUnder System.onceRounds; split; swap; · exact id
  split; swap; · exact id
  intro this found f
  replace this := this found f
  obtain ⟨-, v, q, -⟩ := F.calm t.sealed (Iop.isSecond j) _
  dsimp only at this ⊢; rw [q, ← lay'] at this ⊢
  exact uncredited (apart _ _) this
include k s T proof
/-- **One family, with all seals and marks.** -/
theorem once_bare {fine} (told : ∀ i σ, fine σ → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0) (small : 1 / 2 ^ 140 ≤ round)
    (all : ∀ i, (z i).isSome) (b : ∀ i, (S i).Idly round' total') (le : round ≤ round') :
    Roster (fun i => (sealedOnce S m wide z Knows y Sees i).marked) (up round') (up (total' + 3 / 2 ^ 140)) fine more Known := by
  refine (once_roster T proof c k s o told small).marked (up_mono le) fun i σ => ?_
  obtain ⟨t, e⟩ := Option.isSome_iff_exists.1 (all i)
  choose est sound using fun g => side_underBare (m := m) (wide := wide) c o i σ g (fine σ) (b i)
  refine ⟨_, _, sound, top_bare c k s i σ (told i σ) e (b i), ?_⟩
  rw [up_add]
  refine add_le_add ?_ (sampling_le i)
  have one (f : Bool → List ℚ≥0) {e : Bytes → List ℝ≥0∞} (h : ∀ o, e o = (f (Iop.isSecond o)).map up) : ∃ b, AnyFiles.most e ≤ up (f b).sum :=
    (max_choice (f false).sum (f true).sum).elim (fun q => ⟨_, iSup_le fun o => by rw [h, up_sum, ← q]; exact le_most (f · |>.sum) _⟩) fun q => ⟨_, iSup_le fun o => by rw [h, up_sum, ← q]; exact le_most (f · |>.sum) _⟩
  have side (g l) := one ((S i).bareOnce g l) (e := (idleScheme (lay (half S i σ g).schemeLayout g)).credit (half S i σ g).errors.model l) fun o => by cases g <;> exact credit_idle ..
  obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩, ⟨d, hd⟩, ⟨d', hd'⟩, u, hu⟩ := And.intro (side false false) (And.intro (side false true) (And.intro (side true false) (And.intro (side true true)
    (one (fun d => ((S i).dues d).map (·.2)) (e := fun o => (idle ((S i).batchLayout (Iop.isSecond o))).credit ((S i).chances.online o)) fun _ => credit_idle ..))))
  refine (add_le_add (add_le_add (add_le_add ha ha') (add_le_add hd hd')) hu).trans ?_
  simp only [← up_add]
  exact up_mono ((b i).2 ..)
end
/-- **The same under any tags and seals.** -/
theorem underAll_bare {front : ℕ} {frame : I → Bytes} {frames fronts} (T : ServiceTypes) (proof : T.Package → ProofFiles) (F : ∀ i, (S i).Formed) (K : OnceKin S frame frames fronts) (long : ∀ i, front ≤ ((S i).describe (m i)).length)
    (k : Alike S m wide (fun _ => []) fun _ _ _ => True)
    (one : ∀ i j, frame i = frame j → ((S i).indexSizes, (S i).index.words, (S i).pt) = ((S j).indexSizes, (S j).index.words, (S j).pt) ∧ ∀ σ, (strungAt S i σ).trueRows (m i) = (strungAt S j σ).trueRows (m j))
    {fine} (told : ∀ i σ, fine σ → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0)
    (small : 1 / 2 ^ 140 ≤ round) (b : ∀ i, (S i).Idly round' total') (le : round ≤ round') (c : ∀ i, (S i).Vouched round total) :
    Roster (fun q => (underAll S m wide front frame frames q).marked) (up round') (up (total' + 3 / 2 ^ 140)) fine (allPlace front fronts) fun _ _ _ => True :=
  let ⟨a, u, d, e, f⟩ := all_parts c F K long k one; once_bare a T proof u d e (fun q σ ok => f q σ (told _ σ ok)) small (fun _ => rfl) (fun q => ⟨⟨fun g => by have := (b q.1.1).1.1 g; cases g <;> exact this, (b q.1.1).1.2⟩, (b q.1.1).2⟩) le
end KL.Guarded
