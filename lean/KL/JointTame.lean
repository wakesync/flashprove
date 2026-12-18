-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointTame.lean: the start of copies on common masters, as roots and bonds ask it. -/
import KL.Joint
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Counted Star Kits
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail]
/-- The inputs that begin the copies' transcripts. -/
def First (K : Kits Report Tail) (y : BitString) : Prop := ∃ e, (∃ m d, y = chainInput zeros ((K.life e).Q m).label (((K.life e).Q m).configuration ++ d)) ∨ ∃ g, Begins ((K.life e).part g) y
theorem First.form {K : Kits Report Tail} (y) (f : First K y) : ∃ label d, y = chainInput zeros label d := by
  obtain ⟨_, ⟨_, _, e⟩ | ⟨_, _, e | ⟨-, e⟩⟩⟩ := f <;> exact ⟨_, _, e⟩
theorem mem_begun {K : Kits Report Tail} {y : K.Secrets} {h w} (m : w ∈ ((begun y).run h).support) : w.1 ∈ (K.masters.run h).support ∧ ∀ e, (w.2 e).1 ∈ ((K.life e).honest.sample.run h).support ∧ (w.2 e).2 = ((K.life e).made (y e) (w.1 ∘ K.of e) (w.2 e).1).evaluate h := by
  obtain ⟨μ, u, v⟩ := mem_bind m; obtain ⟨a, v', rfl⟩ := mem_map_run v
  refine ⟨u, fun e => ?_⟩
  obtain ⟨r, p, q⟩ := mem_bind (mem_each v' e); obtain ⟨k, q', e'⟩ := mem_map_run q
  rw [run_step, PMF.mem_support_pure_iff] at q'
  dsimp only; rw [e']; exact ⟨p, q'⟩
/-- Roots and bonds on these services. -/
abbrev onSites (S : Sites Report Tail) (T : Star Report) (nodeOf : Fin T.k → Fin S.m) : Star Report := { T with n := S.m, node := S.node, nodeOf }
variable {S : Sites Report Tail} {T : Star Report} {nodeOf : Fin T.k → Fin S.m} (first : ∀ e, (S.life e).types.Randomness → (S.node (S.site e)).T.Randomness)
  {c : Star.Layer S.face} (φ : (∀ e, (S.life e).Begun) → c.State) (y : S.Secrets)
variable (T nodeOf) in
def pre : RA (Pre (onSites S T nodeOf) c) := (begun y).bind fun w => (each fun e => (sides (S.life e).lengths (w.2 e).2).asExperimentStep).bind fun s => .done ((default, shown w, φ w.2), draws S first w, fun i => s (S.find i 0))
/-- A service's draws may be drawn, and its first copies are those that were kept. -/
def Sided (x : ∀ i, (S.node i).Secrets) : Prop := ∀ h, ∀ w ∈ ((begun y).run h).support, ∀ i, draws S first w i ∈ (lawOf (S.node i).honest.sample).support ∧
  ((S.node i).sides (x i) (draws S first w i)).evaluate h = (sides (S.life (S.find i 0)).lengths (w.2 (S.find i 0)).2).evaluate h
variable {first φ y} {z : (onSites S T nodeOf).Secrets}
theorem ready {abort} (k : Sided first y z.x) (r : (onSites S T nodeOf).Ready z abort) : Ready (pre T nodeOf first φ y) z abort := fun e h w m b u => by
  obtain ⟨w, v, m⟩ := mem_bind m; obtain ⟨s, m', rfl⟩ := mem_map_run m
  rw [each_sure, PMF.mem_support_pure_iff] at m'; subst m'
  have := r e h _ (k h w v _).1 b u
  dsimp only at this ⊢; rw [(k h w v _).2] at this; exact this
theorem served_eq (k : Sided first y z.x) (h) : (extended φ y ((onSites S T nodeOf).files z ∘ draws S first)).start.run h = (served (pre T nodeOf first φ y) z).start.run h := by
  refine (Ride.run_bind ..).trans (Eq.trans (bind_on fun w m => ?_) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).symm)
  simp only [Function.comp, files_eq, Ride.assoc, Ride.run_bind h _ (each _), each_sure, PMF.pure_bind, ← (k h w m _).2]
  exact (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (each_sure ..)).trans (PMF.pure_bind ..))
def listsAt (τ) (e : Fin S.n) (g : Bool) := if S.number e = 0 then (onSites S T nodeOf).atNode τ (S.site e) g else []
theorem last_eq {shows : Fin S.m → ℕ} (zero : ∀ i, S.number (S.find i 0) = 0) (some : ∀ e, shows (nodeOf e) ≠ 0) (M L) : last (pre T nodeOf first φ y) M L =
    above φ y (fun e => if S.number e = 0 then shows (S.site e) else 0) (listsAt (nodeOf := nodeOf) ((onSites S T nodeOf).coins L)) fun s => (onSites S T nodeOf).more M L fun i => s (S.find i 0) := by
  have e (s s' : (onSites S T nodeOf).Sides) (k : ∀ e, s (nodeOf e) = s' (nodeOf e)) : (onSites S T nodeOf).more M L s = (onSites S T nodeOf).more M L s' := by unfold Star.more Star.after; simp only [sideAt, k]
  simp only [last, above, pre, Ride.assoc, listsAt, zero, if_true, (S.find _ 0).2]
  exact congrArg _ (congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg (RandomizedOracleAlgorithm.bind · _) (e _ _ fun e => (if_neg (some e)).symm))))
variable {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks)
include good
section
variable {h ok} (lets : Lets' h ok) (all : ∀ y, First S.toKits y → ok y)
include lets all
theorem only_write {e m} (x r t texts l both s seals retry) : let A := S.life e; Only h ok (writeOn (A.protocol m) l both s (A.honest.strategy m x r t texts) seals retry) :=
  (only_mapM fun _ _ => lets.tagged 22 _).bind ((lets.levelsAbove _ _ (by simp)).bind ((lets.statement _ _ _ _).bind ((lets.statement _ _ _ _).bind
    ((lets.write (fun _ => (Aside.salted (fun _ => []) (Aside.salted _ (((good.life e).turn m x r.1 t.1 texts).2 ..).1).1).2) (fun _ => by simp only [List.append_assoc]; exact all _ ⟨e, .inl ⟨m, _, rfl⟩⟩) _ _).bind (only_pure _)))))
theorem avoids_pre : Avoids h ok (pre T nodeOf first φ y) := by
  have one e g x t o s σ : Calm h ok ((filled ((S.life e).part g)).salted.release s (((S.life e).prover g x t o s).salted σ)) := lets.release s _ ((good.life e).plain.2.2.2 g).1
    (fun _ z second => (Aside.salted (fun _ => []) (Aside.salted _ ((((good.life e).neat g x t o s).choose_spec.2 z).2 second).2.1).1).2) fun y b => all y ⟨e, .inr ⟨g, b⟩⟩
  refine (((Avoids.quiet Sites.quiet).bind fun μ _ => (Avoids.each fun e => (Avoids.quiet (Life.quiet (good.life e)).1).bind fun r _ => (Avoids.step ?_).map _).map _).bind fun w m => (Avoids.each fun e => .step ?_).map _)
  · exact (lets.string _).bind ((one ..).1.bind ((one ..).1.bind (only_pure _)))
  exact (only_side (lets.statement _ _ _ _)).bind ((only_side (lets.statement _ _ _ _)).bind (only_pure _))
end
theorem tame {turn} (k : Kits.Tame φ turn) (avoids : ∀ h ok, Lets' h ok → Seals ok → (∀ y, First S.toKits y → ok y) → ∀ σ b, Avoids h ok (c.batch σ b)) : Tame (pre T nodeOf first φ y) (First S.toKits) (S.n * (9 * once + 18)) turn := by
  refine ⟨⟨?_, k.few⟩, fun h ok a b d => ⟨avoids_pre good a d, avoids h ok a b d⟩, fun h w m => ?_, k.seals⟩
  · refine qb_mono _ (ManyProofsKit.qb_bind (ManyProofsKit.qb_bind Sites.quiet fun _ => qb_done (qb_each fun e => Life.begin_asks (good.life e) ..) _) fun _ => qb_done (qb_each (c := 4) fun _ => ?_) _) (by ring_nf; omega)
    exact fun _ _ _ _ => trivial
  obtain ⟨w, v, m⟩ := mem_bind m; obtain ⟨s, m', rfl⟩ := mem_map_run m
  rw [each_sure, PMF.mem_support_pure_iff] at m'; subst m'
  refine ⟨k.start _, fun i g => ?_⟩
  cases g <;> simp only [sides, cond, sideOf, statementOf, evaluate_bind, evaluate_pure, Compiler.hash, List.length_append, length_digestBytes]
theorem tame_real : Tame (pre T nodeOf first (real y) y) (First S.toKits) (S.n * (9 * once + 18)) (turn sizes once asks) := tame good (Kits.tame_real good y) fun h ok lets seals all σ ⟨⟨e, m⟩, members⟩ => by
  refine Avoids.map (Avoids.map ?_ _) _
  cases m; · trivial
  show Avoids _ _ (ite _ _ _); split; swap; · trivial
  refine (Avoids.quiet ((Life.quiet (good.life e)).2 _)).bind fun _ _ => (Avoids.step ((only_mapM fun _ _ => ?_).bind (only_bind.2 ⟨only_write good lets all _ _ _ _ _ _ _ _ _, by exact only_pure _⟩))).map _
  exact (only_hash (seals 23 (by decide) _)).bind ((only_hash (seals 6 (by decide) _)).bind ((only_hash (seals 26 (by decide) _)).bind ((only_hash (seals 24 (by decide) _)).bind (only_pure _))))
theorem tame_feigned (x) : Tame (pre T nodeOf first (feigned x) y) (First S.toKits) (S.n * (9 * once + 18)) (turn sizes once asks) := tame good (Kits.tame_feigned good x) fun h ok lets seals all σ ⟨⟨e, m⟩, members⟩ => by
  refine Avoids.map (Avoids.map ?_ _) _
  cases m; · trivial
  show Avoids _ _ (ite _ _ _); split; swap; · trivial
  exact ((Avoids.quiet ((Life.quiet (good.life e)).2 _)).bind fun _ _ => (Avoids.quiet (Twin2.drawList_quiet ..)).bind fun _ _ => (Avoids.step (only_write good lets all _ _ _ _ _ _ _ _ _)).map _).map _
end FlashProve.Compiler.Joint
