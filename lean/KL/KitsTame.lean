-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsTame.lean: the steps after the start, and the worlds in which points, seals and proofs are made in turn. -/
import KL.KitsSeal
import KL.KitsAsks
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) {h : Hash} {ok : BitString → Prop} {labels : Set String}
/-- Steps that ask little, begin no transcript but batches, and lay seals only. -/
structure Tame (asks : ℕ) : Prop where
  few : ∀ σ, (∀ b, (c.batch σ b).QueryBound asks) ∧ ∀ t a, (c.part σ t a).QueryBound 0
  avoids : ∀ labels h ok, Free labels h ok → (∀ e m, ((K.life e).Q m).label ∉ labels) → ∀ σ b, Avoids h ok (c.batch σ b)
  start : ∀ y x, c.laid (φ y) x = none
  seals : ∀ h σ, (∀ x, c.laid σ x ≠ none → Seal x) → (∀ b, ∀ y ∈ ((c.batch σ b).run h).support, ∀ x, c.laid y.2 x ≠ none → Seal x) ∧ ∀ t a, ∀ y ∈ ((c.part σ t a).run h).support, ∀ x, c.laid y.2 x ≠ none → Seal x
variable {φ} {limits : Limits K.face.Mode} (run : Run K.face limits)
theorem Tame.bound {asks} (tame : Tame φ asks) (y es) : (rest φ run y es).QueryBound (limits.queries + limits.batches * asks) :=
  qb_mono _ (steps_bound (W := (topped c).world _) (fun _ _ => trivial) (fun σ x => by show (ask _ ..).QueryBound 1; cases (topped c).laid σ x; exacts [fun _ => trivial, trivial]) (fun _ _ => qb_done ((tame.few _).1 _) _) (fun _ _ _ => qb_done ((tame.few _).2 _ _) _)
    _ _ _ _ _ _ _ (run.bounded ..)) (Nat.add_le_add_left (Nat.mul_le_mul_right asks run.few) _)
theorem law_of {I : Interface} {W W' : World PMF I} (f : W'.State → W.State) (P : W'.State → Prop) (draw : W.draw = W'.draw) (query : ∀ s x, P s → ∃ d, W.query (f s) x = PMF.pure (d, f s) ∧ W'.query s x = PMF.pure (d, s))
    (batch : ∀ s b, P s → W.batch (f s) b = (W'.batch s b).map (Prod.map id f) ∧ ∀ y ∈ (W'.batch s b).support, P y.2) (part : ∀ s t a, P s → W.part (f s) t a = (W'.part s t a).map (Prod.map id f) ∧ ∀ y ∈ (W'.part s t a).support, P y.2) (sched) :
    ∀ (D : Adversary I) k v s, P s → W.steps sched D k v (f s) = W'.steps sched D k v s
  | .stop, _, _, _, _ | .nextBatch _, 0, _, _, _ => rfl
  | .sample _ next, k, _, _, u => by simp only [World.steps, draw, fun i v => law_of f P draw query batch part sched (next i) k v _ u]
  | .query x next, k, _, s, u => by
    obtain ⟨d, a, b⟩ := query s x u
    simp only [World.steps, a, b, bind, PMF.pure_bind, law_of f P draw query batch part sched (next d) k _ _ u]
  | .nextBatch next, k + 1, v, s, u => by
    simp only [World.steps]
    cases sched v; · rfl
    exact (congrArg (PMF.bind · _) (batch _ _ u).1).trans ((PMF.bind_map ..).trans (bind_on fun y m => law_of f P draw query batch part sched (next _) k _ _ ((batch _ _ u).2 y m)))
  | .askPart t a next, k, v, s, u => by
    simp only [World.steps]
    exact (congrArg (PMF.bind · _) (part _ _ _ u).1).trans ((PMF.bind_map ..).trans (bind_on fun y m => law_of f P draw query batch part sched (next _) k _ _ ((part _ _ _ u).2 y m)))
theorem none_of {es : Entries} (off : ∀ z ∈ es, ¬ ok z.1) (x) (o : ok x) : es.lookup x = none := lookup_none fun z m e => off z m (e ▸ o)
/-- Answers that only the adversary meets. -/
theorem Tame.shift {asks} (tame : Tame φ asks) (free : Free labels h ok) (apart : ∀ e m, ((K.life e).Q m).label ∉ labels) {es' : Entries} (off : ∀ z ∈ es', ¬ ok z.1) (y es) :
    (rest φ run y es).run (hashWithValues (es'.lookup ·) h) = (rest φ run y (es ++ es')).run h := by
  have none := none_of off
  refine (World.steps_at ..).trans ((law_of (W' := ((topped c).world _).at h) (W := ((topped c).world _).at _) (fun s => (es, s.2)) (fun s => s.1 = es ++ es' ∧ ∀ x, c.laid s.2 x ≠ .none → Seal x) (by rfl) ?_ ?_ ?_ _ _ _ _ (es ++ es', φ y)
    ⟨rfl, fun x u => absurd (tame.start y x) u⟩).trans (World.steps_at ..).symm)
  · rintro ⟨_, s⟩ x ⟨rfl, k⟩
    refine ⟨_, run_ask .., (run_ask ..).trans (congrArg (fun d => PMF.pure (d, _)) ?_)⟩
    simp only [topped, List.lookup_append, hashWithValues]
    cases es.lookup x; swap; · rfl
    cases u : c.laid s x; · simp
    obtain ⟨v, m, _, rfl⟩ := k x (u ▸ nofun)
    erw [none _ (free.seals v m _)]; rfl
  · rintro ⟨_, s⟩ b ⟨rfl, k⟩
    refine ⟨?_, fun y m => let ⟨z, u, e⟩ := mem_map_run m; e ▸ ⟨rfl, (tame.seals h s k).1 b z u⟩⟩
    simp only [World.at, Layer.world, topped, Ride.run_map, (tame.avoids _ h ok free apart s b).values none, PMF.map_comp]; rfl
  · rintro ⟨_, s⟩ t a ⟨rfl, k⟩
    refine ⟨?_, fun y m => let ⟨z, u, e⟩ := mem_map_run m; e ▸ ⟨rfl, (tame.seals h s k).2 t a z u⟩⟩
    simp only [World.at, Layer.world, topped, Ride.run_map, (Avoids.quiet (h := h) (ok := ok) ((tame.few s).2 t a)).values none, PMF.map_comp]; rfl
variable {bounds sizes moves once asks} (good : K.Good bounds sizes moves once asks)
include good
theorem only_write (free : Free labels h ok) {e m} (apart : ((K.life e).Q m).label ∉ labels) (x r t texts l both s seals retry) : let A := K.life e; Only h ok (writeOn (A.protocol m) l both s (A.honest.strategy m x r t texts) seals retry) :=
  have one a b c d : Only h ok (statementOf a b c d) := (free.tagged 9 _).bind ((free.tagged 9 _).bind (only_pure _))
  (only_mapM fun _ _ => free.tagged 22 _).bind ((free.levelsAbove _ _ (by simp)).bind ((one _ _ _ _).bind ((one _ _ _ _).bind
    ((free.write (fun _ => (Aside.salted _ (((good.life e).turn m x r.1 t.1 texts).2 ..).1).1) ⟨(good.labels e false e false m).1.2.2, apart⟩ _ _ _).bind (only_pure _)))))
theorem tame_real (x : K.Secrets) : Tame (real x) (turn sizes once asks) where
  few σ := ⟨fun b => qb_done (qb_done ((Life.service_asks (good.life _) ..).1 ..) _) _, fun t a => by
    show RandomizedOracleAlgorithm.QueryBound (Option.elim σ.2[t]? _ _) 0; cases σ.2[t]?; exacts [trivial, qb_done ((Life.service_asks (good.life _) ..).2 ..) _]⟩
  avoids labels h ok free apart σ := fun ⟨⟨e, m⟩, members⟩ => by
    refine Avoids.map (Avoids.map ?_ _) _
    cases m; · trivial
    show Avoids _ _ (ite _ _ _); split; swap; · trivial
    refine (Avoids.quiet ((Life.quiet (good.life e)).2 _)).bind fun _ _ => (Avoids.step ((only_mapM fun _ _ => ?_).bind (only_bind.2 ⟨only_write good free (apart _ _) _ _ _ _ _ _ _ _ _, by exact only_pure _⟩))).map _
    exact (free.tagged 23 _).bind ((free.tagged 6 _).bind ((free.tagged 26 _).bind ((free.tagged 24 _).bind (only_pure _))))
  start _ _ := rfl
  seals _ _ _ := ⟨fun _ _ _ _ u => absurd rfl u, fun _ _ _ _ _ u => absurd rfl u⟩
theorem tame_feigned (x : K.Secrets) : Tame (feigned x) (turn sizes once asks) where
  few σ := ⟨fun b => qb_done (qb_done ((Life.program_asks (good.life _) ..).1 ..) _) _, fun t a => by
    show RandomizedOracleAlgorithm.QueryBound (Option.elim σ.2[t]? _ _) 0; cases σ.2[t]?; · trivial
    refine qb_done ?_ _
    show RandomizedOracleAlgorithm.QueryBound (Option.elim σ.1.2[t]? _ _) 0; cases σ.1.2[t]?; exacts [trivial, qb_done ((Life.program_asks (good.life _) ..).2 ..) _]⟩
  avoids labels h ok free apart σ := fun ⟨⟨e, m⟩, members⟩ => by
    refine Avoids.map (Avoids.map ?_ _) _
    cases m; · trivial
    show Avoids _ _ (ite _ _ _); split; swap; · trivial
    exact ((Avoids.quiet ((Life.quiet (good.life e)).2 _)).bind fun _ _ => (Avoids.quiet (Twin2.drawList_quiet ..)).bind fun _ _ => (Avoids.step (only_write good free (apart _ _) _ _ _ _ _ _ _ _ _)).map _).map _
  start _ _ := List.findSome?_eq_none_iff.2 fun _ _ => rfl
  seals h σ k := by
    have all {σ : ∀ e, ((K.life e).program (K.life e).any).State} : (∀ x, firstOf (fun e => (σ e).2.1) x ≠ none → Seal x) ↔ ∀ e x, (σ e).2.1 x ≠ none → Seal x := by
      simp only [firstOf, ne_eq, List.findSome?_eq_none_iff, List.mem_finRange, forall_const, not_forall, forall_exists_index]; exact forall_comm
    have more {L : VerifiableInference.Table} {l : Points} (a : ∀ x, L x ≠ none → Seal x) (b : ∀ x ∈ l, Seal (bitsOfBytes x.1)) x (u : programAll L l x ≠ none) : Seal x :=
      (program_some _ _ x u).elim (a x) fun n => let ⟨y, n, e⟩ := List.mem_map.1 n; e ▸ b y n
    replace k := all.1 k
    refine ⟨fun ⟨⟨e, m⟩, members⟩ y u => ?_, fun t a y u => ?_⟩
    · obtain ⟨_, u', rfl⟩ := mem_map_run u; obtain ⟨z, v, rfl⟩ := mem_map_run u'
      refine all.2 fun e' => keep (Q := fun e (s : ((K.life e).program (K.life e).any).State) => ∀ x, s.2.1 x ≠ none → Seal x) (k e') fun k => ?_
      cases m; · cases (PMF.mem_support_pure_iff ..).1 v; exact k
      change _ ∈ (RandomizedOracleAlgorithm.run h (ite _ _ _)).support at v; split at v; swap; · cases (PMF.mem_support_pure_iff ..).1 v; exact k
      obtain ⟨draft, -, rfl⟩ := mem_map_run v
      refine more k fun x m => ?_
      obtain ⟨slot, -, m⟩ := List.mem_flatMap.1 m
      cases e : (List.lookup slot _).join <;> rw [e] at m; · cases m
      obtain ⟨_, _, u, _⟩ := List.lookup_eq_some_iff.1 (Option.join_eq_some_iff.1 e)
      obtain ⟨⟨⟨request, passes⟩, s⟩, -, u⟩ := List.mem_map.1 (u ▸ List.mem_append_right _ (.head _))
      obtain ⟨_, -, v⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_right_eq_some.1 (Prod.mk.inj u).2).2
      cases v
      rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      exacts [⟨23, by decide, _, rfl⟩, ⟨6, by decide, _, rfl⟩]
    simp only [feigning, Program.layer, program, programs, Program.all] at u
    revert u; cases σ.2[t]? <;> intro u; · cases (PMF.mem_support_pure_iff ..).1 u; exact all.2 k
    obtain ⟨_, u', rfl⟩ := mem_map_run u; clear u
    revert u'; cases σ.1.2[t]? <;> intro u; · cases (PMF.mem_support_pure_iff ..).1 u; exact all.2 k
    obtain ⟨_, v₀, rfl⟩ := mem_map_run u; obtain ⟨_, v₁, rfl⟩ := mem_map_run v₀; obtain ⟨z, v, rfl⟩ := mem_map_run v₁
    refine all.2 fun e' => keep (Q := fun e (s : ((K.life e).program (K.life e).any).State) => ∀ x, s.2.1 x ≠ none → Seal x) (k e') fun k => more k ?_
    unfold Node.bitCheck at v
    split at v; swap; · cases (PMF.mem_support_pure_iff ..).1 v; nofun
    split at v; iterate 2 cases (PMF.mem_support_pure_iff ..).1 v; nofun
    obtain ⟨_, u', rfl⟩ := mem_map_run v; obtain ⟨_, -, w⟩ := mem_bind u'; obtain ⟨_, -, rfl⟩ := mem_map_run w
    refine List.forall_mem_append.2 ⟨?_, ?_⟩ <;> simp only [List.forall_mem_map]
    exacts [fun _ _ => ⟨24, by decide, _, rfl⟩, fun _ _ => ⟨26, by decide, _, rfl⟩]
end FlashProve.Compiler.Kits
