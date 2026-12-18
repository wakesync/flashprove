-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardOpen.lean: roots and bonds on copies on common masters, and on the row of one word's copies. After KL/JointTame, JointRing and YardRow. -/
import KL.YardRow
import KL.JointRing
import KL.JointShow
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Counted Star Kits Keys Function
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail]
namespace Joint
variable {K : Kits Report Tail} {T : Star Report} {nodeOf : Fin T.k → Fin K.n}
/-- Roots and bonds on these copies. -/
abbrev onKits (K : Kits Report Tail) (T : Star Report) (nodeOf : Fin T.k → Fin K.n) : Star Report := { T with n := K.n, node e := (K.life e).node, nodeOf }
variable {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) (y : K.Secrets)
variable (T nodeOf) in
def preOn : RA (Pre (onKits K T nodeOf) c) := (begun y).bind fun w => (each fun e => (sides (K.life e).lengths (w.2 e).2).asExperimentStep).bind fun s => .done ((default, shown w, φ w.2), fun e => (w.2 e).1, s)
theorem masters_quiet : K.masters.QueryBound 0 := Nat.mul_zero K.k ▸ qb_each fun _ _ => Twin2.quiet_bind (fun _ => qb_done (Twin2.drawBytes_quiet _) _) _ (Twin2.drawList_quiet ..)
variable {φ y} {bounds sizes moves once asks} (good : K.Good bounds sizes moves once asks)
include good
section
variable {h ok} (lets : Lets' h ok) (all : ∀ y, First K y → ok y)
include lets all
theorem only_writeOn {e m} (x r t texts l both s seals retry) : let A := K.life e; Only h ok (writeOn (A.protocol m) l both s (A.honest.strategy m x r t texts) seals retry) :=
  (only_mapM fun _ _ => lets.tagged 22 _).bind ((lets.levelsAbove _ _ (by simp)).bind ((lets.statement _ _ _ _).bind ((lets.statement _ _ _ _).bind
    ((lets.write (fun _ => (Aside.salted (fun _ => []) (Aside.salted _ (((good.life e).turn m x r.1 t.1 texts).2 ..).1).1).2) (fun _ => by simp only [List.append_assoc]; exact all _ ⟨e, .inl ⟨m, _, rfl⟩⟩) _ _).bind (only_pure _)))))
theorem avoids_preOn : Avoids h ok (preOn T nodeOf φ y) := by
  have one e g x t o s σ : Calm h ok ((filled ((K.life e).part g)).salted.release s (((K.life e).prover g x t o s).salted σ)) := lets.release s _ ((good.life e).plain.2.2.2 g).1
    (fun _ z second => (Aside.salted (fun _ => []) (Aside.salted _ ((((good.life e).neat g x t o s).choose_spec.2 z).2 second).2.1).1).2) fun y b => all y ⟨e, .inr ⟨g, b⟩⟩
  refine (((Avoids.quiet masters_quiet).bind fun μ _ => (Avoids.each fun e => (Avoids.quiet (Life.quiet (good.life e)).1).bind fun r _ => (Avoids.step ?_).map _).map _).bind fun w m => (Avoids.each fun e => .step ?_).map _)
  · exact (lets.string _).bind ((one ..).1.bind ((one ..).1.bind (only_pure _)))
  exact (only_side (lets.statement _ _ _ _)).bind ((only_side (lets.statement _ _ _ _)).bind (only_pure _))
end
theorem tameOn {turn} (k : Kits.Tame φ turn) (avoids : ∀ h ok, Lets' h ok → Seals ok → (∀ y, First K y → ok y) → ∀ σ b, Avoids h ok (c.batch σ b)) : Tame (preOn T nodeOf φ y) (First K) (K.n * (9 * once + 18)) turn := by
  refine ⟨⟨?_, k.few⟩, fun h ok a b d => ⟨avoids_preOn good a d, avoids h ok a b d⟩, fun h w m => ?_, k.seals⟩
  · refine qb_mono _ (ManyProofsKit.qb_bind (ManyProofsKit.qb_bind masters_quiet fun _ => qb_done (qb_each fun e => Life.begin_asks (good.life e) ..) _) fun _ => qb_done (qb_each (c := 4) fun _ => ?_) _) (by ring_nf; omega)
    exact fun _ _ _ _ => trivial
  obtain ⟨w, v, m⟩ := mem_bind m; obtain ⟨s, m', rfl⟩ := mem_map_run m
  rw [each_sure, PMF.mem_support_pure_iff] at m'; subst m'
  refine ⟨k.start _, fun i g => ?_⟩
  cases g <;> simp only [sides, cond, sideOf, statementOf, evaluate_bind, evaluate_pure, Compiler.hash, List.length_append, length_digestBytes]
theorem tameOn_real : Tame (preOn T nodeOf (real y) y) (First K) (K.n * (9 * once + 18)) (turn sizes once asks) := tameOn good (Kits.tame_real good y) fun h ok lets seals all σ ⟨⟨e, m⟩, members⟩ => by
  refine Avoids.map (Avoids.map ?_ _) _
  cases m; · trivial
  show Avoids _ _ (ite _ _ _); split; swap; · trivial
  refine (Avoids.quiet ((Life.quiet (good.life e)).2 _)).bind fun _ _ => (Avoids.step ((only_mapM fun _ _ => ?_).bind (only_bind.2 ⟨only_writeOn good lets all _ _ _ _ _ _ _ _ _, by exact only_pure _⟩))).map _
  exact (only_hash (seals 23 (by decide) _)).bind ((only_hash (seals 6 (by decide) _)).bind ((only_hash (seals 26 (by decide) _)).bind ((only_hash (seals 24 (by decide) _)).bind (only_pure _))))
theorem tameOn_feigned (x) : Tame (preOn T nodeOf (feigned x) y) (First K) (K.n * (9 * once + 18)) (turn sizes once asks) := tameOn good (Kits.tame_feigned good x) fun h ok lets seals all σ ⟨⟨e, m⟩, members⟩ => by
  refine Avoids.map (Avoids.map ?_ _) _
  cases m; · trivial
  show Avoids _ _ (ite _ _ _); split; swap; · trivial
  exact ((Avoids.quiet ((Life.quiet (good.life e)).2 _)).bind fun _ _ => (Avoids.quiet (Twin2.drawList_quiet ..)).bind fun _ _ => (Avoids.step (only_writeOn good lets all _ _ _ _ _ _ _ _ _)).map _).map _
/-- **Copies with roots and bonds are near their simulators.** -/
theorem kits_rooted {x : K.Secrets} (valid : ∀ e, (K.life e).bare.Valid (x e)) (tied : K.Tied x) (matched : K.Matched x) {z z' : (onKits K T nodeOf).Secrets} {room abort guess once' M asks'}
    (roots : Good (onKits K T nodeOf) (First K) room abort guess once' M asks') (r : Ready (preOn T nodeOf (real x) x) z abort) (r' : Ready (preOn T nodeOf (feigned x) K.blank) z' abort) {shows : Fin K.n → ℕ} (some : ∀ e, shows (nodeOf e) ≠ 0)
    (fit : ∀ e g, ((∃ i, nodeOf i = e ∧ (T.bond i).front = g) → (K.life e).node.shape g = ((K.life e).part g).copy.2) ∧ ∀ τ, ((onKits K T nodeOf).atNode τ e g).flatten.toFinset.card ≤ shows e * (bounds e).opens)
    (space : ∀ e, (K.life e).batches + shows e ≤ (bounds e).serves) (asked : 1 ≤ asks) {b} (most : ∀ e, (K.life e).batches ≤ b) (q p) :
    Below (served (preOn T nodeOf (real x) x) z) (served (preOn T nodeOf (feigned x) K.blank) z') (Limits.all (fun e => (K.life e).node.takes) b q p)
      (aboveError K shows bounds sizes moves once asks b (q + (T.m * (once'.start + 2) + T.k * (asks' + (M * 2 ^ 41 + 5)))) + 2 * bondError (onKits K T nodeOf) M abort guess once' asks' (K.n * (9 * once + 18)) (turn sizes once asks) b q) := by
  let S := onKits K T nodeOf
  refine bonds_below roots (tameOn_real good) (tameOn_feigned good x) r r' (limits := Limits.all (fun e => (K.life e).node.takes) b q p) fun L => ?_
  have e {c : Star.Layer K.face} (φ : (∀ e, (K.life e).Begun) → c.State) y : last (preOn T nodeOf φ y) M L = above φ y shows (S.atNode (S.coins L)) (S.more M L) := by
    have e (s s' : S.Sides) (k : ∀ e, s (nodeOf e) = s' (nodeOf e)) : S.more M L s = S.more M L s' := by unfold Star.more Star.after; simp only [sideAt, S, k]
    simp only [last, above, preOn, Ride.assoc]
    exact congrArg _ (congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg (RandomizedOracleAlgorithm.bind · _) (e _ _ fun e => (if_neg (some e)).symm))))
  rw [e, e]
  refine above_below good valid tied matched space (fun e g place m => ?_) (fun e g => (fit e g).2 _) (fun _ => more_bound roots ..) asked most q p
  obtain ⟨l, u, -⟩ := List.mem_flatten.1 m; obtain ⟨i, -, u⟩ := List.mem_flatMap.1 u
  split at u; swap; · cases u
  exact (fit e g).1 ⟨i, ‹_›⟩ ▸ lists_inside roots _ _ _ _ m
omit good in
theorem also_below {X} (x : K.Secrets) (more : (∀ e, (K.life e).Begun) → RA X) (limits) : Below ((K.service x).also fun σ => more fun e => ((σ.1 e).2.2.2.1, (σ.1 e).1)).world (extended (real x) x (more ·.2)) limits 0 ∧
    Below (extended (feigned x) K.blank (more ·.2)) ((K.program.also fun σ => more fun e => ((σ.1 e).2.2.2.1.2, (σ.1 e).1)).world (leakOfAll fun e => (K.life e).node.tells (x e))) limits 0 := by
  refine ⟨same_start (also (plainly (K.service x)) X) (fun h => ?_) _, same_start (also (feigning x) X) (fun h => Eq.symm ?_) _⟩
  all_goals
    simp only [Program.begin, Program.also, Kits.program, Kits.programs, Service.also, Kits.service, Kits.together, begun, Ride.assoc, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    refine (Ride.run_bind ..).trans (congrArg _ (funext fun μ => (Ride.run_bind ..).trans ?_))
    erw [each_map (h := h) (h' := h) _ fun e => Ride.run_map ..]
    rw [PMF.bind_map]
    exact congrArg _ (funext fun y => (Ride.run_bind ..).trans ((PMF.pure_bind ..).trans (Ride.run_bind ..)))
end Joint
/-- The same copies, with room for fewer batches. -/
abbrev Kits.fewer (K : Kits Report Tail) (most : ℕ) : Kits Report Tail := { K with life e := { K.life e with batches := most } }
def Kits.Good.fewer {K : Kits Report Tail} {bounds sizes moves once asks} (good : K.Good bounds sizes moves once asks) {most} (le : ∀ e, most ≤ (bounds e).serves) : (K.fewer most).Good bounds sizes moves once asks :=
  { good with life e := { good.life e with plain := ⟨(good.life e).plain.1, (good.life e).plain.2.1, le e, (good.life e).plain.2.2.2⟩ } }
namespace Lode
variable {A : Lode Tail} {name : ℕ} {B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report} {vo : Report → Option V} {trees leaves : ℕ} {x z : A.Root} {bounds sizes once asks}
  (g : ∀ link, LoneGood (A.store link) name B vo [] trees leaves x z bounds sizes once asks) (f l most : ℕ) {h : Hash} {X : Type}
abbrev thin : Kits Report Tail := (toy g f l).fewer most
variable (X) in
def openNames : Renaming ((thin g f l most).face.also X) (((keys g).rowFace (f + 1 + l)).also X) := let ρ := rowNames g f l; ⟨ρ.mode, fun c p => (ρ.published c p.1, p.2), ρ.file, id, id, id⟩
variable {moves : ℕ} (good : A.Good trees leaves (bounds.opens * bounds.serves) bounds.abort once moves) (more : (Fin (f + 1 + l) → (A.store false).Made) → RA X)
include good
theorem open_serves {b q p} : Each (((keys g).rowService (rows g f l false) most (x, fun _ => ())).also fun σ => more fun e => (σ.1 e).2.1).world ((openNames g f l most X).world (((thin g f l most).service fun _ => false).also fun σ => more fun e => ((σ.1 e).2.2.2.1, (σ.1 e).1.2.1)).world) ⟨(keys g).rowTakes, b, q, p⟩ := by
  refine services_each _ (fun h _ σ σ' => ∃ (kept : Fin (f + 1 + l) → Life.Kept) (r : Fin (f + 1 + l) → A.Drawn × Salts) (turns : Fin (f + 1 + l) → List Served) (held : Fin (f + 1 + l) → List (keys g).face.Part) (who : List (Fin (f + 1 + l))), σ' = (fun e => (kept e, turns e, none, r e, held e), who) ∧ σ.1 = (fun e => keptOf g (r e) (kept e)) ∧ (∀ e, (kept e).1 = []) ∧
    Lists (fun _ => id) who turns held σ.2.1 σ.2.2) (fun h i le => ?_) ?_ ?_
  · simp only [Service.also, rowService, rows, Kits.service, Kits.together, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine .both fun μ _ => ?_
    erw [each_map (h := h) (h' := h) _ fun e => Ride.run_map ..]
    rw [PMF.bind_map]
    exact .both fun y m => .both fun _ _ => .pure ⟨rfl, rfl, ⟨_, _, _, _, _, rfl, rfl, fun e => string_nil g (mem_each m e), fun _ => ⟨rfl, List.not_mem_nil, rfl, rfl⟩, rfl, fun _ => rfl⟩, rfl⟩
  · rintro h i ⟨_, c, log⟩ _ m r' ⟨kept, r, turns, held, who, rfl, ⟨⟩, nil, k⟩
    have moved (e : Fin (f + 1 + l)) (t a) : update (fun e : Fin (f + 1 + l) => ((kept e, turns e, none, r e, held e) : (((thin g f l most).life e).service false (((thin g f l most).life e).any)).State)) e (kept e, t, none, r e, a) = fun i => (kept i, update turns e t i, none, r i, update held e a i) :=
      funext fun i => by by_cases u : i = e; exacts [by subst u; simp; try rfl, by simp [u]; try rfl]
    have no (e) := k.refused e; have same e : update held e (held e) = held := update_eq_self ..
    obtain _ | ⟨e, j, m⟩ := m
    · simp only [Service.also, rowService, openNames, rowNames, Kits.service, Kits.together, Service.all, Life.service, Option.elim, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, ⟨kept, r, _, held, _, Prod.ext ((moved ..).trans (by rw [same]; try rfl)) rfl, rfl, nil, no _⟩, rfl⟩
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    simp only [Service.also, rowService, openNames, rowNames, Kits.service, Kits.together, Service.all, Life.service, Option.elim, bind, pure, Ride.run_bind]
    by_cases a : c e < most; swap
    · erw [if_neg a, if_neg (mt (k.allows _ e m).1 a)]
      simp only [RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, ⟨kept, r, _, held, _, Prod.ext ((moved ..).trans (by rw [same]; try rfl)) rfl, rfl, nil, no _⟩, rfl⟩
    erw [if_pos a, if_pos ((k.allows _ e m).2 a)]
    simp only [Keys.service, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine .both fun tape _ => ?_
    erw [lengths_eq g good, nil e]
    exact .pure ⟨rfl, rfl, ⟨kept, r, _, _, _, Prod.ext (moved ..) rfl, rfl, nil, k.served e _⟩, rfl⟩
  · rintro h i ⟨_, c, log⟩ _ t _ ⟨kept, r, turns, held, who, rfl, ⟨⟩, nil, k⟩
    simp only [Service.also, rowService, openNames, rowNames, Kits.service, Kits.together, Service.all, Life.service, bind, pure, RandomizedOracleAlgorithm.run, k.2.2 t, rowSpot]
    cases who[t]?; · exact Lift.pure ⟨rfl, ⟨kept, r, turns, held, who, rfl, rfl, nil, k⟩, rfl⟩
    rename_i e
    simp only [Option.elim, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    erw [Node.part_eq]; simp only [PMF.pure_bind]
    refine Lift.of rfl (PMF.pure_bind ..) (Lift.pure ⟨?_, ⟨kept, r, turns, held, who, Prod.ext (update_eq_self ..) rfl, rfl, nil, k⟩, rfl⟩)
    simp only [Ride.look, Option.bind_some]; cases batchAt (turns e) ((who.take t).count e) <;> simp
theorem open_drafts {b q p} : Each ((openNames g f l most X).world (((thin g f l most).program.also fun σ => more fun e => ((σ.1 e).2.2.2.1.2, (σ.1 e).1.2.1)).world (leakOfAll fun e => ((thin g f l most).life e).node.tells false))) ((((keys g).rowProgram (rows g f l true) most (z, fun _ => ())).also fun σ => more fun e => (σ.1 e).2.1).world ((keys g).rowTells (x, fun _ => ()))) ⟨(keys g).rowTakes, b, q, p⟩ := by
  let D := Draft (Σ m, (B.Q m).Outcome) × Option (List Bytes)
  let φ (e : Fin (f + 1 + l)) (a : D) : Fin (f + 1 + l) × Draft (keys g).Outcome × Option (List Bytes) := (e, lift g (link := f < e.1) a.1, a.2)
  refine programs_each _ id id (by rintro ⟨_ | _, _⟩ <;> rfl) (fun h _ σ σ' => ∃ (kept : Fin (f + 1 + l) → Life.Kept) (r : Fin (f + 1 + l) → A.Drawn × Salts) (turns : Fin (f + 1 + l) → List Served) (held : Fin (f + 1 + l) → List D) (who : List (Fin (f + 1 + l))), σ = (fun e => (kept e, σ'.2.2.1 e, turns e, (none, r e), held e), who) ∧ σ'.1 = (fun e => keptOf g (r e) (kept e)) ∧ (∀ e, (kept e).1 = []) ∧
    Lists φ who turns held σ'.2.1 σ'.2.2.2) (by rintro _ _ _ _ ⟨_, _, _, _, _, rfl, -⟩; rfl) (fun h i le => ?_) ?_ ?_
  · simp only [Program.also, rowProgram, rows, Kits.program, Kits.programs, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine .both fun μ _ => ?_
    erw [each_map (h := h) (h' := h) _ fun e => Ride.run_map ..]
    rw [PMF.bind_map]
    exact .both fun y m => .both fun _ _ => .pure ⟨rfl, rfl, ⟨_, _, _, _, _, rfl, rfl, fun e => string_nil g (mem_each m e), fun _ => ⟨rfl, List.not_mem_nil, rfl, rfl⟩, rfl, fun _ => rfl⟩, rfl⟩
  · rintro h i _ ⟨_, c, T, log⟩ m r' told ⟨kept, r, turns, held, who, rfl, ⟨⟩, nil, k⟩
    have moved (e : Fin (f + 1 + l)) (u t a) : update (fun e : Fin (f + 1 + l) => ((kept e, T e, turns e, (none, r e), held e) : (((thin g f l most).life e).program (((thin g f l most).life e).any)).State)) e (kept e, u, t, (none, r e), a) = fun i => (kept i, update T e u i, update turns e t i, (none, r i), update held e a i) :=
      funext fun i => by by_cases u : i = e; exacts [by subst u; simp; try rfl, by simp [u]; try rfl]
    have no (e) := k.refused e; have same e : update held e (held e) = held := update_eq_self ..; have same' e : update T e (T e) = T := update_eq_self ..
    obtain _ | ⟨e, j, m⟩ := m
    · simp only [Program.also, rowProgram, openNames, rowNames, Kits.program, Kits.programs, Program.all, Life.program, Option.elim, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, ⟨kept, r, _, held, _, Prod.ext ((moved ..).trans (by rw [same, same']; try rfl)) rfl, rfl, nil, no _⟩, rfl⟩
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    obtain _ | told := told
    · simp only [Program.also, rowProgram, openNames, rowNames, Kits.program, Kits.programs, Program.all, Life.program, Option.elim, id, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, ⟨kept, r, _, held, _, Prod.ext ((moved ..).trans (by rw [same, same']; try rfl)) rfl, rfl, nil, no _⟩, rfl⟩
    simp only [Program.also, rowProgram, openNames, rowNames, Kits.program, Kits.programs, Program.all, Life.program, Option.elim, id, Ride.run_bind]
    by_cases a : c e < most; swap
    · erw [if_neg a, if_neg (mt (k.allows _ e m).1 a)]
      simp only [RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, ⟨kept, r, _, held, _, Prod.ext ((moved ..).trans (by rw [same, same']; try rfl)) rfl, rfl, nil, no _⟩, rfl⟩
    erw [if_pos a, if_pos ((k.allows _ e m).2 a)]
    have d : ((keys g).draft (z, fun _ => ()) (keptOf g (r e) (kept e)) ⟨(0 : Fin 1), m⟩).run h = ((((thin g f l most).life e).draft (kept e) (r e) m).run h).map (lift g) := by
      simp only [Keys.draft, Life.draft, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
      erw [lengths_eq g good, nil e]; rfl
    simp only [Ride.run_bind, d, PMF.bind_map, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, comp_def]
    refine .both fun d _ => .pure ?_
    have both : ∀ (s : List ℕ) (c) {β} (F : ℕ → β), (s.filterMap fun i => if lt : i < c then some (⟨i, lt⟩ : Fin c) else none).map (F ·.1) = (s.filter (· < c)).map F := fun s c _ F => by
      induction s with
      | nil => rfl
      | cons i s ih => by_cases lt : i < c <;> simp [lt, ih]
    have fit : ((thin g f l most).life e).node.fitted m d r' told = ((r'.zip told.1).zip (told.2.filter (· < (B.Q m).slots))).map fun ((r, passes), slot) => (slot, if passes then (keys g).core.fit ⟨(0 : Fin 1), m⟩ (lift g d) slot r.prompt r.output else none) := by
      rw [← List.map_id (List.filter _ _), ← both _ _ id, List.zip_map_right, List.map_map]; rfl
    simp only [fit]
    exact ⟨rfl, rfl, ⟨kept, r, _, _, _, Prod.ext (moved ..) rfl, rfl, nil, k.served e (d, none)⟩, trivial⟩
  · rintro h i _ ⟨_, c, T, log⟩ t _ reports ⟨kept, r, turns, held, who, rfl, ⟨⟩, nil, k⟩
    have moved (e : Fin (f + 1 + l)) (u a) : update (fun e : Fin (f + 1 + l) => ((kept e, T e, turns e, (none, r e), held e) : (((thin g f l most).life e).program (((thin g f l most).life e).any)).State)) e (kept e, u, turns e, (none, r e), a) = fun i => (kept i, update T e u i, turns i, (none, r i), update held e a i) :=
      funext fun i => by by_cases u : i = e; exacts [by subst u; simp; try rfl, by simp [u]; try rfl]
    have stay : ∃ (kept' : Fin (f + 1 + l) → Life.Kept) (r' : Fin (f + 1 + l) → A.Drawn × Salts) (turns' : Fin (f + 1 + l) → List Served) (held' : Fin (f + 1 + l) → List D) (who' : List (Fin (f + 1 + l))), ((fun e => (kept e, T e, turns e, (none, r e), held e), who) : (thin g f l most).program.State) = (fun e => (kept' e, T e, turns' e, (none, r' e), held' e), who') ∧
      (fun e => keptOf g (r e) (kept e)) = (fun e => keptOf g (r' e) (kept' e)) ∧ (∀ e, (kept' e).1 = []) ∧ Lists φ who' turns' held' c log := ⟨kept, r, turns, held, who, rfl, rfl, nil, k⟩
    have look := k.2.2 t
    simp only [Program.also, rowProgram, openNames, rowNames, Kits.program, Kits.programs, Program.all, Life.program, Node.program, Node.bitCheck, id, look]
    cases w : who[t]? with
    | none => simp only [rowSpot, w]; exact .pure ⟨rfl, stay, rfl⟩
    | some e =>
    simp only [Option.elim, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    cases a : batchAt (turns e) ((who.take t).count e) with
    | none => simp only [rowSpot, w, a, Option.bind, Option.map, RandomizedOracleAlgorithm.run, PMF.pure_bind]; exact .pure ⟨rfl, by erw [update_eq_self]; exact stay, rfl⟩
    | some j =>
    have p := rowSpot_some.2 ⟨w, a⟩
    have lt : j < (held e).length := by rw [(k.1 e).2.2.2, (k.1 e).2.2.1]; exact (batchAt_lt (i' := 0) a).1.1
    rw [p]; simp only [Option.bind_some, List.getElem?_eq_getElem lt, Option.map_some]
    obtain _ | reports := reports
    · simp only [RandomizedOracleAlgorithm.run, PMF.pure_bind]; exact .pure ⟨rfl, by erw [update_eq_self]; exact stay, rfl⟩
    have set := k.set p
    dsimp only; erw [List.getElem?_eq_getElem lt]
    have self : (held e).set j (held e)[j] = held e := List.set_getElem_self ..
    generalize (held e)[j] = u at self ⊢; obtain ⟨d, _ | files⟩ := u
    · simp only [φ, Keys.opening, List.getElem?_cons_zero, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .both fun _ _ => .pure ⟨rfl, ⟨kept, r, turns, _, who, Prod.ext (moved ..) rfl, rfl, nil, set _⟩, rfl⟩
    · simp only [φ, Keys.opening, List.getElem?_cons_zero, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .pure ⟨rfl, ⟨kept, r, turns, _, who, Prod.ext (moved e (T e) (held e)) rfl, rfl, nil, by have := set (d, Option.some files); rw [self] at this; exact this⟩, rfl⟩
variable (T : Star Report) (nodeOf : Fin T.k → Fin (f + 1 + l))
omit good in
abbrev star : Star Report := Joint.onKits (thin g f l most) T nodeOf
omit good in
variable (A) in
/-- What a bond reads of a copy. -/
def side (a : (A.store false).Made) : DeterministicOracleAlgorithm Side := sideOf { a.2 with statement k := statementOf (A.part false).indexLength a.2.commitment a.2.weightsFile (a.2.namesFile k) }
omit good in
variable {g f l most T nodeOf} in
def rooted (s : (star g f l most T nodeOf).Secrets) (U : Fin (f + 1 + l) → (A.store false).Made) : RA T.Files :=
  (each fun e => (A.side (U e)).asExperimentStep).bind fun u => Joint.filesFrom (star g f l most T nodeOf) s (fun e => (U e).1) fun e => ([], fun _ => u e)
variable {T nodeOf} (behind : ∀ e, (T.bond e).front = false)
include behind
theorem served_start {c : Star.Layer (thin g f l most).face} (φ) (b : (thin g f l most).Secrets) (s : (star g f l most T nodeOf).Secrets) (h) : (Joint.served (S := star g f l most T nodeOf) (Joint.preOn T nodeOf (c := c) φ b) s).start.run h =
    ((Joint.begun b).bind fun w => (rooted s fun e => ((w.2 e).1, (w.2 e).2.2.1)).bind fun y => .done (default, (Joint.shown w, y), φ w.2)).run h := by
  simp only [Joint.served, Star.Layer.world, Joint.preOn, rooted, Ride.run_bind, each_sure, PMF.bind_bind, PMF.pure_bind, RandomizedOracleAlgorithm.run]
  refine bind_on fun w m => congrArg (PMF.bind · _) (congrArg (RandomizedOracleAlgorithm.run h) ?_)
  have nil e : (w.2 e).2.1 = [] := by rw [((Joint.mem_begun m).2 e).2]; simp only [Life.made, evaluate_bind, evaluate_pure]; rfl
  have len e : ((thin g f l most).life e).lengths.1 = (A.part false).indexLength := (good.copied _).1.2.2.2
  simp only [Joint.filesFrom, Joint.sides, side, evaluate_bind, evaluate_pure, nil, len]
  refine congrArg _ (funext fun r => congrArg (RandomizedOracleAlgorithm.bind · _) (congrArg each (funext fun e => congrArg _ (funext fun o => congrArg (fun u => (Bond.make _ _ _ _ u).asExperimentStep) (funext fun k => ?_)))))
  unfold Bond.order; split; swap; · rfl
  rename_i a; cases a.trans (behind e); simp only [cond, evaluate_bind, evaluate_pure]
variable (blind : ∀ m y d t, B.attempts m y (A.put t d, ()) = B.attempts m y (d, ())) (some : 2 ≤ once.start)
include blind some
attribute [local irreducible] Below World.Near in
/-- **The row with roots and bonds.** -/
theorem row_rooted (covers : A.CoversBy x z (f + 1) l) {s s' : (star g f l most T nodeOf).Secrets} {room abort guess once' M asks'} (roots : Joint.Good (star g f l most T nodeOf) (Joint.First (thin g f l most)) room abort guess once' M asks')
    (r : Joint.Ready (Joint.preOn (K := thin g f l most) T nodeOf (real fun _ => false) fun _ => false) s abort) (r' : Joint.Ready (Joint.preOn (K := thin g f l most) T nodeOf (feigned fun _ => false) (thin g f l most).blank) s' abort) {shows} (more : shows ≠ 0)
    (few : ∀ τ e, ((star g f l most T nodeOf).atNode τ e false).flatten.toFinset.card ≤ shows * bounds.opens) (space : most + shows ≤ bounds.serves) (asked : 1 ≤ asks) {b} (long : most ≤ b) (q p) : let K := keys g; let S := star g f l most T nodeOf
    Below ((K.rowService (rows g f l false) most (x, fun _ => ())).also fun σ => rooted s fun e => (σ.1 e).2.1).world (((K.rowProgram (rows g f l true) most (z, fun _ => ())).also fun σ => rooted s' fun e => (σ.1 e).2.1).world (K.rowTells (x, fun _ => ()))) ⟨K.rowTakes, b, q, p⟩
      (Joint.aboveError (thin g f l most) (fun _ => shows) (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks b (q + (T.m * (once'.start + 2) + T.k * (asks' + (M * 2 ^ 41 + 5)))) +
        2 * Joint.bondError S M abort guess once' asks' ((f + 1 + l) * (9 * once.start + 18)) (turn (larger sizes once) once.start asks) b q) := by
  intro K S
  let W := thin g f l most
  have k := Joint.kits_rooted ((toyGood g good blind some f l).fewer (most := most) fun _ => by show _ ≤ bounds.serves; omega) (x := fun _ => false) (fun _ => rfl) (toyTied g f l _) (toyMatched g f l covers) roots r r' (shows := fun _ => shows) (fun _ => more)
    (fun e c => ⟨fun ⟨i, _, u⟩ => by cases (behind i).symm.trans u; exact (good.copied _).1.1.trans (good.copied _).1.2.1.symm ▸ rfl, fun τ => by
      cases c; · exact few τ e
      rw [show S.atNode τ e true = [] from List.flatMap_eq_nil_iff.2 fun i _ => if_neg fun u => Bool.false_ne_true ((behind i).symm.trans u.2)]; exact Nat.zero_le _⟩) (fun _ => space) asked (b := b) (fun _ => long) q p
  have a := (Joint.also_below (K := W) (fun _ => false) (fun w => rooted s fun e => ((w e).1, (w e).2.2.1)) (Limits.all (fun e => (W.life e).node.takes) b q p)).1.trans (same_start _ (fun h => (served_start g f l most good behind _ _ s h).symm) _)
  have c := (same_start (Joint.also (feigning (K := W) fun _ => false) T.Files) (served_start g f l most good behind (feigned (K := W) fun _ => false) W.blank s') _).trans (Joint.also_below (K := W) (fun _ => false) (fun w => rooted s' fun e => ((w e).1, (w e).2.2.1)) (Limits.all (fun e => (W.life e).node.takes) b q p)).2
  have := ((open_serves g f l most good (rooted s)).below.trans ((openNames g f l most _).near ((a.trans k).trans c).near (by rintro (_ | _) _ <;> exact id))).trans (open_drafts g f l most good (rooted s')).below
  simpa only [zero_add, add_zero] using this
end Lode
end FlashProve.Compiler
