-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardModel.lean: party and row go step by step with the service of a yard, and with its program at other weights. After KL/KeysModelLinked. -/
import KL.YardCover
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard
open VerifiableInference Ride Counted Star Kits Keys Function
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} {h : Hash} (x : Y.Secrets)
/-- Two worlds go step by step together. -/
structure Steps {I : Interface} (A B : World PMF I) (R : A.State → B.State → Prop) : Prop where
  draw : A.draw = B.draw
  query : ∀ a b y {β : Type} (F G : _ → PMF β), R a b → (∀ d a b, R a b → F (d, a) = G (d, b)) → (A.query a y).bind F = (B.query b y).bind G
  batch : ∀ a b y {β : Type} (F G : _ → PMF β), R a b → (∀ d a b, R a b → F (d, a) = G (d, b)) → (A.batch a y).bind F = (B.batch b y).bind G
  part : ∀ a b t y {β : Type} (F G : _ → PMF β), R a b → (∀ d a b, R a b → F (d, a) = G (d, b)) → (A.part a t y).bind F = (B.part b t y).bind G
/-- With another start, which publishes more. -/
def wider {I : Interface} {m} (W : World m I) {X : Type} (a : m (Commitment × (I.also X).Published × W.State)) : World m (I.also X) := ⟨W.State, a, W.draw, W.query, W.batch, W.part⟩
theorem Steps.run {I : Interface} {A B : World PMF I} {R} (k : Steps A B R) {X a a' sched} : ∀ (D : Adversary (I.also X)) n v s s', R s s' → (wider A a).steps sched D n v s = (wider B a').steps sched D n v s'
  | .stop, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _ => rfl
  | .query _ next, _, _, _, _, r => k.query _ _ _ _ _ r fun _ _ _ r => k.run (next _) _ _ _ _ r
  | .sample _ next, _, _, _, _, r => congrArg₂ PMF.bind (congrFun k.draw _) (funext fun _ => k.run (next _) _ _ _ _ r)
  | .askPart _ _ next, _, _, _, _, r => k.part _ _ _ _ _ _ r fun _ _ _ r => k.run (next _) _ _ _ _ r
  | .nextBatch next, j + 1, v, _, _, r => by
    simp only [World.steps]; cases sched v; · rfl
    exact k.batch _ _ _ _ _ r fun _ _ _ r => k.run (next _) _ _ _ _ r
/-- The service as a deck. -/
def served : Deck Y where
  Own _ := List (ProofFiles × List Bytes × List Report)
  X := Unit
  S := (Y.service x).State
  ground := id
  none' _ := []
  count _ := List.length
  more _ := ()
  serve _ b i y own m := (((Y.keys i).service (Y.at' x i)).batch (y, own) ⟨0, m⟩ (b.members.map (·.1))).bind fun z => .done (z.1, z.2.1, z.2.2.2, ())
  finish _ b z := ((b.mode, z.1, (b.members.zipIdx.filter (·.1.2)).map fun u => (u.1.1, z.2.1 u.2)), z.2.2.1)
  finished _ _ _ := rfl
  laid _ _ := none
  part := (Y.service x).part
  stays _ _ _ _ _ m := by rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  begin μ := bare μ
  begun _ := rfl
/-- The program at the secrets w, told what x leaks, as a deck. -/
def drafting (w : Y.Secrets) : Deck Y where
  Own i := List (Draft (Y.keys i).Outcome × Option (List Bytes))
  X := ℕ → VerifiableInference.Table
  S := ((Y.program w).layer (Y.tells x)).State
  ground s := s.1.1
  none' _ := []
  count _ := List.length
  more s := s.1.2
  serve s b i y own m := ((Y.keys i).draft (Y.at' w i) y ⟨0, m⟩).bind fun d =>
    let u := (Y.keys i).fitting (s.1.2 (s.1.1.copy i), own) ⟨0, m⟩ d b.corrupted ((Y.tells x b).1.getD default); .done (u.1, u.2.1, u.2.2.2, update s.1.2 (s.1.1.copy i) u.2.2.1)
  finish s b z := ((b.mode, z.1, b.corrupted.zipIdx.map fun u => (u.1, z.2.1 u.2)), z.2.2, s.2 ++ [(Y.tells x b).2])
  finished _ _ _ := rfl
  laid := ((Y.program w).layer (Y.tells x)).laid
  part := ((Y.program w).layer (Y.tells x)).part
  stays h s t a y m := by
    simp only [Program.layer] at m; cases e : s.2[t]? <;> rw [e] at m
    · rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    obtain ⟨u, m', rfl⟩ := mem_map_run m; clear m; rename' m' => m
    simp only [program] at m; split at m; swap; · rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    rename_i i _ _ _; cases e : s.1.1.site i <;> rw [e] at m
    · rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    obtain ⟨_, -, rfl⟩ := mem_map_run m
    exact ⟨rfl, rfl, rfl, fun j => by by_cases q : j = i; exacts [by subst q; simp [e], by simp [q]]⟩
  begin μ := ((bare μ, fun _ _ => none), [])
  begun _ := rfl
theorem served_eq : (Y.service x).world.at h = ((((served x).lazy x.2 x.1).world ((master Tail (Y.model.part false).anchor.2.leaves).bind fun μ => .done (default, (), (served x).begin μ))).at h) := by
  simp only [World.at, Service.world, Star.Layer.world, Deck.layer]; congr 1
  · exact congrArg _ (Ride.assoc ..)
  funext s b; simp only [service, served, bind, pure, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]; rw [← turn_eq]; rfl
theorem drafting_eq (w : Y.Secrets) : ((Y.program w).world (Y.tells x)).at h = ((((drafting x w).lazy w.2 w.1).world ((master Tail (Y.model.part false).anchor.2.leaves).bind fun μ => .done (default, (), (drafting x w).begin μ))).at h) := by
  simp only [World.at, Star.Layer.world, Deck.layer]; congr 1
  · simp only [Program.begin, program, Ground.start, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]; rfl
variable {x} (any : Any x) {bounds sizes once moves asks} (good : Y.Good x bounds sizes once moves asks) {v : Early x} (μ₀ μ : Master Tail)
theorem called_some {σ : Y.Cover} {move u} (e : σ.called any move = some u) : ∃ i m turns y files ν, ∃ lt : σ.ground.copy i < Y.size, move = .inl ⟨i, some m⟩ ∧ σ.ground.site i = some (turns, y, files) ∧ σ.ground.late (Y.ward i) = some ν ∧
    (Y.budget i).Allows turns (some m) ∧ u = (⟨_, lt⟩, ⟨0, i, ⟨0, m, .of (any.2 i) (y.2.2 0) (σ.theirs i)⟩, strOf _ y.1⟩) := by
  obtain ⟨i, _ | m⟩ | i := move <;> try cases e
  obtain ⟨⟨turns, y, files⟩, a, b⟩ := Option.bind_eq_some_iff.1 e
  split at b <;> cases b
  rename_i c; obtain ⟨ν, l⟩ := Option.isSome_iff_exists.1 c.1
  exact ⟨i, m, turns, y, files, ν, c.2.2, rfl, a, l, c.2.1, rfl⟩
theorem none_shown {Mode P : Type} (b : Batch Mode) : (b.members.zipIdx.filter (·.1.2)).map (fun u => (u.1.1, (none : Option P))) = b.corrupted.map (·, none) ∧ b.corrupted.zipIdx.map (fun u => (u.1, (none : Option P))) = b.corrupted.map (·, none) := by
  refine ⟨?_, by rw [show b.corrupted.map _ = (b.corrupted.zipIdx.map Prod.fst).map _ by rw [List.zipIdx_map_fst], List.map_map]; rfl⟩
  rw [Batch.corrupted, List.map_map]; conv_rhs => rw [← List.zipIdx_map_fst 0 b.members, List.filter_map, List.map_map]
  rfl
theorem cut_eq (i m π s cs z) (y : (row x).Kept) (t l) : let md : (row x).Mode := ⟨0, i, ⟨0, m, π⟩, s, cs⟩; let L := (Y.keys i).toy (Y.at' x i)
    (∀ seals retry, writeOn ((row x).protocol md) ((row x).lengths 0) (y.2.1.2, (y.2.2 0).2) y.1 ((row x).prover (z, fun _ => ()) y md t l) seals retry = writeOn (L.protocol ⟨0, 0, m, π⟩) (L.lengths 0) (y.2.1.2, (y.2.2 0).2) s (L.prover (z, fun _ => ()) (s, y.2) ⟨0, 0, m, π⟩ t l) seals retry) ∧
    proveOn ((row x).protocol md) ((row x).lengths 0) (y.2.1.2, (y.2.2 0).2) y.1 ((row x).prover (z, fun _ => ()) y md t l) = proveOn (L.protocol ⟨0, 0, m, π⟩) (L.lengths 0) (y.2.1.2, (y.2.2 0).2) s (L.prover (z, fun _ => ()) (s, y.2) ⟨0, 0, m, π⟩ t l) := by
  intro md L
  have a seals retry : writeOn ((row x).protocol md) ((row x).lengths 0) (y.2.1.2, (y.2.2 0).2) y.1 ((row x).prover (z, fun _ => ()) y md t l) seals retry = writeOn (L.protocol ⟨0, 0, m, π⟩) (L.lengths 0) (y.2.1.2, (y.2.2 0).2) s (L.prover (z, fun _ => ()) (s, y.2) ⟨0, 0, m, π⟩ t l) seals retry := by
    unfold writeOn; rfl
  exact ⟨a, by unfold proveOn; simp only [a]; rfl⟩
abbrev party := veil any (fun i => (good.formed i).form) μ₀
include good
theorem narrow {ι} (r : Renames First ι) (i m z y t l both lengths s) : let K := Y.keys i; let p := K.protocol ⟨0, m⟩; let q := K.prover z y ⟨0, m⟩ t l
    (∀ seals retry, (writeOn p lengths both s q seals retry).evaluate (fun y => h (Y.narrowed ι y)) = (writeOn p lengths both s q seals retry).evaluate fun y => h (ι y)) ∧
    (proveOn p lengths both s q).evaluate (fun y => h (Y.narrowed ι y)) = (proveOn p lengths both s q).evaluate fun y => h (ι y) := by
  intro K p q
  let h' y := h (ι y); let ok y := ¬First y ∨ Y.Ours y
  have a := (Keys.lets (h := h')).1; have b := (Keys.lets (h := h')).2
  have lets : Lets' h' ok := ⟨fun _ e => .inl (a.even _ e), fun _ m _ => .inl (a.use _ m _), fun _ _ m _ => .inl (a.inner _ _ m _), fun _ _ m _ => .inl (a.cell _ _ m _)⟩
  have same {α : Type} {d : DA α} (k : Only h' ok d) : d.evaluate (fun y => h (Y.narrowed ι y)) = d.evaluate h' := by
    have := (Avoids.step k).run (h' := fun y => h (Y.narrowed ι y)) fun y o => congrArg h (by unfold narrowed; split; exacts [rfl, (r.off y (o.resolve_right ‹_›)).symm])
    rw [run_step, run_step] at this; exact (PMF.mem_support_pure_iff ..).1 (this ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  have write seals retry : Only h' ok (writeOn p lengths both s q seals retry) := by
    refine (only_mapM fun _ _ => lets.tagged 22 _).bind ((lets.levelsAbove _ _ (by simp)).bind ((lets.statement _ _ _ _).bind ((lets.statement _ _ _ _).bind (Only.bind ?_ (only_pure _)))))
    let u := q.attempts s (both.1.data 1) (both.2.data 1)
    have two second : (u second).1.length = 2 ∧ (u second).2.EvenLeaves := by
      let v : (Y.desk i).Before := ⟨(z.1, z.2 0), (y.2.1.1.1, (y.2.2 0).1.1), s, both.1.data 1, both.2.data 1, ⟨m, l.map fun u => (⟨0, u.1, u.2⟩, false)⟩⟩
      have lv : Desk.texts (v.batch.members.map (·.1)) = l := by simp [v, Desk.texts, comp_def]
      have a := (good.desk i).small v t.1
      simp only [Desk.Before.attempt, Attempts.Small, lv] at a
      exact ⟨by cases second; exacts [a.1.1, a.2], (Fixed.even ((good.desk i).turn _ _ _ _ _ _ _ _ second).1).salted _⟩
    have one (f : Bytes → Bytes) trees (first : ∀ o : Bytes, o.length = 2 → ok (chainInput zeros p.label (f o))) (second : Bool) : Only h' ok (chain zeros p.label (f (u second).1) >>= fun t => (u second).2.run t trees [] >>= fun r => pure ((u second).1, r)) :=
      (chain' (first _ (two _).1)).1.bind ((lets.run _ (two _).2 _ _ _ (chain' (first _ (two _).1)).2).bind (only_pure _))
    have all (f : Bytes → Bytes) trees (first : ∀ o : Bytes, o.length = 2 → ok (chainInput zeros p.label (f o))) : Only h' ok (u.write retry p.label f trees) := by
      refine (one f trees first false).bind ?_
      split
      exacts [one f trees first true, only_pure _]
    refine all _ _ fun o lo => .inr ⟨_, by rw [show p.label = "batch" from ((good.desk i).plain m).1]; rfl, ?_⟩
    have top := length_top h' (show ∀ d ∈ (seals.mapM fun sealed => hash (tagged 22 sealed)).evaluate h', d.length = 32 by simp)
    generalize e : _ ++ o ++ _ = data
    have len : data.length = p.configuration.length + 258 := by rw [← e]; simp only [List.length_append, length_said, lo]; erw [top, length_zeros]
    refine ⟨by omega, i, m, ?_⟩
    rw [len, Nat.add_sub_cancel, ← e, List.append_assoc, List.append_assoc, List.take_left]
  refine ⟨fun _ _ => same (write _ _), same ((only_mapM fun _ _ => ?_).bind ((write _ _).bind (only_pure _)))⟩
  exact (only_hash (.inl (b 23 (by simp) _))).bind ((only_hash (.inl (b 6 (by simp) _))).bind ((only_hash (.inl (b 26 (by simp) _))).bind ((only_hash (.inl (b 24 (by simp) _))).bind (only_pure _))))
attribute [local irreducible] proveOn writeOn Keys.mending in
theorem firm_cut {i z ι s} {gs : ∀ k, ((Y.keys i).guard k).Made} {G M D d files} {y : (row x).Kept} (r : Renames First ι) (firm : (Y.keys i).Firm (Y.at' x i) h z ι ⟨s, gs, fun _ => G, M, D, d, files⟩ (s, y.2)) (m cs t) (long : ∀ j, j.1 ≠ 0 → (Prod.snd t j).length = 32) (l) :
    let md : (row x).Mode := ⟨0, i, ⟨0, m, .of (any.2 i) (gs 0) G⟩, s, cs⟩; let K := Y.keys i
    let mend file := (K.mending false (fun _ => (good.formed i).form) (Y.at' x i) ⟨0, m⟩ s any.1 (gs 0) (d, (gs 0).2.data 1) M G D file).evaluate h
    (let cut := (proveOn ((row x).protocol md) ((row x).lengths 0) (y.2.1.2, (y.2.2 0).2) y.1 ((row x).prover (z, fun _ => ()) y md t l)).evaluate h
    ∃ batch out, (proveOn (K.protocol ⟨0, m⟩) (K.lengths 0) (y.2.1.2, (gs 0).2) s (K.prover (Y.at' (z, x.2) i) (s, y.2.1, gs) ⟨0, m⟩ t l)).evaluate (fun y => h (Y.narrowed ι y)) = (fun slot => ({ onto y.2.1.2 (gs 0).2 batch with client := (cut slot).1.client }, (cut slot).2)) ∧
      ((cut 0).1.weights = y.2.1.2.weightsFile ∧ (cut 0).1.names = y.2.1.2.namesFile 1) ∧ ((cut 0).1.batch.drop 2).take 32 = (batch.drop 2).take 32 ∧ mend (cut 0).1.batch = (batch, some out)) ∧ ∀ seals retry,
    let whole := (writeOn (K.protocol ⟨0, m⟩) (K.lengths 0) (y.2.1.2, (gs 0).2) s (K.prover (Y.at' (z, x.2) i) (s, y.2.1, gs) ⟨0, m⟩ t l) seals retry).evaluate (fun y => h (Y.narrowed ι y))
    let cut := (writeOn ((row x).protocol md) ((row x).lengths 0) (y.2.1.2, (y.2.2 0).2) y.1 ((row x).prover (z, fun _ => ()) y md t l) seals retry).evaluate h
    cut.2 = whole.2 ∧ whole.1 = onto y.2.1.2 (gs 0).2 whole.1.batch ∧ mend cut.1.batch = (whole.1.batch, some whole.2.2) := by
  intro md K mend
  have e := cut_eq i m (.of (any.2 i) (gs 0) G) s cs z y t l
  have p := firm.prove (any.1, fun _ => any.2 i) (good.keys i) r ⟨0, m⟩ t long l
  dsimp only [Above.kept] at p
  obtain ⟨ba, ou, p₁, p₂, p₃, p₄⟩ := p
  refine ⟨by dsimp only [md, mend, K]; rw [e.2, (narrow good r ..).2]; refine ⟨ba, ou, ?_, ?_, ?_, ?_⟩; exacts [p₁, p₂, p₃, p₄], fun seals retry => ?_⟩
  obtain ⟨a, b, -, c⟩ := firm.batch (any.1, fun _ => any.2 i) (good.keys i) r ⟨0, m⟩ t long l seals retry
  dsimp only [md, mend, K]; rw [e.1, (narrow good r ..).1]; refine ⟨?_, ?_, ?_⟩; exacts [a, b, c]
theorem told_pure {T} (seals : ∀ y, T y ≠ none → Seal y) (g i) : (theirsOf (Y := Y) g i).asExperimentStep.run (hashWithValues T h) = PMF.pure ((theirsOf g i).evaluate h) := by
  refine ((Avoids.step (ok := (¬Seal ·)) ?_).values fun y n => by_contra fun e => n (seals y e)).trans (run_step ..)
  unfold theirsOf; cases g.site i; exacts [only_pure _, Keys.unsealed.statement _ _ _ _]
theorem real_alike {most} (cap : ∀ i, (Y.budget i).batches ≤ most) (fine : v.Fine h x.1) (start a a') : let c := plainly ((row x).rowService start most (x.1, fun _ => ()))
    let R (u : Y.Cover × c.State) (s : (served x).S) := ∃ own, u.2.1 = v.1 ∧ s = raise any v μ u.1.ground own ∧ Base any h v u.1 u.2.2.1 ∧ Items (fun _ _ f (a b : ProofFiles × List Bytes × List Report) => b = (f, a.2)) u.1.ground own u.2.2.2
    Steps (((party any good μ₀).world c a).at h) ((((served x).eager x.2 (v.model any)).world a').at fun y => h (v.names y)) R := by
  intro c R
  let W := ((party any good μ₀).world c a).at h; let W' := (((served x).eager x.2 (v.model any)).world a').at fun y => h (v.names y)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro ⟨σ, τ⟩ _ y _ F G r e
    have : W.query (σ, τ) y = PMF.pure (h (v.names y), σ, τ) := by obtain ⟨_, -, -, k, -⟩ := r; exact congrArg₂ (fun M D => PMF.pure (h (Y.narrowed (namesFrom _ M D) y), σ, τ)) k.posts.2.1 k.posts.2.2
    exact (congrArg (PMF.bind · F) this).trans ((PMF.pure_bind ..).trans ((e _ _ _ r).trans (PMF.pure_bind ..).symm))
  · rintro ⟨σ, _, cn, log⟩ _ b _ F G ⟨own, ⟨⟩, rfl, k, it⟩ e
    dsimp only at k it
    simp only [W, W', c, World.at, Veil.world, veil, plainly, Service.world, rowService, Star.Layer.world, Deck.layer, Option.elim, bind, pure, Ride.run_bind, run_withValues, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    rcases q : σ.called any b.mode with _ | u
    · simp only [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, Option.isSome_none, Bool.false_eq_true, if_false]
      refine idle_turn good k q (fun _ n => absurd rfl n) μ _ own _ _ _ _ _ _ fun file σ' own' k' m => ?_
      simp only [served, (none_shown b).1]; exact e _ _ _ ⟨own', rfl, rfl, k', it.grown m⟩
    obtain ⟨i, m, turns, y, files, ν, lt, mode, site, late, allows, rfl⟩ := called_some any q
    obtain ⟨firm, model, string⟩ := k.firm fine site lt
    obtain ⟨_, ⟨-, count⟩, -⟩ := k.site i _ site
    obtain ⟨move, members⟩ := b; cases mode
    have room : cn ⟨_, lt⟩ < most := (show cn ⟨_, lt⟩ = _ from count).trans_lt (lt_of_lt_of_le allows (cap i))
    have site' : (raise any v μ σ.ground own).site i = some (turns, (y.1, v.model any (σ.ground.copy i), y.2.2), own i) := by simp only [raise, site, Option.map]
    have late' : (raise any v μ σ.ground own).late (Y.ward i) = some ν := late
    have quiet := (good.desk i).quiet m
    simp only [if_pos room, served, id, Cover.turn, Ground.turnWith, site, late, site', late', if_pos allows, Keys.service, Cover.serve, siteOf, Option.isSome_some, if_true, Ride.run_bind, run_step, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    erw [run_quiet (fun y => h (v.names y)) h _ (withSalts_noQuery quiet Y.trees Y.leaves 40)]
    refine bind_on fun t u => ?_
    obtain ⟨s, a₀, gs⟩ := y; dsimp only at *
    generalize strOf (Y.pieces i).length s = str at *; obtain ⟨s', cs⟩ := str; dsimp only at string; subst s'
    let n : Fin Y.size := ⟨_, lt⟩; let md : (row x).Mode := ⟨0, i, ⟨0, m, .of (any.2 i) (gs 0) (σ.theirs i)⟩, s, cs⟩; let l := Desk.texts (members.map (·.1))
    let cut := (proveOn ((row x).protocol md) ((row x).lengths 0) ((v.1 n).2.1.2, ((v.1 n).2.2 0).2) (v.1 n).1 ((row x).prover (x.1, fun _ => ()) (v.1 n) md t l)).evaluate h
    obtain ⟨batch, out, p₁, p₂, p₃, p₄⟩ := (firm_cut any good (y := v.1 n) (namesFrom_renames ..) firm m cs t (reel_long (K := Y.keys i) (m := ⟨0, m⟩) quiet u) l).1
    have plain T (z : T = fun _ => none) : hashWithValues T h = h := funext fun y => by simp [z, hashWithValues]
    rw [plain _ rfl, model]; dsimp only at p₄
    erw [p₁, p₄]
    let f := onto (v.1 n).2.1.2 (gs 0).2 batch
    have file : ({ { (cut 0).1 with client := [] } with batch := batch, safeguardCommitment := (gs 0).2.commitment, safeguardWeights := (gs 0).2.weightsFile, safeguardNames := (gs 0).2.namesFile 1 } : ProofFiles) = f := by simp only [f, onto, cut, md, p₂.1, p₂.2]
    simp only [Option.bind_some, Option.getD_some, Option.map_some]; erw [file]
    refine (e _ (_, v.1, _, _) _ ⟨update own i (own i ++ [(f, _)]), rfl, rfl, k.served site lt (files ++ [f]) files.length, it.served site (f := f) (a := ({ (cut 0).1 with client := [] }, (List.range ((Y.desk i).Q m).slots).map fun slot => (cut slot).2, (Y.desk i).reports (x.1, x.2 _) m (members.map (·.1)))) rfl⟩).trans (congrArg₂ (fun a s => G (a, s)) ?_ ?_)
    · erw [p₃]; rfl
    rw [it.long.2.2 i _ site]
    exact congrArg (Soil.mk _ _ _ · _ _ _ _) (funext fun j => by by_cases q : j = i; exacts [by subst q; simp only [Ground.serving, update_self, Option.map_some, model]; rfl, by simp only [Ground.serving, raise, update_of_ne q]])
  · rintro ⟨σ, y, cn, log⟩ _ t _ _ F G ⟨own, a, rfl, k, it⟩ e
    dsimp only at k it
    simp only [W, W', c, World.at, Veil.world, veil, plainly, rowService, Star.Layer.world, Deck.layer, served, service, Option.elim, Ride.run_bind, run_withValues, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    refine Eq.trans (congrArg (fun p => F (p, _)) ?_) (e _ _ _ ⟨own, a, rfl, k, it⟩)
    simp only [raise, Cover.fileAt]
    rcases w : σ.ground.who[t]?.join with _ | ⟨i, n⟩
    · rw [it.idle t w]; rfl
    obtain ⟨s, f, a, b, p, q, r, u, rfl⟩ := it.held t i n w
    simp only [r, p, q, u, Option.bind_some, Option.map_some, Option.getD_some]
omit good in
theorem firstOf_seal {n} {T : Fin n → VerifiableInference.Table} (k : ∀ e y, T e y ≠ none → Seal y) (y) (c : firstOf T y ≠ none) : Seal y := by
  obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 c; obtain ⟨j, -, e⟩ := List.exists_of_findSome?_eq_some e; exact k j y (by rw [e]; nofun)
variable (x) in
/-- A site's draft is the row's, with the party's file. -/
def Lifts (e : ℕ) (i : Y.Site) (f : ProofFiles) (a : Fin Y.size × Draft (row x).Outcome × Option (List Bytes)) (b : Draft (Y.keys i).Outcome × Option (List Bytes)) : Prop :=
  a.1.1 = e ∧ ∃ m π s files root out slot, a.2.1 = ⟨files, root, ⟨⟨0, i, ⟨0, m, π⟩, s⟩, out⟩, slot⟩ ∧ b = (⟨f, root, ⟨⟨0, m⟩, out⟩, slot⟩, a.2.2)
set_option maxHeartbeats 800000 in
theorem made_alike {most z} (cap : ∀ i, (Y.budget i).batches ≤ most) (fine : v.Fine h z) (start a a') : let c := ((row x).rowProgram start most (z, fun _ => ())).layer ((row x).rowTells (x.1, fun _ => ()))
    let R (u : Y.Cover × c.State) (s : (drafting x (z, x.2)).S) := ∃ own, u.2.1.1 = v.1 ∧ s.1.1 = raise any v μ u.1.ground own ∧ Base any h v u.1 u.2.1.2.1 ∧ Items (Lifts x) u.1.ground own u.2.1.2.2.2 ∧
      ((∀ e : Fin Y.size, s.1.2 e = u.2.1.2.2.1 e) ∧ ∀ e y, u.2.1.2.2.1 e y ≠ none → Seal y) ∧ (u.2.2.length = u.1.ground.who.length ∧ s.2.length = u.1.ground.who.length) ∧ ∀ t : ℕ, u.1.ground.who[t]?.join ≠ none → s.2[t]? = u.2.2[t]?
    Steps (((party any good μ₀).world c a).at h) ((((drafting x (z, x.2)).eager x.2 (v.model any)).world a').at fun y => h (v.names y)) R := by
  intro c R
  let W := ((party any good μ₀).world c a).at h; let W' := (((drafting x (z, x.2)).eager x.2 (v.model any)).world a').at fun y => h (v.names y)
  have r := (narrowed_renames (Y := Y) (Y.size - 1) v.2.1 v.2.2).2
  have more {α : Type} {l l' : List α} {who : List (Option (Y.Site × ℕ))} (len : l.length = who.length ∧ l'.length = who.length) (k : ∀ t : ℕ, who[t]?.join ≠ none → l'[t]? = l[t]?) {a a' w} (new : w ≠ none → a' = a) :
      ((l ++ [a]).length = (who ++ [w]).length ∧ (l' ++ [a']).length = (who ++ [w]).length) ∧ ∀ t : ℕ, (who ++ [w])[t]?.join ≠ none → (l' ++ [a'])[t]? = (l ++ [a])[t]? := by
    refine ⟨by simp [len], fun t c => ?_⟩
    rw [join_more] at c; split at c
    · subst t; rw [new c]; conv_lhs => rw [← len.2]
      rw [← len.1]; simp
    obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 c
    rw [List.getElem?_append_left (len.2 ▸ join_lt e), List.getElem?_append_left (len.1 ▸ join_lt e), k t c]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro ⟨σ, τ⟩ s y _ F G ⟨own, p, q, k, it, tb, w⟩ e
    have same : firstOf τ.1.2.2.1 (v.names y) = firstOf τ.1.2.2.1 y := by
      by_cases f : First y; swap; · exact congrArg _ (r.off y f)
      have none y (f : First y) : firstOf τ.1.2.2.1 y = none := by_contra fun c => first_open f (firstOf_seal tb.2 y c)
      exact (none _ (r.keeps y f)).trans (none _ f).symm
    have name : (party any good μ₀).name σ = v.names := congrArg₂ (fun M D => Y.narrowed (namesFrom _ M D)) k.posts.2.1 k.posts.2.2
    simp only [World.at, Veil.world, Star.Layer.world, name, run_ask, PMF.pure_bind]
    refine Eq.trans (congrArg (fun d => F (d, _)) ?_) (e _ _ _ ⟨own, p, q, k, it, tb, w⟩)
    show (firstOf τ.1.2.2.1 (v.names y)).getD _ = (firstOf (fun e : Fin Y.size => s.1.2 e) y).getD _
    rw [same, funext tb.1]
  · rintro ⟨σ, ⟨_, cn, T, log⟩, heard'⟩ ⟨⟨g, tables⟩, heard⟩ b _ F G ⟨own, ⟨⟩, g', k, it, tb, len, hear⟩ e
    obtain rfl : g = raise any v μ σ.ground own := g'
    dsimp only at k it tb len hear
    simp only [W, W', c, World.at, Veil.world, veil, Program.layer, rowProgram, Star.Layer.world, Deck.layer, Option.elim, Ride.run_bind, run_withValues, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    rcases q : σ.called any b.mode with _ | u
    · simp only [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, Option.isSome_none, Bool.false_eq_true, if_false]
      refine idle_turn good k q (firstOf_seal tb.2) μ _ own _ _ _ _ _ _ fun file σ' own' k' m => ?_
      simp only [drafting, (none_shown b).2]
      exact e _ _ _ ⟨own', rfl, rfl, k', it.grown m, tb, m.1 ▸ more len hear fun c => absurd rfl c⟩
    obtain ⟨i, m, turns, y, files, ν, lt, mode, site, late, allows, rfl⟩ := called_some any q
    obtain ⟨firm, model, string⟩ := k.firm fine site lt
    obtain ⟨_, ⟨-, count⟩, -⟩ := k.site i _ site
    obtain ⟨move, members⟩ := b; cases mode
    have room : cn ⟨_, lt⟩ < most := (show cn ⟨_, lt⟩ = _ from count).trans_lt (lt_of_lt_of_le allows (cap i))
    have site' : (raise any v μ σ.ground own).site i = some (turns, (y.1, v.model any (σ.ground.copy i), y.2.2), own i) := by simp only [raise, site, Option.map]
    have late' : (raise any v μ σ.ground own).late (Y.ward i) = some ν := late
    have quiet := (good.desk i).quiet m
    obtain ⟨s, a₀, gs⟩ := y; dsimp only at *
    generalize strOf (Y.pieces i).length s = str at *; obtain ⟨s', cs⟩ := str; dsimp only at string; subst s'
    let n : Fin Y.size := ⟨_, lt⟩; let md : (row x).Mode := ⟨0, i, ⟨0, m, .of (any.2 i) (gs 0) (σ.theirs i)⟩, s, cs⟩
    have sealed d l t e y (c : update T n ((row x).fitting (T n, []) md d l t).2.2.1 e y ≠ none) : Seal y := by
      by_cases q : e = n; exacts [by subst q; rw [update_self] at c; exact (laid_seals (h := h) (σ := (T n, [])) (tb.2 n)).1 _ _ _ _ y c, by rw [update_of_ne q] at c; exact tb.2 e y c]
    have blind {α : Type} {d : DA α} {T} (o : Only h (¬Seal ·) d) (s : ∀ y, T y ≠ none → Seal y) : d.asExperimentStep.run (hashWithValues T h) = PMF.pure (d.evaluate h) :=
      ((Avoids.step o).values fun y n => by_contra fun c => n (s y c)).trans (run_step ..)
    have mends d l t (K : Keys V Report) f z a b c e g i j k w := blind (d := K.mending false f z a b c e g i j k w) mend_open (firstOf_seal (sealed d l t))
    have told d l t g i := told_pure good (h := h) (firstOf_seal (sealed d l t)) g i
    simp only [rowTells, Option.elim, Prod.map, if_pos room, drafting, Cover.turn, Ground.turnWith, site, late, site', late', if_pos allows, Cover.serve, siteOf, Option.isSome_some, if_true, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, model]
    erw [draft_law (K := row x) (m := md) quiet, draft_law (K := Y.keys i) (m := ⟨0, m⟩) quiet]
    simp only [PMF.bind_bind, PMF.bind_map, comp_def]
    refine congrArg _ (funext fun t => bind_on fun sa u => congrArg _ (funext fun drawn => ?_))
    erw [mends, PMF.pure_bind, told, PMF.pure_bind]
    obtain ⟨p₁, p₂, p₃⟩ := (firm_cut any good (y := v.1 n) (namesFrom_renames ..) firm m cs (t, sa) (fun i n => (length_tableOver u).trans (if_neg n)) []).2 ((List.range ((Y.desk i).Q m).slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (digestIn (drawn (4 * slot + kind)) 0)) false
    let d' := (row x).drafted h (z, fun _ => ()) (v.1 n) md (t, sa) drawn
    let d₀ := (Y.keys i).drafted (fun y => h (v.names y)) (Y.at' (z, x.2) i) (s, (v.1 n).2.1, gs) ⟨0, m⟩ (t, sa) drawn
    let f := onto (v.1 n).2.1.2 (gs 0).2 d₀.files.batch
    have d : d₀ = ⟨f, d'.root, ⟨⟨0, m⟩, d'.outcome.2⟩, d'.slot⟩ := by
      simp only [f, d₀, d', drafted]; erw [← congrArg (·.1) p₁, ← congrArg (·.2) p₁, ← p₂]; rfl
    have w : d'.files.weights = (v.1 n).2.1.2.weightsFile ∧ d'.files.names = (v.1 n).2.1.2.namesFile 1 ∧ d'.files.client = [] := by simp only [d', drafted, writeOn, evaluate_bind, evaluate_pure]; exact ⟨trivial, rfl, trivial⟩
    have file : ({ d'.files with batch := d₀.files.batch, safeguardCommitment := (gs 0).2.commitment, safeguardWeights := (gs 0).2.weightsFile, safeguardNames := (gs 0).2.namesFile 1 } : ProofFiles) = f := by simp only [f, onto, w.1, w.2.1, w.2.2]
    dsimp only at p₃
    simp only [Option.bind_some, Option.getD_some, Option.map_some]
    erw [p₃, file]
    simp only [d₀] at d; erw [d]
    refine Eq.trans (congrArg (fun a => F (a, _)) ?_) (e _ (_, (v.1, _, _, _), _) _ ⟨update own i (own i ++ [(⟨f, d'.root, ⟨⟨0, m⟩, d'.outcome.2⟩, d'.slot⟩, none)]), rfl, ?_, k.served site lt (files ++ [f]) files.length,
      ?_, ⟨fun j => ?_, sealed _ _ _⟩, ?_⟩)
    · rfl
    · rw [it.long.2.2 i _ site]
      exact congrArg (Soil.mk _ _ _ · _ _ _ _) (funext fun j => by by_cases q : j = i; exacts [by subst q; simp only [Ground.serving, update_self, Option.map_some, model]; rfl, by simp only [Ground.serving, raise, update_of_ne q]])
    · exact it.served site (f := f) (a := (n, d', none)) ⟨rfl, _, _, _, _, _, _, _, rfl, rfl⟩
    · by_cases q : j = n
      · subst q; dsimp only; erw [update_self, update_self, ← tb.1 n]; rfl
      · dsimp only; erw [update_of_ne q, update_of_ne (Fin.val_ne_of_ne q)]; exact tb.1 j
    exact more len hear fun _ => rfl
  · rintro ⟨σ, ⟨y, cn, T, log⟩, heard'⟩ ⟨⟨g, tables⟩, heard⟩ t _ _ F G ⟨own, a, g', k, it, tb, len, hear⟩ e
    obtain rfl : g = raise any v μ σ.ground own := g'
    dsimp only at a k it tb len hear
    have stay := e none (σ, (y, cn, T, log), heard') ((_, tables), heard) ⟨own, a, rfl, k, it, tb, len, hear⟩
    simp only [W, W', c, World.at, Veil.world, veil, Program.layer, rowProgram, Star.Layer.world, Deck.layer, drafting, program, Ride.run_bind, run_withValues, RandomizedOracleAlgorithm.run, PMF.pure_bind, Option.elim_some]
    rw [show (raise any v μ σ.ground own).who = σ.ground.who from rfl]
    rcases w : σ.ground.who[t]?.join with _ | ⟨i, j⟩
    · rw [it.idle t w]
      cases heard'[t]? <;> cases heard[t]? <;> simp only [Option.elim, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind] <;> exact stay
    obtain ⟨s, f, ⟨n, d, o⟩, b, p, q, r', u, num, m, π, str, files, root, out, slot, ⟨⟩, rfl⟩ := it.held t i j w
    rw [hear t (by rw [w]; nofun), r']
    rcases heard'[t]? with _ | _ | reports
    iterate 2 simp only [Option.elim, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind]; exact stay
    have site' : (raise any v μ σ.ground own).site i = some (s.1, (s.2.1.1, v.model any (σ.ground.copy i), s.2.1.2.2), own i) := by simp only [raise, p, Option.map]
    have at' : σ.fileAt t = f := by simp only [Cover.fileAt, w, p, q, Option.bind_some, Option.getD_some]
    have num' : (raise any v μ σ.ground own).upon.getD t 0 = n := num.symm
    have moved l : update (raise any v μ σ.ground own).site i (some (s.1, (s.2.1.1, v.model any (σ.ground.copy i), s.2.1.2.2), l)) = (raise any v μ σ.ground (update own i l)).site := funext fun j => by
      by_cases q : j = i; exacts [by subst q; simp only [raise, p, update_self, Option.map_some], by simp only [raise, update_of_ne q]]
    have tabled (U) (sealed : ∀ y, U y ≠ none → Seal y) : (∀ j : Fin Y.size, update tables n U j = update T n U j) ∧ ∀ j y, update T n U j y ≠ none → Seal y :=
      ⟨fun j => by by_cases q : j = n; exacts [by subst q; simp only [update_self], by simp only [update_of_ne q, update_of_ne (Fin.val_ne_of_ne q), tb.1]],
        fun j y c => by by_cases q : j = n; exacts [by subst q; rw [update_self] at c; exact sealed y c, by rw [update_of_ne q] at c; exact tb.2 j y c]⟩
    have set o' := it.set w (a := (n, ⟨files, root, ⟨⟨0, i, ⟨0, m, π⟩, str⟩, out⟩, slot⟩, o')) (b := (⟨f, root, ⟨⟨0, m⟩, out⟩, slot⟩, o')) fun s' f' p' q' => by
      cases p.symm.trans p'; cases q.symm.trans q'; exact ⟨num, _, _, _, _, _, _, _, rfl, rfl⟩
    have seals := (laid_seals (K := row x) (h := h) (σ := (T n, [(⟨files, root, ⟨⟨0, i, ⟨0, m, π⟩, str⟩, out⟩, slot⟩, o)])) (tb.2 n)).2 0 reports
    simp only [Option.elim, site', num', tb.1, Keys.opening, u, List.getElem?_cons_zero, at', moved] at seals ⊢
    obtain _ | opened := o
    · simp only [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind] at seals ⊢
      erw [run_quiet (fun y => h (v.names y)) h _ (ManyProofsKit.qb_bind (n := 0) (Twin2.drawList_quiet ..) fun _ => qb_done (Twin2.drawList_quiet ..) _)]
      exact bind_on fun z m => e _ (σ, (y, cn, _, _), heard') ((_, _), heard) ⟨_, a, rfl, k, set _, tabled _ (seals _ ((PMF.mem_support_bind_iff ..).2 ⟨z, m, (PMF.mem_support_pure_iff ..).2 rfl⟩)), len, hear⟩
    simp only [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind]
    have self : (own i).set j (⟨f, root, ⟨⟨0, m⟩, out⟩, slot⟩, some opened) = own i := by obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 u; rw [← e, List.set_getElem_self]
    have := set (some opened); rw [self] at this
    exact e _ (σ, (y, cn, _, _), heard') ((_, _), heard) ⟨_, a, rfl, k, this, tabled _ (tb.2 n), len, hear⟩
end FlashProve.Compiler.Yard
