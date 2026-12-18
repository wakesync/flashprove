-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysModelLinked.lean: KL/KeysModel with links. -/
import KL.KeysFirm
import KL.KeysSeldom
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits Function
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {V Report : Type} {h : Hash}
variable (K : Keys V Report) (x : K.Secrets)
structure Rest where
  turns : List Served
  list : List (Bytes × Bytes)
  first : Bytes
  guards : ℕ → ∀ k, (K.guard k).Made
  theirs : ℕ → Fin K.n → Bytes
variable {K} (R : K.Links) (budget : LinkBudget) (form : ∀ k m, List Bytes → Bytes → Data → Data → Rounds ℕ ((K.desk k).Q m).Outcome) (any : K.model.Made × ∀ k, Pub (K.guard k) (x.2 k))
def Above.after (σ : K.Above) (ρ : K.Rest) (n : ℕ) (M D : Bytes) (p : Posted) : K.Above := ⟨σ.string, ρ.guards n, ρ.theirs n, M, D, dataIn K.model.part.indexLength p, σ.files⟩
def twice (n : ℕ) (p : Posted × (Fin 1 → Posted)) : DA (Bytes × Bytes) := do pure (← said n p.1, ← said 0 (p.2 0))
/-- The party makes all copies of the safeguards at its start. -/
def veilLinked : Veil (K.toy x).linked K.linked where
  State := K.Above × K.Rest
  start c p := (R.guards x.2 budget.links).bind fun g => (each fun i : Fin (budget.links + 1) => each fun k => (said (K.guard k).part.indexLength (posted (g i k).2)).asExperimentStep).bind fun s =>
    let theirs i := if lt : i < budget.links + 1 then s ⟨i, lt⟩ else fun _ => []
    (do let M ← said K.model.part.indexLength p.1; let D ← said 0 (p.2 0)
        pure (c, (p.1, fun k => posted (g 0 k).2), ⟨← drawString K.pieces, g 0, theirs 0, M, D, dataIn K.model.part.indexLength p.1, []⟩, ⟨[], [(M, D)], D, g, theirs⟩) : DA _).asExperimentStep
  laid _ _ := none
  name σ := namedBy false σ.2.list σ.2.first
  call σ b := some ⟨b.mode.map fun m => ⟨0, m.1, m.2, .of (any.2 _) (σ.1.guards _) (σ.1.theirs m.1)⟩, b.members⟩
  batch σ b o := o.elim (.done ((b.mode, none, []), σ)) fun y => match b.mode, y.2.1 with
    | some m, some (.inl f) => ((K.veil x form any).batch σ.1 ⟨m, b.members⟩ (some (⟨0, m.1, m.2, any.2 _⟩, f, y.2.2.map (Prod.map id (·.getD default))))).bind fun u =>
      .done ((b.mode, some (.inl u.1.2.1), u.1.2.2.map (Prod.map id some)), u.2, { σ.2 with turns := σ.2.turns ++ [.batch] })
    | _, some (.inr p) => let n := σ.2.turns.count .link + 1
      (twice K.model.part.indexLength p).asExperimentStep.bind fun r =>
        .done ((b.mode, some (.inr (p.1, fun k => posted (σ.2.guards n k).2)), y.2.2), σ.1.after σ.2 n r.1 r.2 p.1, { σ.2 with turns := σ.2.turns ++ [.link], list := σ.2.list ++ [r] })
    | _, _ => .done ((b.mode, none, y.2.2), σ.1, { σ.2 with turns := σ.2.turns ++ [.refused] })
  ask _ t a := some (t, a)
  part σ t _ p := .done (p.map fun q => (σ.1.files.getD ((batchAt σ.2.turns t).getD 0) CodeToy.Argument.noFiles, q.2), σ)
/-- A layer of the toy and one of all keys, which go together under the party of KL/KeysModel. -/
structure Inner (z : K.model.Root) where
  c' : Star.Layer (K.toy x).face
  c : Star.Layer K.face
  put' : (K.toy x).Kept → c'.State → c'.State
  put : K.Kept → c.State → c.State
  begin' : (K.toy x).Kept → c'.State
  begin : K.Kept → c.State
  up : K.Above × c'.State → c.State
  Has : (K.toy x).Kept → ℕ → c'.State → Prop
  begun : ∀ y, Has y 0 (begin' y) ∧ c'.laid (begin' y) = (fun _ => none) ∧ ∀ σ, σ.files = [] → up (σ, begin' y) = begin (σ.kept y)
  laid : ∀ y n σ s, Has y n s → c.laid (up (σ, s)) = c'.laid s ∧ ∀ y, c'.laid s y ≠ none → Seal y
  puts : ∀ y n σ s y' (σ' : K.Above), Has y n s → σ'.files = σ.files → Has y' n (put' y' s) ∧ up (σ', put' y' s) = put (σ'.kept y') (up (σ, s))
  batch : ∀ h ι σ y s (Inv : _ → Prop) a m members, Renames First ι → K.Firm x h z ι σ y → Has y σ.files.length s → (∀ f s', Has y (σ.files.length + 1) s' → Inv ({ σ with files := σ.files ++ [f] }, s')) →
    Mirrors up Inv ((((K.veil x form any).world c' a).batch (σ, s) ⟨m, members⟩).run h) ((c.batch (up (σ, s)) ⟨m, members⟩).run fun y => h (ι y))
  part : ∀ h h' σ y n s (Inv : _ → Prop) a t, Has y n s → (∀ s', Has y n s' → Inv (σ, s')) → Mirrors up Inv ((((K.veil x form any).world c' a).part (σ, s) t ()).run h) ((c.part (up (σ, s)) t ()).run h')
theorem Mirrors.outer {A A' S S' T T' : Type} {ψ : S' → S} {φ : T' → T} {Inv} {a : PMF (A × S')} {b} {f : A → A'} {g' : S' → T'} {g : S → T} (m : Mirrors ψ (Inv ∘ g') a b) (e : ∀ s, φ (g' s) = g (ψ s)) :
    Mirrors φ Inv (a.map (Prod.map f g')) (b.map (Prod.map f g)) :=
  ⟨by rw [← m.1, PMF.map_comp, PMF.map_comp]; exact congrArg (PMF.map · a) (funext fun u => Prod.ext rfl (e _)), fun _ u => let ⟨r, p, q⟩ := (PMF.mem_support_map_iff ..).1 u; q ▸ m.2 r p⟩
theorem Mirrors.sure {A S S' : Type} {ψ : S' → S} {Inv} {a : A × S'} {b} (e : Prod.map id ψ a = b) (i : Inv a.2) : Mirrors ψ Inv (.pure a) (.pure b) :=
  ⟨(PMF.pure_map ..).trans (congrArg _ e), fun _ u => (PMF.mem_support_pure_iff ..).1 u ▸ i⟩
namespace Inner
variable {x form any} {z} (N : Inner x form any z)
abbrev below (all) := (early N.c' N.put' (·.shown.2) budget).world (earlyStart N.c' N.put' (·.shown.2) budget all fun y => (y.shown.1, y.shown.2, N.begin' y))
abbrev above (all) := (early N.c N.put (·.shown.2) budget).world (earlyStart N.c N.put (·.shown.2) budget all fun y => (y.shown.1, y.shown.2, N.begin y))
abbrev toyAll := let S := loneLinks R.model K.second (K.deskAt x) K.verdictOf K.pieces K.trees K.leaves; aheadOf ((K.toy x).begin (z, fun _ => ())) (fun y _ => S.relink (z, fun _ => ()) y) budget.links
abbrev veiled := (veilLinked x R budget form any).world (early N.c' N.put' (·.shown.2) budget) (earlyStart N.c' N.put' (·.shown.2) budget (toyAll R budget (z := z)) fun y => (y.shown.1, y.shown.2, N.begin' y))
variable {R budget} {bounds sizes once asks opens} (g : R.Good budget x bounds sizes once asks opens)
def toyAt (v : Ahead K × Hollows K.second) (i : ℕ) : (K.toy x).Kept := ((v.1.kept i).1, (v.1.kept i).2.1, v.2.1 i)
def aboveAt (v : Ahead K × Hollows K.second) (i : ℕ) (files : List ProofFiles) : K.Above := ⟨(v.1.kept i).1, (v.1.kept i).2.2, fun k => v.1.said i (some k), v.1.said i none, v.2.2 i, dataIn K.model.part.indexLength (posted (v.1.kept i).2.1.2), files⟩
def restAt (budget : LinkBudget) (v : Ahead K × Hollows K.second) (t : List Served) : K.Rest := ⟨t, (listOf budget v none).take (t.count .link + 1), v.2.2 0, fun i => (v.1.kept i).2.2, fun i k => v.1.said i (some k)⟩
theorem firm {v} (k : Made budget v h (z, x.2)) (new : ¬v.1.Meets budget none) {n} (le : n ≤ budget.links) (files) : K.Firm x h z (namesOf budget v none) (aboveAt v n files) (toyAt (x := x) v n) :=
  ⟨rfl, (k.kept n).2.1, fun j => ⟨(k.kept n).2.2 j, (k.said n le).1 _, k.hits (side := none) new le ⟨(k.long le).2 _, (k.long le).2 _⟩ rfl⟩, (k.said n le).1 _, (k.kept n).2.1.2.1, (k.said n le).2, k.junk n⟩
include g
theorem mirror {limits} (run : Run K.linked limits) (E) : let a := VerifiableInference.Prob ((N.veiled R budget).experiment run.scheduler run.adversary run.batchCount) E
    let b := VerifiableInference.Prob ((N.above budget (aheadOf (K.begin (z, x.2)) (fun y _ => R.relink (z, x.2) y) budget.links)).experiment run.scheduler run.adversary run.batchCount) E
    let e := VerifiableInference.Prob ((R.ahead budget (z, x.2)).bind fun v => if v.Meets budget none then .done true else flagged (N.above budget (.done v.kept)) (fun σ => v.Early budget none σ.1) run) {true}
    a ≤ b + e ∧ b ≤ a + e := by
  have key := mirrored_late (W := fun v : Ahead K × Hollows K.second => N.above budget (.done v.1.kept)) (W' := N.veiled R budget) (d := R.late budget (z, x.2) K.second) (ι := fun v => namesOf budget v none) (fun v => namesOf_renames ..) (fun _ => (g.late _).1)
    (fun v u => (u.2.1, (v.1.kept, 0), N.up (u.1.1, u.2.2.2)))
    (fun h v u => ∃ t files s, u = ((aboveAt v (t.count .link) files, restAt budget v t), t, (toyAt v, 0), s) ∧ t.count .link ≤ budget.links ∧ N.Has (toyAt v (t.count .link)) files.length s ∧ Made budget v h (z, x.2) ∧ ¬v.1.Meets budget none)
    (fun v => v.1.Meets budget none) (fun v σ => v.1.Early budget none σ.1) (limits := limits) (fun _ => ⟨rfl, fun _ => rfl⟩) (fun h => ?_) ?_ run E
  · rw [Links.drop (R := R) _ _ fun v => (N.above budget (.done v.kept)).experiment run.scheduler run.adversary run.batchCount, Links.early,
      Links.drop (R := R) _ _ fun v => if v.Meets budget none then .done true else flagged (N.above budget (.done v.kept)) (fun σ => v.Early budget none σ.1) run] at key
    exact key
  · refine ⟨fun v => PMF.pure ((v.1.kept 0).shown.1, (v.1.kept 0).shown.2, (aboveAt v 0 [], restAt budget v []), [], (toyAt v, 0), N.begin' (toyAt v 0)), ?_, fun v m new => ⟨?_, ?_⟩⟩
    · simp only [veiled, Veil.world, earlyStart, early, renewing, Links.late, Ride.run_bind, Links.split, Links.ahead_eq, hollowAll_eq, veilLinked, (N.begun _).2.1, values_none, RandomizedOracleAlgorithm.run, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def]
      refine congrArg _ (funext fun A => (PMF.bind_comm ..).trans (congrArg _ (funext fun G => congrArg _ (funext fun e => ?_))))
      erw [each_map (h := h) (f := fun _ : Fin (budget.links + 1) => .done ()) (fun i _ k => (said (K.guard k).part.indexLength (posted (G i k).2)).evaluate h) fun i => (each_sure ..).trans (PMF.pure_map (fun _ : Unit => _) ()).symm]
      simp only [PMF.bind_map, comp_def, run_step, PMF.pure_bind, PMF.bind_const, evaluate_bind, evaluate_pure]
      refine congrArg (fun r => PMF.pure (_, _, r, _)) (Prod.ext rfl ?_)
      simp only [restAt, listOf, List.range_succ_eq_map, List.map_cons, List.count_nil, List.take_succ_cons, List.take_zero, Rest.mk.injEq]
      and_intros <;> first | trivial | rfl | exact funext fun i => by split <;> simp only [*, if_true, if_false] <;> rfl
    · exact (PMF.pure_map ..).trans (congrArg (fun s => PMF.pure (_, _, [], _, s)) ((N.begun _).2.2 _ rfl))
    · intro _ u; rw [(PMF.mem_support_pure_iff ..).1 u]; exact ⟨[], [], _, rfl, Nat.zero_le _, (N.begun _).1, (g.late _).2 v m, new⟩
  rintro h v _ ⟨t, files, s, rfl, le, has, k, new⟩
  obtain ⟨same, sealed⟩ := N.laid _ _ (aboveAt v (t.count .link) files) s has
  have r := namesOf_renames budget v none
  refine ⟨fun y late => ?_, fun ⟨move, members⟩ _ => ?_, fun i _ => ?_⟩
  · have e : N.c'.laid s (namesOf budget v none y) = N.c'.laid s y := by
      by_cases f : First y; swap; · rw [r.off y f]
      have none y (f : First y) : N.c'.laid s y = none := by_contra fun c => first_open f (sealed y c)
      rw [none _ f, none _ (r.keeps y f)]
    simp only [Veil.world, Star.Layer.world, run_ask]
    refine ⟨(PMF.pure_map ..).trans (congrArg (fun d => PMF.pure (d, _)) ?_), fun _ u => (PMF.mem_support_pure_iff ..).1 u ▸ ⟨_, _, _, rfl, le, has, k, new⟩⟩
    show (N.c'.laid s (namedBy false _ _ y)).getD (h (namedBy false _ _ y)) = (N.c.laid _ y).getD _
    erw [k.early (side := none) late, e, same]
  · simp only [Veil.world, Star.Layer.world, early, renewing, veilLinked, Option.elim]
    have allow : budget.Allows t (move.map fun m : K.Mode => (⟨0, m.1, m.2, .of (any.2 _) ((aboveAt v (t.count .link) files).guards _) ((aboveAt v (t.count .link) files).theirs m.1)⟩ : (K.toy x).Mode)) ↔ budget.Allows t move := by cases move <;> rfl
    by_cases a : budget.Allows t move; swap
    · erw [if_neg (mt allow.1 a), if_neg a]
      have count : (t ++ [Served.refused]).count .link = t.count .link := by simp
      cases move <;> exact .sure rfl ⟨t ++ [.refused], files, s, by simp only [restAt, count], count ▸ le, count ▸ has, k, new⟩
    erw [if_pos (allow.2 a), if_pos a]
    obtain _ | m := move
    · have count : (t ++ [Served.link]).count .link = t.count .link + 1 := by simp
      have le' : t.count .link + 1 ≤ budget.links := a
      obtain ⟨has', up⟩ := N.puts _ _ (aboveAt v (t.count .link) files) s (toyAt v (t.count .link + 1)) (aboveAt v (t.count .link + 1) files) has rfl
      have both : (twice K.model.part.indexLength (toyAt (x := x) v (t.count .link + 1)).shown.2).asExperimentStep.run (hashWithValues (N.c'.laid (N.put' (toyAt v (t.count .link + 1)) s)) h) = PMF.pure (v.1.said (t.count .link + 1) none, v.2.2 (t.count .link + 1)) := by
        rw [(Avoids.step (show Only h (¬Seal ·) (twice ..) from (unsealed.statement _ _ _ _).bind ((unsealed.statement _ _ _ _).bind (only_pure _)))).values fun y n => by_contra fun c => n ((N.laid _ _ (aboveAt v 0 []) _ has').2 y c), run_step, (k.said _ le').1 none, (k.said _ le').2]
        simp only [twice, evaluate_bind, evaluate_pure]; rfl
      simp only [Option.map, RandomizedOracleAlgorithm.bind, Ride.run_bind, run_withValues, RandomizedOracleAlgorithm.run]
      erw [both]; simp only [PMF.pure_bind]
      have e : (aboveAt v (t.count .link) files).after (restAt budget v t) (t.count .link + 1) (v.1.said (t.count .link + 1) none) (v.2.2 (t.count .link + 1)) (toyAt (x := x) v (t.count .link + 1)).shown.2.1 = aboveAt v (t.count .link + 1) files :=
        congrArg (Above.mk · _ _ _ _ _ _) ((k.kept _).1.trans (k.kept _).1.symm)
      rw [show (restAt budget v t).turns = t from rfl, e]
      refine .sure ?_ ⟨t ++ [.link], files, _, ?_, count ▸ le', count ▸ has', k, new⟩
      · exact congrArg (fun s => (_, _, _, s)) up
      simp only [restAt, count, listOf, ← List.map_take, List.take_range, Nat.min_eq_left (Nat.succ_le_succ le'), Nat.min_eq_left (Nat.succ_le_succ le), List.range_succ (n := t.count .link + 1), List.map_append, List.map_cons, List.map_nil]
    have count : (t ++ [Served.batch]).count .link = t.count .link := by simp
    refine (congrArg₂ (Mirrors _ _) ?_ (Ride.run_map ..)).mpr (Mirrors.outer (f := fun u : VerifiableInference.Shown K.face => ((some m, some (.inl u.2.1), u.2.2.map (Prod.map id some)) : VerifiableInference.Shown K.linked))
      (g' := fun u : K.Above × N.c'.State => ((u.1, restAt budget v (t ++ [.batch])), t ++ [.batch], (toyAt v, 0), u.2)) (g := fun s => (t ++ [.batch], (v.1.kept, 0), s))
      (N.batch h _ _ _ s _ (.done (default, (default, default), s)) m members r (firm k new le files) has fun f s' u => ?_) fun _ => rfl); swap
    · exact ⟨t ++ [.batch], files ++ [f], s', by rw [count]; rfl, count ▸ le, by rw [count, List.length_append]; exact u, k, new⟩
    simp only [Veil.world, veil, Option.elim, Option.map, Ride.run_bind, run_withValues, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, List.map_map, restAt, count]
    refine congrArg _ (funext fun u => congrArg _ (funext fun w => congrArg (fun l => PMF.pure ((_, _, l), _)) (List.map_congr_left fun _ _ => rfl)))
  · simp only [Veil.world, Star.Layer.world, early, renewing, veilLinked, Option.elim, restAt]
    cases e : batchAt t i
    · exact .sure rfl ⟨_, _, _, rfl, le, has, k, new⟩
    refine (congrArg₂ (Mirrors _ _) ?_ (Ride.run_map ..)).mpr (Mirrors.outer (f := id) (g' := fun u : K.Above × N.c'.State => ((u.1, restAt budget v t), t, (toyAt v, 0), u.2)) (g := fun s => (t, (v.1.kept, 0), s))
      (N.part h (fun y => h (namesOf budget v none y)) (aboveAt v (t.count .link) files) _ _ s _ (.done (default, (default, default), s)) _ has fun s' u => ?_) fun _ => rfl); swap
    · exact ⟨t, files, s', rfl, le, u, k, new⟩
    simp only [Veil.world, veil, Option.elim, Ride.run_bind, run_withValues, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, Option.getD]; rfl
end Inner
variable {x R budget} {bounds sizes once asks opens} (g : R.Good budget x bounds sizes once asks opens)
def real : Inner x (fun k => (g.keys.formed k).form) any x.1 where
  c' := plainly ((K.toy x).service (x.1, fun _ => ()))
  c := plainly (K.service x)
  put' y σ := (y, σ.2)
  put y σ := (y, σ.2)
  begin' y := (y, [])
  begin y := (y, [])
  up := realUp
  Has y n s := s.1 = y ∧ s.2.length = n
  begun _ := ⟨⟨rfl, rfl⟩, rfl, fun _ _ => rfl⟩
  laid _ _ _ _ _ := ⟨rfl, fun _ c => absurd rfl c⟩
  puts _ _ _ _ _ _ k e := ⟨⟨rfl, k.2⟩, by simp only [realUp, e]⟩
  batch := by rintro h ι σ _ ⟨y, bitChecks⟩ Inv a m members r k ⟨rfl, len⟩ keeps; exact real_batch any g.keys r k len.symm (fun f a => keeps f _ ⟨rfl, by rw [← len]; exact List.length_append⟩) a m members
  part := by rintro h h' σ _ _ ⟨y, bitChecks⟩ Inv a t k keeps; exact real_part any (keeps _ k) a t () h'
def blank' : Inner x (fun k => (g.keys.formed k).form) any K.model.blank where
  c' := ((K.toy x).program (K.model.blank, fun _ => ())).layer ((K.toy x).told (x.1, fun _ => ()))
  c := (K.program (K.model.blank, x.2)).layer (K.told x)
  put' y σ := ((y, σ.1.2), σ.2)
  put y σ := ((y, σ.1.2), σ.2)
  begin' y := ((y, fun _ => none, []), [])
  begin y := ((y, fun _ => none, []), [])
  up := madeUp
  Has y n s := s.1.1 = y ∧ s.1.2.2.length = n ∧ ∀ y, s.1.2.1 y ≠ none → Seal y
  begun _ := ⟨⟨rfl, rfl, fun _ c => absurd rfl c⟩, rfl, fun _ _ => rfl⟩
  laid _ _ _ _ k := ⟨rfl, k.2.2⟩
  puts _ _ _ _ _ _ k e := ⟨⟨rfl, k.2⟩, by simp only [madeUp, e]⟩
  batch := by
    rintro h ι σ _ ⟨⟨y, table, drafts⟩, heard⟩ Inv a m members r k ⟨rfl, len, sealed⟩ keeps
    exact made_batch any g.keys r k len.symm sealed (fun f _ _ _ l s => keeps f _ ⟨rfl, l.trans (congrArg (· + 1) len), s⟩) a m members
  part := by rintro h h' σ _ _ ⟨⟨y, table, drafts⟩, heard⟩ Inv a t k keeps; exact made_part any k.2.2 (fun _ _ l s => keeps _ ⟨k.1, l.trans k.2.1, s⟩) a t () h'
include g
theorem veilLinked_start (c p) : ((veilLinked x R budget (fun k => (g.keys.formed k).form) any).start c p).QueryBound (K.firstCost budget once) := qb_mono _ (ManyProofsKit.qb_bind (ahead_asks (qb_each fun j => (g.keys.guard j).asks _) fun _ _ => qb_each fun j => (g.guard j).asks ..) fun _ => ManyProofsKit.qb_bind (qb_each fun _ => qb_each fun _ => FewAlg.queryBound (few_statement ..)) fun _ =>
    FewAlg.queryBound (Q := Any) (n := once.start + 4) (step (few_statement ..) (fun _ _ => step (few_statement ..) (fun _ _ => step (few_strings _) (fun _ _ => done trivial) (by have := g.keys.pieces; omega)) (by omega)) (by omega))) (by unfold firstCost; nlinarith [Nat.zero_le (budget.links * K.n), Nat.zero_le (budget.links * once.start)])
theorem veilLinked_fair : (veilLinked x R budget (fun k => (g.keys.formed k).form) any).Turns true (turnCost sizes asks) (fun b => (K.toy x).takes b.mode (b.members.map (·.1))) fun b => K.takes b.mode (b.members.map (·.1)) where
  batch σ b shown := by
    obtain _ | y := shown; · trivial
    simp only [veilLinked, Option.elim]; split
    · exact qb_done (qb_done (qb_mono _ (FewAlg.queryBound (few_mend fun _ => (g.keys.formed _).costs ..)) (by unfold turnCost; omega)) _) _
    · exact qb_done (FewAlg.queryBound (Q := Any) (step (few_statement ..) (fun _ _ => step (few_statement ..) (fun _ _ => done trivial) (by unfold turnCost; omega)) (by unfold turnCost; omega))) _
    trivial
  part _ _ _ _ := trivial
  call _ b k := ⟨fun _ => rfl, by obtain ⟨_ | _, _⟩ := b <;> rintro _ ⟨⟩ <;> exact k⟩
  ask := by rintro _ _ _ _ ⟨⟩; exact ⟨rfl, rfl⟩
omit any
/-- **Step B with links.** -/
theorem linked_model (some : Nonempty (Fin K.n)) (b q p) : Below (K.served budget x (K.begin x) fun y _ => R.relink x y) (K.made budget x (K.model.blank, x.2) (K.begin (K.model.blank, x.2)) fun y _ => R.relink (K.model.blank, x.2) y) ⟨K.takes, b, q, p⟩
    (linkedError bounds sizes once budget b (q + (K.firstCost budget once + b * turnCost sizes asks)) + 2 * K.lateError budget sizes once asks b q) := by
  have good := g.keys
  have made (A : Store) (y) : Nonempty A.Made := ⟨((A.make K.trees K.leaves y).run fun _ => default).support_nonempty.some⟩
  let any : K.model.Made × ∀ k, Pub (K.guard k) (x.2 k) := ⟨(made _ x.1).some, fun k => let a := (made _ (x.2 k)).some; ⟨(a.1.1, _, List.replicate 96 0), ((good.guard k).made (h := fun _ => default) _ a.1).1, List.length_replicate⟩⟩
  have ne := good.names.1; have name := good.names.2
  have d := Desk.Good.all (B := fun k => (K.desk k).fixing (P := Pub (K.guard k) (x.2 k)) K.second (fun _ (a : _ × Unit) => (a.1, x.2 k)) (fun π (d : _ × Unit) => (d.1, π.1.1)) (fun π a => (a, π.1.2.1)) (·.1.2.2) (K.desk k).admits)
    (copies := (K.toy x).copies 0) (fun k => (good.desk k).fixing (Runs' := fun v => K.Runs x k v.back) (fun π => ((K.guard k).copy (x.2 k) π.1.1).2)
      (fun _ _ _ => by simp [copies, Store.copy, List.lookup_cons, name, beq_false_of_ne ne]) (fun _ _ _ n c => by simp [copies, Store.copy, List.lookup_cons, name, beq_false_of_ne c]) fun _ => id) (good.desk some.some).quick
    (Runs' := fun v => (v.x.1 = x.1 ∧ (K.deskAt x).admits v.batch.mode (v.batch.members.map Prod.fst) ∨ v.x.1 = K.model.blank ∧ v.batch.members = []) ∧ Coins K.pieces.length v.string ∧ K.model.Fit v.x.1 v.d.1 v.a ∧ v.b = ([], []))
    fun v ⟨r, c, f, _⟩ => ⟨r.elim (fun r => .inl ⟨Prod.ext r.1 rfl, r.2⟩) fun r => .inr ⟨.inl (Prod.ext r.1 rfl), r.2⟩, c, f, v.batch.mode.2.2.2.1⟩
  have lone := aloneLinked (B := K.deskAt x) (x := x.1) (z := K.model.blank) ⟨good.model, d.some, ne, good.pieces, (good.some some.some).map fun m => ⟨some.some, m, any.2 _⟩⟩ g.model g.room b (q + (K.firstCost budget once + b * turnCost sizes asks)) p
  have near : ((real any g).below budget (Inner.toyAll R budget)).Near ((blank' any g).below budget (Inner.toyAll R budget)) ⟨(K.toy x).takes, b, q + (K.firstCost budget once + b * turnCost sizes asks), p⟩ _ := fun run =>
    (Extending.triangle _ _ _).trans (add_le_add ((ahead _ _ _ _ _ _ _ _).2.near run) ((Extending.triangle _ _ _).trans (add_le_add (lone run) ((ahead _ _ _ _ _ _ _ _).1.near run))))
  intro run E
  have a := ((real any g).mirror g run E).2.trans (add_le_add_right (seldom g x none run).1 _)
  have c := ((blank' any g).mirror g run E).1.trans (add_le_add_right (seldom g (K.model.blank, x.2) none run).2 _)
  refine ((ahead _ _ _ _ _ _ _ _).1 run E).trans ((add_le_add_left (a.trans (add_le_add_left ((Veil.nearFrom (veilLinked_fair any g) (veilLinked_start any g) near run E).trans (add_le_add_left (c.trans (add_le_add_left ((ahead _ _ _ _ _ _ _ _).2 run E) _)) _)) _)) _).trans_eq ?_)
  exact (by intro P a b; ring : ∀ P a b : ℝ≥0∞, P + 0 + b + (0 + (a + 0)) + b + 0 = P + (a + 2 * b)) _ _ _
end FlashProve.Compiler.Keys
