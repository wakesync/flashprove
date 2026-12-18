-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BitsReturns.lean: the service with bits under returns to earlier states. After KL/Marked and KL/RolledBack. -/
import KL.BitsGame
import KL.Marked
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference
local notation "RA" => RandomizedOracleAlgorithm
variable {I : Interface} {X : Type} {ask : I.Ask} {piece : I.Part → ℕ → Option X} {seat : I.Package → Option ℕ}
namespace Marks
variable {T : ServiceTypes} {G Y V Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V}
/-- As within, recast and together, where the logs of past turns stand. -/
def logged (honest : Honest protocol Y Tape Report) (later : LinkStrategies protocol Y Tape) (x : Y) (budget : LinkBudget) : Marks ((honest.linkingService later x).within budget) :=
  ⟨fun next old now => ((within (honest.linkingService later x) budget).mend next old now).map fun u => (u.1, u.2.1, u.2.2.1, now.2.2.2)⟩
variable {S : Service I} (M : Marks S)
def recastLogged {N P F : Type} (R : Recast I N P F) : Marks (S.recast R) := ⟨fun next old now => ((M.recast R).mend next old now).map fun u => (u.1, now.2.1, u.2.2)⟩
def togetherLogged {n : ℕ} {N : Fin n → Type} {D : Type} (draw : RA D) {s : ∀ i, Service (I.moded (N i))} (a) (M : ∀ i, Marks (s i)) : Marks (Kits.together draw s a) :=
  ⟨fun next old now => ((together draw a M).mend next old now).map fun u => (u.1, now.2)⟩
/-- **A return loses the openings that were kept since.** -/
def withBits : Marks (S.withBits ask piece seat) := ⟨fun next old now => (M.mend next old.1 now.1).map (·, now.2.zipIdx.map fun e => old.2.getD e.2 fun _ => none)⟩

/-! ## Proofs -/
variable {M}
/-- After a turn the state is the one without returns. -/
def Safe.Exact (k : M.Safe) : Prop := ∀ a b, k.Alike a b → a = b
theorem Lock.mono {α β : Type} {R Q : α → β → Prop} {x : RA α} {y : RA β} (k : Lock R x y) (e : ∀ a b, R a b → Q a b) : Lock Q x y := by
  induction k with
  | done r => exact .done (e _ _ r)
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih
theorem Lock.diagonal {α β : Type} {R : α → β → Prop} {x : RA α} {y : RA β} (k : Lock R x y) : Lock (fun a b => a = b ∧ ∃ b, R a b) x x := by
  induction k with
  | done r => exact .done ⟨rfl, _, r⟩
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih
namespace Safe
def logged (honest : Honest protocol Y Tape Report) (later : LinkStrategies protocol Y Tape) (x : Y) (budget : LinkBudget) : (logged honest later x budget).Safe := let k := within honest later x budget
  { Alike := Eq, Later := k.Later, alike _ := rfl, later := k.later
    step := by
      rintro ⟨t, c, z, a⟩ _ ⟨t', c', z', a'⟩ m r rfl y
      obtain ⟨rfl, rfl, rfl, y'⟩ : t' = t ∧ z' = z ∧ a' = a ∧ (c' = c ∨ m = none ∧ budget.Allows t (none : Option T.Mode)) := by
        obtain ⟨⟨⟩⟩ | ⟨⟨_, _, _, _⟩, l, y⟩ := y; · exact ⟨rfl, rfl, rfl, .inl rfl⟩
        obtain ⟨_, y₀, ⟨⟩⟩ := Option.map_eq_some_iff.1 y; obtain ⟨g, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 y₀
        exact ⟨rfl, l.1, rfl, g.imp l.2.2 fun ⟨⟨_, y⟩, ok⟩ => ⟨(Prod.mk.inj (Option.some.inj y)).1, ok⟩⟩
      obtain rfl | ⟨rfl, ok⟩ := y'
      · have := k.step (m := m) (r := r) (k.alike (t', c', z', a')) (.inl rfl)
        exact this.diagonal.mono fun _ _ ⟨e, _, u⟩ => e ▸ ⟨rfl, rfl, rfl, u.2.2.2⟩
      simp only [LinkingService.within, if_pos ok]
      refine Lock.bind (R := fun p q => p = q ∧ p.2.2.1 = z') (Lock.bind (R := fun p q => p = q ∧ p.2.2.1 = z') (.same _ fun _ => .same _ fun _ => .done ⟨rfl, rfl⟩) fun _ _ ⟨p, q⟩ => p ▸ .done ⟨rfl, q⟩)
        fun _ _ ⟨p, u⟩ => p ▸ .done ⟨rfl, rfl, rfl, ⟨u.symm, by simp, by simp⟩, fun w l => ⟨l.1.trans u.symm, ?_, ?_⟩⟩
      all_goals have := l.2.1; simp only [List.count_append, List.count_singleton_self] at *; omega
    idle := by
      rintro ⟨t, c, z, a⟩ _ old u rfl l y
      obtain ⟨_, y₀, rfl⟩ := Option.map_eq_some_iff.1 y; obtain ⟨g, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 y₀
      have e : (t, old.2.1, old.2.2.1, a) = (t, c, z, a) := by rw [l.2.2 (g.resolve_right fun k => nomatch k.1), l.1]
      exact ⟨e, fun _ n => e ▸ n⟩ }
theorem Exact.after {Z : Type} {first : RA Z} {s : Z → Service I} {M : ∀ x, Marks (s x)} {k : ∀ x, (M x).Safe} (e : ∀ x, (k x).Exact) : (after first k).Exact := by
  rintro _ _ ⟨x, u, v, rfl, rfl, a⟩; rw [e x u v a]
def recastLogged (k : M.Safe) (e : k.Exact) {N P F : Type} (R : Recast I N P F) : (M.recastLogged R).Safe where
  Alike := Eq
  Later a b := a.1 = b.1 ∧ k.Later a.2.2 b.2.2
  alike _ := rfl
  later _ := ⟨rfl, k.later _⟩
  step := by
    rintro ⟨c, l, a⟩ _ ⟨d, j, w⟩ m r rfl y
    obtain ⟨rfl, rfl, y'⟩ : d = c ∧ j = l ∧ (w = a ∨ ∃ old, k.Later old a ∧ M.mend (some (R.mode c m, r)) old a = some w) := by
      obtain ⟨⟨⟩⟩ | ⟨o, l, y⟩ := y; · exact ⟨rfl, rfl, .inl rfl⟩
      obtain ⟨_, y₀, ⟨⟩⟩ := Option.map_eq_some_iff.1 y; obtain ⟨_, g, ⟨⟩⟩ := Option.map_eq_some_iff.1 y₀; exact ⟨l.1, rfl, .inr ⟨_, l.2, g⟩⟩
    exact (k.step (k.alike _) y').bind fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨p, q, c, d, f⟩ => by cases p; cases q; cases e _ _ c; exact .same _ fun _ => .done ⟨rfl, rfl, rfl, ⟨rfl, d⟩, fun t l => ⟨l.1, f _ l.2⟩⟩
  idle := by
    rintro ⟨c, j, a⟩ _ old u rfl l y
    obtain ⟨_, y₀, rfl⟩ := Option.map_eq_some_iff.1 y; obtain ⟨_, g, rfl⟩ := Option.map_eq_some_iff.1 y₀; have z := k.idle (k.alike _) l.2 g
    exact ⟨by rw [e _ _ z.1, show old.1 = c from l.1], fun t n => ⟨n.1.trans l.1.symm, z.2 _ n.2⟩⟩
def togetherLogged {n : ℕ} {N : Fin n → Type} {D : Type} (draw : RA D) {s : ∀ i, Service (I.moded (N i))} (a) {M : ∀ i, Marks (s i)} (k : ∀ i, (M i).Safe) (e : ∀ i, (k i).Exact) : (togetherLogged draw a M).Safe := let j := together draw a k
  { Alike := Eq, Later := j.Later, alike _ := rfl, later := j.later
    step := by
      rintro now _ u ⟨i, m⟩ r rfl y
      obtain ⟨w, same, y'⟩ : ∃ w, u = (u.1, now.2) ∧ ((u.1, w) = now ∨ ∃ old, j.Later old now ∧ (Marks.together draw a M).mend (some (⟨i, m⟩, r)) old now = some (u.1, w)) := by
        obtain rfl | ⟨o, l, y⟩ := y; · exact ⟨_, rfl, .inl rfl⟩
        obtain ⟨v, y₀, rfl⟩ := Option.map_eq_some_iff.1 y; exact ⟨v.2, rfl, .inr ⟨o, l, y₀⟩⟩
      have all : (u.1 i = now.1 i ∨ ∃ old, (k i).Later old (now.1 i) ∧ (M i).mend (some (m, r)) old (now.1 i) = some (u.1 i)) ∧ ∀ j ≠ i, u.1 j = now.1 j := by
        obtain c | ⟨o, l, y⟩ := y'; · exact c ▸ ⟨.inl rfl, fun j _ => rfl⟩
        obtain ⟨h, c⟩ := Option.dite_none_right_eq_some.1 y; rw [← (Prod.mk.inj (Option.some.inj c)).1]
        exact ⟨.inr ⟨_, l i, Eq.trans (by simp) (Option.some_get (h i)).symm⟩, fun j ne => e j _ _ ((k j).idle ((k j).alike _) (l j) (Eq.trans (by simp [ne.symm]) (Option.some_get (h j)).symm)).1⟩
      rw [same]
      refine ((k i).step ((k i).alike _) all.1).bind fun _ _ ⟨p, q, c, d, f⟩ => .done ⟨p, q, Prod.ext (funext fun j => ?_) rfl, fun j => ?_, fun t l j => ?_⟩ <;> obtain rfl | ne := eq_or_ne j i <;> dsimp only <;> first | rw [Function.update_self, Function.update_self] | rw [Function.update_of_ne ne, Function.update_of_ne ne] | rw [Function.update_self] | rw [Function.update_of_ne ne]
      exacts [e _ _ _ c, all.2 j ne, d, (k j).later _, f _ (l _), (all.2 j ne).symm ▸ l j]
    idle := by
      rintro now _ old u rfl l y
      obtain ⟨v, y₀, rfl⟩ := Option.map_eq_some_iff.1 y; have z := j.idle (j.alike _) l y₀
      exact ⟨Prod.ext (funext fun i => e i _ _ (z.1 i)) rfl, z.2⟩ }
def withBits (k : M.Safe) (e : k.Exact) (still : S.Still) : (M.withBits (ask := ask) (piece := piece) (seat := seat)).Safe where
  Alike a b := a.1 = b.1 ∧ a.2.length = b.2.length
  Later a b := k.Later a.1 b.1
  alike _ := ⟨rfl, rfl⟩
  later _ := k.later _
  step := by
    rintro ⟨a, l⟩ ⟨_, l'⟩ ⟨w, j⟩ m r ⟨⟨⟩, long⟩ y
    obtain ⟨long', y'⟩ : j.length = l'.length ∧ (w = a ∨ ∃ old, k.Later old a ∧ M.mend (some (m, r)) old a = some w) := by
      obtain ⟨⟨⟩⟩ | ⟨o, u, y⟩ := y; · exact ⟨long, .inl rfl⟩
      obtain ⟨_, g, ⟨⟩⟩ := Option.map_eq_some_iff.1 y; exact ⟨by simpa using long, .inr ⟨_, u, g⟩⟩
    refine (k.step (k.alike _) y').bind fun ⟨_, _, σ⟩ ⟨_, _, _⟩ ⟨p, q, c, d, f⟩ => ?_
    cases p; cases q; cases e _ _ c
    obtain ⟨x, u⟩ := still σ l'.length ask
    simp only [long', u]; exact .done ⟨rfl, rfl, ⟨rfl, by simp [long']⟩, d, fun t => f t.1⟩
  idle := by
    rintro ⟨a, l⟩ ⟨_, l'⟩ old u ⟨⟨⟩, long⟩ v y
    obtain ⟨_, g, rfl⟩ := Option.map_eq_some_iff.1 y; have z := k.idle (k.alike _) v g
    exact ⟨⟨e _ _ z.1, by simpa using long⟩, fun t => z.2 t.1⟩
end Safe
end Marks
theorem withBits_asks {S : Service I} {a b c} (k : S.AsksAtMost a b c) : (S.withBits ask piece seat).AsksAtMost a (b + c) 0 := by
  obtain ⟨R, x, y, z⟩ := k
  refine ⟨fun σ => R σ.1, Rolled.few x, Rolled.all _ y fun _ => id, fun σ r => ⟨fun m l => ?_, fun _ _ => ⟨trivial, r⟩⟩⟩
  have one {α β} {P : α → Prop} {Q : β → Prop} {f : α → RA β} {n} (v : ∀ x, P x → (f x).QueryBound n ∧ (f x).Always Q) : ∀ (u : RA α) m, u.QueryBound m → u.Always P → (u.bind f).QueryBound (m + n) ∧ (u.bind f).Always Q := fun u => by
    induction u with
    | done x => exact fun _ _ p => ⟨ManyProofsKit.qb_mono le_add_self (v x p).1, (v x p).2⟩
    | query _ _ ih => rintro (_ | m) b p; exacts [b.elim, ⟨by rw [Nat.add_right_comm]; exact fun d => (ih d m (b d) (p d)).1, fun d => (ih d m (b d) (p d)).2⟩]
    | sample _ _ ih => exact fun m b p => ⟨fun d => (ih d m (b d) (p d)).1, fun d => (ih d m (b d) (p d)).2⟩
  exact one (fun x p => ⟨Rolled.few ((z _ p).2 σ.2.length ask).1, Rolled.all _ ((z _ p).2 σ.2.length ask).2 fun _ k => by exact k⟩) _ _ ((z _ r).1 m l).1 ((z _ r).1 m l).2
theorem restored_like {service : Service I} (Like : service.State → service.State → Prop) (h) (start : ∀ x ∈ (service.start.run h).support, Like x.2.2 x.2.2) (forgets : ∀ s s', Like s s' → ∀ m r (k k' : _ → PMF (ServiceView I)),
      (∀ a b t t', Like t t' → (∀ u, Like u s' → Like u t') → k (a, b, t) = k' (a, b, t')) → ((service.batch s m r).run h).bind k = ((service.batch s' m r).run h).bind k') (back) {limits : Limits I.Mode} (run : Run I { limits with parts := 0 }) :
    ((Final.restored service back).world.experiment run.scheduler run.adversary run.batchCount).run h = (service.world.experiment run.scheduler run.adversary run.batchCount).run h := by
  have steps (A : Adversary I) : ∀ q seen n view (s : service.State × List service.State) s', A.Bounded q 0 seen → (∀ t ∈ s.1 :: s.2, Like t s') →
      ((Final.restored service back).world.steps run.scheduler A n view s).run h = (service.world.steps run.scheduler A n view s').run h := by
    induction A with
    | «stop» => exact fun _ _ _ _ _ _ _ _ => rfl
    | query i k ih => exact fun _ _ _ _ _ _ b e => ih _ _ _ _ _ _ _ (b.2 _) e
    | sample b k ih => exact fun _ _ _ _ _ _ b e => congrArg (PMF.bind _) (funext fun d => ih d _ _ _ _ _ _ (b d) e)
    | askPart _ _ _ => exact fun _ _ _ _ _ _ b => absurd b.1 (lt_irrefl _)
    | nextBatch next ih =>
      rintro q seen (_ | n) view s s' b e; · rfl
      simp only [World.steps]; cases run.scheduler view; · rfl
      rename_i x
      have now : Like (((back s.2.length x.mode (x.members.map (·.1))).bind (s.2[·]?)).getD s.1) s' := by
        cases z : (back s.2.length x.mode (x.members.map (·.1))).bind (s.2[·]?); · exact e _ (.head _)
        obtain ⟨_, -, z⟩ := Option.bind_eq_some_iff.1 z; exact e _ (.tail _ (List.mem_of_getElem? z))
      simp only [Service.world, Final.restored, bind, through_run_bind, PMF.bind_bind, pure, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact forgets _ _ now _ _ _ _ fun a c t t' u v => ih _ _ _ _ _ (t, _) t' (b _) (List.forall_mem_cons.2 ⟨u, List.forall_mem_append.2 ⟨fun y m => v y (e y (.tail _ m)), List.forall_mem_singleton.2 (v _ now)⟩⟩)
  simp only [World.experiment, Service.world, Final.restored, bind, through_run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  exact ProofService.bind_congr_support _ fun x m => steps _ _ _ _ _ (_, []) _ (run.bounded ..) (List.forall_mem_singleton.2 (start x m))
section
variable {T : ServiceTypes} {G V Y M P F Report Z : Type} {Tape} {protocol : Z → T.Mode → Protocol T.Weights G V} {honest : ∀ z, Compiler.Honest (protocol z) Y Tape Report} {secrets f} {first : RandomizedOracleAlgorithm Z}
  {R : Recast ((proofsOnly T.Mode (List ProofFiles) Report).also Z) M P F} {S} (is : S = ((Service.after first fun z => (honest z).service secrets).recast R).onRequests f)
  {piece : ProofFiles × List Bytes × List Report → ℕ → Option X} {seat : ℕ × Option Bytes → Option ℕ}
include is
theorem bits_restored (back h) {limits : Limits M} (run : Run (((proofsOnly T.Mode (List ProofFiles) Report).as M P F).withBits X) { limits with parts := 0 }) :
    ((Final.restored (S.withBits () piece seat) back).world.experiment run.scheduler run.adversary run.batchCount).run h = ((S.withBits () piece seat).world.experiment run.scheduler run.adversary run.batchCount).run h := by
  subst is
  let Even (s : (R.Known × List F × Σ _ : Z, T.Randomness × List (ProofFiles × List Bytes × List Report)) × List (ℕ → Option X)) := s.1.2.1.length = s.2.length ∧ s.1.2.2.2.2.length = s.2.length
  let Like s t := Even s ∧ Even t ∧ (s.1.1, s.1.2.2.1, s.1.2.2.2.1) = (t.1.1, t.1.2.2.1, t.1.2.2.2.1)
  refine restored_like (by exact Like) h (fun x m => ?_) ?_ back run
  · simp only [Service.withBits, Service.onRequests, Service.recast, Service.after, Compiler.Honest.service, bind, through_run_bind, PMF.bind_bind, pure, RandomizedOracleAlgorithm.run, PMF.pure_bind] at m
    iterate 4 obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  rintro ⟨⟨n, l, z, x, a⟩, o⟩ ⟨⟨_, l', _, _, a'⟩, o'⟩ ⟨⟨u, v⟩, ⟨u', v'⟩, ⟨⟩⟩ m r k k' e
  dsimp only at u v u' v'
  simp only [Service.withBits, Service.onRequests, Service.recast, Service.after, Compiler.Honest.service, bind, through_run_bind, PMF.bind_bind, pure, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  iterate 3 refine congrArg _ (funext fun _ => ?_)
  have at' {α} {l : List α} {y n} (e : l.length = n) : (l ++ [y])[n]? = some y := e ▸ List.getElem?_concat_length
  erw [at' u, at' v, at' u', at' v']
  exact e _ _ _ _ ⟨⟨by simp [u], by simp [v]⟩, ⟨by simp [u'], by simp [v']⟩, rfl⟩ fun _ c => ⟨c.1, ⟨by simp [u'], by simp [v']⟩, c.2.2⟩
theorem bits_follow (h) : ∃ Q, Rolled.Follows ((rolledBack (S.withBits () piece seat)).world.at h) ((S.withBits () piece seat).world.at h) Q := by
  subst is
  have grow {α : Type} {a' l : List α} {y} {line : List ℕ} (e : l.map some = line.map (a'[·]?)) : l.map some = line.map ((a' ++ [y])[·]?) := e.trans (List.map_congr_left fun j k => by
    obtain ⟨_, -, z⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := (a'[·]?)) k); exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 z.symm).1).symm)
  have next {α : Type} {a' l : List α} {y} {line : List ℕ} {n} (len : a'.length = n) (e : l.map some = line.map (a'[·]?)) : (l ++ [y]).map some = (line ++ [n]).map ((a' ++ [y])[·]?) := by
    simp only [List.map_append]; exact congrArg₂ _ (grow e) (congrArg ([·]) (List.getElem?_concat_length.symm.trans (congrArg (_[·]?) len)))
  have found {α : Type} {a' l : List α} {line : List ℕ} {i} (held : i ∈ line) (e : l.map some = line.map (a'[·]?)) : ∃ y, l[line.idxOf i]? = some y ∧ a'[i]? = some y := by
    have := congrArg (·[line.idxOf i]?) e
    simp only [List.getElem?_map, List.getElem?_idxOf held, Option.map_some, Option.map_eq_some_iff] at this
    exact this.imp fun _ => And.imp_right Eq.symm
  let Even (s : (R.Known × List F × Σ _ : Z, T.Randomness × List (ProofFiles × List Bytes × List Report)) × List (ℕ → Option X)) := s.1.2.1.length = s.2.length ∧ s.1.2.2.2.2.length = s.2.length
  refine ⟨fun b (v : (((R.Known × List F × Σ _ : Z, T.Randomness × List _) × List _) × List ℕ) × List _) w => b = (v.1.2, v.2.map (·.2)) ∧ (Even w ∧ w.2.length = v.2.length) ∧
    ∀ t ∈ v.1 :: v.2, (t.1.1.1 = w.1.1 ∧ t.1.1.2.2.1 = w.1.2.2.1 ∧ t.1.1.2.2.2.1 = w.1.2.2.2.1) ∧ Even t.1 ∧ t.1.2.map some = t.2.map (w.2[·]?), fun _ k k' e => ?_, rfl, fun r i _ k k' e => (PMF.pure_bind ..).trans ((e _ _ ⟨rfl, r⟩).trans (PMF.pure_bind ..).symm), ?_, ?_⟩
  · simp only [World.at, Service.world, rolledBack, Service.withBits, Service.onRequests, Service.recast, Service.after, Compiler.Honest.service, bind, through_run_bind, PMF.bind_bind, pure, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    iterate 4 refine congrArg _ (funext fun _ => ?_)
    exact e _ _ ⟨rfl, rfl, rfl, ⟨⟨rfl, rfl⟩, rfl⟩, List.forall_mem_singleton.2 ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩⟩
  · rintro _ ⟨⟨⟨⟨c, l, u, x, a⟩, o⟩, line⟩, old⟩ ⟨⟨_, l', _, _, a'⟩, o'⟩ ⟨rfl, ⟨⟨p', q'⟩, n⟩, all⟩ i _ k k' e; obtain ⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, ⟨p, q⟩, w⟩ := all _ (.head _)
    dsimp only at p q p' q' n w
    simp only [World.at, Service.world, rolledBack, Service.withBits, Service.onRequests, Service.recast, Service.after, Compiler.Honest.service, bind, through_run_bind, PMF.bind_bind, pure, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    iterate 3 refine congrArg _ (funext fun _ => ?_)
    have at' {α} {l : List α} {y n} (e : l.length = n) : (l ++ [y])[n]? = some y := e ▸ List.getElem?_concat_length
    erw [at' p, at' q, at' p', at' q']
    exact e _ _ ⟨rfl, congrArg₂ Prod.mk (congrArg (line ++ [·]) (List.length_map _)) (List.map_append (l₂ := [(_, line)])).symm, ⟨⟨by simp [p'], by simp [q']⟩, by simp only [List.length_append, n]; exact (List.length_append (as := old) (bs := [_])).symm⟩,
      List.forall_mem_cons.2 ⟨⟨⟨rfl, rfl, rfl⟩, ⟨by simp [p], by simp [q]⟩, next n w⟩, fun t m => have m := all t ((List.perm_append_singleton ..).subset m); ⟨m.1, m.2.1, grow m.2.2⟩⟩⟩
  rintro _ ⟨⟨σ, line⟩, old⟩ w ⟨rfl, n, all⟩ i lt
  replace lt : i < old.length := lt.trans_eq (List.length_map _)
  refine ⟨⟨_, rfl, congrArg (·, _) (List.getD_map old (_, line) (·.2)), n, List.forall_mem_cons.2 ⟨all _ (.tail _ (List.getD_eq_getElem _ _ lt ▸ List.getElem_mem lt)), fun t m => all t (.tail _ m)⟩⟩, fun ask => ?_⟩
  simp only [World.at, Service.world, rolledBack]
  split; swap; · rfl
  rename_i held; intro _ k k' e
  obtain ⟨_, y, z⟩ := found held (all _ (.head _)).2.2
  simp only [Service.withBits, bind, through_run_bind, PMF.bind_bind, pure, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  erw [y, z]
  exact e _ _ ⟨rfl, rfl, n, all⟩
end
end KL
