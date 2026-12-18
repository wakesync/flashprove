-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Services.Calls

/-! The one step: a session with such a prover is a run against the service, so completeness and zero knowledge carry over. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty.Carry
open VerifiableInference FlashProve Posting
open Statements (StatefulProver AnsweringSimulator InstanceView InstanceVerifier RandomizedAlgorithm)
variable {I : Interface} {N D R V A B α β : Type}

theorem run_bind (h) (f : α → RandomizedAlgorithm β) : ∀ a : RandomizedAlgorithm α, (a.bind f).run h = (a.run h).bind fun x => (f x).run h
  | .done _ => (PMF.pure_bind _ fun x => (f x).run h).symm
  | .query _ k => run_bind h f (k _)
  | .sample _ k => (congrArg (PMF.bind _) (funext fun d => run_bind h f (k d))).trans (PMF.bind_bind ..).symm
theorem run_copied (h) : ∀ a : RandomizedOracleAlgorithm α, (copied a).run h = a.run h
  | .done _ => rfl
  | .query _ k => run_copied h (k _)
  | .sample _ k => congrArg (PMF.bind _) (funext fun d => run_copied h (k d))
theorem run_then (h) (a : RandomizedOracleAlgorithm α) (f : α → β) : ((copied a).bind fun x => .done (f x)).run h = (a.run h).map f := (run_bind ..).trans (congrArg (PMF.bind · _) (run_copied ..))
theorem run_steps {K X W Y S} (h) (prove : S → X → W → RandomizedAlgorithm (Y × S)) (Z) : ∀ (T : InstanceVerifier X Y) n (v : InstanceView K X Y) σ,
    (T.steps (.sample · .done) (fun σ x => .query x fun a => .done (a, σ)) prove Z n v σ).run h = T.steps (fun _ => PMF.uniformOfFintype _) (fun σ x => PMF.pure (h x, σ)) (fun σ x w => (prove σ x w).run h) Z n v σ
  | .stop, _, _, _ | .requestProof _, 0, _, _ => rfl
  | .query _ k, _, _, _ => (run_steps h prove Z (k _) ..).trans (Eq.symm (PMF.pure_bind ..))
  | .sample _ k, _, _, _ => congrArg (PMF.bind _) (funext fun d => run_steps h prove Z (k d) ..)
  | .requestProof k, n + 1, v, _ => by
    simp only [InstanceVerifier.steps]; cases Z v; · rfl
    exact (run_bind ..).trans (congrArg _ (funext fun _ => run_steps h prove Z (k ..) ..))

def Lift (Q : α → β → Prop) (μ : PMF α) (ν : PMF β) : Prop := ∀ (γ : Type) (f : α → PMF γ) g, (∀ a b, Q a b → f a = g b) → μ.bind f = ν.bind g
theorem Lift.maps {γ : Type} {Q : α → β → Prop} {μ : PMF γ} {f g} (k : ∀ x ∈ μ.support, Q (f x) (g x)) : Lift Q (μ.map f) (μ.map g) := fun _ _ _ e => by
  rw [PMF.bind_map, PMF.bind_map]; exact ProofService.bind_congr_support μ fun x m => by exact e _ _ (k x m)

variable {s : Service I} {limits : Limits I.Mode} {values : Values I D R V} {q k : ℕ} (z : (prover s limits values N).Session q k) (o : Option Hash)
def tree : InstanceVerifier (Call I N D R V) (Answer I) → ℕ → View I N D R V → Posting.Tree I (View I N D R V)
  | .stop, _, v | .requestProof _, 0, v => .stop v
  | .query x next, n, v => let go d := tree (next d) n { v with trace := v.trace ++ [(x, d)] }; o.elim (.query x go) fun h => go (h x)
  | .sample b next, n, v => .sample b fun d => tree (next d) n { v with randomDraws := v.randomDraws ++ [d.val] }
  | .requestProof next, n + 1, v => (z.environment v).elim (.stop v) fun x => let go a := tree (next x.1 a) n { v with proofs := v.proofs ++ [(x.1, a)] }
    match x.1 with
    | .turn name mode _ _ => .nextBatch v ⟨mode, z.secrets name⟩ fun y => go (.inl (y.2.1, y.2.2.map (·.2)))
    | .later t a _ => .askPart t a fun p => go (.inr p)
abbrev calls (v : View I N D R V) := v.proofs.map (·.1)
theorem tree_ok : ∀ T n v q, (o = none → InstanceVerifier.QueryBound T q) → (tree z o T n v).Batches (fun b => limits.admits b.mode (b.members.map (·.1))) ∧
    (tree z o T n v).erase.Bounded q (limits.parts - (calls v).countP (·.named.isNone)) ((calls v).filterMap Call.named).length
  | .stop, _, _, _, _ | .requestProof _, 0, _, _, _ => ⟨trivial, trivial⟩
  | .sample _ k, _, _, _, b => ⟨fun d => (tree_ok (k d) _ _ _ (b · d)).1, fun d => (tree_ok (k d) _ _ _ (b · d)).2⟩
  | .query _ k, _, _, _, b => by
    have ih d := tree_ok (k d); rw [tree]; cases o
    exacts [⟨fun d => (ih d _ _ _ fun _ => (b rfl).2 d).1, (b rfl).1, fun d => (ih d _ _ _ fun _ => (b rfl).2 d).2⟩, ih _ _ _ _ nofun]
  | .requestProof k, n + 1, v, _, b => by
    rw [tree]; rcases e : z.environment v with _ | ⟨x, u⟩; · exact ⟨trivial, trivial⟩
    have f := z.fair _ _ _ e; have ih a := tree_ok (k x a) n { v with proofs := v.proofs ++ [(x, a)] } _ (b · x a)
    cases x
    · exact ⟨⟨f.2.1, fun _ => (ih _).1⟩, fun _ => by simpa [Call.named] using (ih _).2⟩
    · obtain ⟨a, _, c, -⟩ := f
      exact ⟨fun _ => (ih _).1, Nat.sub_pos_of_lt a, (List.getElem?_eq_some_iff.1 c).1, fun _ => by simpa [Call.named, Nat.sub_add_eq] using (ih _).2⟩

variable (limits values) in
/-- Each call was admitted and got an answer of its kind. -/
def Good (P : I.Mode → List ClientRequest → I.BatchFile → Prop) : Call I N D R V × Answer I → Prop
  | (.turn _ mode declared own, .inl answer) => answer.2.length = own.length ∧ ∃ members : List (ClientRequest × Bool), let l := members.map (·.1)
    limits.admits mode l ∧ declared = values.declared mode l ∧ own = values.own mode members ∧ P mode l answer.1
  | (.later .., .inr _) => True
  | _ => False
variable (limits values) in
def Same (P : I.Mode → List ClientRequest → I.BatchFile → Prop) (v : View I N D R V) (u : ServiceView I) : Prop := v.key = (u.commitment, u.published) ∧ v.turns = u.batches ∧ v.laters = u.parts ∧ ∀ x ∈ v.proofs, Good limits values P x
theorem own_fst (m l) : (values.own m l).map (·.1) = Batch.corrupted ⟨m, l⟩ := by
  rw [Values.own, Batch.corrupted, List.map_map]; conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.filter_map, List.map_map]
  rfl

theorem plays (W : World PMF I) {S : Type} {start : PMF (_ × S)} {answer prove P} (Q : List (Call I N D R V) → W.State → S → Prop) (draw : W.draw = fun _ => PMF.uniformOfFintype _)
    (first : Lift (fun a b => (a.1, a.2.1) = b.1 ∧ Q [] a.2.2 b.2) W.start start) (sure : ∀ h ∈ o, ∀ τ x, answer τ x = PMF.pure (h x, τ))
    (query : ∀ l σ τ x, Q l σ τ → Lift (fun a b => a.1 = b.1 ∧ Q l a.2 b.2) (W.query σ x) (answer τ x))
    (batch : ∀ l σ τ name m d own, let x := Call.turn name m d own; let b : Batch _ := ⟨m, z.secrets name⟩; Q l σ τ → (prover s limits values N).Admits z.secrets l x () →
      Lift (fun a c => .inl (a.1.2.1, a.1.2.2.map (·.2)) = c.1 ∧ (a.1.1 = m ∧ a.1.2.2.map (·.1) = b.corrupted ∧ P m (b.members.map (·.1)) a.1.2.1) ∧ Q (l ++ [x]) a.2 c.2) (W.batch σ b) (prove τ x ()))
    (part : ∀ l σ τ t a c, let x := Call.later t a c; Q l σ τ → (prover s limits values N).Admits z.secrets l x () → Lift (fun a c => .inr a.1 = c.1 ∧ Q (l ++ [x]) a.2 c.2) (W.part σ t a) (prove τ x ())) :
    let root c p := tree z o (z.verifier (c, p)) z.proofs { key := (c, p) }; let old := W.experiment (scheduler root) (fun c p => (root c p).erase) limits.batches
    (start.bind fun y => (z.verifier y.1).steps (fun _ => PMF.uniformOfFintype _) answer prove z.environment z.proofs { key := y.1 } y.2) = old.map (back root) ∧
    ∀ u ∈ old.support, Same limits values P (back root u) u ∧ (o = none → (back root u).trace = u.queryLog) := by
  intro root old
  let E (v : View I N D R V) u := Same limits values P v u ∧ (o = none → v.trace = u.queryLog)
  have stop {v u} (i : InStep root u (.stop v)) (e : E v u) : (PMF.pure u).map (fun w => (back root w, E (back root w) w)) = (PMF.pure v).map (·, True) := by
    rw [PMF.pure_map, PMF.pure_map, show back root u = v from congrArg Prod.fst (i [] [] [] []), eq_true e]
  have all (T : InstanceVerifier _ _) : ∀ n v u σ τ r, InStep root u (tree z o T n v) → E v u → Q (calls v) σ τ → ((calls v).filterMap Call.named).length + r = limits.batches →
      (W.steps (scheduler root) (tree z o T n v).erase r u σ).map (fun w => (back root w, E (back root w) w)) = (T.steps (fun _ => PMF.uniformOfFintype _) answer prove z.environment n v τ).map (·, True) := by
    induction T with
    | stop => exact fun _ _ _ _ _ _ i e _ _ => stop i e
    | sample b k ih =>
      intro n v u σ τ r i e c l
      simp only [tree, Tree.erase, World.steps, InstanceVerifier.steps, draw]
      exact (PMF.map_bind ..).trans (Eq.symm ((PMF.map_bind ..).trans (congrArg _ (funext fun d => (ih d _ _ _ _ _ _ (i.sample _) e c l).symm))))
    | query x k ih =>
      intro n v u σ τ r i e c l
      refine Eq.trans ?_ (PMF.map_bind ..).symm
      cases o
      · refine (PMF.map_bind ..).trans (query _ _ _ x c _ _ _ ?_)
        rintro ⟨d, _⟩ ⟨_, _⟩ ⟨⟨⟩, c⟩; exact ih d _ _ _ _ _ _ (i.query _) ⟨e.1, fun _ => congrArg (· ++ _) (e.2 rfl)⟩ c l
      · rw [sure _ rfl, PMF.pure_bind]; exact ih _ _ _ _ _ _ _ i ⟨e.1, nofun⟩ c l
    | requestProof k ih =>
      rintro (_ | n) v u σ τ r i e c l; · exact stop i e
      rw [tree] at i ⊢; rw [InstanceVerifier.steps]
      rcases p : z.environment v with _ | ⟨x, ⟨⟩⟩ <;> rw [p] at i; · exact stop i e
      have f := z.fair _ _ _ p
      refine Eq.trans ?_ (PMF.map_bind ..).symm
      obtain ⟨name, m, d, own⟩ | ⟨t, a, y⟩ := x
      · obtain _ | r := r; · exact absurd f.1 (l ▸ lt_irrefl _)
        simp only [Option.elim, Tree.erase, World.steps, show scheduler root u = some ⟨m, z.secrets name⟩ from congrArg Prod.snd (i [] [] [] [])]
        refine (PMF.map_bind ..).trans (batch _ _ _ name m d own c f _ _ _ ?_)
        rintro ⟨⟨_, file, j⟩, _⟩ ⟨_, _⟩ ⟨⟨⟩, ⟨⟨⟩, a, b⟩, c⟩
        have w : own.map (·.1) = j.map (·.1) := f.2.2.2 ▸ (own_fst ..).trans a.symm
        refine ih _ _ _ _ _ _ _ _ (i.batch _) ⟨⟨e.1.1, ?_, ?_, List.forall_mem_append.2 ⟨e.1.2.2.2, List.forall_mem_singleton.2 ⟨by simpa using (congrArg List.length w).symm, _, f.2.1, f.2.2.1, f.2.2.2, b⟩⟩⟩, e.2⟩ (by simpa [calls] using c) (by simp [Call.named] at l ⊢; omega)
        · rw [← e.1.2.1]; simp [View.turns, w, List.zip_map']
        · rw [← e.1.2.2.1]; simp [View.laters]
      · refine (PMF.map_bind ..).trans (part _ _ _ t a y c f _ _ _ ?_)
        rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟨⟩, c⟩
        refine ih _ _ _ _ _ _ _ _ (i.part _) ⟨⟨e.1.1, ?_, ?_, List.forall_mem_append.2 ⟨e.1.2.2.2, List.forall_mem_singleton.2 trivial⟩⟩, e.2⟩ (by simpa [calls] using c) (by simpa [Call.named] using l)
        · rw [← e.1.2.1]; simp [View.turns]
        · rw [← e.1.2.2.1]; simp [View.laters]
  have e : old.map (fun w => (back root w, E (back root w) w)) = (start.bind fun y => (z.verifier y.1).steps (fun _ => PMF.uniformOfFintype _) answer prove z.environment z.proofs { key := y.1 } y.2).map (·, True) := by
    refine (PMF.map_bind ..).trans (.trans (first _ _ _ ?_) (PMF.map_bind ..).symm)
    rintro ⟨c, p, _⟩ ⟨_, _⟩ ⟨⟨⟩, r⟩; exact all _ _ _ _ _ _ _ (fun _ _ _ _ => rfl) ⟨⟨rfl, rfl, rfl, nofun⟩, fun _ => rfl⟩ r (Nat.zero_add _)
  refine ⟨?_, fun u m => ?_⟩
  · simpa only [PMF.map_comp, Function.comp_def, show ∀ p : PMF (View I N D R V), p.map (fun x => x) = p from PMF.map_id] using (congrArg (PMF.map Prod.fst) e).symm
  · obtain ⟨_, -, y⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨u, m, rfl⟩)
    exact of_eq_true (congrArg Prod.snd y).symm

/-- From states of this kind, each turn's file has the property. -/
structure FilesAt (s : Service I) (P : I.Mode → List ClientRequest → I.BatchFile → Prop) (h : Hash) (K : s.State → Prop) : Prop where
  start : ∀ y ∈ (s.start.run h).support, K y.2.2
  batch : ∀ σ m l, K σ → ∀ y ∈ ((s.batch σ m l).run h).support, P m l y.1 ∧ K y.2.2
  part : ∀ σ t a, K σ → ∀ y ∈ ((s.part σ t a).run h).support, K y.2
def Files (s : Service I) (P : I.Mode → List ClientRequest → I.BatchFile → Prop) : Prop := ∀ h, ∃ K, FilesAt s P h K
theorem Files.any : Files s fun _ _ _ => True := fun _ => ⟨fun _ => True, fun _ _ => trivial, fun _ _ _ _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ _ _ _ => trivial⟩

theorem real {P} (files : Files s P) (h) (sure : ∀ g ∈ o, g = h) : let root c p := tree z o (z.verifier (c, p)) z.proofs { key := (c, p) }
    let old := (s.world.experiment (scheduler root) (fun c p => (root c p).erase) limits.batches).run h
    (z.real ()).run h = old.map (back root) ∧ ∀ u ∈ old.support, Same limits values P (back root u) u := by
  obtain ⟨K, a, b, c⟩ := files h
  have := plays z o (s.world.at h) (start := ((prover s limits values N).start () z.secrets).run h) (answer := fun σ x => PMF.pure (h x, σ)) (prove := fun σ x w => ((prover s limits values N).prove () σ x w).run h) (P := P)
    (fun _ σ τ => τ = (z.secrets, σ) ∧ K σ) (funext fun _ => PMF.bind_pure _) ?_ (fun g m _ _ => sure g m ▸ rfl) ?_ ?_ ?_
  · simp only [← World.experiment_at] at this
    exact ⟨((run_bind ..).trans (congrArg _ (funext fun _ => run_steps ..))).trans this.1, fun u m => (this.2 u m).1⟩
  · erw [run_then, ← PMF.map_id (World.start _)]; exact .maps fun y m => ⟨rfl, rfl, a y m⟩
  · rintro _ σ _ x ⟨rfl, r⟩ _ f g e; exact (PMF.pure_bind ..).trans ((e (h x, σ) (h x, _, σ) ⟨rfl, rfl, r⟩).trans (PMF.pure_bind ..).symm)
  · rintro _ σ _ name m d own _ _ ⟨rfl, r⟩ -
    erw [run_then, show (s.world.at h).batch σ _ = PMF.map _ _ from through_run_bind ..]
    exact .maps fun y u => ⟨by simp only [List.map_map]; rfl, ⟨rfl, by rw [← own_fst (values := values), Values.own]; simp only [List.map_map]; rfl, (b _ _ _ r y u).1⟩, rfl, (b _ _ _ r y u).2⟩
  · rintro _ σ _ t a y _ ⟨rfl, r⟩ -
    erw [run_then, ← PMF.map_id (World.part ..)]; exact .maps fun y u => ⟨rfl, rfl, c _ _ _ r y u⟩
def run (few : o = none → q ≤ limits.queries) : Run I limits := let root c p := tree z o (z.verifier (c, p)) z.proofs { key := (c, p) }
  have ok c p := tree_ok z o (z.verifier (c, p)) z.proofs { key := (c, p) } (o.elim q fun _ => 0) (by rintro rfl; exact z.bounded _)
  ⟨scheduler root, fun c p => (root c p).erase, limits.batches, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2.mono (by cases o; exacts [few rfl, Nat.zero_le _]) le_rfl, le_rfl⟩

/-- **Completeness carries over**, to any number of queries. -/
theorem always {φ ψ P} (old : HoldsInEveryRun s limits φ) (files : Files s P) (step : ∀ h v u, φ h u → Same limits values P v u → ψ h v) : Always (prover s limits values N) ψ := fun h _ _ z v m => by
  obtain ⟨a, b⟩ := real z (some h) files h fun _ e => (Option.some.inj e).symm
  obtain ⟨u, c, rfl⟩ := (PMF.mem_support_map_iff ..).1 (a ▸ m)
  exact step _ _ _ (old (run z (some h) nofun) h u c) (b u c)

/-- How the old simulator's inputs are read off the calls. -/
structure Reading (I : Interface) (D R V A B : Type) where
  now : I.Mode → D → List R → A
  later : I.Mode → D → I.Ask → V → B
variable (S : ServiceSimulator I A B) (g : Reading I D R V A B)
def simulator (count : ℕ) (N : Type) : Simulator I N D R V where
  State := S.State × List (I.Mode × D)
  start := (S.start count).map fun x => ((x.1, x.2.1), x.2.2, [])
  answerQuery σ x := (S.query σ.1 x).map fun y => (y.1, y.2, σ.2)
  simulateProof σ
    | .turn _ m d own => (S.batch σ.1 m (own.map (·.1)) (g.now m d (own.map (·.2)))).map fun y => (.inl (y.1, (own.map (·.1)).zipIdx.map (y.2.1 ·.2)), y.2.2, σ.2 ++ [(m, d)])
    | .later t a c => σ.2[t]?.elim (.pure (.inr none, σ)) fun w => (S.part σ.1 t a (g.later w.1 w.2 a c)).map fun y => (.inr y.1, y.2, σ.2)
def Fits (leak : Batch I.Mode → PMF (A × B)) (values : Values I D R V) (admits : I.Mode → List ClientRequest → Prop) : Prop := ∀ m (members : List (ClientRequest × Bool)), let l := members.map (·.1); let d := values.declared m l
  admits m l → ∃ b, leak ⟨m, members⟩ = .pure (g.now m d ((values.own m members).map (·.2)), b) ∧ ∀ σ t a, S.part σ t a b = S.part σ t a (g.later m d a (values.later m l a))
variable {S g}
/-- **Zero knowledge carries over.** -/
theorem hides {leak ε count} (old : ZeroKnowledgeBy S s leak limits ε) (fits : Fits S g leak values limits.admits) (same : limits.batches = count) : Hides (prover s limits values N) (simulator S g count N) limits.queries ε := by
  refine ⟨fun k z => ?_, fun _ _ _ _ _ _ => rfl⟩
  subst same
  let T := simulator S g limits.batches N
  obtain ⟨near, steady⟩ := old (run z none fun _ => le_rfl)
  have := plays z none (S.world leak limits.batches) (start := T.start) (answer := T.answerQuery) (prove := fun σ x _ => T.simulateProof σ x) (P := fun _ _ _ => True)
    (fun l σ τ => let all (w : N × _) := (z.secrets w.1).map (·.1); τ = (σ.1, (l.filterMap Call.named).map fun w => (w.2, values.declared w.2 (all w))) ∧
      List.Forall₂ (fun w b => ∀ σ t a, S.part σ t a b = S.part σ t a (g.later w.2 (values.declared w.2 (all w)) a (values.later w.2 (all w) a))) (l.filterMap Call.named) σ.2)
    rfl (.maps fun _ _ => ⟨rfl, rfl, .nil⟩) nofun (by rintro _ σ _ x ⟨rfl, r⟩; exact .maps fun _ _ => ⟨rfl, rfl, r⟩) ?_ ?_
  rotate_left
  · rintro l σ _ name m _ _ _ _ ⟨rfl, r⟩ ⟨-, ok, rfl, rfl⟩
    obtain ⟨b, e, c⟩ := fits m _ ok
    simp +zetaDelta only [simulator, own_fst, ServiceSimulator.world, e, bind, PMF.pure_bind]
    exact .maps fun y _ => ⟨by simp only [List.map_map]; rfl, ⟨rfl, by simp [Function.comp_def, List.zipIdx_map_fst], trivial⟩, by simp [Call.named], by simpa [Call.named] using List.rel_append r (.cons (a := (name, m)) c .nil)⟩
  · rintro l ⟨σ, kept⟩ _ t a _ _ ⟨rfl, r⟩ ⟨-, w, e, rfl⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e; have lt' := lt.trans_eq r.length_eq
    simp +zetaDelta only [simulator, ServiceSimulator.world, List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt', Option.map_some, Option.elim]
    erw [r.get lt lt']
    exact .maps fun y _ => ⟨rfl, by simp [Call.named], by simpa [Call.named] using r⟩
  obtain ⟨b, ends⟩ := this
  intro r v
  rw [show v = _ from b]
  refine ⟨iSup_le fun E => (le_of_eq ?_).trans ((le_iSup _ (back (fun c p => tree z none (z.verifier (c, p)) z.proofs { key := (c, p) }) ⁻¹' E)).trans near), fun w m => ?_⟩
  · have a h := (real z none .any h nofun).1
    simp only [r, Statements.Prob, show ∀ h, RandomizedAlgorithm.run h (do z.real (← (Statements.DeterministicAlgorithm.done ()).toRandomized)) = _ from a, PMF.toOuterMeasure_map_apply]; rfl
  · obtain ⟨u, c, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    rw [eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left] at steady
    exact (ends u c).2 rfl ▸ not_not.1 (steady c)
/-- **One simulator makes two provers look alike.** -/
theorem _root_.TwoParty.Hides.lookAlike {Z Z'} {S : Simulator I N D R V} {q ε ε'} (a : Hides Z S q ε) (b : Hides Z' S q ε') : LookAlike Z Z' q (ε + ε') := fun k z z' n v e => by
  have c := (a.1 k z).1; have d := (b.1 k z').1
  have all (T : InstanceVerifier _ _) : ∀ n u σ, T.steps (fun _ => PMF.uniformOfFintype _) S.answerQuery (fun σ x _ => S.simulateProof σ x) z.environment n u σ =
      T.steps (fun _ => PMF.uniformOfFintype _) S.answerQuery (fun σ x _ => S.simulateProof σ x) z'.environment n u σ := by
    induction T with
    | requestProof k ih =>
      rintro (_ | n) u σ; · rfl
      have := e u; simp only [InstanceVerifier.steps, ih]
      revert this; rcases z.environment u with _ | ⟨_, _⟩ <;> rcases z'.environment u with _ | ⟨_, _⟩ <;> rintro ⟨⟩ <;> rfl
    | _ => intros; simp only [InstanceVerifier.steps, *]
  simp only [n, v, all] at c
  exact (Extending.triangle _ _ _).trans (add_le_add c (le_of_eq_of_le (iSup_congr fun _ => max_comm ..) d))
end TwoParty.Carry
