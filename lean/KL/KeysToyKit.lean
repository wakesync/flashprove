-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysToyKit.lean: a world read under other names, two tables of salts for one, and counts of queries. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.KitsToyRun
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits Function
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch

/-! ## A world under other names -/
structure Renaming (I J : Interface) where
  mode : J.Mode → I.Mode
  published : Commitment → I.Published → J.Published
  file : I.BatchFile → J.BatchFile
  package : I.Package → J.Package
  ask : J.Ask → I.Ask
  part : I.Part → J.Part
namespace Renaming
variable {I J : Interface} (ρ : Renaming I J)
def shown (b : Batch J.Mode) (y : Shown I) : Shown J := (b.mode, ρ.file y.2.1, y.2.2.map (Prod.map id ρ.package))
def world (W : World RandomizedOracleAlgorithm I) : World RandomizedOracleAlgorithm J :=
  ⟨W.State, W.start.bind fun s => .done (s.1, ρ.published s.1 s.2.1, s.2.2), W.draw, W.query, fun σ b => (W.batch σ ⟨ρ.mode b.mode, b.members⟩).bind fun y => .done (ρ.shown b y.1, y.2),
    fun σ i a => (W.part σ i (ρ.ask a)).bind fun y => .done (y.1.map ρ.part, y.2)⟩
variable (sched : ServiceView J → Option (Batch J.Mode))
def tree : Adversary J → ℕ → ServiceView J → Posting.Tree I (ServiceView J)
  | .stop, _, v | .nextBatch _, 0, v => .stop v
  | .query x next, κ, v => .query x fun d => tree (next d) κ { v with queryLog := v.queryLog ++ [(x, d)] }
  | .sample b next, κ, v => .sample b fun d => tree (next d) κ { v with randomSamples := v.randomSamples ++ [d.val] }
  | .nextBatch next, κ + 1, v => (sched v).elim (.stop v) fun b => .nextBatch v ⟨ρ.mode b.mode, b.members⟩ fun y => tree (next (ρ.shown b y)) κ { v with batches := v.batches ++ [ρ.shown b y] }
  | .askPart t a next, κ, v => .askPart t (ρ.ask a) fun p => tree (next (p.map ρ.part)) κ { v with parts := v.parts ++ [(t, a, p.map ρ.part)] }
theorem tree_out (W) : ∀ (D : Adversary J) κ v s, (ρ.tree sched D κ v).out W κ s = (ρ.world W).steps sched D κ v s
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => by simp only [tree]; rfl
  | .sample _ next, κ, _, _ => by rw [tree, World.steps]; exact congrArg _ (funext fun i => tree_out W (next i) κ ..)
  | .query x next, κ, _, _ => by rw [tree, World.steps]; exact congrArg _ (funext fun i => tree_out W (next _) κ ..)
  | .nextBatch next, κ + 1, v, s => by
    rw [tree, World.steps]
    obtain _ | x := sched v; · rfl
    exact Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (tree_out W (next _) κ ..).symm)))
  | .askPart t x next, κ, v, s => by rw [tree, World.steps]; exact Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (tree_out W (next _) κ ..).symm)))
theorem tree_ok {ok : Batch I.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, ok ⟨ρ.mode b.mode, b.members⟩) : ∀ (D : Adversary J) κ v q p s, D.Bounded q p s →
    (ρ.tree sched D κ v).Batches ok ∧ (ρ.tree sched D κ v).erase.Bounded q p s
  | .stop, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _ => by simp only [tree]; exact ⟨trivial, trivial⟩
  | .sample _ next, κ, _, _, _, _, b => have ih d v := tree_ok fits (next d) κ v _ _ _ (b d); ⟨fun d => (ih ..).1, fun d => (ih ..).2⟩
  | .query x next, κ, _, _, _, _, b => have ih d v := tree_ok fits (next d) κ v _ _ _ (b.2 d); ⟨fun d => (ih ..).1, b.1, fun d => (ih ..).2⟩
  | .askPart t a next, κ, _, _, _, _, b => have ih d v := tree_ok fits (next d) κ v _ _ _ (b.2.2 d); ⟨fun d => (ih ..).1, b.1, b.2.1, fun d => (ih ..).2⟩
  | .nextBatch next, κ + 1, v, _, _, _, b => by
    rw [tree]
    cases e : sched v; · exact ⟨trivial, trivial⟩
    have ih d v := tree_ok fits (next d) κ v _ _ _ (b d)
    exact ⟨⟨fits v _ e, fun _ => (ih ..).1⟩, fun _ => (ih ..).2⟩
theorem near {W W' : World RandomizedOracleAlgorithm I} {admits admits' b q p ε} (near : W.Near W' ⟨admits, b, q, p⟩ ε) (fits : ∀ m l, admits' m l → admits (ρ.mode m) l) : Below (ρ.world W) (ρ.world W') ⟨admits', b, q, p⟩ ε := fun run E => by
  have out (W) : (W.start.bind fun s => (ρ.tree run.scheduler (run.adversary s.1 (ρ.published s.1 s.2.1)) run.batchCount { commitment := s.1, published := ρ.published s.1 s.2.1 }).out W run.batchCount s.2.2) =
      (ρ.world W).experiment run.scheduler run.adversary run.batchCount := (congrArg _ (funext fun s => ρ.tree_out ..)).trans (by symm; exact Ride.assoc ..)
  rw [← out, ← out]
  exact tree_near near (fun c x => ρ.tree run.scheduler (run.adversary c (ρ.published c x)) run.batchCount { commitment := c, published := ρ.published c x }) run.few
    (fun c x => ρ.tree_ok _ (fun v b m => fits _ _ (run.fits v b m)) _ _ _ _ _ _ (run.bounded ..)) E
end Renaming

/-! ## Salts -/
def overlay (ix : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (v σ : Salts) : Salts := l.foldr (fun κ τ => update τ (ix κ) (v κ)) σ
theorem over_at {ix} (inj : Injective ix) (v σ κ) : ∀ l, overlay ix l v σ (ix κ) = if κ ∈ l then v κ else σ (ix κ)
  | [] => by simp [overlay]
  | a :: l => by
    have := over_at inj v σ κ l
    by_cases e : κ = a
    · simp [overlay, e]
    · simpa [overlay, e, update_of_ne (inj.ne e)] using this
theorem over_off {ix v σ i} (off : ∀ κ, ix κ ≠ i) : ∀ l, overlay ix l v σ i = σ i
  | [] => rfl
  | a :: l => (update_of_ne (off a).symm ..).trans (over_off off l)
theorem over_law {ix L} : ∀ {l}, l.Nodup → (∀ κ ∈ l, ix κ ∈ L) → tableOver (fun _ => 32) L = (tableOver (fun _ => 32) L).bind fun σ => (tableOver (fun _ => 32) l).map (overlay ix l · σ)
  | [], _, _ => by simp only [tableOver, PMF.pure_map]; exact (PMF.bind_pure _).symm
  | a :: l, ν, μ => by
    have same (v : Salts) (x σ) : overlay ix (a :: l) (update v a x) σ = update (overlay ix l v σ) (ix a) x := by
      rw [overlay, List.foldr_cons, update_self]; congr 1
      exact List.foldr_ext _ _ _ fun κ y τ => by rw [update_of_ne (ne_of_mem_of_not_mem y (List.nodup_cons.1 ν).1)]
    conv_lhs => rw [tableOver_fresh (μ a (.head _)), over_law (ix := ix) ν.of_cons fun κ y => μ κ (.tail _ y)]
    simp only [tableOver, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def, same]
theorem table_off {length i} : ∀ {l σ}, σ ∈ (tableOver length l).support → i ∉ l → σ i = littleEndian (length i) 0
  | [], _, μ, _ => by obtain rfl := (PMF.mem_support_pure_iff ..).1 μ; rfl
  | a :: l, _, μ, ν => by
    obtain ⟨_, u, m⟩ := (PMF.mem_support_bind_iff ..).1 μ; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    rw [update_of_ne (List.ne_of_not_mem_cons ν)]; exact table_off u (List.not_mem_of_not_mem_cons ν)
def Low (σ σ' : Salts) : Prop := ∀ g < 4, ∀ i, σ (g, i) = σ' (g, i)
/-- Two tables are as the halves of one. -/
theorem halves (trees leaves) : ∃ (μ : PMF (Salts × Salts × Salts)), (saltLaw trees leaves 32).bind (fun σ => (saltLaw trees leaves 32).map (σ, ·)) = μ.map (fun x => (x.1, x.2.1)) ∧ saltLaw trees leaves 32 = μ.map (·.2.2) ∧
    ∀ x ∈ μ.support, Low x.1 x.2.2 ∧ Low x.2.1 (KL.upper x.2.2) := by
  let l := List.range 4 ×ˢ List.range trees ×ˢ List.range leaves; let up (κ : ℕ × ℕ × ℕ) := (4 + κ.1, κ.2)
  let S := tableOver (fun _ => 32) (List.range 8 ×ˢ List.range trees ×ˢ List.range leaves); let V := tableOver (fun _ => 32) l
  have e : saltLaw trees leaves 32 = S := by simp only [saltLaw, ite_self, S]
  have nodup : l.Nodup := List.nodup_range.product (List.nodup_range.product List.nodup_range)
  have mem {g i} : (g, i) ∈ l ↔ g < 4 ∧ i.1 < trees ∧ i.2 < leaves := by obtain ⟨_, _⟩ := i; simp [l]
  have a : S = S.bind fun σ => V.map (overlay id l · σ) := over_law nodup fun κ m => mem_indices (by have := mem.1 m; omega) (mem.1 m).2.1 (mem.1 m).2.2
  have b : S = S.bind fun σ => V.map (overlay up l · σ) := over_law nodup fun κ m => mem_indices (by have := mem.1 m; omega) (mem.1 m).2.1 (mem.1 m).2.2
  refine ⟨S.bind fun σ => S.bind fun σ' => V.map fun v => (σ, overlay id l v σ', overlay up l v σ), ?_, ?_, fun x m => ?_⟩
  · rw [e, PMF.map_bind]; refine congrArg _ (funext fun σ => ?_)
    conv_lhs => rw [a]
    simp only [PMF.map_bind, PMF.map_comp, comp_def]
  · rw [e]; simp only [PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]; exact b
  obtain ⟨σ, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨σ', u', m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine ⟨fun g lt i => (over_off (fun κ e => by have := congrArg Prod.fst e; simp only [up] at this; omega) l).symm, fun g lt i => (over_at injective_id v σ' (g, i) l).trans (.trans ?_ (over_at (ix := up) (fun _ _ e => by
    simp only [up, Prod.mk.injEq] at e; exact Prod.ext (by omega) e.2) v σ (g, i) l).symm)⟩
  split; · rfl
  rename_i out
  have off n : (n, i) ∉ List.range 8 ×ˢ List.range trees ×ˢ List.range leaves := fun m => out (mem.2 ⟨lt, by obtain ⟨_, _⟩ := i; simp at m; exact m.2⟩)
  exact (table_off u' (off _)).trans (table_off u (off _)).symm
theorem Low.release {N X : Type} [DecidableEq N] {P : Committed N X} {σ σ'} (e : Low σ σ') (s) (q : P.Prover) : P.salted.release s (q.salted σ) = P.salted.release s (q.salted σ') := by
  have a : ∀ n, (fun p => σ (0, 0, p)) = (fun p => σ' (0, 0, p)) ∧ (fun p => σ (1, n, p)) = fun p => σ' (1, n, p) := fun n => ⟨funext fun _ => e _ (by omega) _, funext fun _ => e _ (by omega) _⟩
  have b (A : Attempts N (Bytes × (ℕ → Bytes))) : A.salted σ = A.salted σ' := funext fun c => congrArg (fun τ => ((A c).1, (A c).2.salted τ)) (funext fun _ => e _ (by cases c <;> simp) _)
  let F (u : ℕ → Bytes) (v : ℕ → ℕ → Bytes) (w : Bytes) (A : Bytes → Bytes → Attempts N (Bytes × (ℕ → Bytes))) := Committed.release (part := { P with
      Randomness := Unit, leaf := fun s x _ => P.anchor.2.salted (P.leaf s x q.randomness) u, answer := fun s x _ z => (w, (P.answer s x q.randomness z).2) }) s ⟨q.secret, (), fun s c => P.copy.2.salted (q.copy s c) (v c), fun _ => A⟩
  have one τ : P.salted.release s (q.salted τ) = F (τ ⟨0, 0, ·⟩) (τ ⟨1, ·, ·⟩) (τ (0, 1, 0)) fun y z => (q.attempts s y z).salted τ := rfl
  rw [one, one, (a 0).1, funext fun n => (a n).2, e 0 (by omega) (1, 0), funext₂ fun y z => b (q.attempts s y z)]

/-! ## Counts -/
section
variable {α β : Type}
theorem few_same {R : α → β → Prop} {x y} (h : SameQueries R x y) : ∀ {n}, Few x n Any → Few y n Any := by
  induction h with
  | done => exact fun _ => trivial
  | query _ ih => exact fun κ => ⟨κ.1, fun d => ih d (κ.2 d)⟩
theorem few_rest {f : α → DA β} {Q} : ∀ {x : DA α} {q : ℕ}, FewAlg (x.bind f) q Q → ∃ a, FewAlg (f a) q Q
  | .done a, _, b => ⟨a, b⟩
  | .query _ _, _, b => (few_rest (b.2 default)).imp fun _ κ => κ.mono (fun _ => id) (Nat.sub_le ..)
theorem few_build {shape : TreeShape} (salted : shape.rule.saltLength ≠ 0) {leaves n} (κ : Few (shape.build leaves) n Any) (leaves') : Few (shape.build leaves') n Any := by
  refine few_same (R := fun _ _ => True) ((SameQueries.mapM (Q := Eq) (R := Eq) (fun place _ e => ?_) (List.forall₂_refl _)).bind fun digests _ e => ?_) κ
  · revert salted; cases shape.rule
    exacts [fun _ => .hash _ _, (absurd rfl ·), (absurd rfl ·)]
  · obtain rfl := List.forall₂_eq_eq_eq ▸ e
    dsimp only
    split
    exacts [.same fun _ => .same fun _ => .done trivial, .same fun _ => .done trivial]
/-- All paths end in Q. -/
def Ends (Q : α → Prop) : DA α → Prop | .done a => Q a | .query _ κ => ∀ d, Ends Q (κ d)
theorem Ends.bind {Q : β → Prop} {f : α → DA β} (κ : ∀ a, Ends Q (f a)) : ∀ x : DA α, Ends Q (x >>= f)
  | .done a => κ a
  | .query _ ν => fun d => Ends.bind κ (ν d)
theorem Ends.few {Q : α → Prop} : ∀ {x : DA α} {n}, Ends Q x → Few x n Any → Few x n Q
  | .done _, _, κ, _ => κ
  | .query _ _, _, κ, b => ⟨b.1, fun d => (κ d).few (b.2 d)⟩
variable {N X : Type} [DecidableEq N] {P : Committed N X} {s} {q : P.Prover} {n : ℕ} (κ : Few (P.release s q) n Any)
include κ
theorem few_stated : Few (P.release s q) n fun r => ∀ c, Few (r.statement c) 2 Any :=
  Ends.few (.bind (fun _ => .bind (fun _ => .bind (fun _ => .bind (fun _ => .bind (fun _ => .bind (fun _ => .bind (fun _ => .bind (fun _ => .bind
    (by rintro ⟨_, _, ⟨_, _⟩, _⟩ _; exact ⟨two_pos, fun _ => ⟨one_pos, fun _ => trivial⟩⟩) _) _) _) _) _) _) _) _) _) κ
theorem few_trees (plain : Plain P) : ∀ shape ∈ [P.anchor.2, P.copy.2], ∀ leaves, Few (shape.build leaves) n Any := by
  obtain ⟨_, rest⟩ := few_rest κ
  have := few_of_then rest
  simp only [plain.2.2.2, List.range_one, List.mapM_cons] at this
  exact List.forall_mem_cons.2 ⟨few_build plain.1 (few_of_then κ), List.forall_mem_singleton.2 (few_build plain.2.1 (few_of_then this))⟩
end
theorem always_play {N α : Type} [DecidableEq N] {p : α → Prop} (τ given) : ∀ (s : Strategy N α) moves sent, s.Always p → p (s.play τ given moves sent).result
  | .done _, _, _, κ => κ
  | .message _ s, _, _, κ | .oracle _ _ _ s, _, _, κ | .answer _ _ _ s, _, _, κ => always_play τ given s _ _ κ
  | .coins _ s, _, _, κ | .draw _ s, _, _, κ => always_play τ given (s _) _ _ (κ _ ⟨by simp [Strategy.play.values], by simp [Strategy.play.values, length_digestBytes]⟩)
  | .work _ s, _, _, κ => always_play τ given (s _) _ _ (κ _)
end FlashProve.Compiler.Keys
