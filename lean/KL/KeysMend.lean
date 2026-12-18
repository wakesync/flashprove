-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysMend.lean: the file of a batch is woven from the file without one commitment's openings, under other first bytes. -/
import KL.KeysWeave
import KL.KeysErased
import KL.KeysToyRun
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride Counted Star Kits Function
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {α : Type} {h : Hash}
/-- The hash function under the names that a statement picks. -/
abbrev under (h : Hash) (c : Bool) (D : Bytes) : Hash := fun y => h (named c D y)
theorem Only.named {ι} (r : Renames First ι) {d : DA α} (k : Only h (¬First ·) d) : d.evaluate (fun y => h (ι y)) = d.evaluate h := by
  have := (Avoids.step k).run (h' := fun y => h (ι y)) fun y n => congrArg h (r.off y n)
  rw [run_step, run_step] at this; exact (PMF.mem_support_pure_iff ..).1 (this ▸ (PMF.mem_support_pure_iff ..).2 rfl)
theorem Avoids.named {ι} (r : Renames First ι) {a : RA α} (k : Avoids h (¬First ·) a) : a.run (fun y => h (ι y)) = a.run h := k.run fun y n => congrArg h (r.off y n)
/-- The names send first states on these two statements to the toy's. -/
def Hits (ι : BitString → BitString) (c : Bool) (M G D : Bytes) : Prop := ∀ cfg u : Bytes, u.length = 66 → ι (first (cfg ++ M ++ u ++ G)) = first (cfg ++ (bif c then M ++ G else G ++ M) ++ u ++ D)
theorem hits {c} {M G D : Bytes} (l : M.length = 96 ∧ G.length = 96 ∧ D.length = 96) : Hits (named c D) c M G D := fun _ _ u => by rw [Keys.named, if_pos l.2.2, renamed_first, moved_at _ _ l.1 u l.2.1]
theorem Only.same {c D} {d : DA α} (k : Only h (¬First ·) d) : d.evaluate (under h c D) = d.evaluate h := by
  have := (Avoids.step k).run (h' := under h c D) fun y n => congrArg h ((names c D).off y n)
  rw [run_step, run_step] at this; exact (PMF.mem_support_pure_iff ..).1 (this ▸ (PMF.mem_support_pure_iff ..).2 rfl)
theorem Avoids.same {c D} {a : RA α} (k : Avoids h (¬First ·) a) : a.run (under h c D) = a.run h := k.run fun y n => congrArg h ((names c D).off y n)
theorem unsealed : Lets' h (¬Seal ·) := by
  have use {u x} (lt : u < 128) (no : u ∉ [6, 23, 24, 26]) : ¬Seal (HashCore.bitsOfBytes (tagged u x)) := fun ⟨v, m, _, e⟩ =>
    no ((HashCore.Hide.Twin2.tagged_use lt (by clear e; revert v; decide) (HashCore.bitsOfBytes_injective e)).1 ▸ m)
  exact ⟨fun b even ⟨_, _, _, e⟩ => HashCore.Hide.Twin2.tagged_even even (HashCore.bitsOfBytes_injective e).symm, fun u m _ => use (by revert u; decide) (by revert u; decide),
    fun _ _ _ _ => use (u := 2) (by decide) (by decide), fun _ u m _ => use (by revert u; decide) (by revert u; decide)⟩
theorem first_open {y} (f : First y) : ¬Seal y := fun ⟨v, m, _, e'⟩ => let ⟨_, e⟩ := f
  absurd ((HashCore.Hide.Twin2.tagged_use (by decide) (by clear e'; revert v; decide) (HashCore.bitsOfBytes_injective (e.symm.trans e'))).1 ▸ m : 2 ∈ _) (by decide)
theorem length_said (a b c d) : ((statementOf a b c d).evaluate h).length = 96 := by simp [statementOf, evaluate_bind, length_digestBytes]
/-- From the 66 bytes of the head on. -/
def mend (before D : Bytes) (g : ℕ) (T : Tree) (word : ℕ → Bytes) (U : Bytes → Rounds ℕ α) (shapes : List (ℕ × TreeShape)) (file : Bytes) : DA (Bytes × Option α) := do
  let r ← weave g T word (U (file.take 2)) (← chain zeros "batch" (before ++ file.take 66 ++ D)) shapes (file.drop 66) 0 []
  pure (file.take 66 ++ r.1, r.2)
theorem few_mend {before D g T word} {U : Bytes → Rounds ℕ α} {shapes file q} (k : ∀ o, Costs (U o) q) : Few (mend before D g T word U shapes file) (q + 1) Any :=
  step (few_chain ..) (fun _ _ => step (few_weave _ _ _ _ _ _ _ (k _)) (fun _ _ => done trivial) le_rfl) (by omega)
theorem mend_open {before D g T word} {U : Bytes → Rounds ℕ α} {shapes file} : Only h (¬Seal ·) (mend before D g T word U shapes file) :=
  have a := chain' (h := h) (ok := (¬Seal ·)) (first_open ⟨_, rfl⟩); a.1.bind ((only_weave unsealed _ _ _ _ _ _ a.2).bind (only_pure _))
theorem mend_write {att : Attempts ℕ α} {U : Bytes → Rounds ℕ α} {given g T shape leaves} (tr : ∀ second, (att second).1.length = 2 ∧ (att second).2.EvenLeaves ∧ Tracks (att second).2 (U (att second).1) given)
    {σ : Salts} (long : ∀ i, i.1 ≠ 0 → (σ i).length = 32) {trees trees' : List (ℕ × Tree)} {shapes : List (ℕ × TreeShape)}
    (built : ∀ name shape leaves, given.lookup name = some (shape, leaves) → ∃ τ : ℕ → Bytes, (∀ i, (τ i).length = 32) ∧ trees.lookup name = some ((shape.build (shape.salted leaves τ)).evaluate h) ∧ (name ≠ g → shapes.lookup name = some shape))
    (same : ∀ name ≠ g, trees'.lookup name = trees.lookup name) (has : given.lookup g = some (shape, leaves) ∧ trees.lookup g = some T)
    (c : Bool) {cfg M G D root : Bytes} {ι} (r : Renames First ι) (hit : Hits ι c M G D) (l : root.length = 32) (retry) :
    let before := cfg ++ (bif c then M else G) ++ (bif c then G else M)
    let whole := ((att.salted σ).write retry "batch" (cfg ++ M ++ · ++ (root ++ zeros ++ G)) trees).evaluate (fun y => h (ι y))
    let cut := ((Attempts.salted (fun second => (att second).map id (erase g)) σ).write retry "batch" (before ++ · ++ (root ++ zeros ++ D)) trees').evaluate h
    whole.1.length = 2 ∧ cut.1 = whole.1 ∧ cut.2.2 = whole.2.2 ∧ (mend before D g T (fun p => (leaves p).2) U shapes (cut.1 ++ root ++ zeros ++ cut.2.1)).evaluate h = (whole.1 ++ root ++ zeros ++ whole.2.1, some whole.2.2.1) := by
  intro before
  have one second : let o := (att second).1; let σ' := (σ ⟨2 + second.toNat, ·⟩); let t := (chain zeros "batch" (before ++ o ++ (root ++ zeros ++ D))).evaluate h
      let whole := (((att second).2.salted σ').run t trees []).evaluate h; let cut := (((erase g (att second).2).salted σ').run t trees' []).evaluate h
      (((att second).2.salted σ').run ((chain zeros "batch" (cfg ++ M ++ o ++ (root ++ zeros ++ G))).evaluate (fun y => h (ι y))) trees []).evaluate (fun y => h (ι y)) = whole ∧
      cut.2 = whole.2 ∧ (mend before D g T (fun p => (leaves p).2) U shapes (o ++ root ++ zeros ++ cut.1)).evaluate h = (o ++ root ++ zeros ++ whole.1, some whole.2.1) := by
    intro o σ' t whole cut
    have u : (o ++ root ++ zeros).length = 66 := by simp [o, (tr second).1, l]
    have e : (chain zeros "batch" (cfg ++ M ++ o ++ (root ++ zeros ++ G))).evaluate (fun y => h (ι y)) = t := by
      have : ι (first (cfg ++ M ++ (o ++ root ++ zeros) ++ G)) = first (before ++ o ++ (root ++ zeros ++ D)) := by
        rw [hit _ _ u]; cases c <;> simp [before]
      exact congrArg (fun y => ({ state := digestBytes (h y) } : Transcript)) ((congrArg (ι <| first ·) (by simp)).trans this)
    have k := weave_run (h := h) (tr second).2.2 σ' (fun i => long _ (by simp)) built same has t
    refine ⟨by rw [e]; exact Only.named r (lets.1.run _ ((tr second).2.1.salted _) _ _ _ ⟨_, rfl⟩), k.1, ?_⟩
    simp only [mend, evaluate_bind, evaluate_pure, List.take_left' u, List.drop_left' u]
    rw [show (o ++ root ++ zeros ++ cut.1).take 2 = o by rw [List.append_assoc, List.append_assoc]; exact List.take_left' (tr second).1, show before ++ (o ++ root ++ zeros) ++ D = before ++ o ++ (root ++ zeros ++ D) by simp, k.2]
  simp only [Attempts.write, Attempts.salted, evaluate_bind, evaluate_pure, Prod.map, id]
  obtain ⟨a, b, d⟩ := one false; obtain ⟨a', b', d'⟩ := one true
  erw [a, b]
  split <;> simp only [evaluate_bind, evaluate_pure]
  · erw [a']; exact ⟨(tr true).1, trivial, b', d'⟩
  exact ⟨(tr false).1, trivial, b, d⟩
theorem merge_list (n l : ℕ) (P : ℕ → Prop) : ((lawOf (drawList n l)).bind fun a => (lawOf (drawList n l)).map fun b i => if P i then b i else a i) = lawOf (drawList n l) := by
  have key : ∀ (u : List ℕ) (P : ℕ → Prop), let μ := (lawOf (u.mapM fun _ => drawBytes l)).map fun d i => d.getD i []; (μ.bind fun a => μ.map fun b i => if P i then b i else a i) = μ := fun u => by
    induction u with
    | nil => intro P; simp [PMF.pure_map, drawn_pure]
    | cons x u ih =>
      intro P μ
      have e : μ = (lawOf (drawBytes l)).bind fun d => ((lawOf (u.mapM fun _ => drawBytes l)).map fun d i => d.getD i []).map fun f i => i.casesOn d f := by
        simp only [μ, List.mapM_cons, drawn_bind, drawn_pure, PMF.map_bind, PMF.pure_map, PMF.map_comp]
        exact congrArg _ (funext fun d => congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure (funext fun i => by cases i <;> rfl)))
      have := ih fun i => P (i + 1); dsimp only at this
      generalize PMF.map _ (lawOf _) = ν at e this
      rw [e]; conv_rhs => rw [← this]
      simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind]
      have cut (d d' : Bytes) (a b : ℕ → Bytes) : (fun i => if P i then (Nat.rec d' (fun n _ => b n) i : Bytes) else Nat.rec d (fun n _ => a n) i) = fun i => Nat.rec (if P 0 then d' else d) (fun n _ => if P (n + 1) then b n else a n) i :=
        funext fun i => by cases i <;> rfl
      simp only [cut]
      by_cases z : P 0 <;> simp only [z, if_true, if_false, PMF.bind_const]
      exact PMF.bind_comm ..
  have e : lawOf (drawList n l) = _ := (drawn_bind ..).trans (by simp only [drawn_pure]; rfl)
  rw [e]; exact key _ P
end FlashProve.Compiler.Keys
