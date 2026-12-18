-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsDraw.lean: draws may be made ahead; answers to bit checks as one list. -/
import KL.Kits
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Star Function
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {h : Hash}
theorem each_sub {N} {α : Fin N → Type} (D : ∀ e, RA (α e)) : ∀ {n} (ι : Fin n → Fin N), Injective ι → ((each D).run h).map (fun f i => f (ι i)) = (each fun i => D (ι i)).run h
  | 0, _, _ => (congrArg (PMF.map · _) (funext fun _ => funext finZeroElim)).trans (PMF.map_const ..)
  | n + 1, ι, inj => by
    rw [run_each, ← each_sub D (fun i => ι i.succ) (inj.comp (Fin.succ_injective _))]
    conv_lhs => rw [each_first (g := D) (ι 0) fun _ _ => rfl, PMF.map_bind]
    refine congrArg _ (funext fun a => (PMF.map_comp ..).trans ((congrArg (PMF.map · _) (funext fun f => funext (Fin.cases (update_self ..) fun i => ?_))).trans (PMF.map_comp ..).symm))
    exact update_of_ne (inj.ne (Fin.succ_ne_zero i)) ..
def mix {N} {α : Fin N → Type} (U : Fin N → Prop) (g f : ∀ e, α e) : ∀ e, α e := fun e => if U e then g e else f e
theorem each_mix : ∀ {N} {α : Fin N → Type} (D : ∀ e, RA (α e)) (U), (((each D).run h).bind fun g => ((each D).run h).map (mix U g)) = (each D).run h
  | 0, _, _, _ => (PMF.pure_bind ..).trans ((PMF.pure_map ..).trans (congrArg PMF.pure (funext finZeroElim)))
  | N + 1, α, D, U => by
    have e (a b : α 0) (g f : ∀ i : Fin N, α i.succ) : mix U (Fin.cons a g) (Fin.cons b f) = Fin.cons (if U 0 then a else b) (mix (fun i => U i.succ) g f) := funext (Fin.cases rfl fun _ => rfl)
    rw [run_each]
    conv_rhs => rw [← each_mix (fun i => D i.succ) fun i => U i.succ]
    simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, e]
    by_cases u : U 0 <;> simp only [u, if_true, if_false, PMF.bind_const]
    exact PMF.bind_comm ..
/-- **Draws ahead**: a turn reads none of them, or one that wasn't used. -/
theorem ahead {I : Interface} {N} {α : Fin N → Type} (D : ∀ e, RA (α e)) (S : Service I) (turn : (∀ e, α e) → S.State → I.Mode → List ClientRequest → RA (I.BatchFile × (ℕ → I.Package) × S.State)) (U : S.State → Fin N → Prop)
    (batch : ∀ σ m l, ((∀ f, turn f σ m l = S.batch σ m l) ∧ ∀ y ∈ ((S.batch σ m l).run h).support, U y.2.2 = U σ) ∨ ∃ e, ∃ k : α e → _, ¬U σ e ∧ (S.batch σ m l).run h = ((D e).run h).map k ∧
      (∀ f, (turn f σ m l).run h = PMF.pure (k (f e))) ∧ ∀ a, U (k a).2.2 = fun e' => e' = e ∨ U σ e')
    (part : ∀ σ t a, ∀ y ∈ ((S.part σ t a).run h).support, U y.2 = U σ) (sched) : ∀ (A : Adversary I) n v σ g,
    (S.world.steps sched A n v σ).run h = ((each D).run h).bind fun f => (({ S with batch := turn (mix (U σ) g f) } : Service I).world.steps sched A n v σ).run h
  | .stop, _, _, _, _ | .nextBatch _, 0, _, _, _ => (PMF.bind_const ..).symm
  | .query x next, n, _, _, g => ahead D S turn U batch part sched (next (h x)) n _ _ g
  | .sample b next, n, _, _, g => (congrArg (PMF.bind _) (funext fun i => ahead D S turn U batch part sched (next i) n _ _ g)).trans (PMF.bind_comm ..)
  | .askPart t a next, n, _, σ, g => by
    refine (Ride.run_bind ..).trans (Eq.trans ((bind_on fun y m => ?_).trans (PMF.bind_comm ..)) (congrArg _ (funext fun f => (Ride.run_bind ..).symm)))
    exact part σ t a y m ▸ ahead D S turn U batch part sched (next _) n _ _ g
  | .nextBatch next, n + 1, v, σ, g => by
    simp only [World.steps]
    cases sched v with
    | none => exact (PMF.bind_const ..).symm
    | some b =>
      have ih y v σ := ahead D S turn U batch part sched (next y) n v σ
      simp only [Service.world, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind] at ih ⊢
      obtain ⟨same, keeps⟩ | ⟨e, k, new, a, c, d⟩ := batch σ b.mode (b.members.map (·.1))
      · simp only [same]
        exact (bind_on fun y m => keeps y m ▸ ih _ _ _ g).trans (PMF.bind_comm ..)
      simp only [a, c, PMF.pure_bind, PMF.bind_map, comp_def]
      conv_rhs => rw [each_first (g := D) e fun _ _ => rfl]
      simp only [PMF.bind_bind, PMF.bind_map, comp_def]
      refine congrArg _ (funext fun x => (ih _ _ _ (update g e x)).trans (congrArg _ (funext fun f => ?_)))
      have : mix (U σ) g (update f e x) = mix (U (k x).2.2) (update g e x) f := funext fun e' => by
        rw [d]; by_cases u : e' = e
        · subst u; simp [mix, new]
        · simp [mix, u]
      rw [show mix (U σ) g (update f e x) e = x by simp [mix, new], this]
variable {ι A : Type} [BEq ι] [LawfulBEq ι] [DecidableEq ι]
/-- Services side by side answer the ask for a turn from this list. -/
def Answers (who : List ι) (T : ι → List Served) (a : ι → List A) (L : List (Option A)) : Prop := (L.length = who.length ∧ ∀ i, (T i).length = who.count i ∧ (T i).count .batch = (a i).length) ∧
  ∀ t, (who[t]?.bind fun i => look (T i) (a i) ((who.take t).count i)) = L[t]?.join
theorem count_less {who : List ι} {t i} (e : who[t]? = some i) : (who.take t).count i < who.count i := by
  obtain ⟨lt, m⟩ := List.getElem?_eq_some_iff.1 e
  conv_rhs => rw [← List.take_append_drop t who, List.drop_eq_getElem_cons lt, m]
  simp
theorem Answers.push {who : List ι} {T T' a a'} {L : List (Option A)} (k : Answers who T a L) {i s o} (is : s = .batch ↔ o.isSome) (own : T' i = T i ++ [s] ∧ a' i = a i ++ o.toList) (rest : ∀ j ≠ i, T' j = T j ∧ a' j = a j) :
    Answers (who ++ [i]) T' a' (L ++ [o]) := by
  obtain ⟨⟨u, v⟩, w⟩ := k
  refine ⟨⟨by simp [u], fun j => ?_⟩, fun t => ?_⟩
  · by_cases e : j = i
    · subst e; cases o <;> simp_all
    · simp [rest j e, v, Ne.symm e]
  obtain lt | rfl | lt := lt_trichotomy t who.length
  · rw [List.getElem?_append_left lt, List.getElem?_append_left (u ▸ lt), List.take_append_of_le_length lt.le, ← w]
    refine Option.bind_congr fun j m => ?_
    by_cases e : j = i; swap; · rw [(rest j e).1, (rest j e).2]
    subst e; rw [own.1, own.2]
    by_cases c : (T j)[(who.take t).count j]? = some .batch; · exact look_old (v j).2 c
    simp only [look, batchAt, List.getElem?_append_left ((v j).1 ▸ count_less m), if_neg c, Option.bind_none]
  · rw [List.getElem?_concat_length, ← u, List.getElem?_concat_length, u, List.take_left' rfl, Option.bind_some, own.1, own.2, ← (v i).1]
    cases o <;> simp_all [look, batchAt]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl
/-- The place of a turn among those that were passed on. -/
def placed (log : List Bool) (t : ℕ) : Option ℕ := if log[t]? = some true then some ((log.take t).count true) else none
theorem placed_at : ∀ (L : List (Option A)) t, ((placed (L.map (·.isSome)) t).bind fun u => (L.filter (·.isSome))[u]?.join) = L[t]?.join
  | [], _ | none :: _, 0 | some _ :: _, 0 => by simp [placed]
  | none :: L, t + 1 | some _ :: L, t + 1 => by
    have := placed_at L t
    simp only [placed, List.map_cons, List.getElem?_cons_succ, List.take_succ_cons] at this ⊢
    rw [← this]; split <;> simp
end FlashProve.Compiler.Kits
