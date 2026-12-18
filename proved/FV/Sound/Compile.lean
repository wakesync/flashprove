-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The listing that compile writes computes the outputs that the monad's run names. -/
import FV.Lower.Compile
namespace FV.Low.Encode

/-- A task's slots after a step. -/
noncomputable def Step.run (n : ℕ) (shared μ : Values) (s : Step) : Values := fun k =>
  if k ∈ s.frees then .none else if k = s.result then s.instr.eval fun j => if j < n then μ j else shared (j - n) else μ k
noncomputable def Task.own (shared : Values) (t : Task) : Values := t.steps.foldl (Step.run t.size shared) fun _ => .none
def given (next : Values) (t : Values × ℕ × List ℕ) : Values := (t.2.2.zipIdx t.2.1).foldl (fun g q k => if k = q.1 then t.1 q.2 else g k) next
noncomputable def after (shared : Values) (stage : List Task) : Values := stage.foldl (fun g t => given g (t.own shared, t.first, t.onto)) shared
noncomputable def Listing.eval (l : Listing) (inputs : List Val) : List Val := l.outputs.map (l.stages.foldl after (inputs.getD · .none))

/-- The slots μ hold these registers of ν. -/
def Holding.Right (h : Holding) (μ ν : Values) : Prop := ∀ k r, h[k]? = some (some r) → μ k = ν r

variable {d : Draft} {n : ℕ} {g h h' : Holding} {γ μ ν : Values}

theorem Holding.Right.get (right : h.Right μ ν) {k r} (x : h.getD k none = some r) : μ k = ν r := by
  refine right k r ?_
  rw [Array.getD_eq_getD_getElem?] at x
  cases g : h[k]? <;> simp_all

theorem Holding.Right.has (right : h.Right μ ν) (shared : g.Right γ ν) {slots rs} (e : h.has n g slots rs) :
    slots.map (fun j => if j < n then μ j else γ (j - n)) = rs.map ν := by
  rw [Holding.has, decide_eq_true_eq] at e
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at e ⊢
  refine e.imp fun k r x => ?_
  split_ifs at x ⊢; exacts [right.get x, shared.get x]

theorem Holding.freed {k r} : ∀ {frees : List ℕ} {h : Holding}, (frees.foldl (·.setIfInBounds · none) h)[k]? = some (some r) → k ∉ frees ∧ h[k]? = some (some r)
  | [], _, e => ⟨List.not_mem_nil, e⟩
  | _ :: _, _, e => by have := freed (List.foldl_cons .. ▸ e); grind

theorem Holding.Right.after (right : h.Right μ ν) (shared : g.Right γ ν) (sat : d.Sat ν) {s} (e : Holding.after d n g h s = some h') : h'.Right (s.run n γ μ) ν := by
  unfold Holding.after at e
  split at e; cases e
  rename_i i origin
  split_ifs at e with same; cases e
  intro k r held
  obtain ⟨kept, held⟩ := Holding.freed held
  rw [Step.run, if_neg kept]
  split_ifs with result
  · obtain rfl : r = d.inputs + s.origin := by grind
    rw [sat _ _ origin, same.1]
    exact congrArg (i.group.eval i.code · i.words) (right.has shared same.2)
  · exact right k r (by grind)

theorem Holding.Right.fold {α : Type} {f : Holding → α → Option Holding} {F : Values → α → Values}
    (next : ∀ ⦃h μ a h'⦄, h.Right μ ν → f h a = some h' → h'.Right (F μ a) ν) :
    ∀ {l : List α} {h : Holding} {μ}, h.Right μ ν → l.foldlM f h = some h' → h'.Right (l.foldl F μ) ν
  | [], _, _, right, e => by cases e; exact right
  | _ :: _, _, _, right, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.1 e
    rw [List.foldl_cons]; exact Right.fold next (next right first) rest

theorem Holding.Right.task (right : h.Right μ ν) (shared : g.Right γ ν) (sat : d.Sat ν) {t} (e : Holding.task d g h t = some h') :
    h'.Right (given μ (t.own γ, t.first, t.onto)) ν := by
  obtain ⟨_, steps, gives⟩ := Option.bind_eq_some_iff.1 e
  have own := Right.fold (fun _ _ s _ r => r.after shared sat (s := s)) (by grind [Right] : Right (.replicate t.size none) (fun _ => .none) ν) steps
  refine Right.fold (fun _ _ _ _ old e k r held => ?_) right gives
  cases e
  split_ifs; exacts [own.get (by grind), old k r (by grind)]

theorem Listing.eval_eq {l : Listing} {outputs} (follows : l.follows d outputs) (sat : d.Sat ν) {inputs : List Val}
    (same : ∀ k < l.inputs, ν k = inputs.getD k .none) : l.eval inputs = outputs.map ν := by
  obtain ⟨_, stages, has⟩ := (Option.any_eq_true ..).1 follows
  refine Holding.Right.has (μ := ν) (by simp [Holding.Right]) (.fold (F := after) (fun _ _ _ _ g => .fold (fun _ _ t _ h => h.task g sat (t := t)) g) (fun k r e => ?_) stages) has
  obtain ⟨-, lt, rfl⟩ : k < l.inputs + l.spare ∧ k < l.inputs ∧ k = r := by simpa [Array.getElem?_ofFn] using e
  exact (same k lt).symm

/-- A draft's equations have a solution, on any inputs. -/
theorem exists_values (h : ordered d) (μ : Values) : ∃ ν : Values, (∀ k < d.inputs, ν k = μ k) ∧ d.Sat ν := by
  have earlier {k : ℕ} {i : Instr} (e : d.code[k]? = some i) : ∀ r ∈ i.args, r < d.inputs + k := by
    simpa using Array.all_eq_true'.1 h (i, k) (Array.mk_mem_zipIdx_iff_getElem?.2 e)
  have (n : ℕ) : ∃ ν : Values, (∀ k < d.inputs, ν k = μ k) ∧ ∀ k < n, ∀ i, d.code[k]? = some i → ν (d.inputs + k) = i.eval ν := by
    induction n with
    | zero => exact ⟨μ, fun _ _ => rfl, nofun⟩
    | succ n ih =>
      obtain ⟨ν, first, sat⟩ := ih
      refine ⟨Function.update ν (d.inputs + n) ((d.code[n]?.getD default).eval ν), fun k lt => ?_, fun k lt i e => ?_⟩
      · rw [Function.update_of_ne (by grind), first k lt]
      · have same (v) : i.eval (Function.update ν (d.inputs + n) v) = i.eval ν :=
          congrArg (i.group.eval i.code · i.words) (List.map_congr_left fun r hr => Function.update_of_ne (by have := earlier e r hr; grind) ..)
        rw [same]
        by_cases last : k = n
        · subst last; rw [Function.update_self, e]; rfl
        · rw [Function.update_of_ne (by grind), sat k (by omega) i e]
  obtain ⟨ν, first, sat⟩ := this d.code.size
  exact ⟨ν, first, fun k i e => sat k (Array.getElem?_eq_some_iff.1 e).1 i e⟩

theorem compile_ok {α : Type} {n} {m : M (List Reg × α)} {code a} (compiled : compile n m = .ok (code, a)) :
    ∃ l : Listing, code = (l.numbers.flatMap digits).toByteArray ∧ l.told ∧
      ∀ inputs : List Val, inputs.length = l.inputs → ∃ ν rs, m.Returns ν (rs, a) ∧ inputs = (List.range n).map ν ∧ l.eval inputs = rs.map ν := by
  unfold compile draft at compiled
  split at compiled; swap; cases compiled
  rename_i q d _ ran
  change (encode n d q.1 >>= fun x => pure (x, q.2)) = _ at compiled
  cases encoded : encode n d q.1 <;> rw [encoded] at compiled <;> cases compiled
  unfold encode at encoded
  generalize listing d q.1 = l at encoded
  dsimp only at encoded
  split_ifs at encoded with sizes tests
  split at encoded <;> cases encoded
  obtain ⟨rfl, same, order⟩ := sizes
  refine ⟨l, rfl, tests.2, fun inputs length => ?_⟩
  obtain ⟨ν, first, sat⟩ := exists_values order (inputs.getD · .none)
  refine ⟨ν, q.1, ⟨_, _, _, ran, sat⟩, List.ext_getElem (by simp [length, same]) fun k lt _ => ?_, l.eval_eq tests.1 sat (same ▸ first)⟩
  simp [first k (by omega), lt]
end FV.Low.Encode
