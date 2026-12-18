-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The order of a toss's runs changes neither values nor chances. -/
import Direct.Enforced
import Direct.CircuitCompiled
import Protocol.CircuitInputs
import Protocol.Key
import KL.Law
noncomputable section
namespace Readable
open KL Function Direct FlashProve FlashProve.Compiler
/-! ## Orders -/
theorem perm_groups {α κ : Type} [DecidableEq κ] (key : α → κ) : ∀ {ks : List κ} (l : List α), ks.Nodup →
    (ks.flatMap fun k => l.filter (key · = k)).Perm (l.filter (key · ∈ ks))
  | [], _, _ => by simp
  | k :: ks, l, n => by
    rw [List.nodup_cons] at n
    refine ((perm_groups key l n.2).append_left _).trans (.trans (.of_eq ?_) (List.filter_append_perm (key · = k) _))
    rw [List.filter_filter, List.filter_filter]
    congr 1 <;> refine List.filter_congr fun a _ => ?_ <;> by_cases e : key a = k <;> simp [e, n.1]
theorem nodup_erased {α : Type} [DecidableEq α] (l : List α) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with | _ n ih => ?_
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, ih _ (h ▸ Nat.lt_succ_of_le (List.length_filter_le ..)) _ rfl⟩
theorem Toss.order_perm (t : Toss) (read) : (t.order read).Perm (List.range t.runs.size) := by
  rw [show List.range t.runs.size = t.runs.toList.zipIdx.map (·.2) by simp [List.range_eq_range'], Toss.order]
  generalize t.runs.toList.zipIdx = runs
  simp only [List.partition_eq_filter_filter, List.append_assoc]
  refine .trans (.append (.map _ (.append_left _ (.trans (.append_left _ (List.mergeSort_perm ..).flatten) ?_)))
    ((List.mergeSort_perm ..).map _)) (?_ : List.Perm (List.map _ (_ ++ runs.filter (·.1.2 matches .coins _)) ++ _) _)
  · rw [← List.flatten_append]
    refine (List.filter_append_perm ..).flatten.trans (.trans (perm_groups (fun q : (ℕ × Use) × ℕ => q.1.2) runs (nodup_erased _)) (.of_eq ?_))
    refine List.filter_congr fun a m => Bool.eq_iff_iff.2 ?_
    simp only [List.mem_eraseDups, List.mem_filterMap, decide_eq_true_eq, Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨fun ⟨_, _, b, e⟩ => e ▸ b, fun b => ⟨a, m, b, rfl⟩⟩
  · induction runs with
    | nil => simp
    | cons q runs ih =>
      obtain ⟨⟨n, _ | _ | _⟩, k⟩ := q <;> simp only [List.map_append, List.append_assoc] at ih <;> simp
      · simpa using ih
      · exact List.perm_middle.trans (by simpa using ih)
      · rw [← List.append_assoc]; exact List.perm_middle.trans (by simpa using ih)

/-! ## Chances -/
theorem Pr_moved {counts counts' : List ℕ} {π : ℕ → ℕ} (same : ∀ k, counts'.getD (π k) 0 = counts.getD k 0)
    (inj : Injective π) (E : Raw → Prop) :
    Pr counts' (fun raw => E (raw ∘ π)) = Pr counts E := by
  have lt {l i} (h : i < counts.getD l 0) : l < counts.length := not_le.1 fun g => by rw [List.getD_eq_default _ _ g] at h; omega
  let ι := Σ l : Fin counts.length, Fin (counts.getD l 0)
  let E' (x : ι → ℕ) := E fun l i => if h : i < counts.getD l 0 then x ⟨⟨l, lt h⟩, i, h⟩ else 0
  have one : Injective fun q : ι => ((q.1 : ℕ), (q.2 : ℕ)) := fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ e => by cases e; rfl
  refine .trans ?_ (((law_fin (counts := counts') (fun q : ι => (π q.1, q.2)) (fun a b e => one ?_) (fun q => (same _).symm ▸ q.2.2) E').trans
    (law_fin _ one (fun q => q.2.2) E').symm).trans ?_)
  · exact congrArg (chance _) (funext fun c => congrArg E (funext₂ fun l i => by simp only [comp, rawOf, same]; split <;> rfl))
  · exact Prod.ext (inj (congrArg Prod.fst e)) (congrArg Prod.snd e :)
  · exact congrArg (chance _) (funext fun c => congrArg E (funext₂ fun l i => by simp only [rawOf]; split <;> rfl))
/-- t' has run k of t in place π k. -/
structure Toss.Moved (π : ℕ → ℕ) (t t' : Toss) : Prop where
  counts : ∀ k, (t'.runs.toList.map (·.1)).getD (π k) 0 = (t.runs.toList.map (·.1)).getD k 0
  apart : Injective π
  made : t'.made.toList.Perm (t.made.toList.map fun q => (q.1, π q.2.1, q.2.2))
  rest : t'.work = t.work ∧ t'.risks = t.risks ∧ t'.runs.toList.Perm t.runs.toList
theorem placeIn_inj {order : List ℕ} {n} (h : order.Perm (List.range n)) : Injective (placeIn order) := fun k k' e => by
  have mem {k} (a : k < order.length) : k ∈ order := h.mem_iff.2 (List.mem_range.2 (a.trans_eq (h.length_eq.trans List.length_range)))
  unfold placeIn at e; split_ifs at e with a b b
  exacts [(List.idxOf_inj (mem a)).1 e, (b (e ▸ List.idxOf_lt_length_of_mem (mem a))).elim,
    (a (e ▸ List.idxOf_lt_length_of_mem (mem b))).elim, e]
theorem Toss.moved (t : Toss) {order : List ℕ} (h : order.Perm (List.range t.runs.size)) : t.Moved (placeIn order) (t.arranged order) := by
  have len := h.length_eq.trans List.length_range
  refine ⟨fun k => ?_, placeIn_inj h, List.mergeSort_perm .., rfl, rfl, (h.map _).trans (.of_eq ?_)⟩
  · by_cases a : k < t.runs.size
    · simp [arranged, placeIn, len, List.getElem?_idxOf (h.mem_iff.2 (List.mem_range.2 a)), a]
    · simp [arranged, placeIn, len, a]
  · exact List.ext_getElem (by simp) fun i a b => by simp at a; simp [a]
section
variable {π t t'} (h : Toss.Moved π t t')
include h
theorem Toss.Moved.chance (E : Raw → Prop) : Pr (t'.runs.toList.map (·.1)) (fun raw => E (raw ∘ π)) = Pr (t.runs.toList.map (·.1)) E :=
  Pr_moved h.counts h.apart E
theorem Toss.Moved.ids : (t'.made.toList.map (·.1)).Perm (t.made.toList.map (·.1)) := by simpa [comp_def, -Array.toList_map] using h.made.map (·.1)
theorem Toss.Moved.make {G : Ground prime} (n : (t'.made.toList.map (·.1)).Nodup) (raw σ) :
    make G raw t'.made.toList σ = make G (raw ∘ π) t.made.toList σ := funext fun i => by
  have look {β : Type} {l : List (ℕ × β)} (n : (l.map (·.1)).Nodup) {y} : l.lookup i = some y ↔ (i, y) ∈ l := ⟨mem_of_lookup, fun m => by
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨_, m, beq_self_eq_true i⟩)
    cases List.inj_on_of_nodup_map n (mem_of_lookup e) m rfl; exact e⟩
  have : t'.made.toList.lookup i = (t.made.toList.lookup i).map fun q => (π q.1, q.2) := Option.ext fun y => by
    simp only [look n, Option.map_eq_some_iff, look (h.ids.nodup_iff.1 n), h.made.mem_iff, List.mem_map]
    exact ⟨by rintro ⟨q, m, ⟨⟩⟩; exact ⟨_, m, rfl⟩, by rintro ⟨q, m, rfl⟩; exact ⟨_, m, rfl⟩⟩
  rw [KL.make, KL.make, this]; cases List.lookup i _ <;> rfl
end

/-! ## Values -/
variable {f : KL.Name → KL.Name} {σ : Leaves F} {ρ : Coins F}
theorem sumT_renamed (e ts) : sumT σ e (renamed f ts) ρ = sumT σ e ts (ρ ∘ f) := sumT_map _ _ fun t _ =>
  congrArg ((t.coef : F) * sumOver t.bound · e) (funext fun e => by
    rw [prodF, List.map_map]; exact congrArg List.prod (List.map_congr_left fun ⟨h, _⟩ _ => by cases h <;> rfl))
theorem Step.value_renamed (x : Step) {v} : (x.renamed f).value σ ρ v = x.value σ (ρ ∘ f) v := by
  cases x <;> first | exact congrArg (clip _) (funext fun _ => sumT_renamed ..) | rfl | (simp only [renamed]; unfold value; split <;> simp_all)
theorem free_renamed (ts) : (renamed f ts).flatMap Term.free = ts.flatMap Term.free := by
  simp [renamed, List.flatMap_map, Term.free, Term.vars, varsOf, show Term.free = fun t => t.free from rfl]
theorem ids_renamed (ts) : ids (renamed f ts) = ids ts := by
  simp only [ids, renamed, List.flatMap_map]; congr! 4 with t q; obtain ⟨h, _⟩ := q; cases h <;> rfl
theorem names_renamed (ts) : names (renamed f ts) = (names ts).map f := by
  simp only [names, renamed, List.flatMap_map, List.map_flatMap]; congr! 4 with t q; obtain ⟨h, _⟩ := q; cases h <;> rfl
theorem check_renamed (c : Claim) : Claim.check σ ρ { c with terms := renamed f c.terms } = c.check σ (ρ ∘ f) := by
  simp only [Claim.check, free_renamed, sumT_renamed]
/-- Run k of toss r has the place π r k. -/
def moving (π : ℕ → ℕ → ℕ) (k : KL.Name) : KL.Name := (k.1, π k.1 k.2)
theorem drawAt_moving (π now c) : drawAt ρ now c ∘ moving π = drawAt (ρ ∘ moving π) now (c ∘ π now) := funext fun k => by
  simp only [drawAt, comp, moving]; split <;> simp [*]
/-- Tosses from number now on. -/
def AllMoved (π : ℕ → ℕ → ℕ) : ℕ → List Toss → List Toss → Prop
  | _, [], [] => True
  | now, t :: ts, t' :: ts' => t.Moved (π now) t' ∧ AllMoved π (now + 1) ts ts'
  | _, _, _ => False
theorem Direct.Enforced.moved {G K π} : ∀ {l ts ts' now D σ ρ}, AllMoved π now ts ts' → Enforced G K l ts now D σ (ρ ∘ moving π) →
    Enforced G (fun σ ρ => K σ (ρ ∘ moving π)) (l.map (·.renamed (moving π))) ts' now D σ ρ
  | [], _, _, _, _, _, _, _, h => by simpa only [List.map, Enforced] using h
  | .draw :: _, _, [], _, _, _, _, _, _ => trivial
  | .draw :: l, t :: ts, t' :: ts', now, D, σ, ρ, ⟨a, m⟩, h => fun D' sub σ' same n new => by
    refine le_trans (Pr_mono fun raw no => ?_) (((a.chance _).trans_le (h D' sub σ' same (a.ids.nodup_iff.1 n)
      fun i u => new i (a.ids.mem_iff.2 u))).trans_eq (by rw [a.rest.2.1]))
    refine fun y => no (moved m ?_)
    simpa only [drawAt_moving, a.make n, a.ids.mem_iff] using! y
  | .send .. :: l, ts, ts', _, _, _, _, m, h | .commit .. :: l, ts, ts', _, _, _, _, m, h => by
    simp only [List.map, Step.renamed, Enforced] at h ⊢; exact fun D' a σ' b c x => moved m (h D' a σ' b c x)
  | .query .. :: l, ts, ts', _, _, _, _, m, h | .ghost .. :: l, ts, ts', _, _, _, _, m, h => by
    simp only [List.map, Step.renamed, Enforced] at h ⊢; exact fun D' a σ' b c => (h D' a σ' b c).imp fun _ y => moved m (by rwa [← Step.value_renamed] at y)
  | .define id vs body :: l, ts, ts', _, _, _, _, m, h => by
    simp only [List.map, Step.renamed, Enforced] at h ⊢
    exact fun D' a σ' b c => (h D' a σ' b c).imp fun _ y => moved m ((Step.define id vs body).value_renamed ▸ y)

/-! ## Programs -/
def placesOf (orders : Array (List ℕ)) (r : ℕ) : ℕ → ℕ := placeIn (orders.getD r [])
/-- Each toss has an order of its runs. -/
def Program.Orders (P : Program) (orders : Array (List ℕ)) : Prop :=
  List.Forall₂ (fun t order => order.Perm (List.range t.runs.size)) P.tosses orders.toList
theorem Transcript.orders_ok (s : Transcript) (fed fed' o) : (s.program fed o).Orders (s.orders fed') :=
  List.forall₂_iff_get.2 ⟨by simp [program, orders], fun i a b => by simp [program, orders, Toss.order_perm]⟩
theorem Program.arranged_eq (P : Program) (orders) : let f := moving (placesOf orders); P.arranged orders =
    { P with steps := P.steps.map (·.renamed f), checks := P.checks.map fun c => { c with terms := renamed f c.terms }
             tosses := P.tosses.zipWith (·.arranged) orders.toList, index := P.index.map fun q => (q.1, q.2.map (·.renamed f)) } := by
  suffices e : ∀ k : KL.Name, (k.1, ((orders.map fun o => (List.range o.length).toArray.map (placeIn o)).getD k.1 #[]).getD k.2 k.2) =
      moving (placesOf orders) k by simp only [Program.arranged, e]
  intro k
  by_cases a : k.1 < orders.size; swap; · simp [moving, placesOf, placeIn, a]
  by_cases b : k.2 < orders[k.1].length <;> simp [moving, placesOf, placeIn, a, b]
variable {P : Program} {orders} (h : P.Orders orders)
include h
theorem Program.Orders.apart : Injective (moving (placesOf orders)) := fun ⟨r, k⟩ ⟨_, k'⟩ e => by
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  refine congrArg _ (placeIn_inj (n := (P.tosses[r]?.map (·.runs.size)).getD 0) ?_ e)
  obtain ⟨len, h⟩ := List.forall₂_iff_get.1 h
  by_cases a : r < orders.size
  · simpa [a, len] using h r (by simpa [len]) a
  · simp [a, len]
theorem Program.Orders.moved : AllMoved (placesOf orders) 0 P.tosses (P.arranged orders).tosses := by
  suffices H : ∀ {ts os} now, List.Forall₂ (fun (t : Toss) (order : List ℕ) => order.Perm (List.range t.runs.size)) ts os →
      orders.toList.drop now = os → AllMoved (placesOf orders) now ts (ts.zipWith (·.arranged) os) from H 0 h rfl
  intro ts os now h e
  induction h generalizing now with
  | nil => trivial
  | @cons t o _ _ a _ ih =>
    have : orders[now]? = some o := by simpa using congrArg List.head? e
    exact ⟨by simpa [this] using (show orders.getD now [] = o → t.Moved (placesOf orders now) _ from fun e => e ▸ t.moved (e ▸ a)), ih _ (by simpa using congrArg List.tail e)⟩
omit h in
theorem indexSizes_renamed (l : List Step) : indexSizes (l.map (·.renamed f)) = indexSizes l := by
  simp only [indexSizes, List.getLast?_map]
  rcases l.getLast? with _ | x; · rfl
  cases x <;> try rfl
  rename_i vs _; rcases vs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
omit h in
theorem Program.lines_arranged : (P.arranged orders).lines = P.lines.map (·.renamed (moving (placesOf orders))) := by
  rw [Program.arranged_eq, Program.lines, Program.lines]
  rcases P.index with _ | ⟨n, l⟩; · rfl
  simp only [Option.map, indexSizes_renamed, List.map_append, List.map_cons, List.map_flatMap, List.flatMap_map]
  congr 4; funext x
  cases x <;> try rfl
  simp only [Step.renamed]; split <;> rfl
/-- **What the program enforces with its runs in the order of the text, it enforces in the final order.** -/
theorem Program.Orders.enforced {G K D} (y : Enforced G K P.lines P.tosses 0 D σ (ρ ∘ moving (placesOf orders))) :
    Enforced G (fun σ ρ => K σ (ρ ∘ moving (placesOf orders))) (P.arranged orders).lines (P.arranged orders).tosses 0 D σ ρ :=
  lines_arranged ▸ y.moved h.moved
omit h in
theorem Program.split_arranged (brought) : let g (c : Claim) := { c with terms := renamed (moving (placesOf orders)) c.terms }
    split brought (P.arranged orders).checks = (Readable.split brought P.checks).map (·.map g) (·.map g) := by
  simp [Program.arranged_eq, Readable.split, List.filter_map, comp_def, ids_renamed]
/-- **A file that is checked against the final program obeys the law** at the delegation point of the text's run. -/
theorem Program.Orders.law {x : Circuit} {early late vs body data file files layout} {τ ρ}
    (steps : P.steps = early ++ [.define x.inputs[0]! vs body] ++ late) (checked : x.compiles ((P.arranged orders).handed x) data file)
    (listed : ∀ q ∈ data, τ q.1 = fun l => Int.cast ((datumOf files layout q.2.2).val (tops q.2.1) l))
    (defined : Defined τ ρ (early ++ [.define x.inputs[0]! vs body])) :
    x.Law (x.addressIn file) (fun r => (x.inputs.map (τ · [r])).sum) (τ x.outputs) := by
  refine Circuit.law_of_compiles (ρ := ρ ∘ invFun (moving (placesOf orders))) checked listed fun id us ts m => ?_
  rw [handed, arranged_eq, steps] at m; dsimp only at m
  rw [List.map_append, List.take_append_of_le_length] at m
  · obtain ⟨y, m', e⟩ := List.mem_map.1 (List.mem_of_mem_take m)
    cases y <;> cases e
    refine (defined _ _ _ m').trans (.trans ?_ ((Step.define id ..).value_renamed (v := 0)).symm)
    erw [comp_assoc, (leftInverse_invFun h.apart).comp_eq_id]; rfl
  · have lt := List.findIdx_lt_length_of_exists (p := fun | Step.define id .. => id = x.inputs[0]! | _ => false) ⟨_, List.mem_map_of_mem
      (f := (·.renamed (moving (placesOf orders)))) (List.mem_append_right early (.head (a := .define _ vs body) [])), decide_eq_true rfl⟩
    rw [List.findIdx_append]; exact (if_pos lt).trans_lt lt
omit h in
theorem finish_ok {s s'} (run : finish s = .ok P s') : s' = s ∧
    (s.cards = 8 ∧ 20 ≤ s.queryWork ∧ s.queryWork ≤ 28 ∧ s.delegates = (s.positions != 0) ∧ s.counts.numbers ≤ 2 ^ 22) ∧
    ∃ fed orders, (∀ q ∈ fed, ∃ y ∈ s.fed, (y.1, y.2.1) = q) ∧ (s.program fed orders).Orders orders ∧
      P = (s.program fed orders).arranged orders := by
  change (require _ _ >>= fun _ => pure _ : Readable.P _) s = _ at run
  unfold require at run; split at run <;> cases run
  exact ⟨rfl, of_decide_eq_true ‹_›, _, _, fun q m => (Array.mem_map.1 m).imp fun _ => .imp_left Array.mem_of_mem_filter,
    Transcript.orders_ok .., rfl⟩
end Readable
