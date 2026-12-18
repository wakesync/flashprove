-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinWalk.lean: through the public programs of KL/FinalJoin, each site's turns are those of its provers, written anew. -/
import KL.FinalJoin
import KL.YardBand
noncomputable section
namespace KL.Final.Joining.Proof
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
variable {J : Joining} (x : J.Secrets) (h : Hash) (model : Unit → Indexed Tag)
def guardAt (i : J.Name) : Indexed Tag := (J.sets i).outer.make.evaluate h true
abbrev seat (i : J.Name) : J.Name × Bytes := (i, tagOf i (guardAt h i))
abbrev yard := (campAt x (J.indexes.tags model ())).real fun _ _ _ => True
abbrev adding (i : J.Name) := adder model i (guardAt h i)
abbrev known (i : J.Name) (y : Commitment × List ProofFiles) := ((adding h model i).start y.1 y.2).evaluate h
theorem at_count {α : Type} : ∀ {l : List (Option α)} {t a}, l[t]?.join = some a → (l.filterMap id)[(l.take t).countP (·.isSome)]? = some a
  | [], _, _, e => nomatch e
  | _ :: _, 0, _, e => by cases (Option.join_some.symm.trans e :); rfl
  | none :: l, t + 1, _, e => at_count (l := l) e
  | some _ :: l, t + 1, _, e => by simpa using at_count (l := l) e
theorem turns_concat (l : List (VerifiableInference.Shown J.interfaceAsRun)) (b i) : ownTurns (l ++ [b]) i = ownTurns l i ++ [if i ∈ (joined l).map (·.1) then ownTurn i b else none] := by
  rw [ownTurns, List.mapIdx_concat, List.take_left' rfl]; congr 1
  exact List.ext_getElem (by simp [ownTurns]) fun t a _ => by simp only [ownTurns, List.getElem_mapIdx]; rw [List.take_append_of_le_length (by simpa using a.le)]
/-- What a walk keeps. -/
structure Walked (inner : List (VerifiableInference.Shown J.taggedFace)) (outer : List (VerifiableInference.Shown J.interfaceAsRun)) (σ : J.front.State) : Prop where
  state : ∃ K z, σ = ⟨model, K, z⟩ ∧ ∀ i, (K i = none ∧ seat h i ∉ (yard x model).members inner) ∨ ∃ y, K i = some ⟨guardAt h i, known h model i y⟩ ∧ (seat h i, y) ∈ inner.filterMap (yard x model).joining
  seats : ∀ z ∈ inner.filterMap (yard x model).joining, z.1 = seat h z.1.1
  joins : joined outer = (inner.filterMap (yard x model).joining).map fun z => (z.1.1, z.2.1, (adding h model z.1.1).shows z.2.2 (known h model z.1.1 z.2))
  turns : ∀ i y, (seat h i, y) ∈ inner.filterMap (yard x model).joining ∨ seat h i ∉ (yard x model).members inner → ownTurns outer i = ((yard x model).ownTurns inner (seat h i)).map (Option.map ((adding h model i).shown h (known h model i y))) ∧
    ∀ s, some s ∈ (yard x model).ownTurns inner (seat h i) → ∃ m, s.1 = (adding h model i).mode (known h model i y) m
  each : ∀ t b, outer[t]? = some b → let ahead := (joined (outer.take t)).map (·.1); match b.1 with
    | .inr i => ∃ y, b.2.1 = .inr y ∧ (y.isSome ↔ (yard x model).Fits (ahead.map (seat h) ++ [seat h i]))
    | .inl m => b.2.1.isLeft ∧ (m.1 ∉ ahead → b.2.1 = .inl none)
variable {x h model}
theorem Walked.members {inner outer σ} (k : Walked x h model inner outer σ) : (yard x model).members inner = ((joined outer).map (·.1)).map (seat h) := by
  rw [k.joins, List.map_map, List.map_map, Yard.members, ← List.map_filterMap]; exact List.map_congr_left fun z m => k.seats z m
theorem walked {inner outer σ} (w : J.front.Walk h ⟨model, fun _ => none, model ()⟩ inner outer σ) (within : ∀ v : ServiceView J.taggedFace, v.batches = inner → (yard x model).JoinsWithin v) (once : ((yard x model).members inner).Nodup) :
    Walked x h model inner outer σ ∧ inner.length = outer.length := by
  induction w with
  | nil => exact ⟨⟨⟨_, _, rfl, fun _ => .inl ⟨rfl, nofun⟩⟩, nofun, rfl, fun _ _ _ => ⟨rfl, nofun⟩, nofun⟩, rfl⟩
  | @snoc inner outer τ c z m file own w ec ez ih =>
    let Y := yard x model
    have all := within ⟨default, (), _, [], [], []⟩ rfl
    obtain ⟨k, len⟩ := ih (fun v e t s a => by have := all t s ((List.getElem?_append_left (List.getElem?_eq_some_iff.1 (e ▸ a)).1).trans (e ▸ a)); dsimp only at this ⊢; erw [List.take_append_of_le_length (List.getElem?_eq_some_iff.1 (e ▸ a)).1.le, ← e] at this; exact this)
      (once.sublist (List.Sublist.filterMap _ (List.sublist_append_left ..)))
    have now := all inner.length _ List.getElem?_concat_length; dsimp only at now; erw [List.take_left' rfl] at now
    refine ⟨?_, by simp [len]⟩
    obtain ⟨K, z₀, rfl, state⟩ := k.state; have mem := k.members
    have inj : Injective (seat (J := J) h) := fun _ _ e => congrArg Prod.fst e
    have has i : i ∈ (joined outer).map (·.1) ↔ seat h i ∈ Y.members inner := by rw [mem]; exact (List.mem_map_of_injective inj).symm
    have past {b} (last : let ahead := (joined outer).map (·.1); match b.1 with
        | .inr i => ∃ y, b.2.1 = .inr y ∧ (y.isSome ↔ Y.Fits (ahead.map (seat h) ++ [seat h i])) | .inl m => b.2.1.isLeft ∧ (m.1 ∉ ahead → b.2.1 = .inl none)) : ∀ t s, (outer ++ [b])[t]? = some s → let ahead := (joined ((outer ++ [b]).take t)).map (·.1); match s.1 with
        | .inr i => ∃ y, s.2.1 = .inr y ∧ (y.isSome ↔ Y.Fits (ahead.map (seat h) ++ [seat h i])) | .inl m => s.2.1.isLeft ∧ (m.1 ∉ ahead → s.2.1 = .inl none) := fun t s at' => by
      by_cases lt : t < outer.length; · rw [List.getElem?_append_left lt] at at'; rw [List.take_append_of_le_length lt.le]; exact k.each t s at'
      have : t = outer.length := by have := (List.getElem?_eq_some_iff.1 at').1; simp at this; omega
      subst this; rw [List.getElem?_append_right le_rfl, Nat.sub_self] at at'; cases at'; rw [List.take_left' rfl]; exact last
    have quiet {a : VerifiableInference.Shown (J.taggedFace.also (Unit → Indexed Tag))} {b : VerifiableInference.Shown J.interfaceAsRun} {σ} (u : Y.joining a = none) (v : joined [b] = []) (keep : ∃ z, σ = ⟨model, K, z⟩) (turn : ∀ i y, (seat h i, y) ∈ inner.filterMap Y.joining → ownTurn i b = (Y.ownTurn (seat h i) a).map ((adding h model i).shown h (known h model i y)) ∧
        ∀ s ∈ Y.ownTurn (seat h i) a, ∃ m, s.1 = (adding h model i).mode (known h model i y) m) (last : let ahead := (joined outer).map (·.1); match b.1 with
        | .inr i => ∃ y, b.2.1 = .inr y ∧ (y.isSome ↔ Y.Fits (ahead.map (seat h) ++ [seat h i])) | .inl m => b.2.1.isLeft ∧ (m.1 ∉ ahead → b.2.1 = .inl none)) : Walked x h model (inner ++ [a]) (outer ++ [b]) σ := by
      have e : (inner ++ [a]).filterMap Y.joining = inner.filterMap Y.joining := List.filterMap_append.trans ((congrArg _ (List.filterMap_cons_none u)).trans (List.append_nil _))
      have e' : Y.members (inner ++ [a]) = Y.members inner := List.filterMap_append.trans ((congrArg _ (List.filterMap_cons_none (f := fun b => (Y.joining b).map (·.1)) (by rw [u]; rfl))).trans (List.append_nil _))
      obtain ⟨z, rfl⟩ := keep
      refine ⟨⟨K, z, rfl, e ▸ e' ▸ state⟩, e ▸ k.seats, by rw [e, ← k.joins, joined, List.filterMap_append]; exact (congrArg _ v).trans (List.append_nil _), fun i y m => ?_, past last⟩
      rw [e, e'] at m; obtain ⟨p, q⟩ := k.turns i y m
      erw [turns_concat, Yard.turns_concat, List.map_append, p]; simp only [has]
      obtain m | m := m; swap; · rw [if_neg m]; erw [if_neg m]; exact ⟨rfl, fun s r => q s ((List.mem_append.1 r).resolve_right (by simp))⟩
      have here : seat h i ∈ Y.members inner := by obtain ⟨s, a, b⟩ := List.mem_filterMap.1 m; exact List.mem_filterMap.2 ⟨s, a, by rw [b]; rfl⟩
      rw [if_pos here]; erw [if_pos here, (turn i y m).1]; exact ⟨rfl, fun s r => (List.mem_append.1 r).elim (q s) fun r => (turn i y m).2 s (List.mem_singleton.1 r).symm⟩
    have one {i y y'} (a : (seat h i, y) ∈ inner.filterMap Y.joining) (b : (seat h i, y') ∈ inner.filterMap Y.joining) : y = y' := by
      have n : ((inner.filterMap Y.joining).map (·.1)).Nodup := by rw [List.map_filterMap]; exact once.sublist (List.Sublist.filterMap _ (List.sublist_append_left ..))
      exact congrArg Prod.snd (List.inj_on_of_nodup_map n a b rfl)
    obtain ⟨i, move⟩ | i := m
    · obtain ⟨none, out⟩ | ⟨y, some, here⟩ := state i
      · obtain rfl : c = (.inl ⟨(i, []), move.map fun m => ⟨m.1, m.2, someTag⟩⟩, ⟨model, K, z₀⟩) := ec.trans (by simp only [front, none]; rfl)
        obtain ⟨f, rfl⟩ := Sum.isLeft_iff.1 now.1; obtain rfl : z = (.inl .none, id, ⟨model, K, z₀⟩) := ez.trans (by simp only [front, none]; rfl)
        refine quiet rfl rfl ⟨_, rfl⟩ (fun j y m => ?_) ⟨rfl, fun _ => rfl⟩
        have ne : i ≠ j := by rintro rfl; obtain ⟨s, a, b⟩ := List.mem_filterMap.1 m; exact out (List.mem_filterMap.2 ⟨s, a, by rw [b]; rfl⟩)
        have off {m f p} : Y.ownTurn (seat h j) (.inl ⟨(i, []), m⟩, .inl f, p) = .none := dif_neg fun e => ne (congrArg Prod.fst e)
        erw [off]; exact ⟨dif_neg ne, nofun⟩
      obtain rfl : c = (.inl ⟨seat h i, (adding h model i).mode (known h model i y) move⟩, ⟨model, K, z₀⟩) := ec.trans (by simp only [front, some]; rfl)
      obtain ⟨f, rfl⟩ := Sum.isLeft_iff.1 now.1
      obtain rfl : z = (let u := ((adding h model i).file (known h model i y) ((adding h model i).mode (known h model i y) move) f).evaluate h; (.inl u.1, u.2, ⟨model, K, z₀⟩)) := ez.trans (by simp only [front, some, Option.elim_some, evaluate_bind]; rfl)
      refine quiet rfl rfl ⟨_, rfl⟩ (fun j y' m => ?_) ⟨rfl, fun n => absurd ((has i).2 (by obtain ⟨s, a, b⟩ := List.mem_filterMap.1 here; exact List.mem_filterMap.2 ⟨s, a, by rw [b]; rfl⟩)) n⟩
      by_cases e : i = j; swap
      · have off {m f p} : Y.ownTurn (seat h j) (.inl ⟨seat h i, m⟩, .inl f, p) = .none := dif_neg fun r => e (inj r)
        erw [off]; exact ⟨dif_neg e, nofun⟩
      subst e; cases one here m
      have hit {m f p} : Y.ownTurn (seat h i) (.inl ⟨seat h i, m⟩, .inl f, p) = .some (m, f, p) := dif_pos rfl
      erw [hit]
      exact ⟨(dif_pos rfl).trans (congrArg (fun m => Option.some (m, _, _)) ((adding h model i).back_mode ..).symm), by rintro _ ⟨⟩; exact ⟨_, rfl⟩⟩
    obtain rfl : c = (.inr (seat h i), ⟨model, K, guardAt h i⟩) := ec.trans (evaluate_bind ..)
    rw [mem] at now; dsimp only at now; split at now <;> rename_i room; swap
    · subst now; obtain rfl : z = (.inr none, id, ⟨model, K, guardAt h i⟩) := ez
      exact quiet rfl rfl ⟨_, rfl⟩ (fun _ _ _ => ⟨rfl, nofun⟩) ⟨none, rfl, iff_of_false nofun room⟩
    obtain ⟨y, rfl⟩ := now
    obtain rfl : z = (.inr (some (y.1, (adding h model i).shows y.2 (known h model i y))), id, ⟨model, update K i (some ⟨guardAt h i, known h model i y⟩), guardAt h i⟩) := ez.trans (evaluate_bind ..)
    have e (p) : (inner ++ [((.inr (seat h i), .inr (some y), p) : VerifiableInference.Shown (J.taggedFace.also (Unit → Indexed Tag)))]).filterMap Y.joining = List.append (inner.filterMap Y.joining) [(seat h i, y)] := List.filterMap_append
    have e' (p) : Y.members (inner ++ [((.inr (seat h i), .inr (some y), p) : VerifiableInference.Shown (J.taggedFace.also (Unit → Indexed Tag)))]) = List.append (Y.members inner) [seat h i] := List.filterMap_append
    have new : seat h i ∉ Y.members inner := fun n => (List.nodup_append.1 (e' _ ▸ once)).2.2 _ n _ (.head _) rfl
    refine ⟨⟨_, _, rfl, fun j => ?_⟩, by rw [e]; exact List.forall_mem_append.2 ⟨k.seats, List.forall_mem_singleton.2 rfl⟩, by rw [e]; exact List.filterMap_append.trans ((congrArg (· ++ _) k.joins).trans (Eq.symm (List.map_append (l₂ := [(seat h i, y)])))), fun j y' m => ?_, past ⟨_, rfl, iff_of_true rfl room⟩⟩
    · rw [e, e']; by_cases r : j = i; · subst r; exact .inr ⟨y, update_self .., List.mem_append_right _ (.head _)⟩
      rw [update_of_ne r]; exact (state j).imp (.imp_right fun n m => (List.mem_append.1 m).elim n fun m => r (inj (List.mem_singleton.1 m))) (.imp fun _ => .imp_right (List.mem_append_left _))
    rw [e, e'] at m
    obtain ⟨p, q⟩ := k.turns j y' (m.elim (fun m => (List.mem_append.1 m).imp_right fun m => by cases inj (congrArg Prod.fst (List.mem_singleton.1 m)); exact new) fun n => .inr fun m => n (List.mem_append_left _ m))
    erw [turns_concat, Yard.turns_concat, List.map_append, p, show ownTurn j _ = none from rfl, show Y.ownTurn (seat h j) _ = none from rfl, ite_self, ite_self]
    exact ⟨rfl, fun s r => q s ((List.mem_append.1 r).resolve_right (by simp))⟩
end KL.Final.Joining.Proof
