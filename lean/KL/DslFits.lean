-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslFits.lean: fits decides whether a member's text fits the spec, with the values of the variables or the first mismatch. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslSolve
import KL.DslCatalog
namespace KL.Dsl
open Value

def Mismatch.text (miss : Mismatch) : String :=
  s!"{".".intercalate (miss.place.map (·.2))}: the class has {miss.wanted.brief}, the member {miss.found.brief}"

/-! ## One family -/

def Assignment.total (α : Assignment) (v : String) : Value := (α.lookup v).getD (.int 0)
theorem Assignment.agrees (α : Assignment) : Agrees α.total α := fun v a h => by simp [total, h]

def Assignment.rank (α : Assignment) (names : List String) : List Int :=
  names.map fun v => match α.lookup v with | some (.int n) => n | _ => -1

/-- The least assignment in the order of the names; no value counts as less than any. -/
def least (names : List String) (first : Assignment) (others : List Assignment) : Assignment :=
  others.foldl (fun best α => if α.rank names < best.rank names then α else best) first

theorem least_mem (names : List String) (first : Assignment) (others : List Assignment) : least names first others ∈ first :: others := by
  unfold least
  induction others generalizing first with
  | nil => simp
  | cons α others ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.1 (ih _) with e | m
    · rw [e]; split <;> simp
    · exact .tail _ (.tail _ m)

theorem least_le (names : List String) (first : Assignment) (others : List Assignment) :
    ∀ α ∈ first :: others, (least names first others).rank names ≤ α.rank names := by
  unfold least
  induction others generalizing first with
  | nil => simp
  | cons β others ih =>
    rw [List.foldl_cons]
    have step := ih (if β.rank names < first.rank names then β else first)
    have head := step _ (.head _)
    intro α m
    rcases List.mem_cons.1 m with rfl | m
    · refine List.le_trans head ?_
      split
      · next less => exact List.le_of_lt less
      · exact List.le_refl _
    rcases List.mem_cons.1 m with rfl | m
    · refine List.le_trans head ?_
      split
      · exact List.le_refl _
      · next more => exact List.not_lt.1 more
    · exact step α (.tail _ m)

def Outcome.answer (o : Outcome) (names : List String) : Except String Assignment :=
  match o.found with
  | first :: others => .ok (least names first others)
  | [] => .error ((o.miss.map (·.text)).getD "no match")

theorem Outcome.of_answer {o : Outcome} {names : List String} {α : Assignment} (h : o.answer names = .ok α) : o.Has α.total := by
  unfold answer at h
  split at h <;> cases h
  next e => exact ⟨_, e ▸ least_mem .., Assignment.agrees _⟩

theorem Outcome.answer_of {o : Outcome} (names : List String) {σ : String → Value} (h : o.Has σ) : ∃ α, o.answer names = .ok α := by
  unfold answer
  split
  · exact ⟨_, rfl⟩
  · next e => simp [Has, e] at h

/-- Whether a model fits one family. -/
def Model.fits (member family : Model) : Except String Assignment :=
  if member.alike family then (member.search family).answer (family.variables.map (·.1))
  else .error s!"numerics or variants: the class has {family.scheme.word} with {family.variants.length} variants, the member {member.scheme.word} with {member.variants.length}"

theorem Model.of_fits {member family : Model} {α : Assignment} (h : member.fits family = .ok α) : member.FitsAt family α.total := by
  unfold fits at h; split at h
  · exact ⟨‹_›, (has_search ..).1 (Outcome.of_answer h)⟩
  · cases h

theorem Model.fits_of {member family : Model} {σ : String → Value} (h : member.FitsAt family σ) : ∃ α, member.fits family = .ok α := by
  rw [fits, if_pos h.1]; exact Outcome.answer_of _ ((has_search ..).2 h.2)

/-- The values are the least: whatever values fit agree with a way of the search that ranks no lower. -/
theorem Model.fits_least {member family : Model} {α : Assignment} {σ : String → Value} (h : member.fits family = .ok α)
    (fit : member.FitsAt family σ) : let names := (family.variables.map (·.1))
    ∃ β, Agrees σ β ∧ α.rank names ≤ β.rank names := by
  obtain ⟨β, m, agrees⟩ := (has_search ..).2 fit.2
  refine ⟨β, agrees, ?_⟩
  rw [fits, if_pos fit.1] at h
  dsimp only [Outcome.answer] at h
  split at h <;> cases h
  next e => exact least_le _ _ _ β (e ▸ m)

/-! ## A class -/

/-- With the require lines. -/
def Spec.takes (spec : Spec) (family member : Model) : Except String Assignment := do
  let values ← member.fits family
  if spec.Affords family member then return values else
  let line := ((family.requires ++ spec.requires).find? (¬member.KeepsAll spec.depth spec.step [·])).getD (.word "lines together")
  throw s!"require {line.brief}{if line.isNode "activations" then s!" at head_weight {(line.field "head_weight").brief}, causal_weight {(line.field "causal_weight").brief}" else ""}: the member doesn't keep it"
theorem Spec.takes_iff {spec : Spec} {family member α} : spec.takes family member = .ok α ↔ member.fits family = .ok α ∧ spec.Affords family member := by
  unfold takes
  cases member.fits family; · simp [bind, Except.bind]
  simp only [bind, Except.bind]; split
  · exact (and_iff_left ‹_›).symm
  · exact iff_of_false nofun fun k => absurd k.2 ‹_›

/-- **fits**: the number of the first family that takes the member, from 1, and the values of its variables; or the mismatches. -/
def fits (member spec : Spec) : Except String (Nat × Assignment) :=
  match member.families with
  | [model] => if model.concrete then let all := (spec.families.zipIdx 1).map fun x => (x.2, spec.takes x.1 model)
      (all.findSome? fun x => x.2.toOption.map (x.1, ·)).elim (.error (.join (all.map fun | (k, .error why) => s!"family {k}, {why}\n" | _ => ""))) .ok
    else .error (if model.value.fixed then s!"{((model.layers.parts.find? (!model.sized ·)).getD default).brief}: its sizes break a rule of the block" else "a member has no private size, choice or depth")
  | _ => .error "a member is a lone model"

/-- **The answer is right**: the member fits the named family at the named values and keeps its lines. The relation's membership is KL.Eval.IsMember (KL/EvalFitsMember, one way). -/
theorem fits_answer {member spec : Spec} {j : Nat} {α : Assignment} (h : fits member spec = .ok (j, α)) :
    ∃ model, (member.families = [model] ∧ model.concrete = true) ∧ ∃ family, (family, j) ∈ spec.families.zipIdx 1 ∧ model.FitsAt family α.total ∧ spec.Affords family model := by
  have ok {x : Except String Assignment} (k : x.toOption = some α) : x = .ok α := by cases x <;> cases k; rfl
  unfold fits at h; split at h; rotate_left; · cases h
  split at h; rotate_left; · cases h
  dsimp only at h; generalize e : List.findSome? _ _ = found at h; cases found <;> cases h
  obtain ⟨_, m, k⟩ := List.exists_of_findSome?_eq_some e; obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
  obtain ⟨_, k, ⟨⟩⟩ := Option.map_eq_some_iff.1 k
  have k := Spec.takes_iff.1 (ok k)
  exact ⟨_, ⟨‹_›, ‹_›⟩, x.1, m', Model.of_fits k.1, k.2⟩

/-- **fits decides whether a member's text fits the spec** (Spec.Member). Weights and bounds: KL.Eval.IsMember. -/
theorem fits_iff (member spec : Spec) : (∃ answer, fits member spec = .ok answer) ↔ member.Member spec := by
  refine ⟨fun ⟨_, h⟩ => let ⟨model, a, family, m, b, c⟩ := fits_answer h; ⟨model, a.1, a.2, family, List.fst_mem_of_mem_zipIdx m, ⟨_, b⟩, c⟩, ?_⟩
  rintro ⟨model, e, closed, family, m, ⟨σ, fit⟩, keeps⟩
  simp only [fits, e, closed, if_true]
  generalize found : List.findSome? _ _ = x; cases x; rotate_left; · exact ⟨_, rfl⟩
  obtain ⟨α, k⟩ := Model.fits_of fit; obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m
  have := List.findSome?_eq_none_iff.1 found _ (List.mem_map_of_mem (a := (spec.families[i], 1 + i)) (by simp [List.mem_zipIdx_iff_le_and_getElem?_sub]))
  rw [Spec.takes_iff.2 ⟨k, keeps⟩] at this; cases this

instance (member spec : Spec) : Decidable (member.Member spec) :=
  decidable_of_iff ((fits member spec).toBool = true) (by rw [← fits_iff]; cases fits member spec <;> simp [Except.toBool])

/-- [family, {"v1": n, ..}], with the variables that are sizes or the depth. -/
def fitJson (spec : Spec) (family : Nat) (values : Assignment) : String :=
  let sizes := (spec.families[family - 1]?.elim [] (·.value.parts)).filterMap fun | .size v .. | .times v .. => some v | _ => none
  let sorted := (values.filter (·.1 ∈ sizes)).mergeSort fun a b => (a.1.drop 1).toNat! ≤ (b.1.drop 1).toNat!
  s!"[{family}, " ++ "{" ++ ", ".intercalate (sorted.map fun (name, value) => s!"\"{name}\": {value.brief}") ++ "}]\n"

end KL.Dsl
