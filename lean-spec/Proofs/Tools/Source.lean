-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Algorithms
import Proofs.Goals.CoreTools
import Proofs.Hash.Blake

open Statements KL KL.Dsl
namespace Proofs.Tools
theorem digest_eq (file : String) : Statements.fileDigest file = Dsl.fileDigest file := by
  rw [Statements.fileDigest, Dsl.fileDigest, Hash.blake_eq, Quick.Run.L_toByteArray, Proofs.Hash.blake2bHash_eq]; rfl
mutual
theorem json_eq : (v : Value) → ∀ t, v.json t = t ++ jsonText v
  | .list l, t => by rw [Value.json, items_eq l, jsonText, show l.attach.map _ = l.map jsonText from List.attach_map_val]; simp [← String.append_singleton, String.append_assoc]
  | .node _ l, t => by
    rw [Value.json, fields_eq l, jsonText, show l.attach.map _ = l.map fun x => "\"" ++ x.1 ++ "\":" ++ jsonText x.2 from List.attach_map_val (f := fun x : String × Value => "\"" ++ x.1 ++ "\":" ++ jsonText x.2)]
    simp [← String.append_singleton, String.append_assoc]
  | .atom (.text _), _ => by rw [jsonText]; simp [Value.json, ← String.append_singleton, String.append_assoc]
  | .atom (.int _), _ | .atom (.real _), _ | .atom (.digest _), _ | .atom (.file _), _ | .atom (.word _), _ | .atom (.tap _), _ => by rw [jsonText] <;> first | rfl | (intros; contradiction) | (intro _ h; cases h) | (intro _ _ h; cases h)
  | .byLayer _, _ | .size .., _ | .upTo .., _ | .secret, _ | .once .., _ | .automaton .., _ | .choice .., _ | .times .., _ => by rw [jsonText] <;> first | rfl | nofun
theorem items_eq : (l : List Value) → ∀ first t, jsonItems l first t = t ++ (if first ∨ l = [] then "" else ",") ++ ",".intercalate (l.map jsonText)
  | [], _, _ => by simp [jsonItems]
  | v :: l, first, t => by
    rw [jsonItems, items_eq l, json_eq v]
    cases l <;> cases first <;> simp [← String.append_singleton, String.append_assoc, String.intercalate_cons_cons] <;> rfl
theorem fields_eq : (l : List (String × Value)) → ∀ first t, jsonFields l first t = t ++ (if first ∨ l = [] then "" else ",") ++ ",".intercalate (l.map fun x => "\"" ++ x.1 ++ "\":" ++ jsonText x.2)
  | [], _, _ => by simp [jsonFields]
  | (k, v) :: l, first, t => by
    rw [jsonFields, fields_eq l, json_eq v]
    cases l <;> cases first <;> simp [← String.append_singleton, String.append_assoc, String.intercalate_cons_cons] <;> rfl
end
theorem data_list {l : List Value} : IsData (.list l) ↔ ∀ v ∈ l, IsData v := by
  unfold IsData; rw [Value.parts, List.forall_mem_cons, and_iff_right trivial]
  induction l with
  | nil => simp [Value.partsOfItems]
  | cons v l ih => rw [Value.partsOfItems, List.forall_mem_append, List.forall_mem_cons, ih]
theorem data_int (n) : IsData (.int n) := fun x m => by cases List.mem_singleton.1 m; trivial
theorem data_text {s} (h : '"' ∉ s.toList) : IsData (.atom (.text s)) := fun x m => by cases List.mem_singleton.1 m; exact h
abbrev State := List (List Value) × Option ℕ × Bool × Option String
def Fine (s : State) : Prop := (∀ l ∈ s.1, ∀ v ∈ l, IsData v) ∧ ∀ w ∈ s.2.2.2, '"' ∉ w.toList
theorem readByte_fine {state c} (h : Fine state) : Fine (readByte state c) := by
  obtain ⟨stack, digits, minus, word⟩ := state; obtain ⟨h, w⟩ := h; dsimp only at h w
  have push {x} (d : IsData x) : ∀ l ∈ (match stack with | l :: rest => (x :: l) :: rest | [] => []), ∀ v ∈ l, IsData v := by
    cases stack; · nofun
    simp only [List.forall_mem_cons] at h ⊢; exact ⟨⟨d, h.1⟩, h.2⟩
  have close (s : List (List Value)) (k : ∀ l ∈ s, ∀ v ∈ l, IsData v) (a : ¬c = '"') (b : ¬c.isDigit) (d : ¬c = '-') : Fine (readByte (s, none, false, none) c) := by
    unfold readByte; dsimp only; rw [if_neg a, if_neg b, if_neg d]; refine ⟨?_, nofun⟩; dsimp only [Option.elim]
    have one : ∀ l ∈ ([] :: s).take 10, ∀ v ∈ l, IsData v := fun l m => (List.mem_cons.1 (List.mem_of_mem_take m)).elim (by rintro rfl; nofun) (k l)
    split
    · exact one
    · exact one
    iterate 2 simp only [List.forall_mem_cons] at k ⊢; exact ⟨⟨data_list.2 fun v m => k.1 v (List.mem_reverse.1 m), k.2.1⟩, k.2.2⟩
    exact k
  cases word with
  | some s =>
    unfold readByte; dsimp only; split
    · exact ⟨push (data_text (w s rfl)), nofun⟩
    · refine ⟨h, fun _ e => ?_⟩; cases e; simpa using ⟨w s rfl, fun e => ‹¬c = '"'› e.symm⟩
  | none =>
    by_cases a : c = '"'; · unfold readByte; dsimp only; rw [if_pos a]; exact ⟨h, fun _ e => by cases e; simp⟩
    by_cases b : c.isDigit; · unfold readByte; dsimp only; rw [if_neg a, if_pos b]; exact ⟨h, nofun⟩
    by_cases d : c = '-'; · unfold readByte; dsimp only; rw [if_neg a, if_neg b, if_pos d]; exact ⟨h, nofun⟩
    have := fun s k => close s k a b d
    unfold readByte at this ⊢; dsimp only at this ⊢; simp only [if_neg a, if_neg b, if_neg d] at this ⊢
    cases digits; · exact this _ h
    exact this _ (push (data_int _))
theorem paired_data : ∀ {l : List Value}, (∀ v ∈ l, IsData v) → ∀ x ∈ paired l, IsData (.atom (.text x.1)) ∧ IsData x.2 := by
  intro l; fun_induction paired l with
  | case1 k v l ih => simp only [List.forall_mem_cons]; exact fun h => ⟨⟨h.1, h.2.1⟩, ih h.2.2⟩
  | case2 => exact fun _ => nofun
theorem holds (file : String) : FileHolds file (readFile file) := by
  unfold readFile; cases e : readData file with
  | none => exact .inl rfl
  | some v =>
    have j := json_readData e; rw [json_eq, String.empty_append] at j
    have p : Fine (file.foldl readByte ([[]], none, false, none)) := by
      rw [String.foldl_eq_foldl_toList]; exact List.foldlRecOn (motive := Fine) _ _ ⟨by simp, nofun⟩ fun _ h _ _ => readByte_fine h
    unfold readData at e; split at e; swap; · cases e
    rename_i s; have d := p.1 _ (by rw [s]; exact .head _) _ (.head _)
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e; cases e; refine .inr ⟨j, ?_⟩
    dsimp only [Option.getD]; split_ifs; exacts [fun _ _ m => paired_data (data_list.1 d) _ m, d]
theorem base_entry {d : String} (h : '/' ∉ d.toList) (p : String) : base (d ++ "/" ++ p) = d ∧ base d = d := by
  have all : ∀ x ∈ d.toList, decide (x ≠ '/') := fun x m => decide_eq_true fun e => h (e ▸ m)
  unfold base; rw [String.toList_append, String.toList_append, List.append_assoc, List.takeWhile_append_of_pos all, List.takeWhile_eq_self_iff.2 all]; simp
theorem no_slash (file : String) : '/' ∉ (Dsl.fileDigest file).toList := by
  rw [Dsl.fileDigest, hexOf, String.toList_ofList]; intro m; obtain ⟨x, -, m⟩ := List.mem_flatMap.1 m
  have k : ∀ n < 16, '/' ≠ n.digitChar := by decide
  have := x.toNat_lt; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; exact m.elim (k _ (by omega)) (k _ (by omega))
theorem worded_eq : Statements.worded = Dsl.worded := rfl
theorem entries_eq : Statements.entries = Dsl.entries := rfl
theorem readOne_eq (file : String) : readOne file = (Dsl.fileDigest file, readFile file) :: Statements.entries (Dsl.fileDigest file) (readFile file) := by
  rw [entries_eq, readOne]; refine List.filter_eq_self.2 fun x m => decide_eq_true ?_
  have b := base_entry (no_slash file); generalize Dsl.fileDigest file = d at *; generalize readFile file = v at *
  rcases List.mem_cons.1 m with rfl | m; · exact (b "").2
  cases v <;> try cases m
  obtain ⟨⟨k, y⟩, -, m⟩ := List.mem_flatMap.1 m
  rcases List.mem_cons.1 m with rfl | m; · exact (b _).1
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 m; exact String.append_assoc ▸ (b _).1
theorem guard_ok {p : Prop} [Decidable p] {u} : (guard p : Option Unit) = some u ↔ p := by by_cases h : p <;> simp [guard, h] <;> rfl
abbrev Found (files : List String) (x : String × Dsl.Spec) : Prop := ∃ own, "spec 3\n" ++ own ∈ files ∧ Statements.fileDigest ("spec 3\n" ++ own) = x.1 ∧ printText x.2 = some own
theorem attach_ok {text files s} (e : attachFiles text files = some s) : (s.toSpec = text ∧ (printText text).isSome ∧ s.IsRegular ∧ s.HasFiles files) ∧ (∀ x ∈ s.models, Found files x) ∧
    s.contents = readFiles files ∧ (∀ t ∈ s.inner :: s.models.map (·.2.modelAlone), ∀ d ∈ t.files, ((readFiles files).lookup d).isSome) ∧
    ∀ x ∈ s.families.flatMap (fun x => (x.fields ++ x.variants.flatten).map (·.2)) ++ s.blocks.map (·.tokenizer), ∀ d ∈ x.files, ((readFiles files).lookup d).isSome := by
  simp only [attachFiles, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, guard_ok] at e
  obtain ⟨_, ⟨p, r, f, z, n, t⟩, rfl⟩ := e
  refine ⟨⟨rfl, p, r, ⟨files.map readFile, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x _ => holds x), ?_⟩, fun u a m i _ _ j _ _ k => (n u (a.elim (· ▸ .head _) fun ⟨_, a⟩ => .tail _ (List.mem_map_of_mem (f := (·.2)) a)) m i _ j _ k).imp_right fun h => ?_, fun b m => (t b m).imp_right fun h => ?_⟩, fun x m => ?_, rfl, f, z⟩
  · rw [← List.map_id files, List.map_map, List.zip_map', List.flatMap_map, List.map_id]; exact List.flatMap_congr fun x _ => by rw [readOne_eq, ← digest_eq]; rfl
  · obtain ⟨d, -, h⟩ := List.any_eq_true.1 h; exact ⟨d.1, of_decide_eq_true h⟩
  · obtain ⟨d, -, h⟩ := List.any_eq_true.1 h; obtain ⟨a, h⟩ := of_decide_eq_true h; split at h; swap; · cases h
    exact ⟨d.1, _, a, ‹_›⟩
  · obtain ⟨j, -, k⟩ := List.mem_filterMap.1 m
    simp only [Option.bind_eq_some_iff, Option.some.injEq, guard_ok] at k
    obtain ⟨file, f, _, t, _, -, _, w, rfl⟩ := k
    exact ⟨_, t ▸ List.mem_of_find?_eq_some f, by rw [← t, digest_eq]; simpa using List.find?_some f, w⟩
theorem mem_lookup {α} {l : List (String × α)} {d x} (h : l.lookup d = some x) : (d, x) ∈ l := by obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 h; simp [e]
end Proofs.Tools

open Proofs.Tools in
theorem Proved.canonicalTextFixesSpec : delta% Statements.Goal.canonicalTextFixesSpec := by
  refine ⟨fun s text e => by rw [parseTexts, show readWritten [text] = _ from Spec.read_text (ok_of e)]; rfl, fun text files s e => ?_⟩
  obtain ⟨a, b, c, f, z⟩ := attach_ok e; refine ⟨a, fun _ _ m => b _ m, fun _ files' s' e' apart => ?_⟩; obtain ⟨-, b', c', f', z'⟩ := attach_ok e'
  have one {t : Dsl.Spec} (x : t ∈ s.inner :: s.models.map (·.2.modelAlone)) (y : t ∈ s'.inner :: s'.models.map (·.2.modelAlone)) : Eval.resolve t s.contents = Eval.resolve t s'.contents := by
    unfold Eval.resolve; rw [c, c', Spec.filled_alike (f t x) (f' t y) fun a l b r c => c.1 (apart a l b r (by rw [digest_eq, digest_eq, c.2]))]
  refine ⟨fun same => ?_, fun same => ?_, fun d p q => ?_⟩
  · unfold Spec.resolvedText; rw [← same]; exact one (.head _) (same ▸ .head _)
  · have e : s.families = s'.families := congrArg (·.families) same
    have k {l : List Value} (x : ∀ v ∈ l, ∀ d ∈ v.files, ((readFiles files).lookup d).isSome) (y : ∀ v ∈ l, ∀ d ∈ v.files, ((readFiles files').lookup d).isSome) :
        ∀ n ∈ (l.flatMap (·.parts)).filterMap fun | .atom (.file name) => some name | _ => none, (s.contents.lookup n).map (n, ·) = (s'.contents.lookup n).map (n, ·) := fun n m => by
      obtain ⟨p, m, q⟩ := List.mem_filterMap.1 m; obtain ⟨v, i, m⟩ := List.mem_flatMap.1 m
      have j : base n ∈ v.files := List.mem_map_of_mem (List.mem_filterMap.2 ⟨p, m, q⟩)
      rw [c, c', lookup_alike (x v i _ j) (y v i _ j) fun a l b r c => c.1 (apart a l b r (by rw [digest_eq, digest_eq, c.2]))]
    refine ⟨?_, fun g => ?_⟩ <;> unfold Spec.part <;> dsimp only <;> rw [← e] at z' ⊢ <;> rw [same]
    · congr 1; exact List.filterMap_congr (k (fun v m => z v (List.mem_append_left _ (by simpa using m))) fun v m => z' v (List.mem_append_left _ (by simpa using m)))
    · have tok (s : Statements.Spec) : s.inner.blocks.map (·.tokenizer) = s.blocks.map (·.tokenizer) := List.map_map
      rw [← tok] at z z'; rw [← g] at z' ⊢; congr 1; exact List.filterMap_congr (k z z')
  · obtain ⟨m, p⟩ := Option.isSome_iff_exists.1 p; obtain ⟨m', q⟩ := Option.isSome_iff_exists.1 q
    obtain ⟨t, i, u, v⟩ := b _ (mem_lookup p); obtain ⟨t', i', u', v'⟩ := b' _ (mem_lookup q)
    cases (String.append_right_inj _).1 (apart _ i _ i' (u.trans u'.symm)); cases Except.ok.inj ((Spec.read_text (ok_of v)).symm.trans (Spec.read_text (ok_of v')))
    unfold Spec.judgeModel; rw [p, q]
    exact one (.tail _ (List.mem_map_of_mem (f := (·.2.modelAlone)) (mem_lookup p))) (.tail _ (List.mem_map_of_mem (f := (·.2.modelAlone)) (mem_lookup q)))
