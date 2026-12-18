-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeBackKit.lean: leaves made from a world keep the file's rules. -/
import KL.BridgeBack
import KL.BridgeOk
set_option linter.unusedSectionVars false
namespace KL.Bridge
open Finset Function _root_.KL.Even Spec Ends
variable {p : ℕ} {σ τ : Leaves (ZMod p)} {e : Env}

abbrev Make.In (x : Make) (l : List ℕ) : Prop := List.Forall₂ (fun g i => i < volume (tops g)) x.groups l
def Make.val (x : Make) (σ : Leaves (ZMod p)) (l : List ℕ) : ZMod p := if x.In l then sumT σ (envAt x.groups.flatten (x.groups.zipWith digits l).flatten) x.body 0 else 0
theorem Make.val_congr {x : Make} (h : ∀ j ∈ ids x.body, τ j = σ j) : x.val τ = x.val σ := funext fun l => by
  unfold val; rw [sumT_congr _ h (fun _ _ => rfl) fun _ _ _ _ => rfl]
theorem exists_made {α : Type} (k : α → Make) (f : α → Leaves (ZMod p) → List ℕ → ZMod p) (hf : ∀ x σ τ, (∀ j ∈ ids (k x).body, τ j = σ j) → f x τ = f x σ) :
    ∀ (l : List α) (seen) (σ : Leaves (ZMod p)), ordered (l.map k) seen → ∃ ω : Leaves (ZMod p), (∀ j, seen.contains j ∨ (∀ x ∈ l, (k x).id ≠ j) → ω j = σ j) ∧ ∀ x ∈ l, ω (k x).id = f x ω
  | [], _, σ, _ => ⟨σ, fun _ _ => rfl, nofun⟩
  | x :: l, seen, σ, h => by
    simp only [List.map_cons, ordered, Bool.and_eq_true, Bool.not_eq_true', Std.HashSet.contains_insertMany_list, Bool.or_eq_false_iff] at h
    obtain ⟨ω, a, b⟩ := exists_made k f hf l _ (update σ (k x).id (f x σ)) h.2
    simp only [Std.HashSet.contains_insert, Std.HashSet.contains_insertMany_list, Bool.or_eq_true] at a
    refine ⟨ω, fun j c => ?_, List.forall_mem_cons.2 ⟨?_, b⟩⟩
    · have : j ≠ (k x).id := by rintro rfl; rcases c with c | c; exacts [by simp [c] at h, c x (by simp) rfl]
      rw [a j (c.imp (fun c => .inr (.inl c)) fun c y m => c y (by simp [m])), update_of_ne this]
    · rw [a _ (by simp), update_self]
      exact (hf _ _ _ fun j m => by rw [a j (by simp [m]), update_of_ne (by rintro rfl; simp [m] at h)]).symm
theorem Make.val_at {x : Make} (c : ∀ t ∈ x.body, t.free ⊆ x.groups.flatten) (he : Ok e) : x.val τ ((x.groups.map radix).map (Aff.val e)) = sumT τ e x.body 0 := by
  have a (gs : List (List Var)) : (gs.zipWith digits ((gs.map radix).map (Aff.val e))).flatten = gs.flatten.map e := by induction gs <;> simp_all [digits_radix he]
  have b : x.In ((x.groups.map radix).map (Aff.val e)) := by simp [In, List.forall₂_map_right_iff, List.forall₂_same, radix_lt he]
  simp only [val, if_pos b, a]
  exact sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun t m v hv => envAt_map e (c t m hv)
theorem Make.head_val {x : Make} (h : τ x.id = x.val τ) (c : ∀ t ∈ x.body, t.free ⊆ x.groups.flatten) (he : Ok e) : x.head.1.val τ 0 (x.head.2.map (Aff.val e)) = sumT τ e x.body 0 :=
  (congrFun h _).trans (val_at c he)
variable [Big p] {Gr : Ground p}
theorem boxed_all {a s P} (h : (boxed a s).Holds τ 0 P) (l) (hl : In l s) : P [] (τ a l) := by
  refine RulesKit.all_env (vs := s.mapIdx fun i n => ⟨n, i⟩) (P := fun l => P [] (τ a l)) ?_ (fun e he => by simpa [boxed, leaf, Head.val] using h e ⟨he, nofun⟩) l (by rwa [tops_box])
  exact List.Nodup.of_map Var.name (by rw [show List.map Var.name _ = List.range s.length from List.ext_getElem (by simp) (by simp)]; exact List.nodup_range)
def filling (A : Stage) (own : String → ℕ) (V : World) (σ : Leaves (ZMod p)) (n : Nm) : List ℕ → ZMod p := if n.kind = .cell then fun l => (V n l : ℤ) else values A [] own σ n
theorem stated_true {A : Stage} (hA : A.Fine p) {U R} (h : R.Hold (least U)) (w : ∀ e, Ok e → sumT (fun _ => σ wts) e A.word 0 = A.d) : True' (plus A.N U σ) 0 (A.stated R) := by
  have s (e : Env) : (fun v => (subBy [] v).val e) = e := by simp [subBy]
  intro x m e he
  simp only [Stage.stated, par_eq, List.cons_append, List.mem_cons, List.mem_append, List.mem_filterMap, List.mem_map, id, Option.map_eq_some_iff, Option.ite_none_left_eq_some] at m
  rcases m with rfl | (⟨_, ⟨a, m, rfl⟩, k⟩ | ⟨q, m, z, g, k, rfl⟩) | ⟨q, m, g, k, rfl⟩
  · have : sumT (plus A.N U σ) e ((A.word.mapM (re var ([moved far ·]))).getD A.word) 0 = sumT (plus A.N U σ) e A.word 0 := by
      cases k : A.word.mapM (re var ([moved far ·])); rfl; exact sumT_mapM (fun _ _ => re_var) k
    rw [within_zero, Nil, sumT_cons, this, sumT_congr (σ' := fun _ => σ wts) _ (fun j c => by rw [hA.word j c]; exact plus_low (by decide)) (fun _ _ => rfl) fun _ _ _ _ => rfl, w e he.1]; simp
  · obtain ⟨ts, k', rfl⟩ := Option.map_eq_some_iff.1 k
    rw [within_zero, Nil, lower_val a e (hA.m ▸ k'), sumT_nil, add_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, hA.prime]; exact (h e he.1).zero a m
  · have := (h e he.1).bits q m (e ⟨q.2 - 1, far⟩) (by have := he.1 ⟨q.2 - 1, far⟩; simp at this; omega)
    exact ⟨q.1.bits (least U) e (e ⟨q.2 - 1, far⟩), by dsimp only; omega, by dsimp only; omega, by rw [(Stage.Fine.entry_val k).2, s]; simp [Spec.Cell.bits, least]⟩
  · have := (h e he.1).within q m
    exact ⟨_, this.1, this.2, by rw [(Stage.Fine.entry_val k).2, s]; simp [least]⟩
theorem getD_lt : ∀ {gs : List (List Var)} {l}, List.Forall₂ (fun g i => i < volume (tops g)) gs l → ∀ j, l.getD j 0 < volume (tops (gs.getD j []))
  | _, _, .nil, _ => by simp [volume, tops]
  | _, _, .cons h _, 0 => h
  | _, _, .cons _ k, j + 1 => getD_lt k j

theorem back_good {A : Stage} (hA : A.Fine p) {own base owns R owed h} (c : backFaults A own (wts :: guardWts :: base) owns R owed h = []) (keys : ∀ j ∈ A.pub.keys, j < far)
    (cw : wts ∉ owns) (cg : guardWts ∉ owns) (V : World) (β : Leaves (ZMod p)) : ∃ ω : Leaves (ZMod p), (∀ j ∈ wts :: guardWts :: base, ω j = β j) ∧ ∀ σ : Leaves (ZMod p), (∀ j ∉ owns, j ∈ h.touched base → σ j = ω j) →
      Even.Pub σ A.pub → R.Hold (least (filling A own V σ)) → (∀ e, Ok e → sumT (fun _ => σ wts) e A.word 0 = A.d) → (∀ e, Ok e → ∀ args ∈ blanks owed, σ wts (args.map (Aff.val e)) = 0) → Gr.Format (σ wts) → owed.Holds Gr σ 0 0 ∧
        ∀ r, (A.beside (h.makes.flatMap Make.said ++ A.stated R).toArray own h.view r).Good (plus A.N (filling A own V σ) σ) 0 := by
  simp only [backFaults, hA.m, List.append_eq_nil_iff, par_eq, List.flatten_eq_nil_iff, List.forall_mem_map, need_nil, decide_eq_true_eq] at c
  obtain ⟨⟨⟨o, nm, low, fr, mk⟩, cc⟩, cd⟩ := c
  obtain ⟨ω, keep, made⟩ := exists_made id Make.val (fun _ _ _ => Make.val_congr) _ _ (plus A.N (filling A own V β) β) (by rwa [List.map_id])
  have fix : ∀ j ∈ wts :: guardWts :: base, ω j = β j := fun j m => by
    rw [keep j (.inl (by rwa [Std.HashSet.contains_ofList, List.contains_iff_mem])), plus_low (low j (List.mem_append_left _ m))]
  refine ⟨ω, fix, fun σ same pub hold word blank format => ?_⟩
  have given j (m : j ∈ wts :: guardWts :: base) (k) := same j k (List.mem_append_left _ m)
  replace same x m j c k := same j k (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, m, c⟩))
  generalize hU : filling A own V σ = U at hold
  have reads : ∀ n, n.kind ≠ .cell → U n = values A [] own σ n := fun n k => by rw [← hU, filling, if_neg k]
  have made : ∀ x ∈ h.makes, plus A.N U σ x.id = x.val (plus A.N U σ) := fun x m => by
    obtain ⟨a, b, -, -, c⟩ := mk x m
    rw [plus_low a, same x m _ (.head _) b, show ω x.id = _ from made x m]
    refine (Make.val_congr fun j k => ?_).symm
    by_cases f : j < far
    · rw [plus_low f, same x m j (.tail _ k) (c j k).1]
    · rw [keep j (.inr fun y m k => f (k ▸ (mk y m).1))]; simp only [plus, if_neg f]
      cases hn : A.N.all[j - far]? with
      | none => rfl
      | some n =>
        have := (c j k).2.resolve_left f n hn
        simp only [Option.elim_some, ← hU, filling, values, given _ (by simp) cw, given _ (by simp) cg, fix wts (by simp), fix guardWts (by simp),
          free_congr (A := A) (τ := σ) (σ := β) fun q m => (given _ (fr q m).1 (fr q m).2).trans (fix _ (fr q m).1)]
        cases k : n.kind <;> first | rfl | exact absurd k this
  have hyps : True' (plus A.N U σ) 0 (h.makes.flatMap Make.said ++ A.stated R) := fun y m => (List.mem_append.1 m).elim (fun m e he => by
    obtain ⟨x, k, m⟩ := List.mem_flatMap.1 m
    have := Make.head_val (made x k) (mk x k).2.2.2.1 he.1
    simp only [Make.said, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp [within_zero, Nil, this]) (stated_true hA hold word y)
  have good (r) : (A.beside (h.makes.flatMap Make.said ++ A.stated R).toArray own h.view r).Good (plus A.N U σ) 0 := by
    rw [Stage.beside, hA.m]
    exact scene_good hyps (hA.defs _ _ _ (fun n k => by rw [reads n (by simp [k]), values, k]) pub) (laid_all reads _) (own_all reads _) r
  refine ⟨?_, good⟩
  have pub := pub_plus (N := A.N) (U := U) pub keys
  rw [← Props.congr (σ := plus A.N U σ) _ fun j m => plus_low (low j (List.mem_append_right _ m))]
  have format : Gr.Format (plus A.N U σ wts) := by rwa [plus_low (by decide)]
  rw [← plus_low (N := A.N) (U := U) (σ := σ) (j := wts) (by decide)] at blank
  generalize plus A.N U σ = τ at *
  simp only [Props.names, List.flatMap_eq_nil_iff, List.append_eq_nil_iff] at nm
  replace nm := nm.1
  refine ⟨fun x m e he ρ _ => ?_, fun d m => ?_⟩
  · rw [(nm x m).1, cube, sumT_congr (ρ' := 0) _ (fun _ _ => rfl) (by simp [(nm x m).2]) fun _ _ _ _ => rfl]
    replace cc := cc x m
    split at cc
    · have := hyps _ (List.mem_of_getElem? (by simpa only [need_nil, decide_eq_true_eq, List.getElem?_toArray] using cc)) e ⟨he, by simp⟩
      rwa [within_zero] at this
    · exact Scene.zero_ok (good _) cc e ⟨he, nofun⟩
    · rename_i r _
      replace cc := List.flatMap_eq_nil_iff.1 cc _ (List.mem_range.2 (he.lt r))
      cases k : Eqn.inst [(r, num (e r))] ⟨none, [], x.terms⟩ <;> rw [k] at cc
      · cases cc
      obtain ⟨a, -, b⟩ := Eqn.sub_at (σ := τ) (i := 0) (Option.ite_none_right_eq_some.1 k).2 e
      rw [show (fun v => (subBy [(r, num (e r))] v).val e) = e from funext fun v => by unfold subBy; rw [List.lookup_cons]; split <;> simp_all] at b
      simp only [Option.elim] at cc
      split_ifs at cc with s; swap; · exact b.symm.trans (Scene.zero_ok (good _) cc e ⟨he, a.2 nofun⟩)
      refine b.symm.trans ((Eqn.opened_iff (P := Nil) (G := A.G) (good h.view.route).defs).1 (fun u hu => ?_) e ⟨he, a.2 nofun⟩)
      obtain ⟨t, -, s⟩ := List.any_eq_true.1 s
      split at s; swap; · cases s
      obtain ⟨s, z⟩ := of_decide_eq_true s
      obtain ⟨n, x, y, d⟩ := Scene.ranged_ok (good _) z u hu
      simp only [sumT_cons, val_one, sumT_nil, add_zero, Int.cast_one, one_mul] at d
      rcases s with s | s <;> rw [Nil, s] <;> rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp [Term.val, d]
    · obtain ⟨args, a, -⟩ := List.any_eq_true.1 (need_nil.1 cc)
      have := blank e he args (List.filterMap_subset _ (by simpa using m) a)
      simp only [blanks, List.mem_filterMap, List.mem_singleton, exists_eq_left] at a
      split at a <;> cases a
      simp [*, Head.val]
    · simpa using Scene.word_ok (good _) cc he
    · rename_i k _
      cases a : h.makes.toArray[k]? <;> rw [a] at cc
      · cases cc
      rename_i y
      have m : y ∈ h.makes := List.mem_of_getElem? (by simpa using a)
      simp only [Option.elim, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at cc
      have this (l : List ℕ) : τ y.id l = 0 ∨ τ y.id l = 1 := by
        by_cases c : y.In l
        · obtain ⟨u, hu, rfl⟩ := exists_groups c (mk y m).2.2.1
          obtain ⟨n, a, b, d⟩ := Scene.ranged_ok (good _) cc.2 u ⟨hu, nofun⟩
          simp only [sumT_cons, val_one, Make.head, Head.val, sumT_nil, add_zero, Int.cast_one, one_mul] at d
          rw [d]; rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp
        · rw [made y m, Make.val, if_neg c]; exact .inl rfl
      rw [cc.1]; generalize Prod.snd (List.headD _ y.head) = args
      rcases this (args.map (Aff.val e)) with a | a <;> simp [Head.val, a]
    · rename_i k j _
      simp only [need_nil, Option.any_eq_true, decide_eq_true_eq] at cc
      obtain ⟨y, a, b, c⟩ := cc
      generalize Prod.snd (List.headD _ y.head) = args at b c
      have : ¬ y.In (args.map (Aff.val e)) := fun i => by
        have := getD_lt i j; have d := Aff.c_le e (args.getD j (num 0))
        rw [← List.getD_map args (num 0) (Aff.val e), val_num] at d; omega
      simp [b, Head.val, made y (List.mem_of_getElem? (by simpa using a)), Make.val, this]
    · rename_i k r vs _
      simp only [List.append_eq_nil_iff, need_nil, Option.any_eq_true, decide_eq_true_eq, List.all_eq_true] at cc
      obtain ⟨⟨n, y, a, b, c⟩, z⟩ := cc
      by_cases l : e r < volume (tops vs)
      · obtain ⟨u, hu, v, w⟩ := exists_radix n _ l e he
        cases k : Eqn.sub (subBy [(r, radix vs)]) ⟨none, [], x.terms⟩ <;> rw [k] at z
        · cases z
        obtain ⟨a, -, b⟩ := Eqn.sub_at (σ := τ) (i := 0) k u
        refine (sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun t m j i => ?_).trans (b.symm.trans (Scene.zero_ok (good _) z u ⟨hu, a.2 nofun⟩))
        unfold subBy; rw [List.lookup_cons]; split <;> simp_all [w j ((c t m).2.1 j i)]
      refine List.sum_eq_zero (List.forall_mem_map.2 fun ⟨_, _, fs⟩ m => ?_)
      obtain ⟨rfl, -, ⟨_, args⟩, f, rfl, d⟩ := c _ m
      obtain ⟨_, rfl⟩ := List.head?_eq_some_iff.1 f
      have : ¬ y.In (args.map (Aff.val e)) := fun i => by
        have := getD_lt i 2; rw [← val_num (e := e) 0, List.getD_map, show args.getD 2 _ = _ from d, val_var] at this; omega
      simp [Term.val, Head.val, made y (List.mem_of_getElem? (by simpa using a)), Make.val, this]
  · replace cd := cd d m
    split at cd
    · exact boxed_all (Scene.ranged_ok (good _) cd)
    · rename_i a s V top
      cases k : (filled A.pub owed.debts).lookup (V, top) <;> rw [k] at cd
      · cases k : rooted A.pub a s V top <;> rw [k] at cd
        · cases cd
        refine boxed_all (P := fun _ x => ∃ v ≤ top, x = τ V [v]) fun e he => ?_
        simpa [boxed, leaf, Head.val] using (rooted_iff pub k e).2.1 (Scene.zero_ok (good _) cd e ⟨he.1, by simp [(rooted_iff pub k e).1]⟩)
      · rename_i q
        obtain ⟨_, _, k, -⟩ := List.lookup_eq_some_iff.1 k
        have := (List.mem_filter.1 (show ((V, top), q) ∈ filled A.pub owed.debts by simp [k])).2
        simp only [Option.any_eq_true, decide_eq_true_eq, List.all_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map, List.mem_range] at this
        obtain ⟨f, hf, b, c⟩ := this
        intro l hl
        obtain ⟨n, x, y, z⟩ := boxed_all (Scene.ranged_ok (good _) cd) l hl
        obtain ⟨v, hv, w⟩ := c (n - q.1).toNat (by omega)
        exact ⟨v, by omega, by rw [z, pub _ _ hf]; simp only [w]; congr 1; omega⟩
    · exact format
    · cases cd
theorem back_ok {A : Stage} (hA : A.Fine p) {own base owns R owed h} (c : backFaults A own (wts :: guardWts :: base) owns R owed h = []) (keys : ∀ j ∈ A.pub.keys, j < far)
    (cw : wts ∉ owns) (cg : guardWts ∉ owns) (V : World) (β : Leaves (ZMod p)) : ∃ ω : Leaves (ZMod p), (∀ j ∈ wts :: guardWts :: base, ω j = β j) ∧ ∀ σ : Leaves (ZMod p), (∀ j ∉ owns, σ j = ω j) →
      Even.Pub σ A.pub → R.Hold (least (filling A own V σ)) → (∀ e, Ok e → sumT (fun _ => σ wts) e A.word 0 = A.d) → (∀ e, Ok e → ∀ args ∈ blanks owed, σ wts (args.map (Aff.val e)) = 0) → Gr.Format (σ wts) → owed.Holds Gr σ 0 0 :=
  (back_good hA c keys cw cg V β).imp fun _ => .imp_right fun k σ a b c d e f => (k σ (fun j x _ => a j x) b c d e f).1
end KL.Bridge
