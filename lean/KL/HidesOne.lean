-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HidesOne.lean. -/
import KL.HidesPad
import KL.ProverWords
import KL.Inv
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
theorem entails_sound {p} [Big p] {σ : Leaves (ZMod p)} {ρ now beside c why} (h : entails now beside c why) (hb : ∀ b ∈ beside, b.Holds σ ρ now) : c.Holds σ ρ now := by
  simp only [entails, decide_eq_true_eq] at h; exact h.elim (reduces_sound · hb) (· p σ ρ hb)
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

variable {p : ℕ} [Big p]
theorem ok_envAt {ps : List Var} {l : List ℕ} (h : In l (tops ps)) : Ok (envAt ps l) := fun v => by
  induction ps generalizing l with
  | nil => cases h; simp [envAt]
  | cons u ps ih =>
    rcases h with _ | ⟨ha, hl⟩
    by_cases e : u = v
    · subst e; simpa [envAt] using ha
    · have := ih hl
      simpa [envAt, List.idxOf_cons_ne _ e] using this
theorem map_envAt {ps : List Var} {l : List ℕ} (hn : ps.Nodup) (h : In l (tops ps)) : ps.map (envAt ps l) = l := by
  obtain ⟨e, -, rfl, -⟩ := In.exists_env hn h ok_zero
  exact List.map_congr_left fun v hv => envAt_map e hv
theorem writeLeaf_congr {shape : List ℕ} {x y : List ℕ → ZMod p} (h : ∀ l, In l shape → x l = y l) : writeLeaf shape x = writeLeaf shape y :=
  List.flatMap_congr fun l hl => by rw [h l (mem_box.1 hl)]
theorem uniform_fst {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B] [Nonempty Ω] [Nonempty A] [Nonempty B] (g : Ω ≃ A × B) :
    (PMF.uniformOfFintype Ω).map (fun t => (g t).1) = PMF.uniformOfFintype A := by
  ext y
  rw [PMF.map_apply, ← g.symm.tsum_eq, ENNReal.tsum_prod']
  simp only [Equiv.apply_symm_apply, PMF.uniformOfFintype_apply, Fintype.card_congr g, Fintype.card_prod]
  rw [tsum_eq_single y fun a ha => by simp [ha.symm]]
  simp only [if_true, tsum_fintype, sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
/-- Seeds that, beside the other slots, give the tape back are uniform. -/
theorem seeds_uniform {V : Type} [Fintype V] [Nonempty V] {n slots : ℕ} (own : Fin n → Fin slots) (inj : Injective own) (f : (Fin slots → V) → Fin n → V)
    (back : ∀ t t', f t = f t' → (∀ s, (∀ j, own j ≠ s) → t s = t' s) → t = t') : (PMF.uniformOfFintype _).map f = PMF.uniformOfFintype _ := by
  let g (t : Fin slots → V) : (Fin n → V) × ({s // s ∉ Set.range own} → V) := (f t, fun s => t s.1)
  have one : Injective g := fun t t' e => back t t' (congrArg Prod.fst e) fun s hs => congrFun (congrArg Prod.snd e) ⟨s, fun ⟨j, h⟩ => hs j h⟩
  have le : n ≤ slots := by simpa using Fintype.card_le_of_injective own inj
  have size : Fintype.card {s // s ∈ Set.range own} = n := (Fintype.card_congr (Equiv.ofInjective own inj).symm).trans (Fintype.card_fin n)
  refine uniform_fst (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨one, ?_⟩))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_subtype_compl, ← pow_add]
  congr 1
  simp only [Fintype.card_fin, size]; omega

section
variable {σ σ' : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {K K' : Known}
theorem Known.Agree.sumT (a : K.Agree σ σ') {ts : List Term} (h : K.reads ts) {e : Env} (he : Ok e) : sumT σ e ts ρ = sumT σ' e ts ρ := by
  have h := of_decide_eq_true h
  refine congrArg List.sum (List.map_congr_left fun t ht => congrArg _ (sumOver_congr _ he fun e he _ => congrArg List.prod (List.map_congr_left fun f hf => ?_)))
  by_cases all : ∀ i ∈ f.1.ids, i ∈ K.whole
  · exact f.1.congr (fun i hi => a.1 i (all i hi)) (fun _ _ => rfl) _
  · push Not at all
    obtain ⟨i, hi, out⟩ := all
    obtain ⟨⟨e1, w⟩, x, hx, q, hq, rfl, lo, hi⟩ := (h t ht f hf i hi).resolve_left out
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 hx
    rw [e1, hl, List.map_append]
    simpa [slip, w] using (a.2 q hq).1 _ _ (lo.trans (x.c_le e)) ((x.val_le he).trans_lt hi)
theorem In.snoc {l s : List ℕ} {r t : ℕ} : In (l ++ [r]) (s ++ [t]) ↔ In l s ∧ r ≤ t := by
  unfold In
  rw [← List.forall₂_reverse_iff, ← List.forall₂_reverse_iff (l₁ := l)]
  simp [and_comm]
theorem In.last {l s : List ℕ} {t : ℕ} (h : In l (s ++ [t])) : ∃ l' r, l = l' ++ [r] := by
  rcases l.eq_nil_or_concat with rfl | ⟨l', r, rfl⟩
  · simpa using h.length_eq
  · exact ⟨l', r, by simp⟩
theorem entry_sub (es : List (List Term)) (n : ℕ) : es.getD n [] ⊆ es.flatten := fun t ht => by
  rw [List.getD_eq_getElem?_getD] at ht
  cases e : es[n]? <;> rw [e] at ht
  exacts [(nomatch ht), List.mem_flatten.2 ⟨_, List.mem_of_getElem? e, ht⟩]
theorem How.bare_congr {how : How} (b : how.bare) (h : ∀ i ∈ how.reads, σ i = σ' i) : how.val 0 0 σ ρ = how.val 0 0 σ' ρ := by
  have key (ts : List Term) (g : ∀ i ∈ ids ts, σ i = σ' i) (e) : sumT σ e ts = sumT σ' e ts := funext fun _ => sumT_congr ts g (fun _ _ => rfl) fun _ _ _ _ => rfl
  cases how <;> cases b <;> simp only [How.val, How.reads] at h ⊢
  case stack es => exact clip_congr fun l _ => congrFun (key _ (fun i hi => h i (mem_ids.2 ((mem_ids.1 hi).imp fun _ => .imp_left (entry_sub es _ ·)))) _) _
  case body => simp only [bodyVal, key _ h]
  case coefs => simp only [key _ h]
theorem Known.Agree.step {cfg : Config} {ms : List Move} {z : State} {x : Solve} (a : K.Agree σ σ') (h : K.step cfg ms z x = some K')
    (clipped : ∀ q ∈ z.fixed, q.1 ∈ z.shown → ∀ l, (In l q.2 → σ q.1 l = σ' q.1 l) → σ q.1 l = σ' q.1 l)
    (defined : ∀ id params body, .define id params body ∈ ms → id ∈ z.shown → σ id = bodyVal σ ρ params [] body ∧ σ' id = bodyVal σ' ρ params [] body)
    (ghosts : ∀ id g, .ghost (.is id g) ∈ ms → id ∈ z.shown → σ id = g.val σ ∧ σ' id = g.val σ')
    (checks : ∀ c ∈ z.checks, c.shared cfg → c.Holds σ ρ z.now ∧ c.Holds σ' ρ z.now)
    (made : ∀ id how, x = .made id how → how.bare → σ id = how.val 0 0 σ ρ ∧ σ' id = how.val 0 0 σ' ρ) : K'.Agree σ σ' := by
  cases x with
  | made id how =>
    obtain ⟨⟨b, g⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    exact ⟨List.forall_mem_cons.2 ⟨(made _ _ rfl b).1.trans ((How.bare_congr b fun i hi => a.1 i (g hi)).trans (made _ _ rfl b).2.symm), a.1⟩, a.2⟩
  | sweep =>
    cases h
    have fill {K : Known} (a : K.Agree σ σ') (id) : (K.fill z id).Agree σ σ' := by
      simp only [Known.fill, Option.any_eq_true, decide_eq_true_eq]
      refine iteInduction (motive := (Known.Agree · σ σ')) (fun g => ?_) fun _ => a
      obtain ⟨q, hq, rfl, x, y, g⟩ | ⟨seen, s, hs, top, ht, g⟩ := g
      · exact ⟨List.forall_mem_cons.2 ⟨(a.2 q hq).2 x y (a.1 _ g), a.1⟩, a.2⟩
      refine ⟨List.forall_mem_cons.2 ⟨funext fun l => clipped _ (mem_of_lookup hs) seen l fun hl => ?_, a.1⟩, a.2⟩
      split at ht <;> rename_i w
      · obtain ⟨s', rfl⟩ := List.getLast?_eq_some_iff.1 ht
        obtain ⟨l', r, rfl⟩ := hl.last
        obtain ⟨q, hq, rfl, lo, hi⟩ := g r (In.snoc.1 hl).2
        simpa only [slip, if_pos w] using (a.2 q hq).1 _ _ lo hi
      · obtain _ | ⟨le, -⟩ := hl <;> cases ht
        obtain ⟨q, hq, rfl, lo, hi⟩ := g _ le
        simpa only [slip, if_neg w] using (a.2 q hq).1 _ _ lo hi
    refine List.foldlRecOn (motive := (Known.Agree · σ σ')) _ _ (fill a _) fun K a m hm => ?_
    cases m <;> first | exact a | exact fill a _ | skip
    case ghost f =>
      cases f <;> try exact a
      simp only [Known.pass]; split; swap; · exact a
      obtain ⟨seen, g⟩ := ‹_ ∧ _›
      exact ⟨List.forall_mem_cons.2 ⟨(ghosts _ _ hm seen).1.trans ((Ghost.congr _ fun i hi => a.1 i (g hi)).trans (ghosts _ _ hm seen).2.symm), a.1⟩, a.2⟩
    simp only [Known.pass]; split; swap; · exact a
    obtain ⟨seen, g⟩ := ‹_ ∧ _›
    refine ⟨List.forall_mem_cons.2 ⟨?_, a.1⟩, a.2⟩
    rw [(defined _ _ _ hm seen).1, (defined _ _ _ hm seen).2]
    exact clip_congr fun l hl => a.sumT g (ok_envAt hl)
  | check c why ps lo =>
    simp only [Known.step] at h
    split at h
    swap; · cases h
    rename_i u id args rest hc
    obtain ⟨⟨⟨seen, flat⟩, red, unit, apart, reads⟩, h⟩ := Option.ite_none_right_eq_some.1 h
    have key (e : Env) (he : Ok e) : σ id (args.map (Aff.val e)) = σ' id (args.map (Aff.val e)) := by
      have := (entails_sound red (fun b hb => (checks b (List.mem_filter.1 hb).1 (List.mem_filter.1 hb).2).1) e he ρ (.refl _ _)).trans
        (entails_sound red (fun b hb => (checks b (List.mem_filter.1 hb).1 (List.mem_filter.1 hb).2).2) e he ρ (.refl _ _)).symm
      rw [flat, cube, cube, hc, sumT_cons, sumT_cons, a.sumT reads he] at this
      rcases unit with rfl | rfl <;> simpa using this
    split at h
    · rename_i g
      obtain rfl := Option.some.inj h
      refine ⟨List.forall_mem_cons.2 ⟨funext fun l => clipped _ (mem_of_lookup g.2) seen l fun hl => ?_, a.1⟩, a.2⟩
      obtain ⟨e, he, rfl, -⟩ := In.exists_env apart hl ok_zero
      simpa [g.1] using key e he
    · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Option.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨v, hv, ⟨rfl, s, hs, ⟨ne, w⟩, g⟩, rfl⟩ := h
      refine ⟨a.1, List.forall_mem_cons.2 ⟨⟨fun l r h1 h2 => (show l ++ [r] = slip id l r from (if_pos w).symm) ▸ clipped _ (mem_of_lookup hs) seen _ fun hl => ?_, fun x y => by dsimp only at x y; omega⟩, a.2⟩⟩
      obtain ⟨ps', rfl⟩ := List.getLast?_eq_some_iff.1 hv
      dsimp only at h1 h2 hl ⊢
      rw [← List.dropLast_append_getLast ne, g, List.dropLast_concat] at hl
      have : In (l ++ [r - lo]) (tops (ps' ++ [v])) := by
        rw [tops, List.map_append]; exact In.snoc.2 ⟨(In.snoc.1 hl).1, by omega⟩
      obtain ⟨e, he, ee, -⟩ := In.exists_env apart this ok_zero
      rw [List.map_append] at ee
      obtain ⟨rfl, ev⟩ := List.append_inj' ee rfl
      have ev : lo + e v = r := by have : e v = r - lo := by simpa using ev
                                   omega
      simpa [ev] using key e he
/-- Leaves that fit the same seeds agree on the parts that items show. -/
theorem parts_agree {G pub} {view : View} {ms z k} {seed : ℕ → List ℕ → List ℕ → ZMod p} (c : ∀ (j : ℕ) (item : Item), view.items[j]? = some item → item.Fits z (showings G pub view ms k) σ (seed j))
    (c' : ∀ (j : ℕ) (item : Item), view.items[j]? = some item → item.Fits z (showings G pub view ms k) σ' (seed j)) (same : ∀ id i q n, .residue id i q n ∈ view.items → σ q = σ' q) :
    ∀ q ∈ view.items.flatMap (Item.parts (view.answers ++ queried ms)), PartAgrees σ σ' q := fun q hq => by
  obtain ⟨item, hj, g⟩ := List.mem_flatMap.1 hq
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hj
  refine ⟨fun l r lo hi => ?_, fun x y e => ?_⟩; swap
  · cases item <;> simp only [Item.parts, List.mem_map, List.mem_singleton, List.mem_ite_nil_left, List.mem_ite_nil_right, List.not_mem_nil] at g
    case told => subst g; exact (c j _ hj).trans ((congrArg _ e).trans (c' j _ hj).symm)
    case rows => obtain ⟨u, -, rfl⟩ := g; split_ifs at x y <;> dsimp only at x y <;> omega
    all_goals (first | obtain ⟨-, rfl⟩ := g | subst g); dsimp only at x y; omega
  cases item
  case told => obtain rfl := List.mem_singleton.1 g; dsimp only at lo hi; omega
  case pair =>
    simp only [Item.parts] at g; split at g; · cases g
    obtain rfl := List.mem_singleton.1 g
    obtain rfl := le_antisymm lo (Nat.le_of_lt_succ hi)
    unfold slip; rw [if_neg ‹_›]; exact (c j _ hj l).trans (c' j _ hj l).symm
  case residue =>
    simp only [Item.parts] at g; split at g; swap; · cases g
    obtain rfl := List.mem_singleton.1 g
    obtain rfl := le_antisymm lo (Nat.le_of_lt_succ hi)
    have a := c j _ hj l; have b := c' j _ hj l
    rw [same _ _ _ _ (List.mem_of_getElem? hj)] at a
    unfold slip; rw [if_pos ‹_›]; exact a.trans b.symm
  · cases g
  swap
  · obtain rfl := List.mem_singleton.1 g
    obtain rfl := le_antisymm lo (Nat.le_of_lt_succ hi)
    have a := c j _ hj l; have b := c' j _ hj l
    unfold slip; split_ifs at a b ⊢ <;> exact a.trans b.symm
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 g
  obtain ⟨hu, e⟩ := List.mem_filter.1 hu
  obtain ⟨w, hw, e1, e2⟩ : ∃ w ∈ showings G pub view ms k, w.id = u.1 ∧ w.f = u.2.1 := by
    rcases List.mem_append.1 hu with hu | hu
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hu), rfl, rfl⟩
    · obtain ⟨m, hm, g⟩ := List.mem_filterMap.1 hu
      split at g
      · obtain rfl := Option.some.inj g
        exact ⟨_, List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hm, rfl⟩), rfl, rfl⟩
      · cases g
  have e3 := e2.trans (of_decide_eq_true e)
  have a := c j _ hj w hw e3; have b := c' j _ hj w hw e3
  rw [e1] at a b
  split_ifs at a b lo hi ⊢ with x y
  · exact congrFun (a.trans b.symm) _
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le lo
    have lt := Nat.lt_of_add_lt_add_left hi
    simpa only [slip, if_pos y] using (a l r lt).trans (b l r lt).symm
  · cases hi
/-- A mask that passes the own checks is the one that the view gives. -/
theorem View.mask_eq {view : View} {cfg : Config} {z : State} {shape mine} {b : List ℕ → ZMod p} (h : view.masked cfg z shape) (fin : z.final cfg) (own : mask ∈ cfg.own)
    (pass : (z.checks.filter (!·.shared cfg)).all (·.check (withOwn cfg σ (update mine mask (readLeaf shape (writeLeaf shape b)))) ρ)) :
    writeLeaf shape (bodyVal (withOwn cfg σ mine) ρ view.maskCheck.1 [] (view.maskCheck.2.map Term.neg)) = writeLeaf shape b := by
  obtain ⟨red, out, apart, rfl⟩ := of_decide_eq_true h
  have key := entails_sound red fun c hc => have a := fin.2.2 c (List.mem_filter.1 hc).1; (Claim.check_iff a.1 a.2.1).1 (List.all_eq_true.1 pass c hc)
  refine writeLeaf_congr fun l hl => ?_
  have := key _ (ok_envAt hl) ρ (.refl _ _)
  rw [cube, sumT_cons, val_one, val_leaf, map_envAt apart hl, withOwn, if_pos own, update_self, readLeaf_writeLeaf, clip_in _ hl, Int.cast_one, one_mul,
    sumT_congr (σ' := withOwn cfg σ mine) _ (fun i hi => by simp only [withOwn, update_of_ne (ne_of_mem_of_not_mem hi out)]) (fun _ _ => rfl) fun _ _ _ _ => rfl] at this
  rw [bodyVal, clip_in _ hl, cube, sumT_neg]
  exact (eq_neg_of_add_eq_zero_left this).symm
end
theorem System.Consistent.unique {S : System p} {H : Plans} {batch : Bool} (h : H.determined S.toPrograms batch) {size tosses seen table}
    {seeds : Tape p (H.viewOf batch).items.length size} {σ σ'} (c : S.Consistent batch (H.viewOf batch) tosses seen table seeds σ)
    (c' : S.Consistent batch (H.viewOf batch) tosses seen table seeds σ') : ∀ i ∈ (S.lastState batch).shown, σ i = σ' i := by
  have known (i hi) := (c.known i hi).trans (c'.known i hi).symm
  have fold : ∀ (xs : List Solve) (K K' : Known), xs ⊆ (H.viewOf batch).solve → xs.foldlM (Known.step (S.cfg batch) (S.firstMoves batch) (S.lastState batch)) K = some K' →
      K.Agree σ σ' → K'.Agree σ σ' := by
    intro xs
    induction xs with
    | nil => intro K K' _ e a; obtain rfl := Option.some.inj e; exact a
    | cons x xs ih =>
      intro K K' sub e a
      obtain ⟨K₁, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      refine ih _ _ (fun _ m => sub (.tail _ m)) e2 (a.step e1 (fun q hq s l g => ?_) (fun _ _ _ m s => ⟨c.defined _ _ _ m s, c'.defined _ _ _ m s⟩) (fun _ _ m s => ⟨c.ghosts _ _ m s, c'.ghosts _ _ m s⟩)
        (fun d hd s => ⟨c.checks d hd s, c'.checks d hd s⟩) fun _ _ u b => ⟨c.made _ _ (sub (u ▸ .head _)) b, c'.made _ _ (sub (u ▸ .head _)) b⟩)
      by_cases b : q.1 ∈ (S.part batch).book.base
      · rw [known _ (by simp [b])]
      · rw [← (c.clipped q hq s).resolve_left b, ← (c'.clipped q hq s).resolve_left b]
        unfold clip; split
        · exact g ‹_›
        · rfl
  obtain ⟨h, -, all⟩ := of_decide_eq_true h
  have pass {σ} (c : S.Consistent batch (H.viewOf batch) tosses seen table seeds σ) : Passing S.toGround (S.cfg batch) tosses (S.firstMoves batch) (S.lastState batch) (H.viewOf batch) σ :=
    ⟨fun i hi => (c.known i (List.mem_append_left _ (List.mem_append_right _ hi))).trans (if_pos hi), c.clipped, c.defined, c.ghosts, c.checks, c.made, c.domain⟩
  refine (fun a => h.elim (fun h => let ⟨K, e, sub⟩ := (Option.any_eq_true ..).1 h; fun i hi => (fold _ _ _ (fun _ m => m) e a).1 i (of_decide_eq_true sub hi))
    fun h => h p _ tosses σ σ' S.prime a (pass c) (pass c')) ⟨fun i hi => ?_, parts_agree c.items c'.items fun _ _ _ _ m => known _ (List.mem_append_left _ (List.mem_append_right _ (of_decide_eq_true (List.all_eq_true.1 all _ m))))⟩
  · rcases List.mem_append.1 hi with hi | hi
    · rcases List.mem_append.1 hi with hi | hi
      · exact known i (List.mem_append_left _ hi)
      · cases batch
        · simp at hi
        · rcases List.mem_cons.1 hi with rfl | hi
          · exact known _ (by simp)
          · simp only [queried, List.mem_map, List.mem_filter, List.mem_filterMap, decide_eq_true_eq] at hi
            obtain ⟨q, ⟨⟨m, hm, g⟩, e⟩, rfl⟩ := hi
            split at g
            · obtain rfl := Option.some.inj g
              dsimp only at e; subst e
              exact (c.columns rfl _ _ _ _ _ hm).trans (c'.columns rfl _ _ _ _ _ hm).symm
            · cases g
    · obtain ⟨item, hj, g⟩ := List.mem_filterMap.1 hi
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hj
      split at g
      · obtain rfl := Option.some.inj g
        exact (c.items j _ hj).trans (c'.items j _ hj).symm
      · cases g
/-- Consistent leaves show the same. -/
theorem System.solved_eq (S : System p) (H : Plans) {batch : Bool} (h : H.determined S.toPrograms batch) {size tosses seen table}
    {seeds : Tape p (H.viewOf batch).items.length size} {σ} (c : S.Consistent batch (H.viewOf batch) tosses seen table seeds σ) :
    S.solved batch (H.viewOf batch) tosses seen table seeds = visible (S.lastState batch) σ := funext fun i => by
  unfold System.solved visible
  split
  · exact (Classical.epsilon_spec ⟨σ, c⟩).unique h c i ‹_›
  · rfl
end KL
