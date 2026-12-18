-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CompleteHow.lean. -/
import KL.HidesWalk
import KL.CompleteCube
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
open RulesKit
variable {p : ℕ} [Big p] {ω σ σ' : Leaves (ZMod p)} {rand : ℕ → List ℕ → List ℕ → ZMod p} {ρ ρ' : Coins (ZMod p)} {now now' slots size : ℕ} {how : How}

theorem closedIn.cp_mono {ps pend ts} (h : closedIn now ps pend ts) (hn : now ≤ now') : closedIn now' ps pend ts :=
  ⟨fun k hk => (h.1 k hk).imp_left (·.trans_le hn), h.2⟩
theorem How.cp_ok_mono (h : how.ok now slots size) (hn : now ≤ now') : how.ok now' slots size := by
  cases how <;> simp only [How.ok, decide_eq_true_eq] at h ⊢ <;> first | exact h | exact ⟨h.1.cp_mono hn, h.2⟩ | exact h.cp_mono hn
theorem cp_stacked_congr (len : ℕ) : ∀ {blocks : List Block}, (∀ i ∈ blocks.flatMap fun b => [b.τ, b.load], σ' i = σ i) → stacked len σ' blocks = stacked len σ blocks
  | [], _ => rfl
  | b :: bs, h => funext fun l => by
    rw [stacked, stacked, h b.τ (by simp), h b.load (by simp), cp_stacked_congr len fun i hi => h i (List.mem_append_right _ hi)]
/-- A made leaf reads its sources and past coins. -/
theorem How.cp_val_congr (h : how.ok now slots size) (hσ : ∀ i ∈ how.reads, σ' i = σ i) (hρ : Ext now ρ ρ') : how.val ω rand σ' ρ' = how.val ω rand σ ρ := by
  cases how <;> simp only [How.ok, decide_eq_true_eq, How.reads, How.val] at h hσ ⊢
  case body => exact (bodyVal_congr h.1 (fun i hi => (hσ i hi).symm) hρ).symm
  case coefs k rest ts D =>
    congr! 3 with l x
    refine cube_sumT_congr _ _ hσ (fun j hj hr => ?_) fun _ _ _ _ => rfl
    by_cases e : j = k
    · simp [e]
    · simp only [update_of_ne e]; exact hρ j ((h.1.1 j hj).resolve_right (by simp [e, hr]))
  case binary => rw [hσ _ (by simp)]
  case count => rw [hσ _ (by simp), countsF_congr fun q hq => hσ _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))]
  case rows => exact cp_stacked_congr _ hσ
  case join => exact along_congr hσ
  case stack es =>
    exact clip_congr fun l _ => sumT_congr _ (fun i hi => hσ i (mem_ids.2 ((mem_ids.1 hi).imp fun _ => .imp_left (entry_sub es _ ·))))
      (fun k hk => hρ k ((h.1 k (mem_names.2 ((mem_names.1 hk).imp fun _ => .imp_left (entry_sub es _ ·)))).resolve_right nofun)) fun _ _ _ _ => rfl
  case eval x w _ _ _ => rw [hσ x (by simp), hσ w (by simp)]
  case ghost => exact Ghost.congr _ hσ
  case folded => rw [hσ _ (.head _)]
  case thirdCoefs => exact How.val_congr (ω := ω) (rand := rand) (ρ := ρ) (how := .thirdCoefs ..) hσ
  case thirdStack n _ _ => exact How.val_congr (ω := ω) (rand := rand) (ρ := ρ) (how := .thirdStack n ..) hσ
  case foldAt w _ z _ => rw [hσ w (by simp), hσ z (by simp)]
  case low => exact How.val_congr (ω := ω) (rand := rand) (ρ := ρ) (how := .low ..) hσ
  case extCoefs => exact How.val_congr (ω := ω) (rand := rand) (ρ := ρ) (how := .extCoefs ..) hσ
  case extCube => exact How.val_congr (ω := ω) (rand := rand) (ρ := ρ) (how := .extCube ..) hσ
  case extStack n _ => exact How.val_congr (ω := ω) (rand := rand) (ρ := ρ) (how := .extStack n _) hσ
  case lateMasks | fairFlag => rw [hσ _ (.head _)]
  case fairStack n _ _ _ _ => exact How.val_congr (ω := ω) (rand := rand) (ρ := ρ) (how := .fairStack _ n ..) hσ
  case lateCoefs => exact How.val_congr (ω := ω) (rand := rand) (ρ := ρ) (how := .lateCoefs ..) hσ
  case lateStack n _ => exact How.val_congr (ω := ω) (rand := rand) (ρ := ρ) (how := .lateStack _ n _) hσ

theorem cp_offsets_cons (b : Block) (bs : List Block) : offsets (b :: bs) = (0, b) :: (offsets bs).map fun q => (b.cnt + q.1, q.2) := by
  simp only [offsets, List.mapIdx_cons]
  exact congrArg₂ _ rfl (List.ext_getElem (by simp) (by simp))
theorem cp_offsets_mem : ∀ {blocks : List Block} {q}, q ∈ offsets blocks → q.2 ∈ blocks
  | b :: bs, q, h => by
    rw [cp_offsets_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h; exact List.mem_cons_of_mem _ (cp_offsets_mem (q := u) hu)
theorem cp_stacked_at (len c : ℕ) {r : ℕ} : ∀ {blocks : List Block} {q}, q ∈ offsets blocks → r < q.2.cnt →
    stacked len σ blocks [c, q.1 + r] = joined q.2.T len q.2.cnt (σ q.2.τ) (σ q.2.load) [c, r]
  | b :: bs, q, h, hr => by
    rw [cp_offsets_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · simp [stacked, hr]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
      rw [stacked, if_neg (by simp; omega), ← cp_stacked_at len c hu hr]
      simp [add_assoc]
theorem cp_evaluated_holds {f x w i s col} (h : [i, s, col].Nodup) (H : σ f = encoded (i.top + 1) (col.top + 1) (s.top + 1) (σ x) (σ w)) :
    (evaluated f x w i s col).Holds σ ρ now := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  refine holds_equal.2 fun e he r _ => ?_
  simp [H, encoded_at (he.lt i) (he.lt s), val_bound, evalF, h.1.2.1, h.2.1.1]
theorem cp_cube_first {F : Type} [CommRing F] {σ : Leaves F} {ρ : Coins F} {k : Name} {ts : List Term} (h : ∀ t ∈ ts, ∀ f ∈ t.fs, f.1 ≠ .vec k) (ks e) :
    cube ks (sumT σ e ts) ρ = cube ks (sumT σ e ts) (update ρ k fun _ => ρ k 0) := by
  refine cube_rel (fun a b => ∀ j i, (j = k → i = 0) → a j i = b j i) (fun a b k w h j i hi => ?_) (fun a b g => ?_) _ _ _ fun j i hi => ?_
  · by_cases hj : j = k
    · simp [hj]
    · simpa [hj] using h j i hi
  · refine congrArg List.sum (List.map_congr_left fun t ht => congrArg _ (sumOver_ext _ _ fun e _ => ?_))
    refine congrArg List.prod (List.map_congr_left fun ⟨f, as⟩ hf => ?_)
    have := h t ht _ hf
    cases f with
    | vec j => exact g j _ fun e => absurd (congrArg _ e) this
    | pow j i | bit j i => simp only [Head.val, g j 0 fun _ => rfl]
    | _ => rfl
  · by_cases hj : j = k
    · simp [hj, hi hj]
    · simp [hj]
theorem cube_ones_term {F : Type} [CommRing F] {σ : Leaves F} {ρ : Coins F} {rest : List Name} (apart : rest.Nodup) (t : Term) (h : ∀ j ∈ rest, j ∉ names [t]) (e) :
    cube rest (fun r => Term.val σ r e ⟨t.coef, t.bound, t.fs ++ ones rest⟩) ρ = t.val σ ρ e := by
  have := cube_mul_left rest (t.val σ · e) (fun r => prodF σ r (ones rest) e) ρ fun u hu =>
    t.congr (fun _ _ => rfl) (fun k hk => hu k fun a => h k a (by simpa [names] using hk)) fun _ _ => rfl
  rw [cube_ones _ apart, mul_one] at this
  rw [← this]
  congr 1; funext u
  simp only [Term.val, prodF_append_fun, prodF_ones, mul_comm (prodF σ u t.fs _), sumOver_mul]; ring
theorem cube_coefs {F : Type} [CommRing F] {σ : Leaves F} {ρ : Coins F} {k rest} (apart : (k :: rest).Nodup) (id n : ℕ) (e) :
    cube rest (sumT σ e ((List.range n).map fun i => ⟨-1, [], coin k i :: (.leaf id, [num i]) :: ones rest⟩)) ρ = -∑ i ∈ range n, σ id [i] * ρ k 0 ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, cube_app, ih, sum_range_succ, List.map_singleton, cube_cons, cube_sumT_nil, neg_add, add_zero]
    refine congrArg _ ((cube_ones_term apart.of_cons ⟨-1, [], [coin k n, (.leaf id, [num n])]⟩ (fun j a b => (List.nodup_cons.1 apart).1 ?_) e).trans (by simp [mul_comm]))
    obtain rfl : j = k := by simpa [names, coin, Head.names] using b
    exact a
theorem laid_holds {id vs} : ∀ (parts : List (ℕ × Var)) (off), (∀ i l, σ id ((off + i) :: l) = along σ parts (i :: l)) → ∀ c ∈ laid id vs off parts, c.Holds σ ρ now
  | [], _, _ => nofun
  | q :: qs, off, h => List.forall_mem_cons.2 ⟨holds_equal.2 fun e he r _ => by simp [h, along, he q.2], laid_holds qs _ fun i l => by
      rw [add_assoc, h, along, if_neg (by simp; omega)]; simp⟩
theorem stack_holds {F : Type} [CommRing F] {σ : Leaves F} {ρ : Coins F} {id es} (h : closedIn now [] [] (List.flatten es)) (hv : ∀ n < es.length, σ id [n] = sumT σ (fun _ => 0) (es.getD n []) ρ) :
    ∀ c ∈ (How.stack es).claims id, c.Holds σ ρ now := by
  intro c hc
  obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.1 hc
  have sub t (a : t ∈ es[n]) : t ∈ es.flatten := List.mem_flatten.2 ⟨_, List.getElem_mem hn, a⟩
  refine holds_equal.2 fun e he r hr => (hv n hn).trans ?_
  rw [List.getD_eq_getElem _ _ hn]
  exact sumT_congr _ (fun _ _ => rfl) (fun k hk => (hr k ((h.1 k (mem_names.2 ((mem_names.1 hk).imp fun _ => .imp_left (sub _)))).resolve_right nofun)).symm)
    fun t ht v hv => nomatch h.2 t (sub t ht) hv
theorem coefs_holds {F : Type} [CommRing F] {σ : Leaves F} {ρ : Coins F} {id k rest ts D} (h : (How.coefs k rest ts D).ok now slots size) {ρ'} (same : Ext now ρ ρ')
    (hv : ∀ i ≤ D, σ id [i] = coefsOf D (fun x => cube rest (sumT σ (fun _ => 0) ts) (update ρ' k fun _ => x)) i) : ∀ c ∈ (How.coefs k rest ts D).claims id, c.Holds σ ρ now := by
  obtain ⟨closed, apart, hD, hk⟩ := of_decide_eq_true h
  have poly := round_poly σ ρ' (fun _ => 0) k rest ts D hD
  refine List.forall_mem_singleton.2 fun e he r hr => ?_
  rw [cube_app, cube_coefs apart, cp_cube_first hk, add_neg_eq_zero, sum_congr rfl fun i hi => by rw [hv i (Nat.le_of_lt_succ (mem_range.1 hi))]]
  simp only [coefsOf, dif_pos poly, ← poly.choose_spec]
  refine cube_sumT_congr _ _ (fun _ _ => rfl) (fun j hj hj' => ?_) fun t ht v hv => nomatch closed.2 t ht hv
  by_cases e : j = k
  · simp [e]
  · have := (closed.1 j hj).resolve_right (by simp [e, hj'])
    simp only [update_of_ne e]; exact (hr j this).trans (same j this).symm
theorem How.overs_hold {G : Ground p} {id : ℕ} (h : how.ok now slots size) (hv : σ id = how.val ω rand σ ρ) : ∀ d ∈ how.overs id, d.Holds G σ := by
  cases how <;> simp only [How.overs, List.forall_mem_singleton, List.not_mem_nil, false_imp_iff, implies_true, List.forall_mem_map]
  case low ps ts =>
    obtain ⟨closed, low⟩ := of_decide_eq_true h
    refine fun _ => holds_equal.2 fun e he r _ => ?_
    rw [val_leaf, view_word, hv, How.val, lowOf, clip_in _ (In.env he _), bodyVal_env closed.2 he, cube, (low_sumT low _ _).back]
    exact sumT_congr _ (fun _ _ => rfl) (fun k hk => nomatch closed.1 k hk) fun _ _ _ _ => rfl
  case extCoefs n k rest ts D =>
    exact fun c hc _ => coefs_holds (slots := 0) (size := 0) h (ρ' := past (Bin.view σ) n) (fun _ x => if_pos x) (fun i hi => by rw [view_ext, hv, How.val]; exact (ext_store (shape := [D]) (In.single hi) _).trans (by rw [List.headD_cons])) c hc
  case thirdCoefs n k rest ts D =>
    exact fun c hc _ => coefs_holds (slots := 0) (size := 0) h (ρ' := past (viewG σ) n) (fun _ x => if_pos x) (fun i hi => by rw [viewG_pair, hv, How.val]; exact (pair_store (shape := [D]) (In.single hi) _).trans (by rw [List.headD_cons])) c hc
  case lateCoefs q n k rest ts D => exact fun c hc _ => coefs_holds (slots := 0) (size := 0) h (ρ' := past _ n) (fun _ x => if_pos x) (fun i _ => residue_back (congrFun hv _)) c hc
  case lateStack q n es => exact fun c hc _ => stack_holds (of_decide_eq_true h) (fun i hi => residue_back ((congrFun hv _).trans (if_pos (In.single (by omega))))) c hc
  case extCube n ks rest ts D =>
    obtain ⟨closed, apart, small, each⟩ := of_decide_eq_true h
    obtain ⟨a, b, off⟩ := List.nodup_append.1 apart
    intro _ e he r hr
    have := Classical.epsilon_spec (cube_poly (σ := 0) (e := fun _ => 0) (D := D) (Bin.point_inj.mono fun i m => show i < _ by have := mem_range.1 m; omega) _ ks a
      (fun k m ρ => ⟨cp_cube_first (σ := Bin.view σ) (fun t x => (each k m t x).2) rest fun _ => 0, small_cube (fun t x => (each k m t x).1) _ _ fun x => off k m k x rfl⟩) (past (Bin.view σ) n)) r
    rw [cube_app, cube_sumT_congr (σ' := Bin.view σ) (e' := fun _ => 0) (ρ' := fun k => if k ∈ ks then r k else past (Bin.view σ) n k) _ ts (fun _ _ => rfl) (fun k m out => by
      split; · rfl
      have := (closed.1 k m).resolve_right (by simp [*])
      exact (hr k this).trans (if_pos this).symm) (fun t m v x => nomatch closed.2 t m x), this, show sumT _ _ _ = _ from funext fun _ => congrArg List.sum List.map_map, add_eq_zero_iff_neg_eq, ← sum_neg_distrib]
    refine Eq.trans (sum_congr rfl fun i hi => ?_) (cube_sum (range _) ..).symm
    erw [cube_ones_term b ⟨-1, [], _ :: powers D ks i⟩ fun j x y => off j (powers_names (by simpa [names, Head.names] using y)) j x rfl]
    have := mem_range.1 hi
    rw [Term.val_flat, prodF_cons, Head.val_leaf, view_ext, hv, How.val, powers_val (σ' := Bin.view σ) (e' := e)]
    erw [ext_store (shape := [_]) (In.single (by simp; omega))]
    simp [cubeOf]
  case extStack n es =>
    exact fun c hc _ => stack_holds (of_decide_eq_true h) (fun i hi => by rw [view_ext, hv, How.val]; exact (ext_store (shape := [_]) (In.single (by omega)) _).trans (by rw [List.headD_cons])) c hc
/-- What a leaf meets by its making. -/
theorem How.cp_claims_hold {id : ℕ} (h : how.ok now slots size) (hv : σ id = how.val ω rand σ ρ) : ∀ c ∈ how.claims id, c.Holds σ ρ now := by
  cases how <;> simp only [How.ok, decide_eq_true_eq, How.val, How.claims, List.forall_mem_singleton, List.not_mem_nil, false_imp_iff, implies_true] at h hv ⊢
  case body =>
    intro e he r hr
    rw [cube_cons, cube_leaf h.2.2, cube_sumT_neg, hv, bodyVal_env h.1.2 he, Int.cast_one, one_mul, add_neg_eq_zero]
    exact cube_sumT_congr _ _ (fun _ _ => rfl) (fun k hk hk' => (hr k ((h.1.1 k hk).resolve_right hk')).symm) fun _ _ _ _ => rfl
  case eval => exact cp_evaluated_holds h hv
  case join => exact laid_holds _ _ fun i l => by rw [hv, zero_add]
  case stack es => exact stack_holds h fun n hn => (congrFun hv _).trans (clip_in _ (In.single (by omega)))
  case coefs => exact coefs_holds (slots := 0) (size := 0) (decide_eq_true h) (.refl _ _) (fun i _ => congrFun hv _) _ (.head _)
  case rows len blocks =>
    refine List.forall_mem_flatMap.2 fun q hq => ?_
    obtain ⟨h0, hT⟩ := h _ (cp_offsets_mem hq)
    have key (e : Env) (he : Ok e) (c) (hc : c < len) := (cp_stacked_at (σ := σ) len c hq ((he.lt ⟨q.2.cnt - 1, 1⟩).trans_eq (by simp; omega))).trans
      (clip_in _ (In.pair (by omega) (he _)))
    refine List.forall_mem_cons.2 ⟨holds_equal.2 fun e he r _ => ?_, ?_⟩
    · have := he ⟨len - q.2.T - 1, 0⟩
      simp [hv, key e he (q.2.T + e ⟨len - q.2.T - 1, 0⟩) (by simp at this; omega)]
    · split
      · simp
      · refine List.forall_mem_singleton.2 (holds_equal.2 fun e he r _ => ?_)
        have : e ⟨q.2.T - 1, 0⟩ < q.2.T := by have := he ⟨q.2.T - 1, 0⟩; simp at this; omega
        simp [hv, key e he (e ⟨q.2.T - 1, 0⟩) (by omega), this]
theorem Step.apply_uses {beside live : List Claim} {x : Step} {c c'} (h : x.apply now beside live c = some c') {more} (sub : x.uses ⊆ more) : x.apply now more live c = some c' := by
  induction x generalizing c c' <;> try exact h
  case use => simp only [apply, Option.ite_none_right_eq_some] at h ⊢; exact ⟨⟨sub (.head _), h.1.2⟩, h.2⟩
  case both a b =>
    simp only [apply, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, uses, List.append_subset] at h sub ⊢
    exact h.imp_right (.imp fun _ => .imp (a · sub.1) (b · sub.2))
theorem reduces_uses {beside more c why} (h : reduces now beside c why) (sub : why.flatMap Step.uses ⊆ more) : reduces now more c why := by
  induction why generalizing c with
  | nil => exact h
  | cons x why ih =>
    rw [List.flatMap_cons, List.append_subset] at sub
    cases hx : x.apply now beside [] c with
    | none => simp [reduces, hx] at h
    | some c' => simpa [reduces, Step.apply_uses hx sub.1] using ih (by simpa [reduces, hx] using h) sub.2
/-- An honest round keeps the claim true. -/
theorem rounds_ok {F : Type} [CommRing F] {σ : Leaves F} {ρ : Coins F} {a c sent l beside live c'} (h : roundRests a c sent how = some l) (ok : how.ok now slots size) (made : ∀ x ∈ how.claims a, x.Holds σ ρ now)
    (hc : c.Holds σ ρ now) (hl : ∀ x ∈ l, x.Holds σ ρ now) (e₀ : (Step.round sent).apply now beside live c = some c') : c'.Holds σ ρ now := by
  cases how <;> try cases h
  rename_i k rest ts D
  obtain ⟨pend, terms⟩ := c
  obtain ⟨⟨rfl, rfl, each⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨new, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e₀
  have apart := (of_decide_eq_true ok).2.1
  have out := (List.nodup_cons.1 apart).1
  let u : Term := ⟨if 1 ≤ D then 1 else 0, [], [(.leaf a, [num 1])]⟩
  refine round_forward (g := ⟨u.coef, [], u.fs ++ ones rest⟩ :: (terms.filter (·.rides k)).map fun t => ⟨t.coef, t.bound, t.fs.erase (coin k)⟩) ⟨new.1, out, fun x => ?_⟩ hc fun e he r hr => ?_
  · rcases List.mem_append.1 (names_append .. ▸ x) with x | x
    · exact new.2.2 x
    obtain ⟨t, ht, x⟩ := mem_names.1 x
    rcases List.mem_cons.1 ht with rfl | ht
    · exact out (by simpa [u, ones, coin, Head.names, -Prod.exists] using x)
    · obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht
      exact (of_decide_eq_true (List.mem_filter.1 ht').2).2 (mem_names.2 ⟨_, .head _, x⟩)
  have h1 := made _ (.head _) e he r hr
  have h2 : cube rest (sumT σ e (sent.map fun q => q.2.times (coin k q.1) (-1))) r =
      -∑ i ∈ range (D + 1), sumT σ e ((sent.filter (·.1 = i)).map (·.2.strip rest.length)) r * r k 0 ^ i := by
    clear h hl new e₀
    induction sent with
    | nil => simp
    | cons q sent ih =>
      obtain ⟨le, -, form, free⟩ := each q (.head _)
      have := cube_times (σ := σ) (e := e) (ρ := r) out q.1 (-1) [q.2]
      rw [List.map_singleton, cube_cons, cube_cons, cube_sumT_nil, show q.2 = ⟨_, _, q.2.fs⟩ from rfl, form] at this
      rw [List.map_cons, cube_cons, ih fun x a => each x (.tail _ a), show q.2 = ⟨_, _, q.2.fs⟩ from rfl, form, ← add_zero (cube ..), this, add_zero]
      erw [cube_ones_term apart.of_cons (q.2.strip rest.length) free]
      symm
      rw [sum_congr rfl (g := fun i => (if q.1 = i then (q.2.strip rest.length).val σ r e * r k 0 ^ i else 0) +
        sumT σ e ((sent.filter (·.1 = i)).map (·.2.strip rest.length)) r * r k 0 ^ i) fun i _ => by by_cases x : q.1 = i <;> simp [x, add_mul], sum_add_distrib]
      simp [Nat.lt_succ_of_le le]; ring
  have h3 : sumT σ e (((terms.filter (·.rides k)).map fun t => (⟨t.coef, t.bound, t.fs.erase (coin k)⟩ : Term)).map (Term.times (coin k) (-1))) = sumT σ e ((terms.filter (·.rides k)).map Term.neg) := by
    funext r
    rw [List.map_map]
    refine congrArg List.sum (by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun t ht => ?_
      simp only [comp_apply, Term.val, Term.times, Term.neg, neg_mul, one_mul, funext fun e => prodF_perm (σ := σ) (ρ := r) (e := e) (List.perm_cons_erase (of_decide_eq_true (List.mem_filter.1 ht).2).1).symm])
  have h4 i (hi : i ∈ range (D + 1)) : sumT σ e ((sent.filter (·.1 = i)).map (·.2.strip rest.length)) r = if i = 1 then 0 else σ a [i] := by
    split
    · rw [List.filter_eq_nil_iff.2 fun q hq => by simpa [*] using (each q hq).2.1]; rfl
    · simpa [add_neg_eq_zero] using hl _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 (mem_range.1 hi), by simpa⟩)) e he r hr
  have h5 := cube_times (σ := σ) (e := e) (ρ := r) out 1 (-1) [⟨u.coef, [], u.fs ++ ones rest⟩]
  rw [List.map_singleton, cube_cons, cube_cons, cube_sumT_nil, add_zero, add_zero] at h5
  erw [cube_ones_term apart.of_cons u (by simp [u, names, Head.names])] at h5
  dsimp only at h1 ⊢
  rw [cube_app, cube_coefs apart] at h1
  rw [cube_app, cube_app, h2, sum_congr rfl fun i hi => by rw [h4 i hi], List.map_cons, cube_cons, h5, h3, cube_sumT_neg, ← cube_perm _ (List.filter_append_perm (·.rides k) terms), cube_app]
  have : ∑ i ∈ range (D + 1), σ a [i] * r k 0 ^ i = ∑ i ∈ range (D + 1), (if i = 1 then 0 else σ a [i]) * r k 0 ^ i + r k 0 * u.val σ r e := by
    rw [show r k 0 * u.val σ r e = ∑ i ∈ range (D + 1), if i = 1 then σ a [i] * r k 0 ^ i else 0 by simp [u, mul_comm, Nat.succ_le_iff], ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  push_cast
  linear_combination h1 + this
theorem long_val {F : Type} [CommRing F] (half : F) {w slot top n} {j h : Var} (hw : σ w = (How.longs slot top n).val ω rand σ ρ) (hn : h.top = n / 64) (ne : j ≠ h) {e : Env} (le : e j ≤ top) (r) :
    (longTerm w j h).val (ints σ half) r e = longOf n (rand (slot + e j)) := by
  simp only [longTerm, Term.val, sumOver]
  rw [Int.cast_one, one_mul, ← Nat.mod_eq_of_lt (a := longOf n (rand (slot + e j))) ((Nat.mod_le _ _).trans_lt (long_lt ..)), ← sum_places, Nat.cast_sum, hn]
  refine sum_congr rfl fun i hi => ?_
  have := Nat.mod_lt (longOf n (rand (slot + e j)) / (2 ^ 64) ^ i) (show 0 < 2 ^ 64 by norm_num)
  rw [prodF_cons, val_leaf, RulesKit.ints_int, hw, List.map_cons, List.map_singleton, update_of_ne ne, update_self, How.val, clip_in _ (In.pair le (Nat.le_of_lt_succ (mem_range.1 hi))),
    List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, ← Int.cast_natCast (R := ZMod p), RulesKit.least_cast (by omega) (by omega), Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← pow_mul (_ : F)]
  congr 1
  simp [ints, Aff.val, Aff.scale, var]
theorem coins_ne {coins ts} (h : ∀ c ∈ coins, ∀ i < c.2, pairOf (σ c.1) [i] ≠ 0 ∧ pairOf (σ c.1) [i] ≠ 1) (e : ofCoinsG coins ts) : sumT (viewG σ) (fun _ => 0) ts (coinsAt (viewG σ)) ≠ 0 := by
  unfold ofCoinsG at e; split at e; swap; · cases e
  obtain ⟨sign, all⟩ := of_decide_eq_true e
  rw [sumT_cons, sumT_nil, add_zero, Term.val_flat]
  refine mul_ne_zero (by rcases sign with rfl | rfl <;> simp) (List.prod_ne_zero fun z => ?_)
  obtain ⟨f, m, z⟩ := List.mem_map.1 z
  have := List.all_eq_true.1 all f m
  unfold isCoinG at this; split at this
  iterate 2 obtain ⟨c, hc, rfl, le⟩ := of_decide_eq_true this; exact (h c hc _ le).1 ((viewG_pair ..).symm.trans z)
  iterate 2
    obtain ⟨c, m, e, pos⟩ := of_decide_eq_true this; have := h c m _ pos
    simp only [Head.val, coinsAt, e, viewG_pair] at z; first | exact pow_ne_zero _ this.1 z | (split at z <;> first | exact this.1 z | exact this.2 (sub_eq_zero.1 z).symm)
  cases this
theorem foldTerm_past {w v len c h args e r n} (ch : c ≠ h) (free : ∀ a ∈ args, c ∉ Aff.vars a ∧ h ∉ Aff.vars a) (size : n + 2 * (c.top + 1) = len) (two : h.top = 1) (even : n % 2 = 0) :
    (foldTerm w v c h args n).val (Bin.view σ) r e = foldFrom n (σ w) len (Bin.view σ v (args.map (Aff.val e))) := by
  rw [foldFrom, ← size, Fold.evK_past, mul_comm 2, sum_range_mul, foldTerm, Term.val]
  simp only [sumOver, two, Int.cast_one, one_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  rw [show (n + (2 * i + k)) / 2 = n / 2 + i by omega, show (n + (2 * i + k)) % 2 = k by omega]
  have : args.map (Aff.val (update (update e c i) h k)) = args.map (Aff.val e) := List.map_congr_left fun a m => by rw [a.val_update (free a m).2, a.val_update (free a m).1]
  simp only [prodF_cons, prodF_nil, Head.val_leaf, List.map_cons, Head.val_power, this]
  simp [view_word, ch, radix, Aff.val, num, var, shift, volume, tops, two, Bin.word]
theorem foldTerm_val {w v len c h args e r} (ch : c ≠ h) (free : ∀ a ∈ args, c ∉ Aff.vars a ∧ h ∉ Aff.vars a) (size : 2 * (c.top + 1) = len) (two : h.top = 1) :
    (foldTerm w v c h args).val (Bin.view σ) r e = foldE (σ w) len (Bin.view σ v (args.map (Aff.val e))) := by
  rw [foldTerm_past ch free ((zero_add _).trans size) two rfl, foldFrom, Fold.past_none, foldE]
theorem foldE_low (w : List ℕ → ZMod p) (len b) : Low (foldE w len (.ofB b)) := ⟨_, (Fold.evK_ofB ..).symm⟩
theorem Back.sound {G : Ground p} {made} {facts : List Fact} {b : Back} {q} (e : b.apply made facts = some q) (hm : ∀ id how, made id = some how → how.ok now slots size ∧ σ id = how.val ω rand σ ρ)
    (hf : ∀ f ∈ facts, f.Says G σ ρ) (t : q.1.Holds G σ ρ now) : q.2.Holds G σ ρ now := by
  unfold Back.apply at e; split at e
  · obtain ⟨how, x, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨nofun, How.overs_hold (hm _ _ x).1 (hm _ _ x).2⟩
  · obtain ⟨how, x, e⟩ := Option.bind_eq_some_iff.1 e
    cases how <;> try cases e
    all_goals
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨l, h1, c, h2, rfl, rfl⟩ := e
    exact ⟨nofun, List.forall_mem_singleton.2 fun given => rounds_ok (slots := 0) (size := 0) h1 (hm _ _ x).1
      (fun c hc => How.overs_hold (G := G) (hm _ _ x).1 (hm _ _ x).2 _ (List.mem_map_of_mem hc) nofun) (t.2 _ (.head _) given) (fun c hc => t.2 _ (.tail _ (List.mem_map_of_mem hc)) nofun) h2⟩
  · rename_i o sent g
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e
    generalize o.c.pending.take sent.length = ks at e
    obtain ⟨c, run, ⟨cut, apart, form, free⟩, rfl⟩ := e
    refine ⟨nofun, List.forall_mem_singleton.2 fun given e he r hr => ?_⟩
    have last := t.2 _ (.tail _ (.head _)) given
    obtain ⟨a, -, off⟩ := List.nodup_append.1 (cut ▸ apart)
    have top r : cube c.pending (sumT (Bin.view σ) e (g.map (Term.inside ⟨1, [], ones ks⟩))) r = cube c.pending (sumT (Bin.view σ) e g) r * prodF (Bin.view σ) r (ones ks) e :=
      (cube_inside _ _ _ (by simp [Term.vars, varsOf, ones, coin]) fun k x y => off k (by simpa [names, ones, coin, Head.names, -Prod.exists] using x) k y rfl).trans (by simp [sumOver, mul_comm])
    have first := (steps_hold (cs := []) nofun run).1 last e he r hr
    rw [cube_app, t.2 _ (.head _) given e he r hr, add_zero, cut, cube_append, funext top, cube_mul_left _ _ _ _ fun u x => cube_sumT_congr _ _ (fun _ _ => rfl) (fun k m _ => x k (free k m)) fun _ _ _ _ => rfl,
      cube_ones _ a, mul_one] at first
    have := last e he r hr
    rwa [form, cube_app, top, first, zero_mul, zero_add] at this
  · obtain ⟨le, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    refine ⟨nofun, List.forall_mem_singleton.2 fun _ => holds_equal.2 fun e he r _ => ?_⟩
    have := holds_equal.1 (t.1 _ (.head _)) e he ρ (.refl _ _)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le with rfl | rfl <;> simp_all [view_int, view_word]
  · cases e
  · rename_i col M f s i r
    obtain ⟨⟨hot, apart⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    refine ⟨nofun, List.forall_mem_singleton.2 fun _ => holds_equal.2 fun e he u _ => ?_⟩
    have := holds_equal.1 (t.1 _ (.head _)) e he ρ (.refl _ _)
    obtain ⟨j, lt, one⟩ := hf _ hot _ (he.lt s)
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at apart
    have unit : (1 : ZMod p).valMinAbs = 1 := by
      have := Big.low (p := p)
      exact_mod_cast ZMod.valMinAbs_natCast_of_le_half (n := p) (a := 1) (by omega)
    simp [val_bound, apart.1.1, Ne.symm apart.2.1.1, one, lt, view_int, view_word, apply_ite ZMod.valMinAbs, unit] at this ⊢
    rw [this]
  · obtain ⟨how, x, e⟩ := Option.bind_eq_some_iff.1 e
    cases how <;> try cases e
    obtain ⟨⟨y, rfl, hn, ne⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    refine ⟨nofun, List.forall_mem_singleton.2 fun _ => holds_equal.2 fun e he r _ => ?_⟩
    rw [sumT_cons, sumT_nil, add_zero, val_leaf]
    exact (residue_back ((congrFun (hm _ _ x).2 _).trans ((if_pos (In.single (he _))).trans (by rw [ZMod.val_natCast]; rfl)))).trans (long_val _ (hm _ _ y).2 hn ne (he _) r).symm
  · obtain ⟨how, x, e⟩ := Option.bind_eq_some_iff.1 e
    cases how <;> try cases e
    obtain ⟨⟨rfl, hn, ne⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    refine ⟨nofun, List.forall_mem_singleton.2 fun e he => ?_⟩
    simp only [Extent.Met, sumT_cons, sumT_nil, add_zero, long_val _ (hm _ _ x).2 hn ne (he _), true_and, ← le_iff_lt_or_eq]
    exact ⟨by simp, by rw [← Int.cast_natCast, Int.cast_le]; exact Int.le_sub_one_of_lt (by exact_mod_cast Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  · split at e; swap; · cases e
    rename_i q _ m slot n es _ _ _ _ x y
    obtain ⟨⟨⟨⟩, each⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨v, lo, hi, flag⟩ := t.2 _ (.head _) [] .nil
    rw [(hm _ _ y).2, le_antisymm hi lo, Int.cast_one] at flag
    replace flag := of_not_not fun x => zero_ne_one ((if_neg x).symm.trans flag)
    refine ⟨nofun, List.forall_mem_map.2 fun c hc _ => stack_holds (of_decide_eq_true (hm _ _ x).1) (fun i hi => residue_back ((congrFun (hm _ _ x).2 _).trans ?_)) c hc⟩
    rw [List.length_map] at hi
    refine (if_pos (In.single (by omega))).trans ?_
    simp only [List.headD_cons, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.getD_some, Option.map_some]
    have each := each _ (List.getElem_mem hi)
    refine if_pos (show _ ∧ _ from ⟨?_, ?_⟩) <;> try rw [List.getD_eq_getElem _ _ hi]
    · have := flag.2 _ each.1; have := (RulesKit.oddPart_odd (σ q [0])).2
      have := Nat.div_add_mod (2 ^ n) (oddPart (σ q [0])); have := Nat.mod_lt (2 ^ n) flag.1.1.pos; omega
    · exact coins_unit flag.1 (fun c m => t.2 _ (.tail _ (List.mem_map_of_mem m))) each.2
  · obtain ⟨how, y, e⟩ := Option.bind_eq_some_iff.1 e
    cases how <;> try cases e
    obtain ⟨u, g, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨v, lo, hi, flag⟩ := t.2 _ (.head _) [] .nil
    rw [(hm _ _ y).2, le_antisymm hi lo, Int.cast_one] at flag
    exact livesBy_sound hf (of_not_not fun x => zero_ne_one ((if_neg x).symm.trans flag)).1 u.1 _ g ⟨t.1, fun d m => t.2 d (.tail _ m)⟩
  · obtain ⟨how, x, e⟩ := Option.bind_eq_some_iff.1 e
    cases how <;> try cases e
    obtain ⟨⟨units, each⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    refine ⟨nofun, List.forall_mem_map.2 fun c hc _ => stack_holds (of_decide_eq_true (hm _ _ x).1) (fun i hi => ?_) c hc⟩
    rw [List.length_map] at hi
    rw [viewG_pair, (hm _ _ x).2, How.val]
    refine (pair_store (shape := [_]) (In.single (by omega)) _).trans ?_
    simp only [List.headD_cons, if_pos hi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.getD_some, Option.map_some]
    rw [if_neg (coins_ne (fun c m => hf _ (units c m)) (each _ (List.getElem_mem hi))), maskedG, sumT_append, sumT_scaled rfl, Head.val_leaf, List.map_singleton, val_num]
  · rename_i col f M v c h q j a
    obtain ⟨how, x, e⟩ := Option.bind_eq_some_iff.1 e
    cases how <;> try cases e
    obtain ⟨⟨hot, sizes, top, nd⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    simp only [List.cons.injEq, and_true] at sizes
    obtain ⟨rfl, s2, s3, s4⟩ := sizes
    refine gives_sure (holds_equal.2 fun e he r _ => ?_)
    obtain ⟨s, lt, one⟩ := hf _ hot _ (he.lt q)
    have spot := holds_equal.1 (t.2 _ (.head _) nofun) e he _ (.refl _ _)
    rw [fold_spots nd.of_cons.of_cons (by omega) (Nat.le_of_lt_succ lt) one, val_leaf] at spot
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at nd
    have pick := (holds_picked (by simpa using Ne.symm nd.2.2.2.1.1)).1 (t.1 _ (.head _)) e he ρ (.refl _ _)
    rw [val_leaf, view_word, sumT_cons, sumT_nil, add_zero, foldTerm_val nd.1.1 (by simp [nd, Aff.vars, var]) s3 s4, show [var q, var j].map (Aff.val e) = [q, j].map e by simp, spot, List.map_cons, pick, ← (foldE_low ..).back (p := p), (hm _ _ x).2]
    have := he j
    simp [nd.2.2.1.2.1, one, lt, How.val, lowOf, clip_in _ (In.pair (Nat.le_of_lt_succ lt) (s2 ▸ this))]
  · rename_i id v as c h i
    obtain ⟨how, x, e⟩ := Option.bind_eq_some_iff.1 e
    cases how <;> try cases e
    obtain ⟨⟨sizes, ne, free⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    simp only [List.cons.injEq, and_true] at sizes
    refine gives_sure (holds_equal.2 fun e he r _ => ?_)
    have spot := holds_equal.1 (t.2 _ (.head _) nofun) e he r nofun
    rw [Head.val_leaf, sumT_cons, sumT_nil, add_zero, val_one, val_leaf, Int.cast_one, one_mul, view_ext] at spot
    rw [val_leaf, view_ext, sumT_cons, sumT_nil, add_zero, foldTerm_past ne free sizes.2.1 sizes.2.2.1 sizes.2.2.2, spot, (hm _ _ x).2, How.val]
    exact ext_store (shape := [foldTop]) (In.single (sizes.1 ▸ he i)) _
end KL
