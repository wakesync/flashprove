-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The sum-check over E is complete, and its messages hide. -/
import Direct.BinaryRootSumcheck
import Direct.HonestLogic
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Bin Finset Three Lines Ledger
variable [Setting] {A : Aim} {s : State} {L L' L'' : Ledger} {ι : Type} {K : ℕ} {cells : List ℕ → Cell}

/-- The cells of these masks. -/
def cellsOf (cells : List ℕ → Cell) (K : ℕ) (U : ℕ → Prop) (c : Cell) : Prop := ∃ t < 27 * K, U t ∧ ∃ j ≤ 1, cells [t, j] = c
/-- Messages were sent under the cells U. -/
structure Uses (L L' : Ledger) (U : Cell → Prop) : Prop where
  (le : L ≤ L') (ended : L'.ended = L.ended) (words : L'.words = L.words) (own : L'.own = L.own)
  (barred : ∀ c, L'.barred c ↔ L.barred c ∨ U c) (masks : ∀ c, L'.masks c → L.masks c ∨ U c)
  get : ∀ name, name ≠ "next" → L'.mind.get name = L.mind.get name
theorem Uses.trans {U U' W} (a : Uses L L' U) (b : Uses L' L'' U') (e : ∀ c, W c ↔ U c ∨ U' c) : Uses L L'' W :=
  ⟨a.le.trans b.le, b.ended.trans a.ended, b.words.trans a.words, b.own.trans a.own, fun c => by rw [b.barred, a.barred, e, or_assoc],
    fun c m => by rw [e, ← or_assoc]; exact (b.masks c m).imp_left (a.masks c), fun n h => (b.get n h).trans (a.get n h)⟩
theorem Uses.masksE {U} (a : Uses L L' U) : L'.mind.masksE = L.mind.masksE := by
  funext h t; simp only [Mind.masksE, Mind.operand, a.get "operand" (by decide)]
theorem cellsOf_or {U U' W : ℕ → Prop} (e : ∀ t < 27 * K, W t ↔ U t ∨ U' t) (c) : cellsOf cells K W c ↔ cellsOf cells K U c ∨ cellsOf cells K U' c := by
  simp only [cellsOf, ← exists_or, ← and_or_left, ← or_and_right]; exact exists_congr fun t => and_congr_right fun h => by rw [e t h]
theorem inside {t j n : ℕ} (a : t < n) (b : j ≤ 1) : In [t, j] (tops [n, 2]) := .cons (by dsimp only; omega) (.cons b .nil)
theorem hp_coinE {risk Q} (h : ∀ c, c ≠ 0 → Q c s L) : hp A (coinE.V risk) s L Q := fun _ a _ => a _ _ _ (h _ (element_ne Setting.ground.gen one_pos _))
theorem hp_triple {risk : ℕ → ℚ≥0} {Q} (h : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → Q [a, b, c] s L) : hp A ((List.range 3).mapM (coinE.V <| risk ·)) s L Q :=
  have ne := element_ne Setting.ground.gen one_pos; fun _ a _ _ _ => a _ _ _ (h _ _ _ (ne _) (ne _) (ne _))
theorem hp_toss {β} {m : V β} {Q} (h : hp A m (s.at none false) L Q) : hp A (V.toss >>= fun _ => m) s L Q := h
theorem hp_two {β} {m : V β} {Q} (h : hp A m s L Q) : hp A (V.strings 2 0 >>= fun _ => m) s L Q := fun k a _ => h k a

variable {L₀ : Ledger} (free : L₀.Free true [27 * K, 2] cells)
include free
theorem cell_inj {t j U} (a : t < 27 * K) (b : j ≤ 1) (h : cellsOf cells K U (cells [t, j])) : U t := by
  obtain ⟨u, a', g, i, b', e⟩ := h; cases free.1 (inside a' b') (inside a b) e; exact g
/-- Entry i goes under the mask at i. -/
theorem hp_sayE {β name n} {f : ValuesE → V β} {Q U} {v : Mind → Hid → ℕ → E} (going : ¬L.ended) (old : ∀ c, L.barred c → L₀.barred c ∨ cellsOf cells K U c)
    (pos : 0 < n) (at' : ℕ → ℕ) (inj : at'.Injective) (new : ∀ i < n, at' i < 27 * K ∧ ¬ U (at' i))
    (h : ∀ y L', Uses L L' (cellsOf cells K fun t => ∃ i < n, at' i = t) → L'.mind.summandE = L.mind.summandE →
      (∀ h, L'.path h → ∀ i < n, y [i] = v L.mind h i) → hp A (f y) (s.at none s.opened) L' Q) :
    hp A (V.ghost (fun m => m.sayE n (v m)) >>= fun _ => sendE.V name n .masked >>= f) s L Q := by
  let _ := A.judge
  have two {l} (hl : In l (tops [n, 2])) : ∃ i < n, ∃ j ≤ 1, l = [i, j] := let ⟨i, a, j, b, e⟩ := hl.two; ⟨i, by dsimp only at a; omega, j, b, e⟩
  have next (h) : clip (tops [n, 2]) ((L.think fun m => m.sayE n (v m)).mind.next h) = store [n - 1, 1] (v L.mind h <| ·.headD 0) := by
    simp only [think, Mind.sayE, Mind.say, Mind.set, Mind.next, Function.update_self]; exact clip_clip ..
  have fresh : (L.think fun m => m.sayE n (v m)).Free true [n, 2] fun l => cells (at' (l.headD 0) :: l.tail) := ⟨fun l p l' q e => by
      obtain ⟨i, a, j, a', rfl⟩ := two p; obtain ⟨i', b, j', b', rfl⟩ := two q
      obtain ⟨x, y⟩ := List.cons.inj (free.1 (inside (new i a).1 a') (inside (new i' b).1 b') e); rw [inj x, y], fun l p => by
      obtain ⟨i, a, j, a', rfl⟩ := two p; have := free.2 _ (inside (new i a).1 a')
      exact ⟨fun g => (old _ g).elim this.1 fun g => (new i a).2 (cell_inj free (new i a).1 a' g), this.2⟩⟩
  have same (c) : (∃ l, In l (tops [n, 2]) ∧ cells (at' (l.headD 0) :: l.tail) = c) ↔ cellsOf cells K (fun t => ∃ i < n, at' i = t) c :=
    ⟨fun ⟨l, p, e⟩ => by obtain ⟨i, a, j, b, rfl⟩ := two p; exact ⟨_, (new i a).1, ⟨i, a, rfl⟩, j, b, e⟩,
      by rintro ⟨_, -, ⟨i, a, rfl⟩, j, b, e⟩; exact ⟨_, inside a b, e⟩⟩
  refine hp_bind (hp_ghost (hp_bind (hp_bind (hp_masked going (fun _ => rfl) (fun h _ l => ?_) fresh fun id y _ => hp_pure (h _ _
    ⟨(le_think _).trans ((le_mask fresh).trans (le_said ..)), rfl, rfl, rfl, fun c => or_congr_right (same c), fun c m => (masks_mask m).imp_right (same c).1,
      fun name ne => Function.update_of_ne ne ..⟩ rfl fun h p i hi => ?_)))))
  · rw [next, store, clip]; split
    · rw [ZMod.val_natCast]; exact (Nat.mod_le ..).trans_lt (co_lt ..)
    · simp
  · rw [p.2.symm.trans (next h)]; exact ext_store (shape := [n - 1]) (.cons (by omega) .nil) _

omit free in
/-- The prover's messages, where S r is the sum over the variables behind r. -/
def Said (σ : ℕ → E) (K : ℕ) (e : E) : ℕ → (List E → E) → List Sent → Prop
  | _, _, [] => True
  | k, S, q :: l => (∀ m < 26, q.1 [m] = e * Mind.coefficients S (skip m) + mask σ K k m) ∧ Said σ K e (k + 1) (S <| q.2 ++ ·) l
theorem hp_rounds {further} (e : E) : ∀ n k (L : Ledger), k + n = K → ¬L.ended →
    (∀ c, L.barred c → L₀.barred c ∨ cellsOf cells K (fun t => t < 27 * k ∨ t % 27 = 13) c) →
    hp A ((List.range' k n).mapM (roundE further K e)) (s.at none false) L fun l s' L' => s' = s.at none false ∧ l.length = n ∧
      (∀ q ∈ l, q.2.length = 3) ∧ (l.flatMap (·.2)).prod ≠ 0 ∧ Uses L L' (cellsOf cells K fun t => 27 * k ≤ t ∧ t % 27 ≠ 13) ∧
      ∀ h, L'.path h → Said (L.mind.masksE h) K e k (L.mind.summandE h) l
  | 0, _, _, hk, _, _ => fun _ a => a _ _ _ ⟨rfl, rfl, nofun, one_ne_zero, ⟨le_rfl, rfl, rfl, rfl, fun _ => (or_iff_left fun ⟨_, _, _, _⟩ => by omega).symm,
      fun _ => .inl, fun _ _ => rfl⟩, fun _ _ => trivial⟩
  | n + 1, k, L, hk, going, old => by
    let _ := A.judge
    rw [List.range'_succ, List.mapM_cons]
    have range' (t) : (∃ i < 26, 27 * k + skip i = t) ↔ 27 * k ≤ t ∧ t < 27 * k + 27 ∧ t % 27 ≠ 13 := ⟨by rintro ⟨i, _, rfl⟩; unfold skip; split <;> omega,
      fun _ => ⟨if t % 27 < 13 then t % 27 else t % 27 - 1, by unfold skip; split_ifs <;> omega⟩⟩
    refine hp_bind (hp_sayE free going old (by decide) (27 * k + skip ·) (fun a b => by unfold skip; dsimp only; split_ifs <;> omega)
      (fun i hi => by have := (range' _).1 ⟨i, hi, rfl⟩; omega) fun y L' u kept said => ?_)
    simp only [range'] at u
    refine hp_toss (hp_bind (hp_triple fun a b c ha hb hc => hp_bind (hp_ghost (hp_pure ?_))))
    have u' : Uses L (L'.think (·.boundE [a, b, c])) _ := { u with le := u.le.trans (le_think _) }
    refine (hp_bind (hp_mono (hp_rounds e n (k + 1) _ (by omega) (u.ended ▸ going) fun d m => ?_)
      fun l s' L'' ⟨es, len, three, ne, w, rest⟩ => hp_pure ⟨es, by simp [len], List.forall_mem_cons.2 ⟨rfl, three⟩, ?_,
        u'.trans w (cellsOf_or fun t _ => by omega), fun h p => ⟨said h (w.le.path p), ?_⟩⟩))
    · rw [cellsOf_or (U := fun t => t < 27 * k ∨ t % 27 = 13) (fun t _ => by omega : ∀ t < _, _ ↔ _ ∨ 27 * k ≤ t ∧ t < 27 * k + 27 ∧ t % 27 ≠ 13), ← or_assoc]
      exact ((u.barred d).1 m).imp_left (old d)
    · simpa [-List.prod_eq_zero_iff, ha, hb, hc] using ne
    · rw [← u'.masksE, ← kept]; exact rest h p
omit free
theorem Said.masks {σ σ' e} : ∀ {l : List Sent} {k S}, Said σ K e k S l → Said σ' K e k S l → ∀ j < l.length, ∀ m < 26, mask σ K (k + j) m = mask σ' K (k + j) m
  | _ :: _, _, _, a, b, 0, _, m, hm => add_left_cancel ((a.1 m hm).symm.trans (b.1 m hm))
  | _ :: _, _, _, a, b, j + 1, h, m, hm => by simpa only [add_assoc, add_comm 1] using a.2.masks b.2 j (Nat.lt_of_succ_lt_succ h) m hm
theorem Said.honest {J : Finset ι} {σ e} : ∀ {l : List Sent} {k S w x}, Said σ K e k S l → (∀ q ∈ l, q.2.length = 3) →
    (∀ r, S r = summed J (fold r <| w ·) (fold r <| x ·) (3 * l.length - r.length)) → Honest J σ K e k w x (l.map Sent.round)
  | [], _, _, _, _, _, _, _ => trivial
  | (y, r) :: l, _, S, w, x, h, three, hS => by
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 (three _ (.head _))
    refine ⟨fun m hm => (h.1 m hm).trans ?_, h.2.honest (fun q m => three q (.tail _ m)) fun r => (hS _).trans ?_⟩
    · have e : (S [·, ·, ·]) = fun a b c => summed J (fold [a, b, c] <| w ·) (fold [a, b, c] <| x ·) (3 * l.length) :=
        funext₃ fun a b c => (hS _).trans (congrArg _ (Nat.add_sub_cancel _ 3))
      rw [Mind.coefficients, List.length_map, e, dif_pos (small_summed J w x (3 * l.length))]; rfl
    · simp only [Lines.fold, List.foldl_append, List.length_cons, List.length_append, List.length_nil]
      rw [show 3 * (l.length + 1) - (0 + 1 + 1 + 1 + r.length) = 3 * l.length - r.length by omega]; rfl
theorem words_eq {a b : Values} {t j} (hj : j ≤ 1) (ha : (a [t, j]).val < 2 ^ 64) (hb : (b [t, j]).val < 2 ^ 64) (e : Bin.ext a [t] = Bin.ext b [t]) :
    a [t, j] = b [t, j] := by
  rw [Bin.ext, Bin.ext, of_words fun h => (a ([t] ++ [h])).val, of_words fun h => (b ([t] ++ [h])).val] at e
  have := congrArg (HashCore.Bf.toNat <| ·.co j) e
  simp only [Ef.co_of _ (show j ≤ extTop from hj)] at this
  exact ZMod.val_injective _ ((Nat.mod_eq_of_lt ha).symm.trans ((UInt64.toNat_ofNat'.symm.trans (this.trans UInt64.toNat_ofNat')).trans (Nat.mod_eq_of_lt hb)))

/-- **Complete and hiding.** The sum-check's terms are worth what the summands were. -/
theorem hp_sumcheckE (pos : 0 < K) {bits further} (calm : L.Calm) (free : L.Free true [27 * K, 2] cells)
    (masks : ∀ h l, In l (tops [27 * K, 2]) → L.mind.operand 0 0 h l = h.tape (cells l)) (settled : L.Settled L.mind.summandE)
    (J : Finset ι) (w x : Hid → ι → ℕ → E) (right : ∀ h, L.good h → ∀ r, L.mind.summandE h r = summed J (fold r <| w h ·) (fold r <| x h ·) (3 * K - r.length)) :
    hp A (sumcheckE.V K bits further) s L fun o s' L' => s' = s.at none false ∧ o.point.length = 3 * K ∧
      Uses L L' (cellsOf cells K fun _ => True) ∧ L'.Calm ∧ ∀ h, L'.good h → o.worth K (L.mind.masksE h)
        (∑ j ∈ J, fold o.point (w h j) 0 * fold o.point (x h j) 0) = ∑ j ∈ J, ∑ i ∈ range (2 ^ (3 * K)), w h j i * x h j i := by
  let _ := A.judge
  rw [sumcheckE_eq, List.range_eq_range']
  let idle := cellsOf cells K fun t => t % 27 = 13 ∧ t ≠ 13
  refine hp_bar idle (hp_sayE free calm.going (fun _ => id) one_pos (13 + ·) (add_right_injective _) (fun i _ => by omega) fun mu L₁ u kept said => ?_)
  refine hp_toss (hp_bind (hp_coinE fun eps ne => hp_two (hp_then (hp_rounds free eps K 0 L₁ (zero_add _) (u.ended ▸ calm.going) fun c m => ?_) ?_)))
  · rw [cellsOf_or (U := fun t => t % 27 = 13 ∧ t ≠ 13) (U' := fun t => ∃ i < 1, 13 + i = t) fun t _ => by simp; omega, ← or_assoc]; exact (u.barred c).1 m
  rintro l s' L' ⟨es, rfl, three, ne', u', rest⟩
  have v := u.trans u' (cellsOf_or (W := fun t => ¬ (t % 27 = 13 ∧ t ≠ 13)) fun t _ => by simp; omega)
  have le : L ≤ L' := (le_bar _).trans v.le
  rw [u.masksE, kept, show (L.bar idle).mind = L.mind from rfl] at rest
  refine hp_pure ⟨es, by simp [outcomeE, List.map_congr_left three, mul_comm], { v with
    le, barred := fun c => ?_, masks := fun c m => (v.masks c m).imp_right fun ⟨t, a, _, b⟩ => ⟨t, a, trivial, b⟩ },
    ⟨v.ended ▸ calm.going, fun c m => (v.masks c m).elim (fun m => (calm.masks c m).mono le) ?_, fun id r m => (calm.loads id r (v.words ▸ m)).mono le fun _ => _root_.id,
      calm.late.mono le v.own⟩, fun h g => ?_⟩
  · rw [v.barred, cellsOf_or (W := fun _ => True) fun t _ => (iff_true_intro (em (t % 27 = 13 ∧ t ≠ 13))).symm, ← or_assoc]; rfl
  · rintro ⟨t, a, -, j, b, rfl⟩ h h' same
    have short (h : Hid) {t j} (a : t < 27 * l.length) (b : j ≤ 1) : (L.mind.operand 0 0 h [t, j]).val < 2 ^ 64 := by
      obtain ⟨-, -, key, i, e⟩ := free.2 _ (inside a b); rw [masks h _ (inside a b), e]; exact h.short ..
    dsimp only
    rw [← masks h _ (inside a b), ← masks h' _ (inside a b)]
    refine words_eq b (short h a b) (short h' a b) (masks_eq (σ := L.mind.masksE h) (σ' := L.mind.masksE h')
      ((said h (u'.le.path same.left) 0 one_pos).symm.trans (said h' (u'.le.path same.right) 0 one_pos)) (fun k hk => ?_) (fun k hk p => ?_) t a)
    · simpa only [zero_add] using (rest h same.left).masks (settled h h' (le.same h h' same) ▸ rest h' same.right) k hk
    · unfold Mind.masksE Bin.ext
      refine sum_congr rfl fun i hi => ?_
      have b : i ≤ 1 := Nat.le_of_lt_succ (mem_range.1 hi)
      have a : 27 * k + 13 < 27 * l.length := by omega
      obtain ⟨-, -, key, n, e⟩ := free.2 _ (inside a b)
      rw [List.singleton_append, masks h _ (inside a b), masks h' _ (inside a b), e,
        show h.tape _ = h'.tape _ from (calm.bar idle).barred (.inr ⟨_, a, by omega, i, b, e⟩) h h' (v.le.same h h' same)]
  · have := outcomeE_worth (List.length_pos_iff.1 pos) three (mul_ne_zero ne ne') (L.mind.masksE h) 0 (mu [0])
      (summed J (fold (l.flatMap (·.2)) <| w h ·) (fold (l.flatMap (·.2)) <| x h ·) 0)
    have e := honest_eq J _ _ _ _ 0 (eps * 0 + cubeSum (L.mind.masksE h) - mu [0]) _ _ ((rest h g.1).honest three (right h (le.good h g)))
    rw [point_round three, List.length_map] at e
    rw [e, zero_add, show cubeSum (L.mind.masksE h) = mu [0] from (said h (u'.le.path g.1) 0 one_pos).symm] at this
    have unit : inverseOf eps l * _ = 1 := inverse_mul (mul_ne_zero ne ne')
    simp only [summed, pow_zero, range_one, sum_singleton] at this
    exact this.trans (by linear_combination (∑ j ∈ J, ∑ i ∈ range (2 ^ (3 * l.length)), w h j i * x h j i) * unit)
theorem Uses.spent {U} (a : Uses L L' U) (calm : L'.Calm) : L.Spent L' U := ⟨a.le, calm, fun c => (a.barred c).1⟩
theorem Uses.keeps {U} (a : Uses L L' U) : L.mind.Keeps L'.mind := fun n h _ => a.get n h
end Readable.Direct
