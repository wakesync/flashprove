-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JudgeRules.lean: a judge, whose requests begin with room for a committed prompt (spec/ENDS.md, section 11; functions/ends/behind.py). -/
import KL.ClassBack
namespace KL.Judge
open Finset Function Spec Ends Model Bridge Says
variable (S : Model) (n : ℕ)
abbrev word : Var := ⟨n - 1, 85⟩
abbrev sent : Nm := ⟨.own, 0, "token"⟩
/-- The committed prompt, and the tokens that hold its place in a request. -/
def prompt (g : Tensors) : List ℕ := (List.range n).map fun k => (S.number g (3 + S.question + k)).toNat
def room (start : Option ℕ) (n : ℕ) : List ℕ := start.getD 0 :: List.replicate (n - 1) 0
def added : Ex := .sum (word n) (.tie (var (word n)) (var S.row) * .leaf (datum "judge/skip") [.on [word n]] * .sum (limb 5) (.total ((List.range 5).map fun i => is (limb 5) i * power (16 * i)) *
  .sum S.channel (words (.num (S.body.probes + S.spare)) (.on [S.channel]) * .leaf (datum "ends/prompt") [.on [word n, limb 5], .on [S.channel]])))
def telling (a : Ex) (j : ℕ) : Ex := S.told j "token" [.on [S.row]] (S.picked j (S.token - a))
def data : Data := [(datum "ends/prompt", [5 * n - 1, S.channels - 1], fun l => if l.getD 1 0 = 5 * (3 + S.question) + l.headD 0 then 1 else 0), (datum "judge/skip", [n - 1], fun l => if S.start.isSome ∧ l.headD 0 = 0 then 0 else 1)]
def begins : List Ex := S.start.toList.map fun x => S.numberEx (3 + S.question) - .num x
def rules (R : Rules) : Rules := { R with zero := begins S ++ (List.range S.turns).map (telling S (S.asked + added S n)) ++ R.zero.filter (sent ∉ ·.names) }
/-- The prompt is in the vocabulary, and begins as texts do. -/
def Prompted (g : Tensors) : Prop := (∀ k < n, 0 ≤ S.number g (3 + S.question + k) ∧ S.number g (3 + S.question + k) < S.vocabulary) ∧ ∀ x ∈ S.start, S.number g (3 + S.question) = x
/-- **What a verdict says**: it is that of the text behind the committed prompt. A yes says nothing of the reply. -/
def sense (claim : Request → Prop) (b : Branch) : Branch :=
  { b with claim _ p r := claim (request p r), IsRight w g p r v := Prompted S n g → ∀ q, 10 < q.length → p = Behind.joined (room S.start n) q → b.IsRight w g (Behind.joined (prompt S n g) q) r v }
def onto (claim : Request → Prop) (b : Branch) : Branch := { sense S n claim b with data := b.data ++ data S n, rules := rules S n b.rules }
def ok : Prop := (S.ok ∧ S.question ≠ 0 ∧ S.heats = 0 ∧ S.prompted = none) ∧ (0 < n ∧ 5 * (3 + S.question + n) ≤ S.channels ∧ S.many = 1) ∧
  (∀ a ∈ S.rules.zero, sent ∈ a.names → a ∈ (List.range S.turns).map (telling S S.asked)) ∧ sent ∉ S.rules.bits.map (·.1.table) ++ S.rules.within.map (·.1) ++ S.branch.data.map (·.1) ∧
  ∀ a ∈ [S.token, S.asked, added S n] ++ S.unveilRule.zero, sent ∉ a.names
instance : Decidable (ok S n) := by unfold ok; infer_instance
def named (N : Naming) : Naming := { N with axes := N.axes ++ [(word n, "prompt_token")] }
/-- What the prompt adds at a row. -/
def extra (g : Tensors) (t : ℕ) : ℤ := if t < n ∧ ¬(S.start.isSome ∧ t = 0) then S.number g (3 + S.question + t) else 0
variable {S n} {W : World} {e : Env}
theorem added_val (k : ok S n) (D : Spec.Based (data S n) W) : (added S n).val W e = extra S n W.guard (e S.row) := by
  obtain ⟨-, ⟨l0, l2, one⟩, -⟩ := k
  rw [added, Ex.val_sum, size_eq l0, sum_congr rfl (g := fun k => if e S.row = k then extra S n W.guard k else 0) fun k m => ?_]
  · rw [sum_ite_eq]; split_ifs with y; rfl; exact (if_neg fun z => y (mem_range.2 z.1)).symm
  have lt := mem_range.1 m; have s := D.data _ (.tail _ (.head _)) [k] (.cons (by omega) .nil)
  rw [Ex.val_mul, show Ex.val W (.sum (limb 5) _) _ = S.number W.guard (3 + S.question + k) from ?_]
  · simp only [List.headD_cons] at s; simp [s, extra, lt]; by_cases y : k = e S.row; swap; · simp [y, Ne.symm y]
    rw [← y]; split_ifs <;> first | rfl | tauto
  simp only [Model.number, shelf_one one]
  refine sum_congr rfl fun i y => congrArg₂ (· * ·) ?_ ?_ <;> have y : i < 5 := mem_range.1 y
  · interval_cases i <;> simp [List.range_succ]
  refine sum_one (v := S.channel) (d := 5 * (3 + S.question + k) + i) (g := fun j => W ⟨.guard, 0, "safeguard/words"⟩ [S.body.probes + S.spare, j]) (by simp only; omega) fun j u => ?_
  have := D.data _ (.head _) [5 * k + i, j] (.cons (by omega) (.cons u .nil))
  simp [Ix.val_on] at this ⊢; simp only [this]; split_ifs <;> first | rfl | omega
/-- The rule on tokens, read with the prompt on the client's side. -/
theorem telling_iff (k : ok S n) (D : Spec.Based (data S n) W) {u} (hu : ∀ t, prime ∣ u [t] - (W sent [t] + extra S n W.guard t)) {j} (hj : j < S.turns) (o : Ok e) :
    prime ∣ (telling S (S.asked + added S n) j).val W e - (telling S S.asked j).val (update W sent u) e := by
  have so := k.1.1; have off := k.2.2.2.2
  have same (a) (m : a ∈ [S.token, S.asked, added S n]) (e) : a.val (update W sent u) e = a.val W e := a.val_congr e fun x y => update_of_ne (by rintro rfl; exact off a (List.mem_append_left _ m) y) ..
  simp only [telling, told_flat so, Ex.val_sum, ← sum_sub_distrib]
  refine dvd_sum fun c a => dvd_sum fun i b => ?_
  have o' := (o.update (v := S.card) (Nat.le_of_lt_succ (mem_range.1 a))).update (v := S.its j) (Nat.le_of_lt_succ (mem_range.1 b))
  have lt := (turn_lt so.1.2.2.1 so.2.2.2.1.2.2 hj o').2
  simp only [Ex.val_mul, Ex.val_sub, id, picked_any lt, Ex.val_add, same _ (.head _), same _ (.tail _ (.head _)), added_val k D]
  have := hu (e S.row)
  simp [own]; rw [← mul_sub]; exact (this.trans (dvd_of_eq (by ring))).mul_left _
theorem rules_iff (k : ok S n) (D : Spec.Based (data S n) W) {u} (hu : ∀ t, prime ∣ u [t] - (W sent [t] + extra S n W.guard t)) :
    (rules S n S.rules).Hold W ↔ S.rules.Hold (update W sent u) ∧ ∀ e, Ok e → ∀ a ∈ begins S, prime ∣ a.val W e := by
  have apart := k.2.2.2.1; simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at apart
  have val (a : Ex) (h : sent ∉ a.names) (e) : a.val (update W sent u) e = a.val W e := a.val_congr e fun x y => update_of_ne (ne_of_mem_of_not_mem y h) ..
  have bits (q) (m : q ∈ S.rules.bits) (e) : q.1.bits (update W sent u) e = q.1.bits W e := by unfold Cell.bits; rw [update_of_ne (apart.1.1 q m)]
  have mem (j) (hj : j < S.turns) : telling S S.asked j ∈ S.rules.zero := by
    refine List.mem_flatMap.2 ⟨S.headRules j, by simp; exact .inr (.inr (.inl ⟨j, hj, rfl⟩)), ?_⟩
    have : telling S S.asked j ∈ (S.turnRules j).zero := List.mem_of_getElem? (i := 8) rfl
    rw [headRules, if_pos k.1.2.2.1, bentRules]; split; exacts [List.mem_flatMap.2 ⟨_, .head _, this⟩, this]
  refine ⟨fun H => ⟨fun e o => ⟨fun a m => ?_, fun q m => bits q m e ▸ (H e o).bits q m, fun q m => update_of_ne (apart.1.2 q m) u W ▸ (H e o).within q m⟩, fun e o a m => (H e o).zero a (by simp [rules, m])⟩,
    fun ⟨H, B⟩ e o => ⟨?_, fun q m => bits q m e ▸ (H e o).bits q m, fun q m => update_of_ne (apart.1.2 q m) u W ▸ (H e o).within q m⟩⟩
  · by_cases y : sent ∈ a.names; swap; · exact val a y e ▸ (H e o).zero a (List.mem_append_right _ (List.mem_filter.2 ⟨m, decide_eq_true y⟩))
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (k.2.2.1 a m y)
    simpa using ((H e o).zero _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hj)))).sub (telling_iff k D hu (List.mem_range.1 hj) o)
  simp only [rules, List.forall_mem_append, List.forall_mem_map, List.mem_range]
  exact ⟨⟨B e o, fun j hj => by simpa using (telling_iff k D hu hj o).add ((H e o).zero _ (mem j hj))⟩, fun a m => val a (of_decide_eq_true (List.mem_filter.1 m).2) e ▸ (H e o).zero a (List.mem_filter.1 m).1⟩
/-- What a client's numbers fix, if the next token is told on judged rows alone (after ModelScore). -/
theorem seen {c s x y f} {r : Request} (A : Slot S W c s) (R : Rows S W c s x y) (q : S.question ≠ 0) (cold : S.heats = 0) (V : r.Valid S.toTerms) (O : Owns S.toTerms W f)
    (same : ∀ key l, key ≠ "next" ∨ l.headD 0 ∈ r.judged → f key l = r.own S.toTerms (S.cards * s + c) key l) : Seen S W c s x y r := by
  obtain ⟨j, j0, j1, j2⟩ := turn_of A.ok.2.2.2.1.2.2 A.slot
  obtain ⟨-, -, ⟨-, -, l0, l1, -⟩, ⟨w0, w1, -⟩, -⟩ := A.ok
  obtain ⟨T, U⟩ := A.hold j0 j1 j2.1; replace U := U q
  rw [headGuard, if_pos cold] at U; rw [headRules, if_pos cold, bent_iff] at T; replace T := T.1
  simp only [Rules.Hold, dealt, if_pos cold, turnRules, turnGuard, margins, all_at, List.forall_mem_cons, at_iff, lay_at, List.not_mem_nil, false_imp_iff, implies_true, and_true] at T U
  obtain ⟨p0, p1, p2, p3, -, p4, -⟩ := V; rw [if_neg q] at p4
  have rows := A.rows; have M := A.marked
  have v0 : 0 < S.vocabulary := by have := p3 _ (List.getElem_mem (show 0 < r.text.length from p0.trans p1)); omega
  have tk := Request.token_lt v0 p3
  have env (t) (ht : t < S.rows) : ∃ e, Here S c s t e ∧ e (S.its j) = s - S.first j := let ⟨e, h, _⟩ := A.here ht; ⟨_, h.set (v := S.its j) (i := s - S.first j) (by simp; omega), by simp⟩
  have told {t e key ixs a} (h : Here S c s t e) (g : e (S.its j) = s - S.first j) (d : prime ∣ (S.told j key ixs a).val W e) (y : key ≠ "next" ∨ (vals e ixs).headD 0 ∈ r.judged := by exact .inl (by decide))
      (k : key ∈ S.keys := by simp [Terms.keys, q]) : prime ∣ a.val W e - r.own S.toTerms (S.cards * s + c) key (vals e ixs) := by
    rw [told_val A.ok h A.card (by omega) j2 fun i => eq_of_small (by simpa [Request.own, same "number" _ (.inl (by decide))] using O "number" (by simp [Terms.keys, q]) [i]) (A.data.1 ..) (by split_ifs <;> simp)] at d
    simpa [same _ _ y] using d.add (O key k (vals e ixs))
  have pick {t e} (h : Here S c s t e) (g : e (S.its j) = s - S.first j) (a) := picked_val (W := W) (j := j) (a := a) h A.slot (by omega)
  have six (t) (ht : t < S.rows) : (t = r.length + S.question - 1 → Model.marks W c s t S.question = 1) ∧ (S.marked → W (cell "safeguard/judged") [0, c, s, t, 0] = if r.piece ∧ t = r.length + S.question - 1 then 1 else 0) := by
    obtain ⟨e, h, g⟩ := env t ht
    have d := told h g (U e h.ok).2.2
    have b1 := (((M.marking q).1.of_all (.tail _ (.head _)) _ (h.set (v := S.step) (i := S.question) (by simp)).ok).bitsOf (.head _)).le one_pos
    have b2 := (judged_bits (M.marking q).2 (h.set (v := two) (i := 0) (by simp)).ok).le one_pos
    rw [pick h g] at d
    simp [sixth, closing, q, planes, h.card, h.slot, h.row, Request.own, Request.closer, apply_ite (Ex.val W · e)] at d b1 b2
    have d := near_eq d (by split_ifs <;> omega) (by split_ifs <;> omega)
    simp only [Model.marks, Request.piece]; constructor <;> intro k <;> simp only [k, true_and, if_true] at * <;> split_ifs at * <;> omega
  have mk := M.marks q (n := r.length) p4 ((six _ (by omega)).1 rfl)
  have close {t e} (h : Here S c s t e) : S.closing.val W e = if t = r.length + S.question - 1 then 1 else 0 := by
    have := (mk t (A.lt h)).2 (S.question - 1) (by omega)
    rw [show S.question - 1 + 1 = S.question by omega] at this
    simp [closing, q, planes, h.card, h.slot, h.row, this]; split_ifs <;> omega
  refine ⟨mk, fun t h' => ?_, fun t ht => ?_, fun m t ht => (six t ht).2 m, fun t m => ?_, fun z _ v hv => ?_⟩
  · have ht : t < S.rows := by omega
    obtain ⟨e, h, g⟩ := env t ht
    have d := told h g (T e h.ok).2.1.2.2.2.2.2.2.2.1
    have : S.asked.val W e = ∑ k ∈ range S.question, S.number W.guard (2 + k) * if t = r.length + k then 1 else 0 := by
      simp only [Model.asked, Ex.val_total, List.map_map, comp_def, sum_map_range]
      exact sum_congr rfl fun k hk => by have := mem_range.1 hk; simp [numberEx_val, planes, h.card, h.slot, h.row, (mk t ht).2 k this]
    rw [pick h g, Ex.val_sub, (R.token h).1, this] at d
    simp [Request.own, h.row] at d
    have := (R.lt t ht).1; have := tk t
    rw [withQuestion_at, if_pos h']; split_ifs with k
    · rw [sum_eq_zero fun i _ => if_neg (by omega)] at d; have := near_eq d; omega
    · rw [sum_eq_single_of_mem (t - r.length) (by simp; omega) fun i _ _ => if_neg (by omega), if_pos (by omega), show r.token t = 0 from List.getD_eq_default _ _ (not_lt.1 k)] at d
      have := abs_le.1 (M.number q (k := 2 + (t - r.length)) (by omega)); have := near_eq d; omega
  · obtain ⟨e, h, g⟩ := env t ht
    have d := (U e h.ok).2.1.add (told h g (T e h.ok).2.1.2.2.2.2.2.2.2.2.2.1)
    rw [Ex.val_sub, sub_add_sub_cancel, pick h g] at d
    exact eq_of_small (by simpa [planes, h.card, h.slot, h.row, Request.own] using d) (A.data.1 ..) (by split_ifs <;> simp)
  · have m' := mem_Ico.1 m; obtain ⟨e, h, g⟩ := env t (by omega)
    have d := told h g (T e h.ok).2.1.2.2.2.2.2.2.2.2.1 (.inr (by simpa [h.row] using m))
    simp [pick h g, h.row, Request.own, close h, (R.token h).2.1, show t ≠ r.length + S.question - 1 by omega] at d
    have := (R.lt t (by omega)).2; have := tk (t + 1); have := near_eq d; omega
  obtain ⟨e, h, g⟩ := env (r.length + S.question - 1) (by omega)
  replace h := h.set (v := S.word) (i := v) (by simp; omega)
  have one : (S.closing * (1 - S.beaten)).val W (update e S.word v) = 1 := by rw [Ex.val_mul, close h, if_pos rfl]; have := h.card; have := h.slot; have := h.row; simp_all [planes]
  have d := (U _ h.ok).1
  rw [Ex.val_mul, pick h (by simpa using g), one, one_mul] at d
  have B := (T _ h.ok).2.2.1; have := B.spell 0 12; have := B.spell 24 S.high; have := two_pow_le (show S.high ≤ 62 by unfold high; omega)
  simpa using Behind.cold_best A R j0 j1 j2.1 h (by simpa using g) (fun e h g => List.forall_mem_singleton.2 (by simpa [Request.own, h.row, show ¬r.length + S.question - 1 < r.length - 1 by omega] using told h g (T e h.ok).2.1.2.2.2.2.2.2.2.2.2.2.2))
    cold one (zero_of_le d (by simp only [Ex.val_add, Cell.val_number]; omega) (by simp only [Ex.val_add, Cell.val_number]; omega)) (by simpa)
theorem joined_eq {q : List ℕ} (ten : 10 ≤ q.length) (l r) : request (Behind.joined l q) r = { request q r with text := l ++ (request q r).text, promptLength := l.length + (q.length - 10) } := by
  match q, ten with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => simp [request, Behind.joined]
/-- The request with room and the one with the prompt differ in the prompt's tokens alone. -/
theorem filled {g} {q r : List ℕ} (l0 : 0 < n) (P : Prompted S n g) (ten : 10 < q.length) : let a := request (Behind.joined (room S.start n) q) r; let b := request (Behind.joined (prompt S n g) q) r
    (a.Valid S.toTerms → b.Valid S.toTerms) ∧ b = { a with text := b.text } ∧ b.length = a.length ∧ n < a.promptLength ∧ (∀ t, (b.token t : ℤ) = a.token t + extra S n g t) ∧ ∀ t, a.token (t + 1) = if t + 1 < n then 0 else b.token (t + 1) := by
  intro a b
  have x := And.intro (congrArg (·.text) (joined_eq ten.le (room S.start n) r)) (congrArg (·.promptLength) (joined_eq ten.le (room S.start n) r)); have y := And.intro (congrArg (·.text) (joined_eq ten.le (prompt S n g) r)) trivial
  dsimp only at x y
  have la : (room S.start n).length = n := by simp [room]; omega
  have lb : (prompt S n g).length = n := by simp [prompt]
  have e : b = { a with text := b.text } := by simp only [a, b, joined_eq ten.le, la, lb]
  have len : b.length = a.length := by simp only [Request.length, a, b, x.1, y.1, List.length_append, la, lb]
  have ta (t) : a.token t = if t < n then (if t = 0 then S.start.getD 0 else 0) else (request q r).token (t - n) := by
    rw [Request.token, x.1]; split
    · rw [List.getD_append _ _ _ _ (by omega)]; cases t <;> simp [room, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    · rw [List.getD_append_right _ _ _ _ (by omega), la]; rfl
  have tb (t) : b.token t = if t < n then (S.number g (3 + S.question + t)).toNat else (request q r).token (t - n) := by
    rw [Request.token, y.1]; split
    · rw [List.getD_append _ _ _ _ (by omega)]; simp [prompt, *]
    · rw [List.getD_append_right _ _ _ _ (by omega), lb]; rfl
  refine ⟨fun ⟨v₁, v₂, v₃, v₄, v₅, v₆⟩ => ⟨e ▸ v₁, by rw [len, e]; exact v₂, e ▸ v₃, fun t m => ?_, ⟨fun s m => by rw [tb, if_pos l0, add_zero, P.2 s m]; rfl, len ▸ v₅.2⟩, len ▸ v₆⟩, e, len, by rw [x.2, la]; omega, fun t => ?_,
    fun t => by rw [ta, tb]; split <;> simp⟩
  · rw [y.1] at m; rw [x.1] at v₄
    exact (List.mem_append.1 m).elim (fun m => by obtain ⟨k, h, rfl⟩ := List.mem_map.1 m; have := P.1 k (List.mem_range.1 h); omega) fun m => v₄ t (List.mem_append_right _ m)
  rw [ta, tb, extra]; by_cases h : t < n; swap; · simp [h]
  have := P.1 t h; have z := P.2; rw [if_pos h, if_pos h, Int.toNat_of_nonneg this.1]; cases u : S.start <;> by_cases w : t = 0 <;> simp [h, w, l0]; exact z _ u
theorem own_eq {a b : Request} (cold : S.heats = 0) (eq : b = { a with text := b.text }) (len : b.length = a.length) (far : n < a.promptLength) (nx : ∀ t, a.token (t + 1) = if t + 1 < n then 0 else b.token (t + 1))
    {i key l} (y : key ≠ "token") (z : key ≠ "next" ∨ l.headD 0 ∈ b.judged) : a.own S.toTerms i key l = b.own S.toTerms i key l := by
  have pl : b.promptLength = a.promptLength := by rw [eq]
  have gk : b.G = a.G ∧ b.K = a.K ∧ b.E = a.E ∧ b.closer = a.closer ∧ b.noise = a.noise := by unfold Request.G Request.K Request.replyLength; rw [len, eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have nx' (h : a.promptLength - 1 ≤ l.headD 0) : a.token (l.headD 0 + 1) = b.token (l.headD 0 + 1) := (nx _).trans (if_neg (by omega))
  simp only [Request.own, Request.dealt, Request.lead, Request.judged, mem_Ico, cold, if_true, len, pl, gk, if_neg y] at z ⊢
  iterate 3 refine if_congr .rfl rfl ?_
  refine if_ctx_congr .rfl (fun u => by rw [nx' (z.resolve_left (not_not.2 u)).1]) fun _ => ?_
  iterate 3 refine if_congr .rfl rfl ?_
  exact if_congr .rfl (if_ctx_congr .rfl (fun u => by rw [nx' u.1]) fun _ => rfl) rfl
theorem owes {p claim x y} {b : Branch} {X : Data} (k : ok S n) (f : S.body.ForcedOn S.toBatch S.Lined) (lim : S.Limited) (e : (b.Format, b.rules, b.IsRight) = (S.Format, S.rules, S.IsRight))
    (given : ∀ W, Spec.Based (b.data ++ X) W → Spec.Based S.branch.data W) (h : Owes (p := p) b ⟨Unit, x, y, fun _ => (·.own S.toTerms)⟩ (fun _ => X) S.toTerms (S.cards * S.slots) (2 ^ S.flags)) (weak : ∀ r, r.Valid S.toTerms → claim r) :
    Owes (p := p) (onto S n claim b) ⟨Unit, x, y, fun _ => (·.own S.toTerms)⟩ (fun _ => X) S.toTerms (S.cards * S.slots) (2 ^ S.flags) := by
  obtain ⟨e₁, e₂, e₃⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
  have sub : b.data ++ X ⊆ (onto S n claim b).data ++ X := fun _ m => by simp only [onto, List.mem_append] at m ⊢; tauto
  refine ⟨h.format, fun m t a W W' e o D D' => h.one m t a W W' e o (D.mono sub) (D'.mono sub), fun _ _ _ _ _ _ v _ _ _ _ => weak _ v, fun _ W W' i p r v hi hv V O O' same D D' F H H' P q ten eq => ?_⟩
  subst eq; obtain ⟨valid, eq, len, far, tok, nx⟩ := filled (r := r) k.2.1.1 P ten
  have ⟨so, qu, cold, _⟩ := k.1; rw [e₃, right_cool (valid V).2.2.1]; intro _
  generalize request (Behind.joined (prompt S n W.guard) q) r = b' at *; generalize request _ r = a at *; replace valid := valid V
  have tk := Request.token_lt (Nat.zero_lt_of_lt (valid.2.2.2.1 _ (List.getElem_mem (show 0 < b'.text.length from valid.1.trans valid.2.1)))) valid.2.2.2.1
  let U : World := update W sent (b'.own S.toTerms i "token")
  have other (m : Nm) (y : m.kind ≠ .own) : U m = W m := update_of_ne (by rintro rfl; exact y rfl) ..
  have w : U.weights = W.weights ∧ U.guard = W.guard := ⟨funext₂ fun _ _ => other _ nofun, funext₂ fun _ _ => other _ nofun⟩
  simp only [onto, e₂] at H H'
  have G := ((rules_iff k (based_append (based_append D).1).2 (u := b'.own S.toTerms i "token") fun t => by
    have := O "token" (by simp [Terms.keys, qu]) [t]; simp [Request.own, tok] at this ⊢; exact dvd_sub_comm.1 this).1 H).1
  have B := given W (D.mono sub)
  have B' : Spec.Based S.branch.data U := ⟨fun m l => by
      by_cases y : m = sent; swap; · simpa [U, y] using B.1 m l
      have := tk (l.headD 0); have := so.2.2.1; simp [U, y, Request.own, prime_val] at *; omega,
    fun d m l y => (congrFun (update_of_ne (fun z => k.2.2.2.1 (List.mem_append_right _ (List.mem_map.2 ⟨d, m, z⟩))) ..) l).trans (B.2 d m l y)⟩
  have A : Slot S U (i % S.cards) (i / S.cards) := .of (.of so f lim B' (w.1 ▸ e₁ ▸ F) (G.of_all (.head _)) (G.of_all (.tail _ (.head _))) (Nat.mod_lt _ so.1.1) (Nat.div_lt_of_lt_mul hi)) G
  obtain ⟨x, y, R⟩ := A.tokens
  have E := seen A R qu cold valid (f := fun key => if key = "token" then b'.own S.toTerms i key else a.own S.toTerms i key) (fun key m l => by
      by_cases z : key = "token"; exacts [by simp [U, z], by simpa [U, z] using O key m l]) fun key l z => by
    rw [Nat.div_add_mod]; split; rfl
    exact own_eq cold eq len far nx ‹_› z
  rw [← w.1, ← w.2]
  exact A.seat.unveil qu hv O' (fun m y => (same m y).trans (other m y).symm) D'.1 (fun e o => ⟨fun a m => (H' e o).zero a (List.mem_append_right _ (List.mem_filter.2
    ⟨List.mem_flatMap.2 ⟨_, by simp [qu], m⟩, decide_eq_true (k.2.2.2.2 a (List.mem_append_right _ m))⟩)), nofun, nofun⟩) fun b => A.verdict R qu valid E
end KL.Judge
