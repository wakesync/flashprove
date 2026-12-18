-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RidePlay.lean: the wider proof at given coins: its play, regularity, size, salts and drops. -/
import KL.Ride
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Counted
section
variable {Name Name' α β : Type}
theorem Strategy.Counts.rename (f : Name → Name') : ∀ {s : Strategy Name α} {o k}, s.Counts o k → (s.rename f).Counts o k := by
  intro s
  induction s with
  | done => exact id
  | message _ _ ih | answer _ _ _ _ ih => exact ih
  | oracle _ _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | coins _ _ ih | draw _ _ ih => exact fun h => ⟨h.1, fun v => ih v (h.2 v)⟩
  | work _ _ ih => exact fun h v => ih v (h v)
theorem Strategy.Counts.salted : ∀ {s : Strategy Name α} {o k} σ, s.Counts o k → (s.salted σ).Counts o k := by
  intro s
  induction s with
  | done => exact fun _ => id
  | message _ _ ih | answer _ _ _ _ ih => exact ih
  | oracle _ _ _ _ ih => exact fun _ h => ⟨h.1, ih _ h.2⟩
  | coins _ _ ih | draw _ _ ih => exact fun _ h => ⟨h.1, fun v => ih v _ (h.2 v)⟩
  | work _ _ ih => exact fun _ h v => ih v _ (h v)
theorem Strategy.Tidy.salted {a} : ∀ {s : Strategy Name (α × Bool)} σ, s.Tidy a → (s.salted σ).Tidy a := by
  intro s
  induction s with
  | done => exact fun _ => id
  | message _ _ ih => exact ih
  | oracle _ _ _ _ ih => exact fun _ => ih _
  | answer _ _ _ _ ih => exact fun _ h => ⟨h.1, ih _ h.2⟩
  | coins _ _ ih | draw _ _ ih => exact fun _ h v => ih v _ (h v)
  | work _ _ ih => exact fun _ h => ⟨(Strategy.always_salted _ _).2 h.1, ih _ _ h.2⟩
theorem Strategy.EvenLeaves.salted : ∀ {s : Strategy Name α} σ, s.EvenLeaves → (s.salted σ).EvenLeaves := by
  intro s
  induction s with
  | done => exact fun _ => id
  | message _ _ ih | answer _ _ _ _ ih => exact ih
  | oracle _ _ _ _ ih => exact fun _ h => ⟨h.1, ih _ h.2⟩
  | coins _ _ ih | draw _ _ ih | work _ _ ih => exact fun _ h v => ih v _ (h v)
theorem Strategy.withSalt_rename (f : Name → Name') (place : ℕ) (salt : Bytes) : ∀ (s : Strategy Name α) which, (s.rename f).withSalt place salt which = (s.withSalt place salt which).rename f := by
  intro s
  induction s with
  | oracle _ _ _ _ ih => intro w; cases w <;> simp [Strategy.rename, Strategy.withSalt, ih]
  | _ => intro w; simp [Strategy.rename, Strategy.withSalt, *]
theorem Strategy.withSalt_andThen (place : ℕ) (salt : Bytes) (k : α → Strategy Name β) : ∀ {s : Strategy Name α} {o n}, s.Counts o n → ∀ which,
    (s.andThen k).withSalt place salt which = if which < o then (s.withSalt place salt which).andThen k else s.andThen fun a => (k a).withSalt place salt (which - o) := by
  intro s
  induction s with
  | done => rintro _ _ ⟨rfl, -⟩ w; simp [Strategy.andThen]
  | message _ _ ih | answer _ _ _ _ ih => intro o n h w; simp only [Strategy.andThen, Strategy.withSalt, ih h]; split <;> rfl
  | coins _ _ ih | draw _ _ ih => intro o n h w; simp only [Strategy.andThen, Strategy.withSalt, fun v => ih v (h.2 v)]; split <;> rfl
  | work _ _ ih => intro o n h w; simp only [Strategy.andThen, Strategy.withSalt, fun v => ih v (h v)]; split <;> rfl
  | oracle _ _ _ _ ih =>
    intro o n h w
    obtain ⟨o, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
    cases w with
    | zero => simp [Strategy.andThen, Strategy.withSalt]
    | succ w =>
      simp only [Strategy.andThen, Strategy.withSalt, ih h.2, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
      split <;> rfl
theorem Strategy.withSalt_done (place : ℕ) (salt : Bytes) (f : α → β) : ∀ (s : Strategy Name α) which,
    (s.andThen fun a => .done (f a)).withSalt place salt which = (s.withSalt place salt which).andThen fun a => .done (f a) := by
  intro s
  induction s with
  | oracle _ _ _ _ ih => intro w; cases w <;> simp [Strategy.andThen, Strategy.withSalt, ih]
  | _ => intro w; simp [Strategy.andThen, Strategy.withSalt, *]
theorem Strategy.rename_id (s : Strategy Name α) : s.rename id = s := by induction s <;> simp [Strategy.rename, *]
variable [DecidableEq Name] [DecidableEq Name']
theorem Strategy.Counts.play (τ : Tosses) (given : Oracles Name) : ∀ {s : Strategy Name α} {o k}, s.Counts o k → ∀ moves sent,
    tossCount (s.play τ given moves sent).moves = tossCount moves + k ∧ (s.play τ given moves sent).sent.length = sent.length + o := by
  intro s
  induction s with
  | done => rintro _ _ ⟨rfl, rfl⟩ _ _; exact ⟨rfl, rfl⟩
  | message _ _ ih | answer _ _ _ _ ih => exact fun h m s => ⟨(ih h _ s).1.trans (by simp [tossCount]), (ih h _ s).2⟩
  | work _ _ ih => exact fun h m s => ⟨(ih _ (h _) _ s).1.trans (by simp [tossCount]), (ih _ (h _) _ s).2⟩
  | coins _ _ ih | draw _ _ ih =>
    intro o k h m s
    refine ⟨(ih _ (h.2 _) _ s).1.trans ?_, (ih _ (h.2 _) _ s).2⟩
    have := h.1; simp [tossCount]; omega
  | oracle _ _ _ _ ih =>
    intro o k h m s
    refine ⟨(ih h.2 _ _).1.trans (by simp [tossCount]), (ih h.2 _ _).2.trans ?_⟩
    have := h.1; simp; omega
theorem Strategy.Tidy.play (τ : Tosses) {a : Name} {given given' : Oracles Name} (same : ∀ n ≠ a, given.lookup n = given'.lookup n) : ∀ {s : Strategy Name (α × Bool)}, s.Tidy a → ∀ moves sent,
    s.play τ given moves sent = s.play τ given' moves sent := by
  intro s
  induction s with
  | done => exact fun _ _ _ => rfl
  | message _ _ ih | oracle _ _ _ _ ih => exact fun h _ _ => ih h ..
  | coins _ _ ih | draw _ _ ih => exact fun h _ _ => ih _ (h _) ..
  | work _ _ ih => exact fun h _ _ => ih _ h.2 ..
  | answer names _ _ _ ih =>
    intro h m s
    have : names.filterMap ((s.reverse ++ given).lookup ·) = names.filterMap ((s.reverse ++ given').lookup ·) :=
      List.filterMap_congr fun n mem => by rw [List.lookup_append, List.lookup_append, same n fun e => h.1 a rfl (e ▸ mem)]
    simp only [Strategy.play, this]; exact ih h.2 ..
theorem Strategy.play_later {τ τ' : Tosses} (given : Oracles Name) : ∀ (s : Strategy Name α) moves sent, (∀ n, tossCount moves ≤ n → τ n = τ' n) → s.play τ given moves sent = s.play τ' given moves sent := by
  have more {m : List (Move Name)} (x) (h : ∀ n, tossCount m ≤ n → τ n = τ' n) n (le : tossCount (m ++ x) ≤ n) := h n (le_trans (by rw [tossCount_append]; omega) le)
  have v {m : List (Move Name)} (h : ∀ n, tossCount m ≤ n → τ n = τ' n) (c) : Strategy.play.values τ m c = Strategy.play.values τ' m c :=
    List.map_congr_left fun i _ => congrArg (fun f : ℕ → Digest => digestBytes (f i)) (h _ le_rfl)
  intro s
  induction s with
  | done => exact fun _ _ _ => rfl
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih => exact fun _ _ h => ih _ _ (more _ h)
  | work _ _ ih => exact fun _ _ h => ih _ _ _ (more _ h)
  | coins _ _ ih | draw _ _ ih => intro _ _ h; simp only [Strategy.play, v h]; exact ih _ _ _ (more _ h)
/-- A mean reads the results of plays only. -/
theorem Strategy.meanOf_plays {g g' : α → ℝ≥0∞} (given : Oracles Name) : ∀ (s : Strategy Name α) moves sent,
    (∀ τ, g (s.play τ given moves sent).result ≤ g' (s.play τ given moves sent).result) → s.meanOf g ≤ s.meanOf g' := by
  have toss {L : Type} (names : List L) (next : List Bytes → Strategy Name α) (m x sent) (one : tossCount (m ++ [x]) = tossCount m + 1)
      (ih : ∀ v moves sent, (∀ τ, g ((next v).play τ given moves sent).result ≤ g' ((next v).play τ given moves sent).result) → (next v).meanOf g ≤ (next v).meanOf g')
      (h : ∀ τ, let p := (next (Strategy.play.values τ m names.length)).play τ given (m ++ [x]) sent; g p.result ≤ g' p.result) :
      mean names (fun v => (next v).meanOf g) ≤ mean names fun v => (next v).meanOf g' := by
    refine ENNReal.tsum_le_tsum fun f => mul_le_mul_right (ih _ (m ++ [x]) sent fun τ => ?_) _
    let τ' : Tosses := Function.update τ (tossCount m) fun i => (names.attach[i]?.map f).getD default
    have e : Strategy.play.values τ' m names.length = names.attach.map fun n => digestBytes (f n) := by
      refine List.ext_getElem (by simp [Strategy.play.values]) fun i a b => ?_
      have : i < names.attach.length := by simpa using b
      simp only [Strategy.play.values, List.getElem_map, List.getElem_range]
      erw [show τ' (tossCount m) = _ from Function.update_self ..]
      simp only [List.getElem?_eq_getElem this, Option.map_some, Option.getD_some]
    have := h τ'
    rwa [e, Strategy.play_later (τ' := τ) given _ _ _ fun n le => Function.update_of_ne (by omega) ..] at this
  intro s
  induction s with
  | done => exact fun _ _ h => h default
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih => exact fun _ _ h => ih _ _ h
  | work _ _ ih => exact fun _ _ h => ih _ _ _ h
  | coins c next ih => exact fun m s h => toss _ next m (.coins c) s (by simp [tossCount]) ih (by simpa [Strategy.play] using h)
  | draw c next ih => exact fun m s h => toss _ next m (.draw c) s (by simp [tossCount]) ih h
theorem SameQueries.walkAll (f : Name → Name') : ∀ (s : Strategy Name α) σ t trees trees' file file' ok,
    SameQueries (fun _ _ => True) (((s.salted σ).rename f).walkAll t trees file ok) (s.run t trees' file')
  | .done _, _, _, _, _, _, _, _ => .done trivial
  | .message _ next, _, _, _, _, _, _, _ => walkAll f next ..
  | .oracle _ shape _ next, _, _, _, _, _, _, _ => by
    refine (build shape fun _ => by rfl).bind fun _ _ e => ?_
    rw [show Tree.root _ = _ from e]; exact .same fun _ => walkAll f next ..
  | .coins _ next, _, _, _, _, _, _, _ => .same fun _ => .same fun _ => walkAll f (next _) ..
  | .draw _ next, _, _, _, _, _, _, _ | .work _ next, _, _, _, _, _, _, _ => .same fun _ => .same fun _ => .same fun _ => walkAll f (next _) ..
  | .answer _ _ _ next, _, _, _, _, _, _, _ => .same fun _ => walkAll f next ..
theorem SameQueries.few {R : α → β → Prop} {x y} (h : SameQueries R x y) : ∀ {n}, Few y n Any → Few x n Any := by
  induction h with
  | done => exact fun _ => trivial
  | query _ ih => exact fun h => ⟨h.1, fun d => ih d (h.2 d)⟩
theorem bare_map (f : Name → Name') {a b : Oracles Name} (e : bareOracles a = bareOracles b) : bareOracles (a.map (Prod.map f id)) = bareOracles (b.map (Prod.map f id)) := by
  have k (a : Oracles Name) : bareOracles (a.map (Prod.map f id)) = (bareOracles a).map (Prod.map f id) := by simp only [bareOracles, List.map_map]; rfl
  rw [k, k, e]
end
namespace Ride.Rider
variable {N Secrets Randomness : Type} [DecidableEq N] {R : Rider N Secrets Randomness} {Valid copies moves asks} (form : R.Form Valid copies moves asks)
include form
theorem look_once {V : Type} (u w a b : V) (n : N) :
    [(R.later R.part.copy.1, u), (R.once R.part.anchor.1, w), (copies.1.1, a), (copies.2.1, b)].lookup (R.once n) = [(R.part.anchor.1, w)].lookup n := by
  obtain ⟨i, -, ne, out, -⟩ := form.names
  by_cases e : n = R.part.anchor.1
  · simp [List.lookup, e, beq_false_of_ne (ne _ _)]
  · simp [List.lookup, beq_false_of_ne e, beq_false_of_ne (i.ne e), beq_false_of_ne (ne _ _), beq_false_of_ne (out _).1, beq_false_of_ne (out _).2]
theorem look_later {V : Type} (u w a b : V) (n : N) : let o := R.order (R.part.copy.1, u) (R.shared ((copies.1.1, a), (copies.2.1, b)))
    [(R.later R.part.copy.1, u), (R.once R.part.anchor.1, w), (copies.1.1, a), (copies.2.1, b)].lookup (R.later n) = [o.1, o.2].lookup n := by
  obtain ⟨-, i, ne, -, two, other, same, own⟩ := form.names
  have other := other n; have ne := (ne R.part.anchor.1 n).symm
  have k : R.later n = (R.shared copies).1 ↔ n = (R.shared copies).1 := ⟨fun e => i (e.trans same.symm), fun e => e ▸ same⟩
  have j : R.later n = R.later R.part.copy.1 ↔ n = R.part.copy.1 := i.eq_iff
  simp only [order, shared] at *
  generalize R.front = b at *
  cases b <;> simp only [cond_true, cond_false, List.lookup_cons, List.lookup_nil, Prod.fst_swap, Prod.snd_swap] at * <;> grind
omit form
def answerIn : List (Move N) → Bytes | .answer _ _ _ [[leaf]] :: _ => leaf.drop 64 | _ => []
def coinsAt (τ : Tosses) : SetupCoins := ⟨default, τ 0 0, τ.from 1⟩
variable (R) in
/-- The wider moves, from the two views, the tables and the hidden strings. -/
def joined (one : List (Move N)) (two : Bytes × List (Move N) × Bytes × Bytes × Bytes) (σ σ' : Salts) (g : ℕ → Bytes) : List (Move N) :=
  [.oracle (R.once R.part.anchor.1) R.part.anchor.2, .message (g 0), .coins 1, .oracle (R.later R.part.copy.1) R.part.copy.2, .message (σ (0, 1, 0) ++ answerIn one ++ g 1), .answer [] [] false []] ++
  one.tail.map (Move.rename R.once) ++ [.message (told ⟨[], [], σ' (0, 0, 0), two.2.2.1, σ' (0, 0, 1), two.2.2.2.1, σ' (1, 0, 0), two.2.2.2.2, σ' (1, 0, 1)⟩ ++ two.1 ++ g 2), .answer [] [] false []] ++
  two.2.1.map (Move.rename R.later)
include form
theorem held_play (x d s c) : let p := (R.behind x d (R.pick s) (digestBytes c.point) false).play c.tosses [(R.held x d s c).anchor] [] []
    (R.held x d s c).play c.tosses = ⟨.answer [R.part.sealName] [0] false [[((R.held x d s c).sealed.2.2 0).2]] :: p.moves, p.result, p.sent⟩ := by
  obtain ⟨_, _, _, -, neat⟩ := form.once
  have := Strategy.play_rename (f := id) Function.injective_id c.tosses (given := [(R.held x d s c).anchor]) (given' := [(R.held x d s c).anchor]) (before := [])
    [.answer [R.part.sealName] [0] false [[((R.held x d s c).sealed.2.2 0).2]]] (fun _ => rfl) (R.behind x d (R.pick s) (digestBytes c.point) false) [] []
  have e : Move.rename (id : N → N) = id := funext fun m => by cases m <;> simp [Move.rename]
  erw [Strategy.rename_id, show Tosses.from c.tosses 0 = c.tosses from funext fun i => congrArg _ (Nat.zero_add i), e] at this
  simp only [List.map_id, List.map_nil, List.append_nil, List.nil_append, Prod.map_id, List.singleton_append] at this
  refine Eq.trans ?_ ((Strategy.Tidy.play _ (given := [(R.held x d s c).anchor, (R.held x d s c).sealed]) (fun n ne => ?_) (neat ..).1.tidy _ _).trans this)
  · simp [Held.play, held, committer, Committed.Prover.held, Strategy.play, List.lookup, beq_false_of_ne form.plain.2.2]
  · simp [held, Committed.Prover.held, List.lookup, beq_false_of_ne ne]
theorem held_data (x d s c) : let p := (R.held x d s c).play c.tosses; ((R.held x d s c).offline c.tosses).data 1 = (p.result.1.1, p.result.1.2 1) := by
  simp [Held.offline, Offline.data, held, Committed.Prover.held, form.plain.1]
variable {o k : ℕ} (counts : ∀ x d s point, (R.behind x d s point false).Counts o k)
include counts
theorem wide_play (x r) (w : R.Own) (s g τ) {H : Held N × Tosses} {A B : TreeShape × Leaves} (e : H.1.copy 1 = R.shared ((copies.1.1, A), (copies.2.1, B))) :
    let c := coinsAt τ; let h := R.held x w.1.1.1 s c; let one := h.play c.tosses; let two := R.play x r w.1.1.1 s c H (τ.from (1 + k)) w.1.1.2
    ((R.wide x r w s g ((H.1.offline H.2).data 1)).play τ [(copies.1.1, A), (copies.2.1, B)] [] []).Alike
      ⟨R.joined one.moves (R.view x r w.1.1.1 s c H (τ.from (1 + k)) w.1.1.2) w.1.2 w.2 g, ((), one.result.2 && two.result.2),
        [Prod.map R.once id h.anchor, Prod.map R.later id (h.copy 1)] ++ one.sent.map (Prod.map R.once id) ++ two.sent.map (Prod.map R.later id)⟩ := by
  intro c h one two
  have hp := held_play form x w.1.1.1 s c
  obtain ⟨m₁, r₁, s₁⟩ := play_salted c.tosses (given := [(R.part.anchor.1, R.part.anchor.2, R.anchor x w s)]) (given' := [h.anchor]) rfl
    (R.behind x w.1.1.1 (R.pick s) (digestBytes c.point) false) (w.1.2 ⟨2, ·⟩) [] (sent := []) rfl
  have first pre (one : tossCount pre = 1) := Strategy.play_rename form.names.1 τ (given := [(R.part.anchor.1, R.part.anchor.2, R.anchor x w s)]) (given' := [(copies.1.1, A), (copies.2.1, B)])
    (before := [(R.once R.part.anchor.1, R.part.anchor.2, R.anchor x w s), (R.later R.part.copy.1, R.part.copy.2, (R.root x w).copy (R.pick s) 1)]) pre (look_once form _ _ _ _) (R.first x w s (digestBytes c.point)) [] []
  simp only [List.map_nil, List.append_nil] at first
  replace first pre (one : tossCount pre = 1) := (first pre one).trans (by rw [one])
  have data : R.tries x r w s (one.result.1.1, one.result.1.2 1) ((H.1.offline H.2).data 1) false = ((R.attempt x r w.1.1.1 s c H w.1.1.2).1, (R.attempt x r w.1.1.1 s c H w.1.1.2).2.salted (w.2 ⟨2, ·⟩)) := by
    rw [attempt, held_data form]; rfl
  let a := R.order (R.part.copy.1, R.part.copy.2, (R.root x w).copy (R.pick s) 1) (R.shared ((copies.1.1, A), (copies.2.1, B)))
  obtain ⟨m₂, r₂, s₂⟩ := play_salted (τ.from (1 + k)) (given := [a.1, a.2]) (given' := [(R.order (h.copy 1) (H.1.copy 1)).1, (R.order (h.copy 1) (H.1.copy 1)).2])
    (by simp only [a, e, order]; cases R.front <;> rfl) (R.attempt x r w.1.1.1 s c H w.1.1.2).2 (w.2 ⟨2, ·⟩) [] (sent := []) rfl
  have second pre (sent : Oracles N) (one : tossCount pre = 1 + k) := Strategy.play_rename form.names.2.1 τ (given := [a.1, a.2]) (given' := [(copies.1.1, A), (copies.2.1, B)])
    (before := [(R.once R.part.anchor.1, R.part.anchor.2, R.anchor x w s), (R.later R.part.copy.1, R.part.copy.2, (R.root x w).copy (R.pick s) 1)] ++ sent.map (Prod.map R.once id)) pre (fun n => by
      rw [List.reverse_append, List.append_assoc, lookup_past fun z m => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 m); exact form.names.2.2.1 _ _]
      exact look_later form _ _ _ _ n) ((R.attempt x r w.1.1.1 s c H w.1.1.2).2.salted (w.2 ⟨2, ·⟩)) [] []
  simp only [List.map_nil, List.append_nil] at second
  replace second pre sent (one : tossCount pre = 1 + k) := (second pre sent one).trans (by rw [one])
  have res : one.result = _ := congrArg (·.result) hp
  simp only [wide, Strategy.play, Strategy.play_andThen, List.nil_append, List.cons_append, List.filterMap_nil, List.map_nil]
  erw [first _ rfl]
  dsimp only
  erw [r₁, ← res, data, second _ _ (by
    rw [tossCount_append, tossCount_append, tossCount_append, tossCount_rename]; erw [(((counts ..).salted _).play ..).1]; simp [tossCount])]
  have ans : (R.answer x w s (digestBytes c.point)).2 = answerIn one.moves := by
    rw [show one.moves = _ from congrArg (·.moves) hp]
    exact (List.drop_left' (l₁ := digestBytes c.root ++ digestBytes c.point) (by simp)).symm
  refine ⟨?_, congrArg (fun z : R.Outcome × Bool => ((), one.result.2 && z.2)) r₂, ?_⟩
  · dsimp only
    erw [m₁, m₂, ans, show one.moves = _ from congrArg (·.moves) hp]
    simp only [joined, List.append_assoc]; rfl
  · have a := bare_map R.once s₁; have b := bare_map R.later s₂
    simp only [bareOracles, List.map_append, List.map_cons] at a b ⊢
    erw [a, b, show one.sent = _ from congrArg (·.sent) hp]
    rfl
omit counts
theorem wide_regular (x r) (w : R.Own) (s g a) : (R.wide x r w s g a).Regular [copies.1, copies.2] 0 := by
  obtain ⟨_, _, _, -, one⟩ := form.once; obtain ⟨_, -, two⟩ := form.batch
  obtain ⟨i, j, ne, out, -, other, same, own⟩ := form.names
  have new : R.later R.part.copy.1 ≠ copies.1.1 ∧ R.later R.part.copy.1 ≠ copies.2.1 := by
    have a := other R.part.copy.1; have b : R.later R.part.copy.1 ≠ (R.shared copies).1 := fun e => own (j (e.trans same.symm))
    simp only [shared] at a b; revert a b; cases R.front <;> exact fun a b => ⟨by assumption, by assumption⟩
  refine ⟨by simp [List.lookup, beq_false_of_ne (out _).1, beq_false_of_ne (out _).2], (form.words x _ _).1.2.2, by split <;> omega, fun v _ =>
    ⟨by simp [List.lookup, beq_false_of_ne (ne _ _).symm, beq_false_of_ne new.1, beq_false_of_ne new.2], (form.words x _ _).2.2.2, nofun, ?_⟩⟩
  simp only [ite_self, Bool.false_eq_true, if_false]
  refine Strategy.regular_andThen i _ _ _ _ _ (Strategy.regular_salted _ _ _ _ (one ..).1.regular) (look_once form _ _ _ _) fun z wide t keep => ⟨nofun, ?_⟩
  rw [if_neg Bool.false_ne_true, if_neg fun e => by have := congrArg List.length e; simp only [List.length_append] at this; erw [(two ..).1] at this; simp at this]
  refine Strategy.regular_andThen j _ _ _ _ _ (Strategy.regular_salted _ _ _ _ (two ..).2.regular) (fun n => (keep _ (.inl fun b => (ne b n).symm)).trans ?_) fun _ _ _ _ => trivial
  have := look_later form R.part.copy.2 R.part.anchor.2 copies.1.2 copies.2.2 n
  exact this
theorem wide_asks (x r) (w : R.Own) (s g a t trees file) : Few ((R.wide x r w s g a).run t trees file) (4 * asks + 11) Any := by
  obtain ⟨_, _, _, -, one⟩ := form.once; obtain ⟨_, -, two⟩ := form.batch
  simp only [wide, Strategy.run, Strategy.run_andThen _ _ _ _ _ true, Bool.false_eq_true, if_false]
  refine step (form.builds _).1 (fun _ _ => step (few_absorb ..) (fun _ _ => step (few_flush _) (fun _ _ => step (few_mapM (c := 1) fun _ _ => few_cell ..) (fun _ _ =>
    step (form.builds _).2 (fun _ _ => step (few_absorb ..) (fun _ _ => step (few_flush _) (fun _ _ => step ((SameQueries.walkAll _ _ _ _ _ [] _ [] _).few ((one ..).1.asks ..)) (fun _ _ =>
    step (few_flush _) (fun _ _ => step ((SameQueries.walkAll _ _ _ _ _ [] _ [] _).few ((two ..).2.asks ..)) (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals (try simp only [List.length_range]); omega
omit form in
theorem fresh_fst {X Y V : Type} {p : PMF X} {q : PMF Y} {value : X × Y → V} {n rep} (h : ∀ y, FreshIn p (fun a => value (a, y)) n rep) : FreshIn (Twin.both p q) value n rep := by
  have swap {W : Type} (f : X × Y → PMF W) : (Twin.both p q).bind f = q.bind fun y => p.bind fun a => f (a, y) := by
    simp only [Twin.both, PMF.bind_bind, PMF.bind_map, Function.comp_def]; exact PMF.bind_comm ..
  rw [FreshIn, swap, PMF.map, swap]
  exact congrArg _ (funext h)
theorem wide_fresh (x r g which place) : FreshIn (lawOf R.own) (fun w s a => R.wide x r w s g a) 32 fun salt v s a => (v s a).withSalt place salt which := by
  obtain ⟨shapes, o, k, fit, one⟩ := form.once; obtain ⟨shapes', fit', two⟩ := form.batch
  obtain ⟨t, l, a, c⟩ := form.table
  have inner (h : ∀ z σ', WritesSalt R.trees R.leaves 32 32 (fun σ s a => R.wide x r ((z, σ), σ') s g a) fun salt v s a => (v s a).withSalt place salt which) :
      FreshIn (lawOf R.own) (fun w s a => R.wide x r w s g a) 32 fun salt v s a => (v s a).withSalt place salt which := by
    rw [own, drawn_withSalts]; exact fresh_fst fun σ' => freshIn_withSalts fun z => h z σ'
  have cut (w : R.Own) (s point salt j) (K : _ → Strategy N (Unit × Bool)) := Strategy.withSalt_andThen place salt K (((one x w.1.1.1 (R.pick s) point).2.salted (w.1.2 ⟨2, ·⟩)).rename R.once) j
  match which with
  | 0 =>
    refine inner fun z σ' => (em (R.part.anchor.2.Reads place)).imp (fun p => ⟨0, by omega, 0, by omega, place, p.2.trans_le a, rfl, fun σ salt => ?_⟩) fun p σ salt => ?_ <;> funext s b
    · simp [wide, Strategy.withSalt, anchor, answer, first, root, Committed.Prover.salted, update_tree, update_first, TreeShape.salted_update p, tries, seat]
    · simp only [wide, Strategy.withSalt, TreeShape.withSalt_outside p]
  | 1 =>
    refine inner fun z σ' => (em (R.part.copy.2.Reads place)).imp (fun p => ⟨1, by omega, 1, by omega, place, p.2.trans_le c, rfl, fun σ salt => ?_⟩) fun p σ salt => ?_ <;> funext s b
    · simp [wide, Strategy.withSalt, anchor, answer, first, root, Committed.Prover.salted, update_tree, update_first, TreeShape.salted_update p, tries, seat]
    · simp only [wide, Strategy.withSalt, TreeShape.withSalt_outside p]
  | j + 2 =>
    by_cases lt : j < o
    · refine inner fun z σ' => (em (∃ shape ∈ shapes[j]?, shape.Reads place)).imp (fun p => ⟨2, by omega, j, (fit.inside p).1, place, (fit.inside p).2, rfl, fun σ salt => ?_⟩) fun p σ salt => ?_ <;> funext s b
      · simp only [wide, Strategy.withSalt, first, cut ((z, σ), σ'), if_pos lt, Strategy.withSalt_rename, ← Strategy.salted_update place salt _ _ _ (one ..).1.sends p]
        simp [anchor, answer, root, Committed.Prover.salted, update_tree, update_first, tries, seat]
      · simp only [wide, Strategy.withSalt, first, cut ((z, σ), σ'), if_pos lt, Strategy.withSalt_rename, Strategy.withSalt_outside salt _ _ (one ..).1.sends p]
    · refine freshIn_withSalts fun z => (em (∃ shape ∈ shapes'[j - o]?, shape.Reads place)).imp (fun p => ⟨2, by omega, j - o, (fit'.inside p).1, place, (fit'.inside p).2, rfl, fun σ salt => ?_⟩) fun p σ salt => ?_ <;> funext s b
      · simp only [wide, Strategy.withSalt, first, cut (z, σ), if_neg lt, Strategy.withSalt_done, Strategy.withSalt_rename, tries, Attempts.salted, ← Strategy.salted_update place salt _ _ _ (two ..).2.sends p]
        simp [anchor, answer, root, update_tree, update_first, seat]
      · simp only [wide, Strategy.withSalt, first, cut (z, σ), if_neg lt, Strategy.withSalt_done, Strategy.withSalt_rename, tries, Attempts.salted, Strategy.withSalt_outside salt _ _ (two ..).2.sends p]
end Ride.Rider
end FlashProve.Compiler
