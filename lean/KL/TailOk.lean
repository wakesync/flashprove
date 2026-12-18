-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TailOk.lean. -/
import KL.Tail
import KL.Complete
import KL.TailTape
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat Classical
open RulesKit
open FlashProve.Iop.Proof (mean_fixed mean_le chance_mean)
section
variable {counts : List ℕ}
def rawBit (raw : Raw) (l j : ℕ) : Bool := (raw l (j / 256)).testBit (j % 256)
open Classical in
/-- Bits of some labels may be complemented, beside the other labels' strings. -/
theorem law_flip (L : ℕ → Prop) (mask : ℕ → ℕ → Bool) (E : Raw → (ℕ → ℕ → Bool) → Prop)
    (blind : ∀ raw raw' β β', (∀ l, ¬L l → raw l = raw' l) → (∀ l, L l → ∀ j < 256 * counts.getD l 0, β l j = β' l j) → E raw β → E raw' β') :
    Pr counts (fun raw => E raw (rawBit raw)) ≤ Pr counts fun raw => E raw fun l j => xor (rawBit raw l j) (mask l j) := by
  let τ (y : Law.Slot counts → VerifiableInference.Digest) : Law.Slot counts → VerifiableInference.Digest := fun s b =>
    xor (y s b) (∃ l i, L l ∧ i < counts.getD l 0 ∧ s.1 = (counts.take l).sum + i ∧ mask l (256 * i + b))
  have key y {l i} (h : i < counts.getD l 0) b : τ y (Law.slot h) b = xor (y (Law.slot h) b) (L l ∧ mask l (256 * i + b)) :=
    congrArg (xor _) (decide_eq_decide.2 ⟨fun ⟨_, _, a, h', e, c⟩ => by obtain ⟨rfl, rfl⟩ := Law.idx_inj h h' e; exact ⟨a, c⟩, fun a => ⟨l, i, a.1, h, rfl, a.2⟩⟩)
  rw [Pr, Pr, chance_avg, chance_avg]
  refine (@HashCore.Game.avg_equiv _ _ (_) (_) (Function.Involutive.toPerm τ fun y => by funext s b; simp [τ]) _).ge.trans (@HashCore.Game.avg_mono _ (_) _ _ fun y => ?_)
  split
  · refine (if_pos (blind _ _ _ _ (fun l a => funext fun i => ?_) (fun l a j hj => ?_) ‹_›)).ge
    · by_cases h : i < counts.getD l 0
      · rw [Law.raw_at _ h, Law.raw_at _ h]; exact congrArg _ (funext fun b => (key y h b).trans (by simp [a]))
      · rw [rawOf, rawOf, if_neg h, if_neg h]
    · have h : j / 256 < counts.getD l 0 := by omega
      have low : j % 256 < 256 := Nat.mod_lt _ (by norm_num)
      simp only [rawBit, Law.raw_at _ h, Nat.testBit_ofBits_lt _ _ low]
      exact (key y h _).trans (by simp [a, Nat.div_add_mod])
  · exact zero_le
open Classical HashCore.Game in
/-- One label's strings are independent of the others'. -/
theorem law_apart {β : Type} (lab : ℕ) (u : Raw → β) (E : (ℕ → ℕ) → β → Prop) {c} (blind : ∀ raw raw', (∀ l ≠ lab, raw l = raw' l) → u raw = u raw')
    (h : ∀ b, Pr counts (fun raw => E (raw lab) b) ≤ c) : Pr counts (fun raw => E (raw lab) (u raw)) ≤ c := by
  let Y := Law.Slot counts → VerifiableInference.Digest
  let raw (y : Y) := rawOf counts ((List.range counts.sum).attach.map fun n => digestBytes (y n))
  let mix (a b : Y) : Y := fun s => if ∃ i < counts.getD lab 0, s.1 = (counts.take lab).sum + i then a s else b s
  have key a b l : raw (mix a b) l = if l = lab then raw a l else raw b l := funext fun i => by
    by_cases x : i < counts.getD l 0
    · split <;> simp only [raw, Law.raw_at _ x, mix]
      · subst l; rw [if_pos ⟨i, x, rfl⟩]
      · rw [if_neg fun ⟨_, y, e⟩ => ‹¬_› (Law.idx_inj x y e).1]
    · split <;> simp only [raw, rawOf, if_neg x]
  simp only [Pr, chance_avg] at h ⊢
  let F (q : Y × Y) : ℝ≥0∞ := if E (raw q.1 lab) (u (raw q.2)) then 1 else 0
  calc _ = avg fun q : Y × Y => F (q.2, q.2) := by rw [avg_prod]; simp only [avg_const]; congr <;> exact Subsingleton.elim _ _
    _ = avg F := (congrArg _ (funext fun q => by simp only [F, Function.Involutive.coe_toPerm, key, if_true, blind (raw (mix q.1 q.2)) (raw q.2) fun l x => by rw [key, if_neg x]])).symm.trans
        (avg_equiv (Function.Involutive.toPerm (fun q : Y × Y => (mix q.2 q.1, mix q.1 q.2)) fun q => by ext s <;> simp only [mix] <;> split <;> rfl) F)
    _ ≤ c := by rw [avg_prod]; exact avg_le fun y => by convert h (u (raw y))
end
section
variable {p : ℕ} [Big p] {G : Ground p} {cfg : Config} {data ω σ σ' : Leaves (ZMod p)} {rand : ℕ → List ℕ → List ℕ → ZMod p} {ρ : Coins (ZMod p)}
  {slots size : ℕ} {h h' fin : Mind} {owed : Props} {plan : Plan} {z : State} {a : Act} {as : List Act} {ms : List Move} {t : Tail} {ts : List Hope}
  {α : Type} {result : Leaves (ZMod p) → Coins (ZMod p) → α} {keeps keeps' : State → Leaves (ZMod p) → Coins (ZMod p) → Prop}

theorem dropped_and : (prover cfg G ω rand result (fun z σ ρ => keeps z σ ρ ∧ keeps' z σ ρ) as ms z σ ρ).dropped ≤
    (prover cfg G ω rand result keeps as ms z σ ρ).dropped + (prover cfg G ω rand result keeps' as ms z σ ρ).dropped := by
  induction as generalizing ms z σ ρ with
  | nil =>
    simp only [prover, Iop.Prover.dropped, decide_eq_true_eq]
    by_cases k : keeps z σ ρ <;> by_cases k' : keeps' z σ ρ <;> simp [k, k']
  | cons a as ih =>
    cases a
    case next =>
      rcases ms with _ | ⟨m, ms⟩
      · exact ih
      · cases m
        case draw => exact (ENNReal.tsum_le_tsum fun _ => (mul_le_mul_right ih _).trans_eq (mul_add ..)).trans_eq ENNReal.tsum_add
        all_goals exact ih
    all_goals exact ih
theorem dropped_all {β : Type} (l : List β) (k : β → Leaves (ZMod p) → Prop) : (prover cfg G ω rand result (fun _ σ _ => ∀ b ∈ l, k b σ) as ms z σ ρ).dropped ≤
    (l.map fun b => (prover cfg G ω rand result (fun _ σ _ => k b σ) as ms z σ ρ).dropped).sum := by
  induction l with
  | nil => exact (cp_dropped_zero fun _ _ _ => nofun).le
  | cons b l ih => simp only [List.forall_mem_cons]; exact dropped_and.trans (add_le_add_right ih _)
def Mind.tosses (h : Mind) (a : Act) : List ℕ := match a, h.left with | .next .., .draw _ counts .. :: _ => counts | _, _ => []
theorem dropped_cons (s : h.step cfg owed plan slots size a = some h') : (prover cfg G ω rand result keeps (a :: as) h.left h.z σ ρ).dropped =
    Compiler.mean (List.range (h.tosses a).sum) fun coins => (prover cfg G ω rand result keeps as h'.left h'.z (a.cpAfter G ω σ rand ρ h coins).1 (a.cpAfter G ω σ rand ρ h coins).2).dropped := by
  cases a
  case next =>
    obtain ⟨m, e, s, -⟩ := Mind.cp_next_cases s
    simp only [e, prover, s, Act.cpAfter, List.head?_cons, Option.elim, Option.getD_some, Mind.tosses]
    cases m
    case draw => rfl
    all_goals exact (mean_fixed _ _).symm
  all_goals rw [(Mind.cp_step_same s nofun).1, (Mind.cp_step_same s nofun).2]; exact (mean_fixed _ _).symm
theorem tail_after_old (s : h.step cfg owed plan slots size a = some h') (coins) {i} (hi : i ∈ h.ids) : (a.cpAfter G ω σ rand ρ h coins).1 i = σ i := by
  cases a
  case next =>
    obtain ⟨m, e, -, new, -⟩ := Mind.cp_next_cases s
    simp only [e, Act.cpAfter, List.head?_cons, Option.elim]
    exact cp_after_old _ _ (new i hi)
  case own =>
    simp only [Mind.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at s
    obtain ⟨_, -, ⟨new, -⟩, -⟩ := s
    exact update_of_ne (ne_of_mem_of_not_mem hi new) _ _
  all_goals rfl
theorem after_toss (s : h.step cfg owed plan slots size a = some h') {counts made} (d : h.toss a = some (counts, made)) : h.tosses a = counts ∧
    ((∀ q ∈ made, q.2.2.fits (counts.getD q.2.1 0)) ∧ ∀ i ∈ h.ids, i ∉ made.map (·.1)) ∧ (∀ i, i ∈ h'.ids ↔ i ∈ made.map (·.1) ∨ i ∈ h.ids) ∧ ∀ coins, (a.cpAfter G ω σ rand ρ h coins).1 = make G (rawOf counts coins) made σ := by
  unfold Mind.toss at d
  split at d <;> cases d
  rename_i e
  obtain ⟨m, e', s, old, made, -⟩ := Mind.cp_next_cases s
  obtain ⟨rfl, -⟩ := List.cons.inj (e.symm.trans e')
  have st := step_cases s
  simp only [e, Act.cpAfter, List.head?_cons, Option.elim, Mind.tosses, cpAfter, implies_true, true_and, and_true, Mind.ids, made, st.news.1, Move.news, List.mem_append, or_assoc]
  refine ⟨?_, fun i a => (old i (List.mem_append.2 a)).resolve_right nofun⟩
  generalize h'.z = z' at st
  cases st with | draw _ _ _ new => exact fun q a => (new q a).2

noncomputable def Piece.bit (q : Piece) (rows : List Var) (l : List ℕ) (σ : Leaves (ZMod p)) (i : ℕ) : Bool := sumT σ (envAt (q.v :: rows) ((i - q.off) :: l)) q.body 0 = 1
def Tail.at (t : Tail) (i : ℕ) : Option Piece := t.pieces.find? fun q => q.off ≤ i ∧ i ≤ q.off + q.v.top
noncomputable def Tail.flipped (t : Tail) (l : List ℕ) (σ : Leaves (ZMod p)) (β : ℕ → ℕ → Bool) (i : Fin t.cert.n) : Bool :=
  (t.at i).any fun q => xor (q.bit t.rows l σ i) (q.flip.any (β · (i - q.off)))
/-- Row l makes a sum leave its range. -/
def Tail.Bad (t : Tail) (l : List ℕ) (σ : Leaves (ZMod p)) : Prop := t.cert.leaves (σ t.K) (σ t.D) (t.flipped l σ fun φ a => σ φ [a] = 1)
theorem Tail.at_mem {i q} (e : t.at i = some q) : q ∈ t.pieces ∧ q.off ≤ i ∧ i ≤ q.off + q.v.top := ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
theorem tiles_cover {n i} (lt : i < n) : ∀ {qs a}, tiles a qs n → a ≤ i → ∃ q ∈ qs, q.off ≤ i ∧ i ≤ q.off + q.v.top
  | [], a, e, le => by simp [tiles] at e; omega
  | q :: qs, a, e, le => by
    simp only [tiles, Bool.and_eq_true, decide_eq_true_eq] at e
    by_cases x : i ≤ a + q.v.top
    exacts [⟨q, .head _, by omega⟩, (tiles_cover lt e.2 (by omega)).imp fun _ => .imp_left (.tail _)]
theorem Piece.bit_congr {q : Piece} {rows l i} (e : ∀ j ∈ ids q.body, σ j = σ' j) : q.bit rows l σ i = q.bit rows l σ' i := by
  rw [bit, sumT_congr _ e (fun _ _ => rfl) fun _ _ _ _ => rfl, bit]
theorem Tail.flipped_congr {l β β'} (e : ∀ q ∈ t.pieces, (∀ j ∈ ids q.body, σ j = σ' j) ∧ ∀ φ ∈ q.flip, ∀ a ≤ q.v.top, β φ a = β' φ a) : t.flipped l σ β = t.flipped l σ' β' := funext fun i => by
  unfold flipped
  cases x : t.at i with
  | none => rfl
  | some q =>
    obtain ⟨mem, lo, hi⟩ := at_mem x
    cases f : q.flip <;> simp only [Option.any_some, Option.any_none, f, Piece.bit_congr (e q mem).1]
    rw [(e q mem).2 _ f _ (by omega)]
/-- Row l, with v where the flips are still to come. -/
noncomputable def Tail.fill (t : Tail) (ts : List Toss) (l : List ℕ) (σ : Leaves (ZMod p)) (v : Fin t.cert.n → Bool) (i : Fin t.cert.n) : Bool :=
  if (t.at i).any (·.flip.any (· ∈ madeBy ts)) then v i else t.flipped l σ (fun φ a => σ φ [a] = 1) i
/-- w at the leaves of these tosses. -/
def laidOver (ts : List Toss) (w σ : Leaves (ZMod p)) : Leaves (ZMod p) := fun j => if j ∈ madeBy ts then w j else σ j
theorem Tail.fill_congr {ts l w} (e : ∀ j ∈ t.fixed ts, σ j = σ' j) : t.fill ts l (laidOver ts w σ) = t.fill ts l (laidOver ts w σ') := funext₂ fun v i => by
  unfold fill flipped
  cases x : t.at i with
  | none => rfl
  | some q =>
    refine if_ctx_congr .rfl (fun _ => rfl) fun f => ?_
    have same j (b : j ∈ q.flip.toList ++ ids q.body) : laidOver ts w σ j = laidOver ts w σ' j := if_ctx_congr .rfl (fun _ => rfl) fun c =>
      e j (List.mem_filter.2 ⟨List.mem_flatMap_of_mem (List.mem_filter.2 ⟨(at_mem x).1, by simpa using f⟩) b, decide_eq_true c⟩)
    cases g : q.flip <;> simp only [Option.any_some, Option.any_none, g, Piece.bit_congr fun j b => same j (List.mem_append_right _ b)]
    rw [same _ (by simp [g])]

theorem Tail.fits {now} (sane : t.sane) (H : t.form.Holds G σ ρ now) (good : ∀ l, In l (tops t.rows) → ¬ t.Bad l σ) : t.debt.Holds G σ := by
  obtain ⟨nd, hn, hm, -, tile, each, -⟩ := of_decide_eq_true sane
  have bit {x : ZMod p} : (∃ n : ℤ, 0 ≤ n ∧ n ≤ 1 ∧ x = n) → x = 0 ∨ x = 1 := by
    rintro ⟨n, lo, hi, eq⟩
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals simp [eq]
  refine all_env nd.of_cons (P := fun l => ∃ n : ℤ, _ ≤ n ∧ n ≤ _ ∧ σ t.Y l = n) fun e he => ?_
  obtain ⟨n, lo, hi, eq⟩ := not_not.1 (good _ (In.env he _)) [e t.o] (.cons (by have := he t.o; omega) .nil)
  refine ⟨t.base + n, by omega, by omega, ?_⟩
  rw [holds_leaf (H.1 _ (.head _)) he, Int.cast_add, ← eq]
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  simp [val_bound, map_update nd.1.2, Ne.symm nd.1.1, hn, sum_range, -ite_mul]
  refine sum_congr rfl fun i _ => congrArg (· * _) ?_
  obtain ⟨q, x⟩ := Option.isSome_iff_exists.1 (show (t.at i).isSome from List.find?_isSome.2 ((tiles_cover i.2 tile (Nat.zero_le _)).imp fun _ => .imp_right decide_eq_true))
  obtain ⟨mem, lo, hi⟩ := Tail.at_mem x
  obtain ⟨apart, closed, free⟩ := each q mem
  have inside : In ((i - q.off) :: t.rows.map e) (tops (q.v :: t.rows)) := .cons (by omega) (In.env he _)
  have env := List.cons.inj (map_envAt apart inside)
  have val := holds_equal.1 (List.forall_mem_map.1 (List.forall_mem_cons.1 H.1).2 q mem) _ (ok_envAt inside) ρ (.refl _ _)
  have u := bit (H.2 _ (.head _) (i :: t.rows.map e) (.cons (by have := i.2; omega) (In.env he _)))
  have times φ (ts : List Term) (a : ∀ u ∈ ts, q.v ∉ u.bound) e' : sumT σ e' (ts.map (Term.times (leaf φ [q.v]) (-2))) ρ = -2 * σ φ [e' q.v] * sumT σ e' ts ρ := by
    induction ts with
    | nil => simp
    | cons u ts ih =>
      rw [List.map_cons, sumT_cons, sumT_cons, ih fun w b => a w (.tail _ b), Term.val, Term.val, Term.times, prodF_cons_fun, sumOver_mul_left _ _ _ _ fun e'' b => by simp [b _ (a u (.head _))]]
      simp; ring
  simp only [Tail.flipped, x, Option.any_some, Piece.bit, sumT_congr (σ := σ) (ρ := 0) (ρ' := ρ) q.body (fun _ _ => rfl) (fun k a => nomatch closed.1 k a) fun _ _ _ _ => rfl]
  cases f : q.flip with
  | none => simp [f, env, Nat.add_sub_cancel' lo] at val ⊢; rcases u with u | u <;> simp [← val, u]
  | some φ =>
    have w := bit (H.2 (.within φ [q.v.top] 0 1) (.tail _ (List.mem_flatMap_of_mem mem (by simp [f]))) [i - q.off] (.cons (by omega) .nil))
    simp [f, env, Nat.add_sub_cancel' lo, times φ _ free] at val ⊢
    generalize sumT σ _ q.body ρ = b at val
    generalize σ t.U _ = c at val u
    rcases w with w | w <;> rw [w] at val ⊢
    · obtain rfl : b = c := by linear_combination -val
      rcases u with u | u <;> simp [u]
    · obtain rfl : b = 1 - c := by linear_combination val
      rcases u with u | u <;> simp [u]

theorem step_acts : h.step cfg owed { plan with acts := as } slots size a = h.step cfg owed plan slots size a := by
  cases a
  case know why => cases why <;> rfl
  case next keep _ => cases keep <;> rfl
  all_goals rfl
/-- A mask is too large. -/
def Hope.High (slots size : ℕ) (rand : ℕ → List ℕ → List ℕ → ZMod p) : Hope → Prop
  | .fair _ q slot top n => (How.fairFlag q slot top n).ok 0 slots size ∧ ∃ j ≤ top, 2 ^ n < longOf n (rand (slot + j)) + 2 ^ 126 | _ => False
def Hope.Good (σ : Leaves (ZMod p)) : Hope → Prop | .sums t => ∀ l ∈ box (tops t.rows), ¬ t.Bad l σ | .fair _ q .. => largePrime (oddPart (σ q [0]))
/-- If no row is bad the hopes come true, one after the other. -/
theorem CpCore.hoped {pre : List Act} (c : CpCore G cfg data ω σ rand ρ slots size h) (one : cfg.book.OneSetting G data)
    (s : as.foldlM (fun h a => h.step cfg owed plan slots size a) h = some fin) (ok : tailed cfg owed plan slots size ts as h) (sane : ∀ t ∈ ts, ∀ u ∈ t.tail, u.sane)
    (tr : CpTruth G cfg ω σ ρ h fin owed { plan with acts := pre }) : CpEnds G cfg ω rand (fun _ σ' ρ' => (∀ i ∈ h.ids, σ' i = σ i) ∧ CpCore G cfg data ω σ' rand ρ' slots size fin ∧
      ((∀ t ∈ ts, t.Good σ' ∧ ¬ t.High slots size rand) → CpGood G cfg ω σ' fin owed { plan with acts := pre } false → ∀ d, .hope d ∈ as → d.Holds G σ')) as h.left h.z σ ρ := by
  induction as generalizing h σ ρ pre with
  | nil => obtain rfl : h = fin := by simpa using s
           exact ⟨fun _ _ => rfl, c, fun _ _ => nofun⟩
  | cons a as ih =>
    have b := (Mind.cp_run_below s).1
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at s
    obtain ⟨h', s, r⟩ := s
    obtain ⟨_, s₀, ok⟩ := (Option.any_eq_true _ _).1 ok
    obtain rfl := Option.some.inj (s.symm.trans s₀)
    obtain ⟨-, hope, ok⟩ := of_decide_eq_true ok
    refine (cp_ends_cons s).2 fun coins => ?_
    have s' : h.step cfg owed { plan with acts := a :: pre } slots size a = some h' := s.symm ▸ step_acts
    obtain ⟨old, c', t'⟩ := c.step (fin := fin) one s' coins
    refine (ih c' r ok (t' List.mem_cons_self b fun σ' mine n g => tr σ' mine n ⟨fun d x => g.hopes d (List.mem_cons_of_mem _ x), g.owed, g.sealed⟩)).mono ?_
    rintro - σ' ρ' ⟨e, c'', k⟩
    replace e i hi := (e i ((Mind.cp_step_below s).1.ids hi)).trans (old i hi)
    refine ⟨e, c'', fun good g => ?_⟩
    have now d (x : .hope d = a) : d.Holds G σ' := by
      subst x
      obtain ⟨t, ht, x⟩ := List.any_eq_true.1 hope
      have good := good t ht
      cases t <;> obtain ⟨rfl, y⟩ := of_decide_eq_true x
      · exact Tail.fits (sane _ ht _ rfl) ((tr.holds (fun i hi => e i hi.1) g).sub (of_decide_eq_true y)) fun l m => good.1 l (mem_box.2 m)
      · obtain ⟨a, r, fit, v⟩ := c.made _ (mem_of_lookup y)
        exact fun l _ => ⟨1, le_rfl, le_rfl, (congrFun ((e _ a.1).trans v) l).trans ((if_pos ⟨e _ (r _ (.head _)).1 ▸ good.1, fun j m => not_lt.1 fun x => good.2 ⟨fit, j, m, x⟩⟩).trans Int.cast_one.symm)⟩
    exact fun d x => (List.mem_cons.1 x).elim (now d) (k good ⟨fun d x => (List.mem_cons.1 x).elim (now d) (g.hopes d), g.owed, nofun⟩ d)

theorem mean_sum {β : Type} [Fintype β] {names : List ℕ} (f : β → List Bytes → ℝ≥0∞) : Compiler.mean names (fun c => ∑ u, f u c) = ∑ u, Compiler.mean names (f u) := by
  simp only [Compiler.mean, mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
theorem mean_div {a : List ℕ} (f : List Bytes → ℝ≥0∞) (c) : (Compiler.mean a fun x => f x / c) = Compiler.mean a f / c := by
  simp only [div_eq_mul_inv, Compiler.mean, ← mul_assoc, ENNReal.tsum_mul_right]
theorem mean_comm {a b : List ℕ} (f : List Bytes → List Bytes → ℝ≥0∞) : (Compiler.mean a fun x => Compiler.mean b (f x)) = Compiler.mean b fun y => Compiler.mean a (f · y) := by
  simp only [Compiler.mean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm.trans (by simp only [mul_left_comm])
variable (G) in
/-- The mean over these tosses. -/
noncomputable def overTosses (k : Leaves (ZMod p) → ℝ≥0∞) : List Toss → Leaves (ZMod p) → ℝ≥0∞
  | [], σ => k σ
  | x :: xs, σ => Compiler.mean (List.range x.2.1.sum) fun c => overTosses k xs (make G (rawOf x.2.1 c) x.2.2 σ)
theorem overTosses_le {n : List ℕ} {k k' : List Bytes → Leaves (ZMod p) → ℝ≥0∞} : ∀ {ts : List Toss} {f g : List Bytes → Leaves (ZMod p)},
    (∀ w, (Compiler.mean n fun c => k c (laidOver ts w (f c))) ≤ Compiler.mean n fun c => k' c (laidOver ts w (g c))) →
    (Compiler.mean n fun c => overTosses G (k c) ts (f c)) ≤ Compiler.mean n fun c => overTosses G (k' c) ts (g c)
  | [], _, _, e => e 0
  | x :: xs, f, g, e => by
    refine (mean_comm _).trans_le ((mean_le fun c => overTosses_le fun w => ?_).trans_eq (mean_comm _).symm)
    have key σ : laidOver xs w (make G (rawOf x.2.1 c) x.2.2 σ) = laidOver (x :: xs) (laidOver xs w (make G (rawOf x.2.1 c) x.2.2 0)) σ := funext fun j => by
      by_cases a : j ∈ madeBy xs
      · simp [laidOver, a, show j ∈ madeBy (x :: xs) from List.mem_append_right _ a]
      cases b : x.2.2.lookup j with
      | some _ => simp [laidOver, a, show j ∈ madeBy (x :: xs) from List.mem_append_left _ (made_id b), make_lookup b]
      | none =>
        have : j ∉ x.2.2.map (·.1) := fun m => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m; simpa using List.lookup_eq_none_iff.1 b u hu
        rw [laidOver, laidOver, if_neg a, if_neg (show j ∉ madeBy (x :: xs) from fun m => (List.mem_append.1 m).elim this a), make_old this]
    simpa only [key (f _), key (g _)] using e _
theorem overTosses_fixed (x : ℝ≥0∞) : ∀ (ts : List Toss) σ, overTosses G (fun _ => x) ts σ = x
  | [], _ => rfl
  | _ :: ts, _ => by simp only [overTosses, overTosses_fixed x ts, mean_fixed]
/-- The chance of a row with uniform bits where the flips are still to come. -/
noncomputable def Tail.share (t : Tail) (ts : List Toss) (l : List ℕ) (K D : List ℕ → ZMod p) (σ : Leaves (ZMod p)) : ℝ≥0∞ :=
  (∑ v, if t.cert.leaves K D (t.fill ts l σ v) then 1 else 0) / 2 ^ t.cert.n
variable (G) in
/-- The chance that row l ends bad: the certificate's before K, and then that chance in the mean over the tosses that are left. -/
noncomputable def Tail.risk (t : Tail) (l : List ℕ) (h : Mind) (σ : Leaves (ZMod p)) : ℝ≥0∞ :=
  if t.K ∉ h.ids then up t.cert.err else overTosses G (t.share (t.left (· ∈ h.ids)) l (σ t.K) (σ t.D)) (t.left (· ∈ h.ids)) σ
def Tail.Stage (t : Tail) (h : Mind) : Prop := (t.K ∈ h.ids → t.D ∈ h.ids ∧ t.fixed (t.left (· ∈ h.ids)) ⊆ h.ids) ∧ (t.K ∉ h.ids → t.left (· ∈ h.ids) = t.tosses)
theorem sum_bools {n} (x : ℝ≥0∞) : (∑ _v : Fin n → Bool, x) / 2 ^ n = x := by
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)]
theorem Tail.toss (sane : t.sane) {x xs} (mem : x ∈ t.tosses) (apart : (madeBy (x :: xs)).Nodup) (fit : ∀ q ∈ x.2.2, q.2.2.fits (x.2.1.getD q.2.1 0)) (l K D w) :
    let τ c := laidOver xs w (make G (rawOf x.2.1 c) x.2.2 σ)
    (Compiler.mean (List.range x.2.1.sum) fun c => t.share xs l K D (τ c)) ≤ Compiler.mean (List.range x.2.1.sum) fun c => t.share (x :: xs) l K D (τ c) := by
  intro τ
  have each := ((of_decide_eq_true sane).2.2.2.2.2.2.2 x mem).2
  have here {j y} (u : x.2.2.lookup j = some y) raw : laidOver xs w (make G raw x.2.2 σ) j = y.2.val G.gen (raw y.1) := by
    rw [laidOver, if_neg (show j ∉ madeBy xs from fun m => (List.nodup_append.1 apart).2.2 j (made_id u) j m rfl), make_lookup u]
  have flips q (a : q ∈ t.pieces) φ (b : φ ∈ q.flip) {y} (u : x.2.2.lookup φ = some y) : ∃ n, y.2 = .bits [n] ∧ (t.labels x.2.2).lookup y.1 = some q.off ∧ q.v.top ≤ n ∧ n < 256 * x.2.1.getD y.1 0 := by
    obtain ⟨z, w⟩ := (each q a).2 φ b y u
    split at w; swap; · cases w
    have := fit _ (mem_of_lookup u)
    rw [‹y.2 = _›] at this
    exact ⟨_, ‹_›, z, of_decide_eq_true w, (mul_one _).ge.trans (of_decide_eq_true this)⟩
  let row raw (β : ℕ → ℕ → Bool) (v : Fin t.cert.n → Bool) (i : Fin t.cert.n) := let σ' := laidOver xs w (make G raw x.2.2 σ)
    if (t.at i).any (·.flip.any (· ∈ madeBy xs)) then v i else t.flipped l σ' (fun φ a => (x.2.2.lookup φ).elim (σ' φ [a] = 1) (β ·.1 a)) i
  let E := t.cert.leaves K D
  have plain raw v : t.fill xs l (laidOver xs w (make G raw x.2.2 σ)) v = row raw (rawBit raw) v := funext fun i => if_congr .rfl rfl (congrFun (flipped_congr fun q a => ⟨fun _ _ => rfl, fun φ b j c => by
    cases u : x.2.2.lookup φ with
    | none => rfl
    | some y => obtain ⟨n, e, -, _, _⟩ := flips q a φ b u; rw [here u, e, bits_val _ (In.single (by omega))]; simp [flat, volume, rawBit]⟩) i)
  have one v (u : Fin t.cert.n → Bool) : (Pr x.2.1 fun raw => E (row raw (rawBit raw) v)) ≤ Pr x.2.1 fun raw => E (t.fill (x :: xs) l (laidOver xs w (make G raw x.2.2 σ)) fun i =>
      if (t.at i).any (·.flip.any (· ∈ madeBy xs)) then v i else xor (row raw (rawBit raw) v i) (u i)) := by
    refine (law_flip ((t.labels x.2.2).lookup · ≠ none) (fun k a => ((t.labels x.2.2).lookup k).any fun off => ∃ h : off + a < _, u ⟨_, h⟩) (fun raw β => E (row raw β v))
      fun raw raw' β β' a b => Eq.mp (congrArg E (funext fun i => if_congr .rfl rfl (congrFun (flipped_congr fun q m => ⟨fun j c => ?_, fun φ c j d => ?_⟩) i)))).trans
      (Pr_mono fun raw => Eq.mp (congrArg E (funext fun i => ?_)))
    · cases y : x.2.2.lookup j with
      | none => simp only [laidOver, make, y, Option.elim]
      | some z => rw [here y, here y, a _ (not_not.2 ((each q m).1 j c z y))]
    · cases y : x.2.2.lookup φ with
      | none => simp only [laidOver, make, y, Option.elim]
      | some z => obtain ⟨n, -, e, _, _⟩ := flips q m φ c y; exact b z.1 (by simp [e]) j (by omega)
    · simp only [row, fill, flipped]
      cases y : t.at i with
      | none => rfl
      | some q =>
        cases f : q.flip with
        | none => simp [f]
        | some φ =>
          by_cases a : φ ∈ madeBy xs
          · simp [f, a, show φ ∈ madeBy (x :: xs) from List.mem_append_right _ a]
          cases z : x.2.2.lookup φ with
          | none =>
            have : φ ∉ madeBy (x :: xs) := fun m => (List.mem_append.1 m).elim (fun m => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 m; simpa using List.lookup_eq_none_iff.1 z u hu) a
            simp [f, a, z, this]
          | some k =>
            obtain ⟨n, -, e, -⟩ := flips q (at_mem y).1 φ f z
            simp [f, a, z, e, show φ ∈ madeBy (x :: xs) from List.mem_append_left _ (made_id z), Nat.add_sub_cancel' (at_mem y).2.1]
  simp only [share, τ, plain, mean_div, mean_sum, ← chance_mean]
  refine ENNReal.div_le_div_right ?_ _
  rw [← sum_bools (n := t.cert.n) (∑ v, _), ← sum_bools (n := t.cert.n) (∑ v, chance _ fun c => E (t.fill (x :: xs) l _ v))]
  refine ENNReal.div_le_div_right ((sum_le_sum fun u _ => sum_le_sum fun v _ => one v u).trans_eq ?_) _
  simp only [Pr, chance_mean, ← mean_sum, ← Fintype.sum_prod_type']
  refine congrArg _ (funext fun c => ?_)
  let late (i : Fin t.cert.n) := (t.at i).any (·.flip.any (· ∈ madeBy xs)); let b := row (rawOf x.2.1 c) (rawBit (rawOf x.2.1 c))
  obtain ⟨b₀, free⟩ : ∃ b₀ : _ → Bool, ∀ v i, ¬ late i → b v i = b₀ i := ⟨b 0, fun _ _ n => (if_neg n).trans (if_neg n).symm⟩
  refine Fintype.sum_equiv ⟨fun q : (_ → Bool) × (_ → Bool) => (fun i => if late i then q.1 i else q.2 i, fun i => if late i then q.2 i else xor (b q.2 i) (q.1 i)),
    fun q => (fun i => if late i then q.1 i else xor (b q.1 i) (q.2 i), fun i => if late i then q.2 i else q.1 i), fun q => ?_, fun q => ?_⟩ _ _ fun _ => rfl
  all_goals clear_value b late; ext i <;> by_cases n : late i <;> simp [n, free]
theorem Tail.step (s : h.step cfg owed plan slots size a = some h') (sane : t.sane)
    (ok : ((h.toss a).elim (∀ i ∈ t.marks, i ∈ h'.ids → i ∈ h.ids) fun q => t.timely (· ∈ h.ids) q.1 q.2 : Bool)) (far : Tailed G [t.cert]) (st : t.Stage h) (l) :
    t.Stage h' ∧ Compiler.mean (List.range (h.tosses a).sum) (fun coins => t.risk G l h' (a.cpAfter G ω σ rand ρ h coins).1) ≤ t.risk G l h σ := by
  have up' := (Mind.cp_step_below s).1.ids
  have old coins i := tail_after_old (G := G) (ω := ω) (σ := σ) (rand := rand) (ρ := ρ) s coins (i := i)
  have fresh i (a' : i ∈ t.marks) (x : i ∉ h.ids) (y : i ∈ h'.ids) : ∃ counts made, h.toss a = some (counts, made) ∧ t.timely (· ∈ h.ids) counts made ∧ (made.lookup i).isSome := by
    cases e : h.toss a with
    | none => rw [e] at ok; exact absurd (of_decide_eq_true ok i a' y) x
    | some q =>
      rw [e] at ok
      exact ⟨_, _, rfl, ok, by simpa [List.lookup_isSome_iff] using (((after_toss (G := G) (ω := ω) (σ := σ) (rand := rand) (ρ := ρ) s e).2.2.1 i).1 y).resolve_right x⟩
  replace far := far _ List.mem_cons_self
  obtain ⟨-, -, -, every, -, -, apart, each⟩ := of_decide_eq_true sane
  by_cases F : ∃ x ∈ t.tosses, x.1 ∉ h.ids ∧ x.1 ∈ h'.ids
  · obtain ⟨x, f, n, y⟩ := F
    obtain ⟨counts, made, e, time, new⟩ := fresh _ (.tail _ (List.mem_map_of_mem f)) n y
    obtain ⟨K, first, r⟩ := (of_decide_eq_true time).2 ⟨x, f, new⟩
    obtain ⟨cnt, ⟨fit, -⟩, now, val⟩ := after_toss (G := G) (ω := ω) (σ := σ) (rand := rand) (ρ := ρ) s e
    replace K := of_decide_eq_true K
    rcases L : t.left (· ∈ h.ids) with _ | ⟨z, xs⟩ <;> rw [L] at first r; · cases first
    obtain ⟨m, _, _⟩ := z
    cases first
    have sub : ((m, counts, made) :: xs).Sublist t.tosses := L ▸ List.filter_sublist
    have nd : (madeBy ((m, counts, made) :: xs)).Nodup := List.Nodup.sublist (by simp only [madeBy, List.flatMap_def]; exact (sub.map _).flatten) apart
    have L' : t.left (· ∈ h'.ids) = xs := by
      have : t.left (· ∈ h'.ids) = (t.left (· ∈ h.ids)).filter fun u => u.1 ∉ made.map (·.1) := by
        simp only [left, List.filter_filter]; exact List.filter_congr fun u _ => by simp only [now]; by_cases u.1 ∈ h.ids <;> simp [*, -List.mem_map]
      rw [this, L, List.filter_cons_of_neg (by simpa using made_id (Option.get_mem (each _ (sub.subset (.head _))).1)), List.filter_eq_self]
      exact fun u b => decide_eq_true fun c => (List.nodup_append.1 nd).2.2 _ c _ (List.mem_flatMap_of_mem b (made_id (Option.get_mem (each _ (sub.subset (.tail _ b))).1))) rfl
    refine ⟨⟨fun _ => ⟨up' (st.1 K).1, L' ▸ fun i b => (r i b).elim (up' <| of_decide_eq_true ·) fun c => (now _).2 (.inl (made_id (Option.get_mem c)))⟩, (absurd (up' K) ·)⟩, ?_⟩
    simp only [Tail.risk, K, up' K, not_true, if_false, old _ _ K, old _ _ (st.1 K).1, L, L']
    simp only [cnt, val, overTosses]
    exact overTosses_le (k := fun _ => _) (k' := fun _ => _) (Tail.toss sane (sub.subset (.head _)) nd fit l _ _)
  have L : t.left (· ∈ h'.ids) = t.left (· ∈ h.ids) := List.filter_congr fun x f => by
    by_cases c : x.1 ∈ h.ids
    exacts [by simp [c, up' c], by simp [c, show x.1 ∉ h'.ids from fun y => F ⟨x, f, c, y⟩]]
  by_cases K' : t.K ∈ h'.ids
  swap; · exact ⟨⟨(absurd · K'), fun _ => L ▸ st.2 (mt (up' ·) K')⟩, by simp [Tail.risk, K', mt (up' ·) K', mean_fixed]⟩
  by_cases K : t.K ∈ h.ids
  · refine ⟨⟨fun _ => L ▸ (st.1 K).imp (up' ·) fun x _ y => up' (x y), (absurd K' ·)⟩, ?_⟩
    simp only [Tail.risk, K, K', not_true, if_false, old _ _ K, old _ _ (st.1 K).1, L]
    refine (overTosses_le (k := fun _ => _) (k' := fun _ => _) (g := fun _ => σ) fun w => mean_le fun c => le_of_eq ?_).trans_eq (mean_fixed _ _)
    simp only [share, fill_congr fun j b => old c j ((st.1 K).2 b)]
  · obtain ⟨counts, made, e, time, new⟩ := fresh _ (.head _) K K'
    obtain ⟨⟨lab, m⟩, dK⟩ := Option.isSome_iff_exists.1 new
    obtain ⟨rfl, cnt, dD, first⟩ := (of_decide_eq_true time).1 _ dK
    replace first i (b : i ∈ t.fixed t.tosses) : i ∈ h.ids ∨ ∃ q, made.lookup i = some q ∧ q.1 ≠ lab := by simpa [Option.any_eq_true] using List.all_eq_true.1 first i b
    obtain ⟨rfl, ⟨-, new⟩, now, val⟩ := after_toss (G := G) (ω := ω) (σ := σ) (rand := rand) (ρ := ρ) s e
    rw [st.2 K] at L
    refine ⟨⟨fun _ => ⟨(now _).2 (.inl (made_id dD)), L ▸ fun i x => (first i x).elim (up' ·) fun ⟨_, y, _⟩ => (now _).2 (.inl (made_id y))⟩, (absurd K' ·)⟩, ?_⟩
    have label u := Pr_label (counts := h.tosses a) lab fun x => t.cert.leaves (t.cert.K.val G.gen x) (t.cert.D.val G.gen x) u
    simp only [cnt] at label
    simp only [← label, every, if_true] at far
    have vK c := (congrFun (val c) _).trans (make_lookup dK)
    have vD c := (congrFun (val c) _).trans (make_lookup dD)
    simp only [Tail.risk, K, K', not_true, if_false, not_false_iff, if_true, vK, vD, L]
    refine (overTosses_le (k' := fun _ _ => up t.cert.err) (g := fun _ => σ) fun w => ?_).trans_eq (by simp only [overTosses_fixed, mean_fixed])
    simp only [share, mean_div, mean_sum, mean_fixed, val, ← chance_mean]
    refine (ENNReal.div_le_div_right (sum_le_sum fun v _ => ?_) _).trans_eq (sum_bools _)
    refine law_apart lab (fun raw => t.fill t.tosses l (laidOver t.tosses w (make G raw made σ)) v) (fun x => t.cert.leaves (t.cert.K.val G.gen x) (t.cert.D.val G.gen x))
      (fun raw raw' x => congrFun (fill_congr fun j b => ?_) v) far
    rcases first j b with y | ⟨q, y, ne⟩
    · rw [make_old (new j y), make_old (new j y)]
    · rw [make_lookup y, make_lookup y, x _ ne]
theorem Tail.rare (ok : tailed cfg owed plan slots size ts as h) (ht : .sums t ∈ ts) (sane : t.sane) (far : Tailed G [t.cert]) (st : t.Stage h) (l) :
    (prover cfg G ω rand result (fun _ σ _ => ¬ t.Bad l σ) as h.left h.z σ ρ).dropped ≤ t.risk G l h σ := by
  induction as generalizing h σ ρ with
  | nil =>
    have := of_decide_eq_true ok _ ht
    rw [Tail.risk, if_neg (not_not.2 (this List.mem_cons_self)), show t.left _ = [] from List.filter_eq_nil_iff.2 fun x a => by simpa using this (.tail _ (List.mem_map_of_mem a)), overTosses, share,
      show t.fill [] l σ = fun _ => _ from funext₂ fun _ _ => if_neg (by simp [madeBy]), sum_bools]
    simp [prover, Iop.Prover.dropped, Tail.Bad]
  | cons a as ih =>
    obtain ⟨h', s, ok⟩ := (Option.any_eq_true _ _).1 ok
    obtain ⟨time, -, ok⟩ := of_decide_eq_true ok
    have := Tail.step (ω := ω) (σ := σ) (rand := rand) (ρ := ρ) s sane (time _ ht) far st l
    exact (dropped_cons s).trans_le ((mean_le fun _ => ih ok this.1).trans this.2)
theorem prime_rare {f q slot top n} (ok : tailed cfg owed plan slots size ts as h) (ht : .fair f q slot top n ∈ ts) :
    (prover cfg G ω rand result (fun _ σ _ => largePrime (oddPart (σ q [0]))) as h.left h.z σ ρ).dropped ≤ if q ∈ h.ids then if ¬largePrime (oddPart (σ q [0])) then 1 else 0 else up (1 / 2 ^ 193) := by
  induction as generalizing h σ ρ with
  | nil => simp [show q ∈ h.ids from of_decide_eq_true ok _ ht (.head _), prover, Iop.Prover.dropped]
  | cons a as ih =>
    obtain ⟨h', s, ok⟩ := (Option.any_eq_true _ _).1 ok
    obtain ⟨time, -, ok⟩ := of_decide_eq_true ok
    refine (dropped_cons s).trans_le ((mean_le fun _ => ih ok).trans ?_)
    by_cases K : q ∈ h.ids
    · simp only [K, (Mind.cp_step_below s).1.ids K, if_true, tail_after_old s _ K, mean_fixed, le_refl]
    by_cases K' : q ∈ h'.ids; swap; · simp only [K, K', if_false, mean_fixed, le_refl]
    replace time := time _ ht
    rcases e : h.toss a with _ | ⟨counts, made⟩ <;> rw [e] at time
    · exact absurd (of_decide_eq_true time q (.head _) K') K
    obtain ⟨rfl, ⟨fit, -⟩, now, val⟩ := after_toss (G := G) (ω := ω) (σ := σ) (rand := rand) (ρ := ρ) s e
    obtain ⟨⟨lab, m⟩, x⟩ := Option.isSome_iff_exists.1 (show (made.lookup q).isSome by simpa [List.lookup_isSome_iff] using ((now q).1 K').resolve_right K)
    obtain rfl : m = _ := of_decide_eq_true time _ x
    simp only [K, K', if_true, if_false, val, make_lookup x, prime_val]
    refine le_of_eq_of_le (by simp only [Pr, chance_mean]; congr!) <| (Pr_mono (counts := h.tosses a) (E := fun raw => ¬largePrime (primeOf (raw lab))) fun raw no => .inl fun yes => no ⟨yes, by have := primeOf_range (raw lab); omega⟩).trans
      ((prime_law lab (of_decide_eq_true (fit _ (mem_of_lookup x))) (n := 1) (L := 1) one_ne_zero (by simp)).trans (up_mono (b := 1 / 2 ^ 193) (by simp [errPrime])))
/-- The chance that a hope fails, at this tape. -/
noncomputable def hazard (slots size : ℕ) (rand : ℕ → List ℕ → List ℕ → ZMod p) (ts : List Hope) : ℝ≥0∞ := (ts.map fun t => up t.err.1 + if t.High slots size rand then 1 else 0).sum
theorem hopes_rare {certs} (ok : tailed cfg owed plan slots size ts as h) (far : Tailed G certs) (new : ∀ t ∈ ts, t.fresh certs h.ids) :
    (prover cfg G ω rand result (fun _ σ _ => ∀ t ∈ ts, t.Good σ ∧ ¬ t.High slots size rand) as h.left h.z σ ρ).dropped ≤ hazard slots size rand ts := by
  refine (dropped_all _ _).trans (List.sum_le_sum fun t ht => dropped_and.trans (add_le_add ?_ ?_))
  swap; · split; exacts [dropped_one _, (cp_dropped_zero fun _ _ _ => ‹_›).le]
  have K := (new t ht).2
  cases t with
  | fair => exact (prime_rare ok ht).trans_eq (if_neg (K _ (.head _)))
  | sums t =>
    have n := (new _ ht).1 t rfl
    refine (dropped_all _ _).trans ((List.sum_le_card_nsmul _ (up t.cert.err) (List.forall_mem_map.2 fun l _ => (Tail.rare ok ht n.2 (List.forall_mem_singleton.2 (far _ n.1))
      ⟨fun x => absurd x (K _ (.head _)), fun _ => List.filter_eq_self.2 fun x a => by simpa using K _ (.tail _ (List.mem_map_of_mem a))⟩ l).trans_eq (if_pos (K _ (.head _))))).trans_eq ?_)
    simp [box_length, up, Hope.err]
theorem mean_hazard (ts : List Hope) : ∑' t, PMF.uniformOfFintype (Tape p slots size) t * hazard slots size (tapeLeaf t) ts ≤ up (tailErr ts) := by
  induction ts with
  | nil => simp only [hazard, List.map_nil, List.sum_nil, mul_zero, tsum_zero, zero_le]
  | cons t ts ih =>
    simp only [hazard, tailErr, List.map_cons, List.sum_cons, mul_add, ENNReal.tsum_add, up_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at ih ⊢
    refine add_le_add (add_le_add_right ?_ _) ih
    cases t with
    | sums => simp only [Hope.High, if_false, mul_zero, tsum_zero, zero_le]
    | fair f q slot top n =>
      by_cases fit : (How.fairFlag q slot top n).ok 0 slots size; swap; · simp only [Hope.High, fit, Bool.false_eq_true, false_and, if_false, mul_zero, tsum_zero, zero_le]
      have fit := of_decide_eq_true fit
      refine (ENNReal.tsum_le_tsum fun t => mul_le_mul_right (c := ∑ j ∈ range (top + 1), if 2 ^ n < longOf n (tapeLeaf t (slot + j)) + 2 ^ 126 then (1 : ℝ≥0∞) else 0) ?_ _).trans ?_
      · split; swap; · exact zero_le
        obtain ⟨-, j, m, x⟩ := ‹Hope.High ..›
        exact (if_pos x).ge.trans (single_le_sum (f := fun j => if 2 ^ n < longOf n (tapeLeaf t (slot + j)) + 2 ^ 126 then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) (mem_range.2 (Nat.lt_succ_of_le m)))
      simp only [mul_sum]
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      exact (sum_le_card_nsmul _ _ _ fun j m => high_rare (by have := mem_range.1 m; omega) fit.2.1 fit.2.2).trans_eq (by simp [up, Hope.err])
theorem Tails.mean (tails : Tails) (b d) {f : Tape p slots size → ℝ≥0∞} (h : ∀ t, f t ≤ hazard slots size (tapeLeaf t) ((tails b).getD d [])) : ∑' t, PMF.uniformOfFintype (Tape p slots size) t * f t ≤ up tails.count := by
  refine (ENNReal.tsum_le_tsum fun t => mul_le_mul_right (h t) _).trans ((mean_hazard _).trans (up_mono ?_))
  rw [List.getD_eq_getElem?_getD]
  cases x : (tails b)[d]? with
  | none => exact zero_le
  | some ts => exact le_foldr_most (List.mem_map_of_mem (by have := List.mem_of_getElem? x; cases b <;> simp [this]))

/-- A plan's hopes fail with at most this chance. -/
theorem System.tails_run {S : System p} {H : Plans} {b : Bool} {w : S.Weights} {certs : List TailCert} {tails : Tails} {d} (yes : S.accepts) (plans : H.accepts S.toPrograms)
    (hd : d < S.batch.rules.length) (far : Tailed S.toGround certs) (ok : H.tailed S.toPrograms certs tails) (one : (S.cfg b).book.OneSetting S.toGround data)
    (c : CpCore S.toGround (S.cfg b) data ω σ rand 0 H.slots H.size (Plans.start S.toPrograms b false))
    (tr : ∀ fin owed plan, CpTruth S.toGround (S.cfg b) ω σ 0 (Plans.start S.toPrograms b false) fin owed plan) (hw : σ wts = w.1)
    (met : ∀ P : Props, P.sub (H.owed S.toPrograms b d) → (∀ i ∈ P.ids, i ∉ (S.cfg b).own) → P.Holds S.toGround (S.beside b data w ω) 0 0) :
    (prover (S.cfg b) S.toGround ω rand result (fun _ σ _ => S.hoped (H.plan b false d) σ) (H.plan b false d).acts (Plans.moves S.toPrograms b false) (S.start b) σ 0).dropped ≤ hazard H.slots H.size rand ((tails b).getD d []) := by
  obtain ⟨-, -, fin, e, -⟩ := Plans.cp_last_of yes plans b false hd
  obtain ⟨new, ok⟩ := of_decide_eq_true ok b d hd
  refine (CpEnds.dropped ((c.hoped (pre := []) one e ok (fun t a u b => ((new t a).1 u b).2) (tr _ _ _)).mono ?_)).trans (hopes_rare ok far new)
  · rintro - σ' ρ' ⟨old, c', k⟩ good x hx
    refine k good ⟨nofun, fun P sub a => ?_, nofun⟩ x (Plan.cp_mem_hopes.1 hx)
    have a i hi e : False := nomatch (a i hi e).1
    exact (P.congr fun i hi => System.cp_beside_at c'.sure.based ((old _ (List.mem_append_left _ (Programs.low yes b (by decide)).1)).trans hw) (a i hi)).2 (met P sub a)
end

open VerifiableInference in
/-- **Hopes fail rarely** if the check matrices have their tails. -/
theorem System.rare_of_tails {p : ℕ} [Big p] (S : System p) (H : Plans) (W : Witness S) (T : ServiceTypes) (proof : T.Package → ProofFiles) (first : S.Mode)
    {certs : List TailCert} {tails : Tails} (yes : S.accepts) (plans : H.accepts S.toPrograms) (ok : H.tailed S.toPrograms certs tails)
    (one : S.OneSetting) (total : S.Total H W) (far : Tailed S.toGround certs) : S.Rare H W T proof first true (up tails.count) := by
  refine ⟨fun w coins => tails.mean false (W.branch w) fun drawn => (add_zero _).trans_le ?_, fun before admits _ =>
    tails.mean true (W.side before.batch.mode before.secrets (System.texts (before.batch.members.map (·.1)))) fun tape => ?_⟩
  · obtain ⟨c, t, -⟩ := System.cp_core_once (ω := W.once w) (w := w) yes plans drawn (digestBytes (coins 0).1) false
    exact System.tails_run yes plans (total w).1 far ok one.1 c t rfl fun P sub _ => (total w).2.1.sub sub
  · obtain ⟨w, string, batch, coins, drawn⟩ := before
    have key (index : Bytes) (true' : S.CpIndex w (S.tailOf H drawn 1) index) :
        (S.attemptBatch H W true batch.mode w drawn tape (System.texts (batch.members.map (·.1))) index false).dropped ≤ hazard H.slots H.size (tapeLeaf tape) ((tails true).getD (W.side batch.mode w (System.texts (batch.members.map (·.1)))) []) := by
      obtain ⟨c, t, -⟩ := System.cp_core_batch (ω := W.batch batch.mode w (System.texts (batch.members.map (·.1)))) (rand := tapeLeaf tape) (mode := batch.mode) yes plans false true'
      exact System.tails_run yes plans (W.side_lt _ _ _ (total w).1) far ok (one.2 _) c t rfl ((total w).2.2 _ _ (admits.imp_right (congrArg _))).2.1
    rw [System.texts, List.map_map] at key ⊢
    refine key ((S.attemptOnce H W true w drawn false (digestBytes (coins 0).1)).play (coins 0).2
      [(given, ⟨(S.codeAt false).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H drawn 0) w.1 false))] [] []).result.1 ?_
    obtain ⟨z, σ, ρ, e, r, -⟩ := (System.cp_ends_once (w := w) yes plans one total drawn (digestBytes (coins 0).1) false).play
      (result := fun σ _ => (S.index (S.offline false) σ, fun _ : ℕ => ([] : Bytes))) (keeps := fun _ σ _ => S.hoped (H.plan false false (W.branch w)) σ) (coins 0).2
      [(given, ⟨(S.codeAt false).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H drawn 0) w.1 false))] [] []
    exact Eq.mpr (congrArg _ (congrArg Prod.fst r)) e.2
end KL
