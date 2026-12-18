-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The run of the honest sum-check. -/
import Direct.HonestSumcheckTalk
import Direct.HonestRanks
import Direct.Sumcheck
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Sumcheck
open KL Finset Function
attribute [local irreducible] prime
variable [Setting] {A : Aim} {g : Degrees} {ss : List Summand.V} {masks : Option SecretV} {bits further : ℕ} {risk : ℚ≥0} {s : State} {L : Ledger}
  {cells : List ℕ → Cell} {more : ℕ → ℕ → Cell}

variable (L g ss masks further cells more) in
/-- The masks are unused cells and all else is settled; a further element is its cell plus what is settled. Without masks, all is settled by the path. -/
structure Covered : Prop where
  pool : ∀ m ∈ masks, L.Masks m cells ∧ ∃ n, m.shape = [n] ∧ g.masks + padsOf.V ss ≤ n
  summand : ∀ h h', (if masks.isSome then L.Same h h' else L.path h ∧ L.path h') → L.mind.summand h = L.mind.summand h' ∧
    ∀ n < ss.length, Summand.masked.V ss[n]! → ∀ i < ss[n]!.unknown.length, L.mind.factors n i h = L.mind.factors n i h'
  more : ∀ a < g.rounds, ∀ j < further, masks.isSome ∧ (¬L.barred (more a j) ∧ (more a j).ok ∧ ∃ key i, more a j = maskCell false key i) ∧
    (∀ t < g.masks + padsOf.V ss, cells [t] ≠ more a j) ∧ (∀ a' < g.rounds, ∀ j' < further, more a j = more a' j' → a = a' ∧ j = j') ∧
    ∀ ρ, L.Settled fun h => L.mind.further a j h ρ - h.tape (more a j)
variable (g ss masks further) in
/-- Message 0 is mu, then come the rounds and the masked values. -/
def isEntry (b : ℕ) (l : List ℕ) : Prop := masks.isSome ∧ ∃ i, l = [i] ∧ i < if b = 0 then 1 else if b ≤ g.rounds then g.at' (b - 1) + further
  else if b = g.rounds + 1 then padsOf.V ss else 0
variable (g cells more) in
def cellOf (b : ℕ) (l : List ℕ) : Cell := let i := l.headD 0; if g.rounds < b then cells [g.masks + i]
  else if b = 0 ∨ i < g.at' (b - 1) then cells [covering g b (exponent i)] else more (b - 1) (i - g.at' (b - 1))
theorem isEntry.cases {b l} (h : isEntry g ss masks further b l) : ∃ i, l = [i] ∧
    ((b = 0 ∧ i = 0 ∨ 0 < b ∧ i < g.at' (b - 1)) ∧ Entry g b (exponent i) ∧ cellOf g cells more b l = cells [covering g b (exponent i)] ∨
    (0 < b ∧ b ≤ g.rounds ∧ g.at' (b - 1) ≤ i ∧ i < g.at' (b - 1) + further) ∧ cellOf g cells more b l = more (b - 1) (i - g.at' (b - 1)) ∨
    (b = g.rounds + 1 ∧ i < padsOf.V ss) ∧ cellOf g cells more b l = cells [g.masks + i]) := by
  obtain ⟨-, i, rfl, h⟩ := h
  refine ⟨i, rfl, ?_⟩
  split_ifs at h with a c d; rotate_right; · omega
  · obtain rfl : i = 0 := by omega
    exact .inl ⟨.inl ⟨a, rfl⟩, ⟨by omega, .inl rfl⟩, (if_neg (by omega)).trans (if_pos (.inl a))⟩
  · by_cases e : i < g.at' (b - 1)
    · exact .inl ⟨by omega, ⟨c, by unfold exponent; split <;> omega⟩, (if_neg (by omega)).trans (if_pos (.inr e))⟩
    · exact .inr (.inl ⟨by omega, (if_neg (by omega)).trans (if_neg (·.elim a e))⟩)
  · exact .inr (.inr ⟨⟨d, h⟩, if_pos (by omega)⟩)
variable (covered : Covered g ss masks further L cells more)
include covered
theorem Covered.inside {m} (e : m ∈ masks) {t} (h : t < g.masks + padsOf.V ss) : In [t] (tops m.shape) :=
  let ⟨_, n, a, b⟩ := covered.pool m e; a ▸ In.single (show t ≤ n - 1 by omega)
theorem Covered.mask (yes : masks.isSome) (h) {t} (lt : t < g.masks + padsOf.V ss) : maskAt masks (L.mind.meanings h) t = h.tape (cells [t]) := by
  obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.1 yes; exact (covered.pool m rfl).1.2 h _ (covered.inside rfl lt)
theorem Covered.inj (yes : masks.isSome) {t t'} (lt : t < g.masks + padsOf.V ss) (lt' : t' < g.masks + padsOf.V ss) (e : cells [t] = cells [t']) : t = t' := by
  obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.1 yes
  exact (List.cons.inj ((covered.pool m rfl).1.1.1 (covered.inside rfl lt) (covered.inside rfl lt') e)).1
theorem Covered.lined (ok : masks.isSome → g.ranked) : L.Lined false (isEntry g ss masks further) (cellOf g cells more) := by
  refine ⟨fun b l b' l' x y e => ?_, fun b l x => ?_⟩ <;> replace ok := ok x.1
  · have inj := @covered.inj _ _ _ _ _ _ _ _ x.1
    obtain ⟨i, rfl, ⟨a, u, c⟩ | ⟨a, c⟩ | ⟨a, c⟩⟩ := x.cases (cells := cells) (more := more) <;>
      obtain ⟨j, rfl, ⟨a', u', c'⟩ | ⟨a', c'⟩ | ⟨a', c'⟩⟩ := y.cases (cells := cells) (more := more) <;> rw [c, c'] at e <;>
      (try have := u.lt ok) <;> (try have := u'.lt ok) <;> rw [List.cons.injEq, eq_self, and_true]
    · have := u.apart ok u' (inj (by omega) (by omega) e); unfold exponent at this; split_ifs at this <;> first | omega | simp at this
    any_goals first
      | exact absurd e ((covered.more _ (by omega) _ (by omega)).2.2.1 _ (by omega))
      | exact absurd e.symm ((covered.more _ (by omega) _ (by omega)).2.2.1 _ (by omega))
      | (have := inj (by omega) (by omega) e; omega)
    have := (covered.more _ (by omega) _ (by omega)).2.2.2.1 _ (by omega) _ (by omega) e
    obtain rfl : b = b' := by omega
    omega
  · obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.1 x.1
    have pool t h := (covered.pool m rfl).1.1.2 [t] (covered.inside rfl h)
    obtain ⟨i, rfl, ⟨a, u, c⟩ | ⟨a, c⟩ | ⟨a, c⟩⟩ := x.cases (cells := cells) (more := more) <;> rw [c]
    exacts [pool _ (by have := u.lt ok; omega), (covered.more _ (by omega) _ (by omega)).2.1, pool _ (by omega)]
omit covered in
theorem pads_le {n} (h : n < ss.length) (m : Summand.masked.V ss[n]!) {k} (lt : n < k) : padsOf.V (ss.take n) + ss[n]!.unknown.length ≤ padsOf.V (ss.take k) := by
  have app (a b : List Summand.V) : padsOf.V (a ++ b) = padsOf.V a + padsOf.V b := by simp [padsOf.V]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lt
  rw [List.take_add, List.take_succ_eq_append_getElem h, app, app]
  simp only [getElem!_pos ss n h] at m ⊢; simp [padsOf.V, m]
theorem Covered.summed {h h'} (e : if masks.isSome then L.Same h h' else L.path h ∧ L.path h')
    (pads : ∀ u < padsOf.V ss, maskAt masks (L.mind.meanings h) (g.masks + u) = maskAt masks (L.mind.meanings h') (g.masks + u)) :
    L.mind.summed g ss masks h = L.mind.summed g ss masks h' := funext fun ρ => congrArg₂ (· + ·) (congrFun (covered.summand h h' e).1 ρ) <|
  sum_congr rfl fun n m => congrArg (_ * ·) <| prod_congr rfl fun i l => by
    have m := mem_filter.1 m; have lt := mem_range.1 m.1; have := pads_le lt m.2 lt; have l := mem_range.1 l
    rw [List.take_length] at this
    simp only [(covered.summand h h' e).2 n lt m.2 i l, pads _ (show padsOf.V (ss.take n) + i < _ by omega)]
theorem Covered.padded {h h'} (e : if masks.isSome then L.Same h h' else L.path h ∧ L.path h') (ρ u) :
    L.mind.padded g ss masks h ρ u - L.mind.padded g ss masks h' ρ u = (ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) *
      (maskAt masks (L.mind.meanings h) (g.masks + u) - maskAt masks (L.mind.meanings h') (g.masks + u)) := by
  rw [Mind.padded, Mind.padded, sum_congr rfl fun n m => sum_congr rfl fun i l => by
    rw [(covered.summand h h' e).2 n (mem_range.1 (mem_filter.1 m).1) (mem_filter.1 m).2 i (mem_range.1 l)]]; ring
local notation "Used" => usedBy (isEntry g ss masks further) (cellOf g cells more)
theorem hp_line (ok : masks.isSome → g.ranked) {L₁ b n} {v : Hid → ℕ → F} (a : L.Talk L₁ (Used b)) (all : masks.isSome → ∀ i < n, isEntry g ss masks further b [i])
    (next : ∀ h l, L₁.mind.next h l = v h (l.headD 0)) (known : masks = none → ∀ h h', L.path h → L.path h' → ∀ i < n, v h i = v h' i) :
    hp A (V.send [n] false (if masks.isSome then .masked else .bare)) s L₁ fun y s' L' => y.shape = [n] ∧ s' = s.at none s.opened ∧ L.Talk L' (Used (b + 1)) ∧
      L₁ ≤ L' ∧ L'.mind = L₁.mind ∧ ∀ h, L'.path h → ∀ i < n, y [i] = v h i := by
  let _ := A.judge
  rcases n with _ | n; · exact fun _ _ => trivial
  have one {l} (m : In l (tops [n + 1])) : ∃ i < n + 1, l = [i] := by obtain _ | ⟨x, ⟨⟩⟩ := m; exact ⟨_, Nat.lt_succ_of_le x, rfl⟩
  cases masks with
  | some m => exact hp_mono (hp_talk (covered.lined ok) a (fun l m => let ⟨i, x, e⟩ := one m; e ▸ all rfl i x) nofun fun _ => nofun) fun y _ _ q =>
      ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, fun h p i x => by rw [q.2.2.2.2.2 h p, clip_in (shape := tops [n + 1]) _ (In.single (Nat.le_of_lt_succ x)), next]; rfl⟩
  | none =>
    obtain ⟨x, hx⟩ : ∃ x : ℕ → F, ∀ h, L₁.path h → ∀ i < n + 1, v h i = x i := (em (∃ h, L.path h)).elim
      (fun ⟨h', p⟩ => ⟨_, fun h q => known rfl h h' (a.le.path q) p⟩) fun z => ⟨0, fun h q => (z ⟨h, a.le.path q⟩).elim⟩
    exact hp_bare' a.going (x := (x <| ·.headD 0)) (fun h p l m => let ⟨i, lt, e⟩ := one m; by rw [next, e]; exact hx h p i lt) fun y e q =>
      ⟨e, rfl, a.mono fun c ⟨_, _, _, z, _⟩ => (nomatch z.1), le_rfl, rfl, fun h p i lt => by rw [q, clip_in (shape := tops [n + 1]) _ (In.single (Nat.le_of_lt_succ lt)), hx h p i lt]; rfl⟩
theorem hp_round (fine : s.Fine) (ok : masks.isSome → g.ranked) {L₁ b n f risk} {v : Hid → ℕ → F} (a : L.Talk L₁ (Used b)) (all : masks.isSome → ∀ i < n, isEntry g ss masks further b [i])
    (next : f L₁.mind = L₁.mind.say fun h l => v h (l.headD 0)) (known : masks = none → ∀ h h', L.path h → L.path h' → ∀ i < n, v h i = v h' i) :
    hp A (do V.ghost f; let h ← V.send [n] false (if masks.isSome then .masked else .bare); V.toss; let x ← V.strings 1 risk; V.ghost (Mind.hear b x); pure (h, x)) s L₁
      fun q s' L' => Gains s s' 0 ∧ (q.1.shape = [n] ∧ q.2.size = 1 ∧ q.2.Drawn) ∧ L.Talk L' (Used (b + 1)) ∧ L₁ ≤ L' ∧
        (∀ h, L'.mind.get "next" 1 h = update (L₁.mind.get "next" 1 h) [b] (q.2.val 0)) ∧ ∀ h, L'.path h → ∀ i < n, q.1 [i] = v h i := by
  let _ := A.judge
  refine hp_bind (hp_ghost (hp_then (hp_line covered ok (a.think (by rw [next]; exact Mind.quiet_set ..)) all (fun h l => ?_) known) ?_))
  · simp [Ledger.think, next, Mind.next, Mind.say, Mind.set]
  rintro y _ L₂ ⟨e, rfl, t, le, mind, val⟩
  refine hp_bind (hp_wp (wp_toss (hp_bind (hp_wp (wp_strings_all fun z _ => hp_bind (hp_ghost (hp_pure ⟨gains_at (gains_at (gains_refl fine)), ⟨e, rfl, rfl⟩,
    t.think (Mind.quiet_set ..), (Ledger.le_think _).trans (le.trans (Ledger.le_think _)), fun h => ?_, val⟩)))))))
  simp [Ledger.think, mind, next, Mind.hear, Mind.say, Mind.set]
omit covered in
theorem hp_each {α β : Type} [Inhabited α] {l : List α} {f : α → V β} (I : List β → State → Ledger → Prop) (start : I [] s L)
    (step : ∀ bs s L, bs.length < l.length → I bs s L → hp A (f l[bs.length]!) s L fun b => I (bs ++ [b])) :
    hp A (l.mapM f) s L fun bs s' L' => bs.length = l.length ∧ I bs s' L' := let _ := A.judge
  hp_mapM (fun done bs s L => bs.length = done.length ∧ I bs s L) ⟨rfl, start⟩ fun done a rest bs s L e ⟨h, i⟩ => by
    have := step bs s L (by simp [e, h]) i
    rw [show l[bs.length]! = a by simp [e, h]] at this
    exact hp_mono this fun _ _ _ q => ⟨by simp [h], q⟩
omit covered in
theorem quiet_eq {m m' : Mind} (e : m'.quiet = m.quiet) : m'.entry g ss masks = m.entry g ss masks ∧ m'.padded g ss masks = m.padded g ss masks := by
  unfold Mind.entry Mind.padded Mind.summed
  rw [Mind.meanings_of e, show m'.summand = m.summand from congrArg (·.summand) e, show m'.factors = m.factors from congrArg (·.factors) e,
    show m'.further = m.further from congrArg (·.further) e]; exact ⟨rfl, rfl⟩
theorem hp_trace (fine : s.Fine) (linear : ∀ m ∈ masks, IsLinearMap F m.entry) (within : ∀ x ∈ ss, x.Within g.rounds) (going : ¬L.ended) :
    hp A (sumcheck.V g ss masks bits further risk) s L fun out s' L' => let ρ := pointOf out.point
      Ended g ss further out ∧ (∀ m ∈ masks, s'.Fixed m.key) ∧ ((∀ a < g.rounds, 0 < g.at' a ∧ ρ a ≠ 1) ∧ 0 < g.rounds ∧ (masks.isSome → g.ranked)) ∧
      L.Talk L' (Used (g.rounds + 2)) ∧ ∃ mu eps v, (eps ≠ 0 ∧ (masks = none → eps = 1) ∧ v = (out.values [·]) ∧ out.values.shape[0]! = padsOf.V ss) ∧
      Gains s s' (fun μ => gained g ss (maskAt masks μ) mu eps v out) ∧ ∀ h, L'.path h →
        mu = shareOf g (maskAt masks (L.mind.meanings h)) 0 0 0 ∧ (∀ u < padsOf.V ss, v u = L.mind.padded g ss masks h ρ u) ∧
        ∀ a < g.rounds, ∀ i < g.at' a + further, out.messages[a]! [i] = L.mind.entry g ss masks h eps (upToRound a ρ) a i := by
  let _ := A.judge
  refine hp_bind (hp_wp (wp_require fun sized => ?_))
  obtain ⟨some', pos, ok⟩ := of_decide_eq_true sized
  refine hp_then (P := fun start s₁ L₁ => Gains s s₁ 0 ∧ L.Talk L₁ (Used 1) ∧ ∃ mu eps, eps ≠ 0 ∧ productOf.V (start.map (·.2)) = eps ∧
    (∀ c, (start.map fun q => q.1 [0] * c).sum = mu * c) ∧ (∀ h, L₁.mind.eps masks h = eps) ∧
    ∀ h, L₁.path h → mu = shareOf g (maskAt masks (L.mind.meanings h)) 0 0 0) ?_ ?_
  · cases masks with
    | none => exact hp_pure ⟨gains_refl fine, .refl going, 0, 1, one_ne_zero, rfl, by simp, fun _ => rfl, by simp [shareOf, maskAt]⟩
    | some m =>
      rw [Option.toList_some, List.mapM_cons]
      exact hp_then (hp_round covered fine ok (b := 0) (v := fun h _ => shareOf g (maskAt m (L.mind.meanings h)) 0 0 0) (.refl going)
        (fun x i h => ⟨x, i, rfl, h⟩) rfl nofun) fun q _ _ h => hp_pure ⟨h.1, h.2.2.1, _, _, (h.2.1.2.2.ne 0).1, by simp [productOf.V], by simp,
          fun x => by simp [Mind.eps, h.2.2.2.2.1], fun x p => h.2.2.2.2.2 x p 0 one_pos⟩
  rintro start s₁ (L₁ : Ledger) ⟨g₁, t₁, mu, eps, ne, he, hmu, heps, first⟩
  refine hp_then (hp_each (fun l s' L' => Gains s s' 0 ∧ L.Talk L' (Used (l.length + 1)) ∧ L₁ ≤ L' ∧ (∀ h, L'.mind.eps masks h = eps) ∧
    ∀ a < l.length, (l[a]!.1.shape = [g.at' a + further] ∧ l[a]!.2.size = 1 ∧ l[a]!.2.Drawn) ∧
      (∀ h, L'.mind.get "next" 1 h [a + 1] = l[a]!.2.val 0) ∧ ∀ h, L'.path h → ∀ i < g.at' a + further,
        l[a]!.1 [i] = L.mind.entry g ss masks h eps (upToRound a (l[·]!.2.val 0)) a i) ⟨g₁, t₁, le_rfl, heps, nofun⟩ ?_) ?_
  · rintro l s₂ L₂ lt ⟨g₂, t₂, le, heps, old⟩
    rw [List.length_range] at lt; rw [show (List.range g.rounds)[l.length]! = l.length by simp [lt]]
    refine hp_mono (hp_round covered g₂.fine ok (v := fun h => L.mind.entry g ss masks h eps (upToRound l.length (l[·]!.2.val 0)) l.length) t₂
      (fun x i h => ⟨x, i, rfl, by simpa [lt] using h⟩) ?_ fun z h h' p p' i m => ?_) ?_
    · refine congrArg L₂.mind.say (funext₂ fun h _ => ?_)
      rw [(quiet_eq t₂.mind).1, heps]
      exact congrArg (L.mind.entry g ss masks h eps · _ _) (funext fun b => if_ctx_congr .rfl (fun x => (old b x).2.1 h) fun _ => rfl)
    · subst z
      have : i < g.at' l.length := by by_contra c; cases (covered.more _ lt (i - g.at' l.length) (by omega)).1
      simp only [Mind.entry, if_pos this, covered.summed (h := h) (h' := h') ⟨p, p'⟩ fun _ _ => rfl]; rfl
    rintro q _ (L₃ : Ledger) ⟨g₃, shape, t₃, le', heard, val⟩
    refine ⟨gains_trans g₂ g₃ (by simp), by simpa using t₃, le.trans le', fun h => ?_, fun a m => ?_⟩
    · simp [← heps h, Mind.eps, heard]
    · have : upToRound a ((l ++ [q])[·]!.2.val 0) = upToRound a (l[·]!.2.val 0) :=
        funext fun b => if_ctx_congr .rfl (fun x => by beta_reduce; rw [snoc_old (by simp at m; omega)]) fun _ => rfl
      rw [this]
      rcases (by simpa using m : a ≤ l.length).lt_or_eq with x | rfl
      · rw [snoc_old x]; exact ⟨(old a x).1, fun h => by rw [heard, update_of_ne (by simp; omega), (old a x).2.1], fun h p => (old a x).2.2 h (le'.path p)⟩
      · rw [snoc_new]; exact ⟨shape, fun h => by rw [heard, update_self], val⟩
  rintro l s₂ (L₂ : Ledger) ⟨len, g₂, t₂, le₂, -, all⟩
  rw [List.length_range] at len; rw [len] at all t₂
  have zip := List.zip_unzip l
  have fst (a : ℕ) : l.unzip.1[a]! = l[a]!.1 := by by_cases h : a < l.length <;> simp [h]; rfl
  have snd a (h : a < g.rounds) : pointOf l.unzip.2 a = l[a]!.2.val 0 := by simp [pointOf, len, h]
  have hr : l.unzip.2.length = g.rounds := by simpa using len
  have coins : ∀ k ∈ l.unzip.2, k.size = 1 ∧ k.Drawn := fun k m => by
    obtain ⟨a, h, rfl⟩ := List.getElem_of_mem m; simpa [show a < l.length by omega] using (all a (by omega)).1.2
  have shapes : l.unzip.1.map (·.shape) = (List.range g.rounds).map fun a => [g.at' a + further] :=
    List.ext_getElem (by simp [len]) fun a h _ => by simp at h; simpa [h] using (all a (by omega)).1.1
  rw [zip]; generalize l.unzip.1 = hs at *; generalize l.unzip.2 = r at *
  refine hp_bind (hp_wp ((gives_number _).wp fun sent e => hp_bind (hp_pure ?_)))
  have nz : ∏ a ∈ range g.rounds, pointOf r a ≠ 0 := prod_ne_zero_iff.2 fun a m => snd a (mem_range.1 m) ▸ ((all a (mem_range.1 m)).1.2.2.ne 0).1
  have inv : productOf.V (start.map (·.2) ++ r) ^ (prime - 2) = eps⁻¹ * (∏ a ∈ range g.rounds, pointOf r a)⁻¹ := by
    have := Big.low (p := prime)
    rw [productOf.V, List.map_append, List.prod_append, ← mul_inv, ← productOf.V, ← productOf.V, he, productOf_eq, hr]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, show prime - 2 + 1 = prime - 1 by omega, ZMod.pow_card_sub_one_eq_one (mul_ne_zero ne nz)])
  replace e : sent [] = -claimed g (pointOf r) mu fun a i => hs[a]! [i] := by
    rw [e, hmu, productOf_eq, hr, claimed, neg_add, sub_eq_add_neg, sum_mapIdx, len]
    refine congrArg (_ + -·) (sum_congr rfl fun a m => ?_)
    have := pos a (mem_range.1 m)
    rw [sum_mapIdx, List.length_cons, List.length_range', Nat.sub_add_cancel this, productOf_drop, hr, fst, snd a (mem_range.1 m)]
    refine sum_congr rfl fun i m => ?_
    have := mem_range.1 m
    cases i <;> simp [sentAt, exponent]
    rename_i i; simp [show i < g.at' a - 1 by omega, add_comm 2, add_assoc]
  rw [inv, he, e, mul_right_comm eps⁻¹ _ eps, inv_mul_cancel₀ ne, one_mul]
  refine hp_bind (hp_of (wp_addKnown g₂.fine) fun _ s₃ g₃ => hp_bind (hp_of (P := fun _ s₄ => (∀ m ∈ masks, s₄.Fixed m.key) ∧
    Gains s₃ s₄ fun μ => eps⁻¹ * (∏ a ∈ range g.rounds, pointOf r a)⁻¹ * claimed g (pointOf r) (shareOf g (maskAt masks μ) 0 0 0)
      fun a i => shareOf g (maskAt masks μ) (a + 1) (exponent i) (pointOf r)) ?_ ?_))
  · cases masks with
    | none => exact wp_pure ⟨nofun, gains_trans (gains_refl g₃.fine) (gains_refl g₃.fine) (by simp [maskAt, shareOf, claimed])⟩
    | some m =>
      have l := linear m rfl
      rw [Option.toList_some, List.forIn_cons]
      refine wp_bind (wp_gives (gives_weights g hr pos) fun W hW => wp_gives (gives_ranking g) fun R hR => wp_bind (wp_mono (wp_claim g₃.fine
        ⟨by simp [l.map_add, mul_add, sum_add_distrib], by simp [l.map_smul, mul_left_comm, mul_sum]⟩) fun _ _ h => wp_pure (wp_pure
        ⟨by simpa using h.2, gains_trans h.1 (gains_refl h.1.fine) fun μ => ?_⟩)))
      rw [sum_congr rfl fun j a => sum_congr rfl fun t b => by rw [hW j (mem_range.1 a), hR j (mem_range.1 a) t (mem_range.1 b)]]
      simp only [shareOf, claimed_sum, mul_sum, mul_assoc, claimed_mul, Pi.zero_apply, add_zero]; rfl
  rintro _ s₄ ⟨fixed, g₄⟩
  refine hp_bind (hp_ghost ?_)
  extract_lets jp
  have t₃ := t₂.think (f := Mind.maskedValues g ss masks r) (Mind.quiet_set ..)
  suffices h : ∀ (v : LeafV) s₅ L₅, Gains s₄ s₅ 0 → L.Talk L₅ (Used (g.rounds + 2)) → L₂ ≤ L₅ → v.shape[0]! = padsOf.V ss →
      (∀ h, L₅.path h → ∀ u < padsOf.V ss, v [u] = L.mind.padded g ss masks h (pointOf r) u) → hp A (jp v) s₅ L₅ _ by
    split
    · exact h _ _ _ (gains_refl g₄.fine) (t₃.mono fun _ ⟨b, x, y⟩ => ⟨b, by omega, y⟩) (Ledger.le_think _) (Eq.symm ‹_›) (by omega)
    · refine hp_bind (hp_then (hp_line covered ok (v := fun h => L.mind.padded g ss masks h (pointOf r)) t₃ (fun x i h => ⟨x, i, rfl, by simpa using h⟩)
        (fun h l => by simp [Ledger.think, Mind.maskedValues, Mind.next, Mind.say, Mind.set, (quiet_eq t₂.mind).2]) fun z k k' p p' i _ => ?_) ?_)
      · subst z; exact sub_eq_zero.1 ((covered.padded (h := k) (h' := k') ⟨p, p'⟩ _ _).trans (by simp [maskAt]))
      rintro v _ L₅ ⟨e, rfl, t, le, -, val⟩
      exact hp_bind (hp_wp (wp_toss (hp_pure (h v _ _ (gains_at (gains_at (gains_refl g₄.fine))) t ((Ledger.le_think _).trans le) (e ▸ rfl) val))))
  intro v s₅ L₅ g₅ t₅ le₅ wide val
  refine hp_bind (hp_of (wp_mapM (fun _ l s' => s₅ = s' ∧ ∀ k ∈ l, k.val 0 ≠ 0) ⟨rfl, nofun⟩ fun _ _ _ _ _ _ e => wp_strings_all fun _ _ =>
    ⟨e.1, List.forall_mem_append.2 ⟨e.2, List.forall_mem_singleton.2 (coinOf_ne _).1⟩⟩) ?_)
  rintro etas _ ⟨rfl, live⟩
  let δ (μ n) (y : Reduced.V) := if Summand.masked.V ss[n]! then (∏ a ∈ range r.length, pointOf r a)⁻¹ * ss[n]!.product (pointOf r) r.length
    (fun i => v [padsOf.V (ss.take n) + i]) + ∑ i ∈ range ss[n]!.unknown.length, y.coefs[i]! * ((pointOf r (r.length - 1) ^ 2 - pointOf r (r.length - 1)) *
      maskAt masks μ (g.masks + (padsOf.V (ss.take n) + i)) - v [padsOf.V (ss.take n) + i]) else 0
  refine hp_bind (hp_of (wp_each (fun ys s' => (∀ n < ys.length, IsReduced ss[n]! r ys[n]!) ∧ Gains s₅ s' (fun μ => ∑ n ∈ range ys.length, δ μ n ys[n]!))
    ⟨nofun, gains_refl g₅.fine⟩ ?_) ?_)
  · rintro ys s₆ lt ⟨left, g₆⟩
    rw [List.length_zipIdx] at lt; rw [show ss.zipIdx[ys.length]! = (ss[ys.length]!, ys.length) by simp [lt], ← hr]
    exact wp_mono (wp_reduce live g₆.fine linear (hr ▸ within _ (by simp [lt])) (by omega))
      fun y _ h => ⟨forall_snoc (p := fun n => IsReduced ss[n]! r) left h.1, gains_trans g₆ h.2.1 fun μ => sum_snoc ..⟩
  rintro ys s₆ ⟨n, left, g₆⟩
  rw [List.length_zipIdx] at n; rw [n] at left g₆
  refine hp_pure (Q := fun (out : Outcome.V) s' L' => _) ⟨⟨⟨hr, coins⟩, shapes, List.forall₂_iff_get.2 ⟨n.symm, fun a h h' => by simpa [h, h'] using left a h⟩⟩,
    fun m a => g₆.keeps _ (g₅.keeps _ (fixed m a)), ⟨fun a m => ⟨pos a m, snd a m ▸ ((all a m).1.2.2.ne 0).2⟩, some', ok⟩, t₅, mu, eps, (v [·]),
    ⟨ne, fun e => (heps ⟨0, 0, by simp⟩).symm.trans (by simp [Mind.eps, e]), rfl, wide⟩,
    gains_trans (gains_trans (gains_trans g₂ g₃ fun _ => rfl) (gains_trans g₄ g₅ fun _ => rfl) fun _ => rfl) g₆ fun μ => ?_,
    fun h p => ⟨first h ((le₂.trans le₅).path p), val h p, fun a m i lt => ?_⟩⟩
  · simp only [gained, sum_filter, claimed_sub, δ, hr, Pi.zero_apply]; ring
  · dsimp only; rw [fst, (all a m).2.2 h (le₅.path p) i lt]
    exact congrArg (L.mind.entry g ss masks h eps · _ _) (funext fun b => if_ctx_congr .rfl (fun x => (snd b (by omega)).symm) fun _ => rfl)
end Readable.Direct.Sumcheck
