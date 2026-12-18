-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The run of the honest sum-check. -/
import Third.HonestLogic
import Third.HonestRanks
import Third.Sumcheck
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Thd.Sumcheck
open KL Finset Function
attribute [local irreducible] prime
variable [Setting] {A : Aim} {g : Degrees} {ss : List Summand.V} {ξ : SecretV} {bits k : ℕ} {risk : ℚ≥0} {s : State} {L : Ledger}

variable (L g ss ξ k) in
/-- The masks are long ones under unspent keys, and all else follows from the view. -/
structure Covered : Prop where
  pool : ∀ t < g.masks + padsOf.V ss, (∀ h, maskAt (some ξ) ((minds L).meanings h) t = longMask (k + t) h) ∧ ¬L.own.spent (k + t) ∧ k + t < 2 ^ 42
  summand : ∀ h h', L.Near h h' → (minds L).summand h = (minds L).summand h' ∧
    ∀ n < ss.length, Summand.masked.V ss[n]! → ∀ i < ss[n]!.unknown.length, (minds L).factors n i h = (minds L).factors n i h'
variable (g ss) in
/-- Message 0 is mu, then come the rounds and the masked values. -/
def isEntry (b i : ℕ) : Prop := i < if b = 0 then 1 else if b ≤ g.rounds then g.at' (b - 1) else if b = g.rounds + 1 then padsOf.V ss else 0
variable (g) in
def maskOf (b i : ℕ) : ℕ := if g.rounds < b then g.masks + i else covering g b (exponent i)
theorem isEntry.cases {b i} (h : isEntry g ss b i) : (b = 0 ∧ i = 0 ∨ 0 < b ∧ i < g.at' (b - 1)) ∧ Entry g b (exponent i) ∧
    maskOf g b i = covering g b (exponent i) ∨ (b = g.rounds + 1 ∧ i < padsOf.V ss) ∧ maskOf g b i = g.masks + i := by
  unfold isEntry at h; split_ifs at h with a c d; rotate_right; · omega
  · obtain rfl : i = 0 := by omega
    exact .inl ⟨.inl ⟨a, rfl⟩, ⟨by omega, .inl rfl⟩, if_neg (by omega)⟩
  · exact .inl ⟨by omega, ⟨c, by unfold exponent; split <;> omega⟩, if_neg (by omega)⟩
  · exact .inr ⟨⟨d, h⟩, if_pos (by omega)⟩
theorem isEntry.lt {b i} (h : isEntry g ss b i) (ok : g.ranked) : maskOf g b i < g.masks + padsOf.V ss := by
  obtain ⟨-, u, c⟩ | ⟨a, c⟩ := h.cases; exacts [by have := u.lt ok; omega, by omega]
theorem isEntry.apart {b i b' j} (h : isEntry g ss b i) (h' : isEntry g ss b' j) (ok : g.ranked) (e : maskOf g b i = maskOf g b' j) : b = b' ∧ i = j := by
  obtain ⟨a, u, c⟩ | ⟨a, c⟩ := h.cases <;> obtain ⟨a', u', c'⟩ | ⟨a', c'⟩ := h'.cases <;> rw [c, c'] at e <;>
    (try have := u.lt ok) <;> (try have := u'.lt ok) <;> try omega
  have := u.apart ok u' e; unfold exponent at this; split_ifs at this <;> first | omega | simp at this
variable (g ss k) in
/-- The keys of the messages before number n. -/
def usedBy (n key : ℕ) : Prop := ∃ b < n, ∃ i, isEntry g ss b i ∧ k + maskOf g b i = key
/-- Only messages were sent. -/
def Talk (L L' : Ledger) (K : ℕ → Prop) : Prop := Follows L L' K ∧ (minds L').quiet = (minds L).quiet
theorem Talk.think {L' K} (a : Talk L L' K) {f} (h : (f (minds L')).quiet = (minds L').quiet) : Talk L (thought L' f) K :=
  ⟨a.1.trans (.thought a.1.going f), minds_thought (L := L') f ▸ h.trans a.2⟩
variable (covered : Covered g ss ξ k L)
include covered
omit covered in
theorem pads_le {n} (h : n < ss.length) (m : Summand.masked.V ss[n]!) {k} (lt : n < k) : padsOf.V (ss.take n) + ss[n]!.unknown.length ≤ padsOf.V (ss.take k) := by
  have app (a b : List Summand.V) : padsOf.V (a ++ b) = padsOf.V a + padsOf.V b := by simp [padsOf.V]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lt
  rw [List.take_add, List.take_succ_eq_append_getElem h, app, app]
  simp only [getElem!_pos ss n h] at m ⊢; simp [padsOf.V, m]
theorem Covered.summed {h h'} (e : L.Near h h')
    (pads : ∀ u < padsOf.V ss, maskAt (some ξ) ((minds L).meanings h) (g.masks + u) = maskAt (some ξ) ((minds L).meanings h') (g.masks + u)) :
    (minds L).summed g ss (some ξ) h = (minds L).summed g ss (some ξ) h' := funext fun ρ => congrArg₂ (· + ·) (congrFun (covered.summand h h' e).1 ρ) <|
  sum_congr rfl fun n m => congrArg (_ * ·) <| prod_congr rfl fun i l => by
    have m := mem_filter.1 m; have lt := mem_range.1 m.1; have := pads_le lt m.2 lt; have l := mem_range.1 l
    rw [List.take_length] at this
    simp only [(covered.summand h h' e).2 n lt m.2 i l, pads _ (show padsOf.V (ss.take n) + i < _ by omega)]
theorem Covered.padded {h h'} (e : L.Near h h') (ρ u) :
    (minds L).padded g ss (some ξ) h ρ u - (minds L).padded g ss (some ξ) h' ρ u = (ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) *
      (maskAt (some ξ) ((minds L).meanings h) (g.masks + u) - maskAt (some ξ) ((minds L).meanings h') (g.masks + u)) := by
  rw [Mind.padded, Mind.padded, sum_congr rfl fun n m => sum_congr rfl fun i l => by
    rw [(covered.summand h h' e).2 n (mem_range.1 (mem_filter.1 m).1) (mem_filter.1 m).2 i (mem_range.1 l)]]; ring
local notation "Used" => usedBy g ss k
theorem hp_line (ok : g.ranked) {L₁ b n} {v : Hid → ℕ → F} (a : Talk L L₁ (Used b)) (all : ∀ i < n, isEntry g ss b i)
    (next : ∀ h l, (minds L₁).next h l = v h (l.headD 0)) :
    hp A (V.send [n] false .masked) s L₁ fun y s' L' => y.shape = [n] ∧ s' = s.at none s.opened ∧ Talk L L' (Used (b + 1)) ∧
      Follows L₁ L' ⊤ ∧ minds L' = minds L₁ ∧ ∀ i < n, Said L' (k + maskOf g b i) (v · i) (y [i]) := by
  let _ := A.judge
  refine hp_mono (hp_late (keys := (k + maskOf g b ·)) a.1.going ⟨fun i m j l e => ((all i m).apart (all j l) ok (Nat.add_left_cancel e)).2, fun i m =>
    (covered.pool _ ((all i m).lt ok)).2.imp_left fun no u => (a.1.spent _ u).elim no fun ⟨_, lt, _, v, e⟩ =>
      lt.ne (v.apart (all i m) ok (Nat.add_left_cancel e)).1⟩) ?_
  rintro _ _ _ ⟨e, e', f, m, said⟩
  exact ⟨e, e', ⟨(a.1.mono fun _ ⟨_, lt, u⟩ => ⟨_, Nat.lt_succ_of_lt lt, u⟩).trans (f.mono fun _ ⟨i, m, u⟩ => ⟨b, b.lt_succ_self, i, all i m, u⟩), m ▸ a.2⟩,
      f.mono fun _ _ => trivial, m, by simpa only [next, List.headD_cons] using said⟩
theorem hp_round (fine : s.Fine) (ok : g.ranked) {L₁ b n f risk} {v : Hid → ℕ → F} (a : Talk L L₁ (Used b)) (all : ∀ i < n, isEntry g ss b i)
    (next : f (minds L₁) = (minds L₁).say fun h l => v h (l.headD 0)) :
    hp A (do V.ghost f; let h ← V.send [n] false .masked; V.toss; let x ← V.strings 1 risk; V.ghost (Mind.hear b x); pure (h, x)) s L₁
      fun q s' L' => Gains s s' 0 ∧ (q.1.shape = [n] ∧ q.2.size = 1 ∧ q.2.Drawn) ∧ Talk L L' (Used (b + 1)) ∧ Follows L₁ L' ⊤ ∧
        (∀ h, (minds L').get "next" 1 h = update ((minds L₁).get "next" 1 h) [b] (q.2.val 0)) ∧ ∀ i < n, Said L' (k + maskOf g b i) (v · i) (q.1 [i]) := by
  let _ := A.judge
  refine hp_bind (hp_ghost (hp_then (hp_line (v := v) covered ok (a.think (by rw [next]; exact Mind.quiet_set ..)) all fun h l => ?_) ?_))
  · simp [next, Mind.next, Mind.say, Mind.set]
  rintro y _ L₂ ⟨e, rfl, t, le, mind, val⟩
  refine hp_bind (hp_wp (wp_toss (hp_bind (hp_wp (wp_strings_all fun z _ => hp_bind (hp_ghost (hp_pure ⟨gains_at (gains_at (gains_refl fine)), ⟨e, rfl, rfl⟩,
    t.think (Mind.quiet_set ..), (Follows.thought a.1.going _).trans (le.trans (.thought le.going _)), fun h => ?_,
    fun i m => (val i m).mono (.thought (K := ⊤) le.going _)⟩)))))))
  simp [mind, next, Mind.hear, Mind.say, Mind.set]
omit covered in
theorem hp_each {α β : Type} [Inhabited α] {l : List α} {f : α → V β} (I : List β → State → Ledger → Prop) (start : I [] s L)
    (step : ∀ bs s L, bs.length < l.length → I bs s L → hp A (f l[bs.length]!) s L fun b => I (bs ++ [b])) :
    hp A (l.mapM f) s L fun bs s' L' => bs.length = l.length ∧ I bs s' L' := let _ := A.judge
  hp_mapM (fun done bs s L => bs.length = done.length ∧ I bs s L) ⟨rfl, start⟩ fun done a rest bs s L e ⟨h, i⟩ => by
    have := step bs s L (by simp [e, h]) i
    rw [show l[bs.length]! = a by simp [e, h]] at this
    exact hp_mono this fun _ _ _ q => ⟨by simp [h], q⟩
omit covered in
theorem quiet_eq {m m' : Mind} (e : m'.quiet = m.quiet) : m'.entry g ss (some ξ) = m.entry g ss (some ξ) ∧ m'.padded g ss (some ξ) = m.padded g ss (some ξ) := by
  unfold Mind.entry Mind.padded Mind.summed
  rw [Mind.meanings_of e, show m'.summand = m.summand from congrArg (·.summand) e, show m'.factors = m.factors from congrArg (·.factors) e,
    show m'.further = m.further from congrArg (·.further) e]; exact ⟨rfl, rfl⟩
theorem hp_trace (fine : s.Fine) (linearT : ∀ m ∈ (some ξ), IsLinearMap F m.entry) (within : ∀ x ∈ ss, x.Within g.rounds) (going : ¬L.ended) :
    hp A (sumcheck.V g ss (some ξ) bits 0 risk) s L fun out s' L' => let ρ := pointOf out.point
      ∃ eps ≠ 0, Ended g ss 0 out ∧ ((∀ a < g.rounds, 0 < g.at' a) ∧ 0 < g.rounds ∧ g.ranked) ∧ Talk L L' (Used (g.rounds + 2)) ∧
      ∃ mu v, Gains s s' (fun μ => gained g ss (maskAt (some ξ) μ) mu eps v out) ∧
        Said L' (k + maskOf g 0 0) (fun h => shareOf g (maskAt (some ξ) ((minds L).meanings h)) 0 0 0) mu ∧
        (∀ u < padsOf.V ss, Said L' (k + maskOf g (g.rounds + 1) u) ((minds L).padded g ss (some ξ) · ρ u) (v u)) ∧ ∀ a < g.rounds, ∀ i < g.at' a,
          Said L' (k + maskOf g (a + 1) i) ((minds L).entry g ss (some ξ) · eps (upToRound a ρ) a i) (out.messages[a]! [i]) := by
  let _ := A.judge
  refine hp_bind (hp_wp (wp_require fun sized => ?_))
  obtain ⟨some', pos, ok⟩ := of_decide_eq_true sized; replace ok := ok rfl
  refine hp_then (P := fun start s₁ L₁ => Gains s s₁ 0 ∧ Talk L L₁ (Used 1) ∧ ∃ mu eps, eps ≠ 0 ∧ productOf.V (start.map (·.2)) = eps ∧
    (∀ c, (start.map fun q => q.1 [0] * c).sum = mu * c) ∧ (∀ h, (minds L₁).eps (some ξ) h = eps) ∧
    Said L₁ (k + maskOf g 0 0) (fun h => shareOf g (maskAt (some ξ) ((minds L).meanings h)) 0 0 0) mu) ?_ ?_
  · rw [Option.toList_some, List.mapM_cons]
    exact hp_then (hp_round covered fine ok (b := 0) (v := fun h _ => shareOf g (maskAt (some ξ) ((minds L).meanings h)) 0 0 0) ⟨.refl going, rfl⟩
      (fun i h => h) rfl) fun q _ _ h => hp_pure ⟨h.1, h.2.2.1, _, q.2.val 0, drawn_ne h.2.1.2, by simp [productOf.V], by simp,
        fun x => by simp [Mind.eps, h.2.2.2.2.1], h.2.2.2.2.2 0 one_pos⟩
  rintro start s₁ (L₁ : Ledger) ⟨g₁, t₁, mu, eps, ne, he, hmu, heps, first⟩
  refine hp_then (hp_each (fun l s' L' => Gains s s' 0 ∧ Talk L L' (Used (l.length + 1)) ∧ Follows L₁ L' ⊤ ∧ (∀ h, (minds L').eps (some ξ) h = eps) ∧
    ∀ a < l.length, (l[a]!.1.shape = [g.at' a + 0] ∧ l[a]!.2.size = 1 ∧ l[a]!.2.Drawn) ∧
      (∀ h, (minds L').get "next" 1 h [a + 1] = l[a]!.2.val 0) ∧ ∀ i < g.at' a, Said L' (k + maskOf g (a + 1) i)
        ((minds L).entry g ss (some ξ) · eps (upToRound a (l[·]!.2.val 0)) a i) (l[a]!.1 [i])) ⟨g₁, t₁, .refl t₁.1.going, heps, nofun⟩ ?_) ?_
  · rintro l s₂ L₂ lt ⟨g₂, t₂, le, heps, old⟩
    rw [List.length_range] at lt; rw [show (List.range g.rounds)[l.length]! = l.length by simp [lt]]
    refine hp_mono (hp_round covered g₂.fine ok (v := fun h => (minds L).entry g ss (some ξ) h eps (upToRound l.length (l[·]!.2.val 0)) l.length) t₂
      (fun i h => by simpa [isEntry, Nat.succ_le_of_lt lt] using h) ?_) ?_
    · refine congrArg (minds L₂).say (funext₂ fun h _ => ?_)
      rw [(quiet_eq t₂.2).1, heps]
      exact congrArg ((minds L).entry g ss (some ξ) h eps · _ _) (funext fun b => if_ctx_congr .rfl (fun x => (old b x).2.1 h) fun _ => rfl)
    rintro q _ (L₃ : Ledger) ⟨g₃, shape, t₃, le', heard, val⟩
    refine ⟨gains_trans g₂ g₃ (by simp), by simpa using t₃, le.trans le', fun h => ?_, fun a m => ?_⟩
    · simp [← heps h, Mind.eps, heard]
    · have : upToRound a ((l ++ [q])[·]!.2.val 0) = upToRound a (l[·]!.2.val 0) :=
        funext fun b => if_ctx_congr .rfl (fun x => by beta_reduce; rw [snoc_old (by simp at m; omega)]) fun _ => rfl
      rw [this]
      rcases (by simpa using m : a ≤ l.length).lt_or_eq with x | rfl
      · rw [snoc_old x]; exact ⟨(old a x).1, fun h => by rw [heard, update_of_ne (by simp; omega), (old a x).2.1], fun i p => ((old a x).2.2 i p).mono le'⟩
      · rw [snoc_new]; exact ⟨shape, fun h => by rw [heard, update_self], val⟩
  rintro l s₂ (L₂ : Ledger) ⟨len, g₂, t₂, le₂, -, all⟩
  rw [List.length_range] at len; rw [len] at all t₂
  have zip := List.zip_unzip l
  have fst (a : ℕ) : l.unzip.1[a]! = l[a]!.1 := by by_cases h : a < l.length <;> simp [h]; rfl
  have snd a (h : a < g.rounds) : pointOf l.unzip.2 a = l[a]!.2.val 0 := by simp [pointOf, len, h]
  have hr : l.unzip.2.length = g.rounds := by simpa using len
  have coins : ∀ k ∈ l.unzip.2, k.size = 1 ∧ k.Drawn := fun k m => by
    obtain ⟨a, h, rfl⟩ := List.getElem_of_mem m; simpa [show a < l.length by omega] using (all a (by omega)).1.2
  have shapes : l.unzip.1.map (·.shape) = (List.range g.rounds).map fun a => [g.at' a + 0] :=
    List.ext_getElem (by simp [len]) fun a h _ => by simp at h; simpa [h] using (all a (by omega)).1.1
  rw [zip]; generalize l.unzip.1 = hs at *; generalize l.unzip.2 = r at *
  refine hp_bind (hp_wp ((gives_number _).wp fun sent e => hp_bind (hp_wp (wp_divideBy ?_))))
  have inv : productOf.V (start.map (·.2) ++ r) = eps * ∏ a ∈ range g.rounds, pointOf r a := by
    rw [productOf.V, List.map_append, List.prod_append, ← productOf.V, ← productOf.V, he, productOf_eq, hr]
  replace e : sent [] = -claimed g (pointOf r) mu fun a i => hs[a]! [i] := by
    rw [e, hmu, productOf_eq, hr, claimed, neg_add, sub_eq_add_neg, sum_mapIdx, len]
    refine congrArg (_ + -·) (sum_congr rfl fun a m => ?_)
    have := pos a (mem_range.1 m)
    rw [sum_mapIdx, List.length_cons, List.length_range', Nat.sub_add_cancel this, productOf_drop, hr, fst, snd a (mem_range.1 m)]
    refine sum_congr rfl fun i m => ?_
    have := mem_range.1 m
    cases i <;> simp [sentAt, exponent]
    rename_i i; simp [show i < g.at' a - 1 by omega, add_comm 2, add_assoc]
  rw [inv, mul_inv, he, e, mul_right_comm eps⁻¹ _ eps, inv_mul_cancel₀ ne, one_mul]
  refine hp_bind (hp_of (wp_addKnown g₂.fine) fun _ s₃ g₃ => hp_bind (hp_of (P := fun _ s₄ => (∀ m ∈ (some ξ), s₄.Fixed m.key) ∧
    Gains s₃ s₄ fun μ => eps⁻¹ * (∏ a ∈ range g.rounds, pointOf r a)⁻¹ * claimed g (pointOf r) (shareOf g (maskAt (some ξ) μ) 0 0 0)
      fun a i => shareOf g (maskAt (some ξ) μ) (a + 1) (exponent i) (pointOf r)) ?_ ?_))
  ·   have l := linearT ξ rfl
      rw [Option.toList_some, List.forIn_cons]
      refine wp_bind (wp_gives (gives_weights g hr pos) fun W hW => wp_gives (gives_ranking g) fun R hR => wp_bind (wp_mono (wp_claim g₃.fine
        ⟨by simp [l.map_add, mul_add, sum_add_distrib], by simp [l.map_smul, mul_left_comm, mul_sum]⟩) fun _ _ h => wp_pure (wp_pure
        ⟨by simpa using h.2, gains_trans h.1 (gains_refl h.1.fine) fun μ => ?_⟩)))
      rw [sum_congr rfl fun j a => sum_congr rfl fun t b => by rw [hW j (mem_range.1 a), hR j (mem_range.1 a) t (mem_range.1 b)]]
      simp only [shareOf, claimed_sum, mul_sum, mul_assoc, claimed_mul, Pi.zero_apply, add_zero]; rfl
  rintro _ s₄ ⟨fixed, g₄⟩
  refine hp_bind (hp_ghost ?_)
  extract_lets jp
  have t₃ := t₂.think (f := Mind.maskedValues g ss (some ξ) r) (Mind.quiet_set ..)
  have le₃ := Follows.thought (K := ⊤) t₂.1.going (Mind.maskedValues g ss (some ξ) r)
  suffices h : ∀ (v : LeafV) s₅ L₅, Gains s₄ s₅ 0 → Talk L L₅ (Used (g.rounds + 2)) → Follows L₂ L₅ ⊤ → (∀ u < padsOf.V ss,
      Said L₅ (k + maskOf g (g.rounds + 1) u) ((minds L).padded g ss (some ξ) · (pointOf r) u) (v [u])) → hp A (jp v) s₅ L₅ _ by
    refine hp_ite (fun _ => h _ _ _ (gains_refl g₄.fine) ⟨t₃.1.mono fun _ ⟨b, x, y⟩ => ⟨b, by omega, y⟩, t₃.2⟩ le₃ (by omega)) fun _ => ?_
    refine hp_bind (hp_then (hp_line covered ok (v := fun h => (minds L).padded g ss (some ξ) h (pointOf r)) t₃ (fun i h => by simpa [isEntry] using h)
      fun h l => by simp [Mind.maskedValues, Mind.next, Mind.say, Mind.set, (quiet_eq t₂.2).2]) ?_)
    rintro v _ L₅ ⟨-, rfl, t, le, -, val⟩
    exact hp_bind (hp_wp (wp_toss (hp_pure (h v _ _ (gains_at (gains_at (gains_refl g₄.fine))) t (le₃.trans le) val))))
  intro v s₅ L₅ g₅ t₅ le₅ val
  refine hp_bind (hp_of (wp_mapM (fun _ _ s' => s₅ = s') rfl fun _ _ _ _ _ _ e => wp_strings_all fun _ _ => e) ?_)
  rintro etas _ rfl
  let δ (μ n) (y : Reduced.V) := if Summand.masked.V ss[n]! then (∏ a ∈ range r.length, pointOf r a)⁻¹ * ss[n]!.product (pointOf r) r.length
    (fun i => v [padsOf.V (ss.take n) + i]) + ∑ i ∈ range ss[n]!.unknown.length, y.coefs[i]! * ((pointOf r (r.length - 1) ^ 2 - pointOf r (r.length - 1)) *
      maskAt (some ξ) μ (g.masks + (padsOf.V (ss.take n) + i)) - v [padsOf.V (ss.take n) + i]) else 0
  refine hp_bind (hp_of (wp_each (fun ys s' => (∀ n < ys.length, IsReduced ss[n]! r ys[n]!) ∧ Gains s₅ s' (fun μ => ∑ n ∈ range ys.length, δ μ n ys[n]!))
    ⟨nofun, gains_refl g₅.fine⟩ ?_) ?_)
  · rintro ys s₆ lt ⟨left, g₆⟩
    rw [List.length_zipIdx] at lt; rw [show ss.zipIdx[ys.length]! = (ss[ys.length]!, ys.length) by simp [lt], ← hr]
    exact wp_mono (wp_reduce g₆.fine linearT (hr ▸ within _ (by simp [lt])) (by omega))
      fun y _ h => ⟨forall_snoc (p := fun n => IsReduced ss[n]! r) left h.1, gains_trans g₆ h.2.1 fun μ => sum_snoc ..⟩
  rintro ys s₆ ⟨n, left, g₆⟩
  rw [List.length_zipIdx] at n; rw [n] at left g₆
  refine hp_pure (Q := fun (out : Outcome.V) s' L' => _) ⟨eps, ne, ⟨⟨hr, coins⟩, shapes, List.forall₂_iff_get.2 ⟨n.symm, fun a h h' => by simpa [h, h'] using left a h⟩⟩,
    ⟨pos, some', ok⟩, t₅, mu, (v [·]),
    gains_trans (gains_trans (gains_trans g₂ g₃ fun _ => rfl) (gains_trans g₄ g₅ fun _ => rfl) fun _ => rfl) g₆ fun μ => ?_,
    first.mono (le₂.trans le₅), val, fun a m i lt => ?_⟩
  · simp only [gained, sum_filter, claimed_sub, δ, hr, Pi.zero_apply]; ring
  · dsimp only; rw [fst, show upToRound a (pointOf r) = upToRound a (l[·]!.2.val 0) from
      funext fun b => if_ctx_congr .rfl (fun x => snd b (by omega)) fun _ => rfl]
    exact ((all a m).2.2 i lt).mono le₅
end Readable.Direct.Thd.Sumcheck
