-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of fingerprints and of the binary end's sheet. -/
import Direct.FingerprintFacts
import Direct.BinaryEndTest
import Direct.HonestTake
import Direct.HonestBits
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting] {A : Aim} {o o' : Oracles.V} {s s' : State} {L L' : Ledger} {sheet : Sheet} {f : Fingerprint.V}
local notation "c" => Setting.parameters.cards

theorem ofBitsW_congr {n} {a b : ℕ → F} (h : ∀ j < n, a j = b j) : ofBitsW n a = ofBitsW n b := sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]
theorem trueN_congr {ts} {θ η : Tabs F} (h : ∀ t ∈ ts, θ t.id = η t.id) (k) : trueN ts c k θ = trueN ts c k η :=
  print_congr fun t m _ _ _ _ _ _ _ _ _ _ => ofBitsW_congr fun _ _ => congrFun (h t m) _
theorem shown_congr {θ η : Tabs F} {id} (h : θ id = η id) : f.shown θ id = f.shown η id := by
  unfold Fingerprint.V.shown
  cases e : f.tables.find? _ with
  | none => exact h
  | some t => have := List.find?_some e; obtain rfl := (of_decide_eq_true this).1; simp only [Option.elim, Slab.entry, show θ t.slab.id = η t.slab.id from h]
theorem trueT_congr {spelled : List Spelled.V} {odd : List (SecretV × LeafV)} {μ ν}
    (a : ∀ x ∈ spelled, ∀ card < c, ∀ i < x.count, ∀ j < 128, x.bits.at μ 1 [card, i, j] = x.bits.at ν 1 [card, i, j])
    (b : ∀ q ∈ odd, ∀ j < 128, q.1.numbered μ 0 j = q.1.numbered ν 0 j) : trueT (elements spelled odd μ) = trueT (elements spelled odd ν) := by
  rw [trueT, trueT, elements_sum, elements_sum]
  exact congrArg₂ _ (congrArg _ (List.map_congr_left fun x m => sum_congr rfl fun _ u => sum_congr rfl fun _ v =>
    congrArg _ (ofBitsW_congr (a x m _ (mem_range.1 u) _ (mem_range.1 v))))) (congrArg _ (List.map_congr_left fun q m => congrArg _ (ofBitsW_congr (b q m))))
theorem tables_after (a : o.After s L o' s' L') : L'.mind.tables = L.mind.tables := by
  unfold Mind.tables; rw [a.registers _ (by decide)]
theorem numbered_inside (dvd : c ∣ 128) {j} (hj : j < 128) : j / (128 / c) < c ∧ j % (128 / c) < 128 / c :=
  have : j < c * (128 / c) := by rwa [Nat.mul_div_cancel' dvd]
  ⟨Nat.div_lt_of_lt_mul (mul_comm c _ ▸ this), Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => by simp [e] at this)⟩

/-- The coefficients of P are laid. -/
theorem hp_polynomial {β Q Y X} {k : SecretV → StateT Oracles.V V β} {P : Mind → Hid → Bivariate} (sure : o.Sure s L) (settled : L.Settled (P L.mind))
    (go : ∀ x o' s' L', Went o s L o' s' L' 0 0 → Gentle o s L o' s' L' → o' = { o with sheets := o'.sheets } → x.Reads → Even x.key →
      (∀ h (D : Decoding) μ, L'.Allows h D μ → ∀ a < Y, ∀ b < X, x.at μ 1 [a, b] = ((P L.mind h).co a b : F)) → hp A (k x) (o', s') L' Q) :
    hp A (StateT.lift (V.ghost fun m => m.sayWhole X (P m)) >>= fun _ => Sheet.addPolynomial.V sheet Y X >>= k) (o, s) L Q := by
  let _ := A.judge
  obtain ⟨sure, after, frame, light⟩ := sure_keeps (f := fun m => m.sayWhole X (P m)) sure fun _ a _ => Mind.get_set_ne a
  delta Sheet.addPolynomial.V; simp only [bind_assoc, pure_bind]
  refine hp_bind (hp_lift (hp_ghost (hp_bind ((serves_addShared fun i _ h h' e => ?_).use sure ?_))))
  · simp only [Ledger.think, Mind.sayWhole, Mind.next_say, settled h h' { e with }]
  rintro x o' s' L' two ⟨same, gentle, plain, even, shape, has⟩
  refine go _ _ _ _ ((went_ledger ⟨sure, after, frame⟩).trans two) (Gentle.trans ⟨light, fun _ => id, Mind.get_set_ne (by decide)⟩ gentle) same
    ((SecretV.reads_of_id plain).part ..) even fun h D μ u a ha b hb => ?_
  have := has h D μ u [X * a + b] (shape ▸ .cons (by nlinarith) .nil)
  simp only [Ledger.think, Mind.sayWhole, Mind.next_say, List.getElem!_cons_zero, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hb, add_zero] at this
  rw [← this]
  delta Secret.part.V Secret.view.V digits.V
  simp [SecretV.at, shape]

def _root_.Readable.Fingerprint.V.Settled (f : Fingerprint.V) (L : Ledger) : Prop := ∀ t ∈ f.tables, L.Settled (L.mind.get "table" t.toTable.id)
/-- After step 2: the honest numbers are laid. -/
structure _root_.Readable.Fingerprint.V.Held (f : Fingerprint.V) (L : Ledger) : Prop where
  (room : f.Roomed) (odd : f.parities.shape = [c, 128 / c, 1] ∧ ∃ v, L.Settled v ∧ L.Has f.parities v)
  laid : ∀ h (D : Decoding) μ, L.Allows h D μ → f.Laid μ (f.shown (L.mind.tables h))
theorem _root_.Readable.Fingerprint.V.Held.after (h : f.Held L) (a : o.After s L o' s' L') : f.Held L' :=
  ⟨h.room, h.odd.imp_right (.imp fun _ v => ⟨v.1.mono a.le, v.2.after a⟩), fun g D μ u => tables_after a ▸ h.laid g D μ (a.allows g D μ u).1⟩
theorem serves_layNumbers (settled : f.Settled L) :
    Serves A (Fingerprint.layNumbers.V f sheet) o s L 0 0 fun f' o' s' L' => f' = { f with N := f'.N, parities := f'.parities, halves := f'.halves } ∧
      f'.Held L' ∧ Gentle o s L o' s' L' ∧ o' = { o with sheets := o'.sheets, bounded := o'.bounded } ∧ ∃ y, y ∈ o'.sheets[sheet.number]? := by
  let _ := A.judge
  refine serves_of fun sure => ?_
  let low (P : Bivariate) (l : List ℕ) : F := digitOfReduced 6 384 P (128 / c * l[0]! + l[1]!) l[2]!
  let half (P : Bivariate) (l : List ℕ) : F := halfOfReduced 6 384 P (128 / c * l[0]! + l[1]!)
  have known : L.Settled (L.mind.N f) := fun h h' e => trueN_congr (List.forall_mem_map.2 fun t m => shown_congr (settled t m h h' e)) _
  have same {o' s' L'} (a : o.After s L o' s' L') : L'.mind.N f = L.mind.N f := by unfold Mind.N; rw [tables_after a]
  have wide : f.width = reducedWidth 6 384 (128 ^ 5 * 32 * c * (f.tables.map fun t => Table.places.V t.toTable * Table.rows.V t.toTable).sum) := by
    rw [Fingerprint.V.width, Fingerprint.V.slabs, List.map_map]; rfl
  delta Fingerprint.layNumbers.V
  refine hp_bind (hp_lift (hp_pure (hp_bind (hp_lift (hp_wp (wp_require fun sizes => ?_))))))
  rw [← wide] at sizes ⊢
  obtain ⟨dvd, pos, narrow⟩ := of_decide_eq_true sizes
  refine hp_polynomial sure known fun N o₁ s₁ L₁ r₁ g₁ e₁ reads even isN => ?_
  by_cases valid : sheet.number < o₁.sheets.size; swap
  · delta Sheet.add.V Sheet.state.V; hp_step; exact absurd (of_decide_eq_true ‹_›) valid
  refine hp_add_fill (v := fun h => low (L.mind.N f h)) r₁.sure (fun _ => by rw [← same r₁.after]; rfl)
    (fun l _ => ((known.mono r₁.after.le).map (low · l)).but) fun π o₂ w₂ g₂ e₂ picks even₂ _ _ ⟨shape, stops⟩ isπ => ?_
  have r₂ := r₁.trans w₂
  generalize L₁.think _ = L₂ at *
  refine hp_add_fill (v := fun h => half (L.mind.N f h)) r₂.sure (fun _ => by rw [← same r₂.after]; rfl)
    (fun l _ => ((known.mono r₂.after.le).map (half · l)).but) fun x o₃ w₃ g₃ e₃ picks' even₃ named _ ⟨shape', _⟩ isx => ?_
  have r₃ := r₂.trans w₃; have a₃ := w₃.after
  generalize L₂.think _ = L₃ at *
  refine hp_bind ((serves_bound picks'.linear even₃ named isx ((known.mono r₃.after.le).map half) fun h _ l _ => ?_).use r₃.sure ?_)
  · have a := Fingerprint.V.half_lt (f := f) (θ := f.shown (L.mind.tables h)) (128 / c * l[0]! + l[1]!)
    refine ⟨(halfOfReduced 6 384 (L.mind.N f h) (128 / c * l[0]! + l[1]!) : ℕ), le_trans (neg_nonpos.2 (by positivity)) (Nat.cast_nonneg _), ?_, by simp [half]⟩
    obtain ⟨w, e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [e, Nat.succ_sub_one] at a ⊢
    rw [pow_succ, mul_two, add_sub_cancel_right]; exact_mod_cast a
  rintro _ o₄ _ _ w₄ ⟨rfl, rfl, e₄⟩
  refine hp_pure ⟨r₃.trans w₄, rfl, ⟨⟨⟨reads, ⟨picks, stops⟩, picks'⟩, ⟨even, even₂, even₃⟩, shape', narrow⟩,
      ⟨shape, _, (known.mono r₃.after.le).map low, isπ.after a₃⟩, fun h D μ u => ?_⟩,
    ((g₁.trans g₂).trans g₃).trans ⟨by rw [e₄]; exact fun _ => id, fun _ => id, rfl⟩, by rw [e₄, e₃, e₂, e₁],
    (((w₂.trans w₃).trans w₄).after.sheets _ _ (Array.getElem?_eq_getElem valid)).imp fun _ => And.left⟩
  rw [tables_after r₃.after]
  refine ⟨isN h D μ ((w₂.trans w₃).after.allows _ _ _ u).1, fun j hj => ?_⟩
  have inside : InBox [j / (128 / c), j % (128 / c), 0] [c, 128 / c, 1] :=
    .cons (numbered_inside dvd hj).1 (.cons (numbered_inside dvd hj).2 (.cons one_pos .nil))
  exact ⟨(isπ.after a₃ h D μ u _ (shape ▸ inside)).trans (by simp [low, Nat.div_add_mod]; rfl), (isx h D μ u _ (shape' ▸ inside)).trans (by simp [half, Nat.div_add_mod]; rfl)⟩

theorem serves_wordClaims {w : Words} {θ : Hid → Tabs F} (sized : f.Sized) (reads : f.Reads) (flat : ∀ t ∈ f.slabs, t.J2 = 1 ∧ w.width = t.rows * 32)
    (right : ∀ h (D : Decoding) μ, L.Allows h D μ → L.valid h → f.Tested μ (θ h) ∧ ∀ t ∈ f.slabs, ∀ card < c, ∀ j1 < t.J1, ∀ a < t.A, ∀ row < t.rows,
      ∀ lane < 32, t.entry (θ h) card j1 a 0 row lane = μ w.key [card, t.A * j1 + a, 32 * row + lane]) :
    Serves A (Fingerprint.wordClaims.V f w) o s L 0 0 fun _ o' s' L' => L' = L ∧ (∃ δ, Gains s s' δ) ∧ o' = { o with words := o'.words } := by
  let _ := A.judge
  intro sure
  obtain ⟨_, _, fine⟩ := sure.shape
  delta Fingerprint.wordClaims.V
  refine hp_bind (hp_lift (hp_of (@Fingerprint.V.wp_test _ _ _ 0 0 A.judge fine.state.1 sized reads 0 _) ?_))
  rintro out s₁ ⟨-, tables, shape, δ, g, -, honest⟩
  obtain ⟨sure₁, after₁, frame₁, -⟩ := sure_gains sure g
  refine hp_then (hp_for (fun done p L' => L' = L ∧ p.2 = s₁ ∧ p.1 = { o with words := p.1.words } ∧ p.1.Sure s₁ L ∧ o.After s L p.1 s₁ L ∧ o.Frame L p.1 s₁ L ∧
    ∀ h (D : Decoding) μ, L.Allows h D μ → L.valid h → ∀ r, o.Holds μ s₁ (r + (done.map (Owed.value · (θ h))).sum) → p.1.Holds μ s₁ r)
    ⟨rfl, rfl, rfl, sure₁, after₁, frame₁, fun _ _ _ _ _ _ u => by simpa using u⟩ ?_) ?_
  · rintro done x rest ⟨o₂, _⟩ _ e ⟨rfl, rfl, same, sure₂, after₂, frame₂, holds⟩
    have m : x ∈ out := by simp [e]
    obtain ⟨t, mt, et⟩ := List.mem_map.1 (show x.1 ∈ f.tables.map (·.toTable) from tables ▸ List.mem_map_of_mem m)
    have ms : t.slab ∈ f.slabs := List.mem_map_of_mem mt
    refine hp_then (Exact.serves (fun [Judge] => exact_claimWords (onCard := none) (fun _ => by simp [shape x m]) nofun rfl) (fun _ _ _ u => ⟨by rw [u.2.2], by rw [u.1]⟩) sure₂) ?_
    rintro _ ⟨o₃, _⟩ _ ⟨sure₃, after₃, frame₃, ⟨rfl, -, rfl, -, same₃⟩, holds₃⟩
    refine hp_pure ⟨rfl, rfl, rfl, by dsimp only at same same₃ ⊢; rw [same₃, same], sure₃, after_trans after₂ after₃, frame_trans after₂ after₃ frame₂ frame₃,
      fun h D μ u v r k => ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_comm (List.sum _), ← add_assoc] at k
    have := holds₃ h D μ u v r (by
      convert holds h D μ u v _ k using 2
      have := t.slab.weigh_words (flat _ ms).1 x.2.1 (x.2.2.1 [·]) (x.2.2.2.1 [·]) (x.2.2.2.2 [·]) (X := (μ w.key [·, ·, ·])) ((right h D μ u v).2 _ ms)
      rw [(flat _ ms).2, Owed.value, ← et]
      refine Eq.trans ?_ this
      simp only [onFirst, onNone, Option.elim, mul_one]; rfl)
    simpa using this
  rintro _ ⟨o₂, _⟩ _ ⟨rfl, rfl, same, sure₂, after₂, frame₂, holds⟩
  refine hp_pure ⟨sure₂, after₂, frame₂, ⟨rfl, ⟨_, g⟩, same⟩, fun h D μ u v r k => holds h D μ u v _ ((holds_gains (sure.fine h D μ u).1 g).2 ?_)⟩
  rwa [add_assoc, add_comm _ (δ μ), honest μ _ (right h D μ u v).1, add_zero]
end Readable.Direct
