-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A stage with exact constraints and houses, for soundness. -/
import Floats.ExactStage
import Mixed.Advised
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Ho
open Stand List
attribute [local instance] strictWalk
variable [Setting] [Unclassed] {lo : ℕ → Prop} {K : ℕ → Prop} {σ : Sides} {γ : Ghost} {s : Floats.V} {l : Lodging.V} {d : Descent.V} {w : All}
local notation "c" => cardCount
omit [Setting] in
theorem ite_unit' {m} [Monad m] [LawfulMonad m] {β} {p} [Decidable p] {a : m Unit} {b : m β} :
    (if p then a >>= fun _ => b else b) = (if p then a else pure ()) >>= fun _ => b := by split <;> simp
theorem _root_.Readable.Direct.Goes.wp' {β} {m : FV β} {P Q} {s : Floats.V × Lodging.V} (h : Goes m d w P) (g : ∀ b d' w', P b d' w' → Q b (s, d', w')) :
    wp (StateT.lift m : LV β) (s, d, w) Q := wp_lift (wp_state.2 (wp_mono h fun _ _ => g _ _ _))
structure Rested (l : Lodging.V) (σ : Sides) (lo : ℕ → Prop) (γ : Ghost) (s : Floats.V) (d : Descent.V) (w : All) (x : Due.V) (ref : Tabs F) (Ω : Hashes) (D : Duty)
    (y : List Copy.V × (List OwnCheck.V × Option (LateClaim.V × Cells)) × Sheet × List SecretV) (p : (Floats.V × Lodging.V) × Descent.V × All) (γ' : Ghost) : Prop where
  (same : p.2.1.commitments = d.commitments) (rest : AtRest lo (fun i => x.stays i ∨ (d.commitments i).isSome) γ' p.1.1 p.2.1 p.2.2)
  (crossed : Crossed lo γ w x.closing (rooting l x.closing x.laid) ref Ω γ' p.2.2) (lodged : LodgedIn σ p.1.2 γ' p.2.2) (after : l.After p.1.2)
  (unlet : Unlet p.1.2 p.1.1 p.2.2.2.s.count) (copies : y.1 = p.1.2.returned p.2.2.1) (sources : ∀ k ∈ y.1, ∀ t ∈ k.source, t ∈ x.closing)
  carried : ∀ z ∈ p.1.1.carried, (z ∈ s.carried ∨ z.x ∈ x.named) ∧ ∀ t ∈ x.closing, t.id ∉ z.x.reads
  late : ∀ z ∈ y.2.1.2, D.Post z.1.rest ∧ ∀ n ∈ z.1.rest.last D.more, p.2.2.2.s.Fixed (Number.words.V n c).key
theorem wide (h : AtRest lo K γ s d w) (lodged : LodgedIn σ l γ w) (far : Distant) {x : Due.V} {ref after named lead D riders v r}
    (R : Refs K γ w x.closing x.laid ref) (fine : Due.V.Fine { x with copies := [] } lo d w) (copies : x.copies ⊆ (l.returned w.1).map (·.whole.id))
    (fits : l.Fits lo x.closing) (sub : weightsOf x.named ⊆ weightsOf named) (bits : ∀ Ω i, x.stays i → ∀ l, Bit (ref Ω i l)) (lasting : Lasting riders v γ.μ w.2.s)
    (returns : ∀ y ∈ Lead.V.returns lead, w.2.s.Fixed (Number.words.V y cardCount).key) (E : _ → Meanings → State → Prop) (G : _ → Tabs F → Meanings → Prop)
    (inner : ∀ γ₁ w₁ A, w.2.Past γ.μ γ.Ω γ₁.μ γ₁.Ω w₁.2 → Astride (v + r) γ₁ w₁ d A d w₁ → Goes after d w₁ fun b d' w' =>
      ∃ γ₂, γ₁.Later w₁ γ₂ w' ∧ d.Near d' ∧ E b γ₂.μ w'.2.s ∧ Astride (v + r) γ₂ w' d' (A ∧ G b γ₁.θ γ₂.μ) d' w') (does : lead.Does D) :
    wp (exactPlain.V x after lead []) (({ s with riders }, l), d, w) fun y p => ∃ γ' Ω μ s₂, Rested l σ lo γ s d w x (ref Ω) Ω D y p γ' ∧
      E y.2.1.1 μ s₂ ∧ Keeps μ s₂ γ'.μ p.2.2.2.s ∧ let Θ := up named γ'.θ
      (γ'.Holds p.2.2 (p.2.1.owed γ'.θ + (r + y.2.1.2.elim 0 fun z => z.1.pending z.2 γ'.θ)) → l.Spelled σ γ'.θ → Limbed named γ'.θ → p.1.1.Owes Θ γ'.μ →
        (∀ z ∈ y.2.1.2, (∀ n ∈ z.1.rest.last D.more, n.Ranged γ'.μ) ∧ D.Owed z.1.rest Θ (z.1.rest.at γ'.θ) (numbersOf γ'.μ)) →
        Back l γ (d.owed γ.θ + (v + r)) w x.closing (ref Ω) γ'.θ ∧ (∀ a ∈ x.rules, a.Zero γ'.θ) ∧ (∀ a ∈ x.exact, ∀ η, InRange η → a.val Θ η = 0) ∧
        G y.2.1.1 γ'.θ μ ∧ s.Owes Θ γ.μ ∧ (y.2.1.2.isSome → (∀ n ∈ lead.returns, n.Ranged γ.μ) ∧ ∀ g ∈ D.gaps, g Θ (numbersOf γ.μ) = 0)) := by
  unfold exactPlain.V
  refine wp_bind (wp_get ?_)
  simp only [partition_eq_filter_filter]; rw [← ite_apply' (m := LV)]
  generalize e : filter _ s.carried = returned; generalize e' : filter _ s.carried = carried
  have parts : returned ++ carried ~ s.carried := e ▸ e' ▸ filter_append_perm ..; clear e e'
  refine wp_then (P := fun masks p => ∃ n, p = (({ s with riders }, l), d, w.more w.2.d.links n) ∧ w.2.s.count ≤ n ∧ (masks = none → x.exact = [] ∧ returned = []) ∧
    ∀ m ∈ masks.toList, Masking m ∧ m.Plain ∧ m.hashed ∧ m.id ∈ Set.Ico w.2.s.count n) (wp_ite (fun u => wp_pure ⟨_, rfl, le_rfl, fun _ => by simpa using u.imp_right And.left,
      forall_mem_nil _⟩) fun _ => wp_map (wp_lift (wp_lift (wp_fromP ?_)))) ?_
  · refine wp_bind (wp_pure (wp_bind (wp_fresh fun i le => ?_))); wp_steps
    exact ⟨_, rfl, le.trans i.le_succ, nofun, forall_mem_singleton.2 ⟨⟨rfl, rfl, by simp [Table.rows.V, roundUp, ceilDiv]⟩, ⟨rfl, (· rfl |>.elim), four_pos, by simp⟩, rfl, le, i.lt_succ_self⟩⟩
  rintro masks _ ⟨n, rfl, le, none, masking⟩
  obtain ⟨h₀, l₀, k₀⟩ := h.more le h.fine.low.d.1 (Subset.refl _)
  let ref' Ω : Tabs F := fun i => if i < w.2.s.count then ref Ω i else masks.elim 0 (·.under Ω)
  have same Ω i (u : i ≺ γ.base) : ref' Ω i = ref Ω i := if_pos (u.trans_le h.fine.base)
  have apart m (u : m ∈ masks.toList) : ¬m.id ≺ γ.base := fun v => (v.trans_le h.fine.base).not_ge (masking m u).2.2.2.1
  refine wp_bind (wp_get (wp_then (P := fun _ p => ∃ waits, p = (({ s with riders }, { l with waits }), d, w.more w.2.d.links n))
    (wp_either (fun _ => wp_pure ⟨_, rfl⟩) fun _ => wp_modifyGet ⟨_, rfl⟩) ?_))
  rintro - _ ⟨waits, rfl⟩
  have L₀ := lodged_more (links := w.2.d.links) lodged le
  refine wp_then (wp_beginAdvised (l := { l with waits }) (ref := ref') (r := v + r) h₀ { L₀ with keys := { L₀.keys with } } ⟨forall_mem_append.2
    ⟨fun t m => (R.plain t m).imp_right (.imp_left .inl), fun t m => let ⟨_, a, b, u⟩ := masking t m; ⟨a, .inr u, fun _ => b⟩⟩,
    forall_mem_append.2 ⟨R.laid, fun t m => (masking t m).2.1.paged⟩, fun Ω a => ⟨forall_mem_append.2 ⟨fun t m => ?_, fun t m => ?_⟩,
      fun i k => (same _ _ (h.low i (h.hard i k))).trans ((R.refs Ω a).2 i k)⟩⟩
    (fun i u => let ⟨t, m, e⟩ := fits.keys i u; ⟨(e ▸ (R.plain t m).2.1.trans_le h.fine.base).trans_le le, .inl ⟨t, mem_append_left _ m, e⟩⟩)
    (forall_mem_append.2 ⟨fun t m k u => fits.coded t m (h.hard _ k) u ((R.plain t m).2.2 k), fun t m k => (apart t m (h.low _ (h.hard _ k))).elim⟩)) ?_
  · simpa only [Table.V.Refers, Table.V.Columns, Slab.entry, Table.V.slab, same _ _ (R.plain t m).2.1] using (R.refs Ω a).1 t m
  · refine (if_pos (masking t m).2.2.1).mpr ((if_neg (masking t m).2.2.2.1.not_gt).trans ?_); rw [Option.mem_toList.1 m]; rfl
  rintro ⟨stage, ripe⟩ ⟨_, d₁, w₁⟩ ⟨waiting, γ₁, made, rfl, rfl : d₁ = _, ⟨p₁, laid, refs⟩, f₁, begun, base, paged, unlet, -, kinds, back⟩
  set l₁ : Lodging.V := { l with houses := made ++ l.houses, waits }
  replace p₁ := l₀.past.trans p₁
  replace refs i (u : lo i) : γ₁.ref i = ref γ₁.Ω i ∧ ((∀ t ∈ x.closing, t.id ≠ i) → γ₁.θ i = ref γ₁.Ω i) := same _ _ (h.low i u) ▸
    (refs i u).imp_right fun k a => k (forall_mem_append.2 ⟨a, fun t m e => apart t m (e ▸ h.low i u)⟩)
  have stay i (u) : γ₁.θ i = ref γ₁.Ω i := (refs i (fine.stays i u).1).2 (fine.stays i u).2
  refine wp_bind ((inner γ₁ w₁ _ p₁ ⟨.refl, h.terms, fun n q m => ?_, by rw [Descent.V.readings, h.alone]; exact .start f₁ back⟩).wp' ?_)
  · have u := Option.isSome_of_mem m
    rw [stay n (.inr u), (R.refs _ fun t m => (p₁.hashed t m).2).2 n (h.weights n u)]; exact (h.served n q m).past p₁
  rintro b d₂ w₂ ⟨γ₂, l₂, near, told, I⟩
  have e₂ := l₂.same.1; have p₂ := p₁.trans l₂.low.past; let Θ := up named γ₁.θ
  set A := Back _ _ _ _ (_ ++ _) _ _
  let Mid (z : Option (LateClaim.V × Cells)) (p : (Floats.V × Lodging.V) × Descent.V × All) := ∃ γ₃ now newest new,
    p.1 = ({ s with carried := now, newest, waiting, gathered := [], riders := riders ++ new }, l₁) ∧ γ₂.Later w₂ γ₃ p.2.2 ∧ γ₃.Fine p.2.2 ∧
    d₂.Near p.2.1 ∧ p.2.1.Fine ∧ p.2.1.shared = [] ∧ (∀ x ∈ newest, x.Made ∧ KL.largePrime x.modulus) ∧ Ridden new p.2.2.2.s ∧
    (∀ y ∈ now, (y ∈ s.carried ∨ y.x ∈ x.named) ∧ y.Fine ∧ p.2.2.2.s.Fixed (Number.words.V y.number c).key) ∧
    (∀ y ∈ z, D.Post y.1.rest ∧ ∀ n ∈ y.1.rest.last D.more, p.2.2.2.s.Fixed (Number.words.V n c).key) ∧
    (γ₃.Holds p.2.2 (p.2.1.owed γ₁.θ + (v + r + riding new γ₁.θ γ₃.μ + z.elim 0 fun z => z.1.pending z.2 γ₁.θ)) →
      ((A ∧ G b γ₁.θ γ₂.μ) ∧ ∀ a ∈ x.rules, a.Zero γ₁.θ) ∧ ∀ μ t, Keeps γ₃.μ p.2.2.2.s μ t → Limbed named γ₁.θ → p.1.1.Owes Θ μ →
      (∀ y ∈ z, (∀ n ∈ y.1.rest.last D.more, n.Ranged μ) ∧ D.Owed y.1.rest Θ (y.1.rest.at γ₁.θ) (numbersOf μ)) →
      (∀ a ∈ x.exact, ∀ η, InRange η → a.val Θ η = 0) ∧ s.Owes Θ γ.μ ∧ (z.isSome → (∀ n ∈ lead.returns, n.Ranged γ.μ) ∧ ∀ g ∈ D.gaps, g Θ (numbersOf γ.μ) = 0))
  have old {γ₃ w₃ μ t y} (l : γ₂.Later w₂ γ₃ w₃) (k : Keeps γ₃.μ w₃.2.s μ t) (f : w.2.s.Fixed (Number.words.V y c).key) :=
    have u := (p₂.trans l.low.past).keeps f; And.intro u.1 (at_eq ((k _ u.1).2.trans (u.2 words_even)))
  have still {γ₃ w₃ μ t y} (l : γ₂.Later w₂ γ₃ w₃) (k : Keeps γ₃.μ w₃.2.s μ t) (m : y ∈ s.carried) (u : y.number.Ranged μ ∧ y.Right Θ (numbersOf μ)) :
      y.number.Ranged γ.μ ∧ y.Right Θ (numbersOf γ.μ) := by simpa only [Number.Ranged, Carried.V.Right, old l k (h.carried y m).2] using u
  simp only [ite_unit']
  refine wp_then (P := fun z p => if masks = .none then z = .none ∧ p = (_, d₂, w₂) else Mid z p) (wp_optionMapM (fun e => (if_pos e).mpr ⟨rfl, rfl⟩) ?_)
    fun z p k => wp_then (P := fun _ => Mid z) ?_ ?_
  · rintro m rfl
    have back y (u : y ∈ returned) := parts.subset (mem_append_left _ u)
    refine wp_bind (wp_lift (wp_lift (wp_mono (I.claim does (fun ok => fine.inputs _ _ _ (masking m (.head _)).1 (fun y u => (h.carried y (back y u)).1)
      ok.queries p₂.choose_spec.1.queries) named γ.μ) ?_)))
    rintro y w₃ ⟨I, large, post, x₀, made, its, ret, gives⟩
    refine wp_bind (wp_lift (wp_lift (wp_fromP (wp_require fun on => wp_bind ((wp_closing made.fine I fun _ J => J.descend fine.rules).wp' ?_)))))
    rintro z d₄ w₄ ⟨γ₃, l₃, f₃, n₃, g₃, alone, fixed, pages, ridden, closed⟩
    have all := made_numbers made; rw [e₂] at closed gives; replace ret := made.same.2.2.1.trans ret
    replace fixed n (u : n ∈ y.carried.map (·.number) ++ y.rest.last D.more) := fixed n (mem_append_left _ (all ▸ mem_append_right _ u))
    refine wp_modifyGet ((if_neg nofun).mpr ⟨γ₃, _, _, _, rfl, l₃, f₃, n₃, g₃, alone, fun q u => (pages q u).imp_right fun e => by
      rwa [Page.V.modulus, e], ridden, forall_mem_append.2 ⟨fun q u => have u := parts.subset (mem_append_right _ u)
      ⟨.inl u, (h.carried q u).imp_right (old l₃ .refl · |>.1)⟩, fun q u => ⟨.inr (its ▸ (made.carried q u).2), (made.carried q u).1,
      fixed _ (mem_append_left _ (mem_map_of_mem u))⟩⟩, by rintro _ ⟨⟩; exact ⟨post, fun n u => fixed n (mem_append_right _ u)⟩, fun H => ?_⟩)
    obtain ⟨B, ranged, closed⟩ := closed (by simpa only [add_assoc, Option.elim] using H)
    refine ⟨B, fun μ t k limbed owes late => ?_⟩
    obtain ⟨kept, owes⟩ := forall_mem_append.1 owes; obtain ⟨short, owed⟩ := late _ rfl
    have was n (u : n ∈ y.returned) : w.2.s.Fixed (Number.words.V n c).key := (mem_append.1 (ret ▸ u)).elim
      (fun u => let ⟨q, u, e⟩ := mem_map.1 u; e ▸ (h.carried q (back q u)).2) (returns n)
    replace ranged n (u : n ∈ y.returned) : n.Ranged γ.μ ∧ n.Ranged μ := by simpa only [Number.Ranged, old l₃ .refl (was n u), old l₃ k (was n u), and_self] using ranged n u
    have bit q (u : q ∈ LateSum.claims.V y.toLateSum) : ∀ l, Bit (γ₁.θ q.1.id l) := by
      refine (of_decide_eq_true (all_eq_true.1 on q u)).elim (fun v => stay _ (.inl v) ▸ bits _ _ v) fun v => ?_
      obtain ⟨t, u, e⟩ : ∃ t ∈ x.closing ++ [m] ++ (w.1.copies.map (·.pieces) ++ l.all.map (·.toTable)), t.id = q.1.id := by
        obtain v | v := mem_cons.1 v; · exact ⟨m, by simp, v.symm⟩
        obtain v | v := mem_append.1 v; · obtain ⟨t, u, e⟩ := mem_map.1 v; exact ⟨t, by simp [u], e⟩
        obtain ⟨k, u, e⟩ := mem_map.1 (copies v); obtain ⟨-, a, b, -⟩ := returned_from h.between lodged u
        exact ⟨_, mem_append_right _ b, a.same.1.trans e⟩
      exact e ▸ (B.1.1.clean t u).2
    obtain ⟨lifts, limbs, cells⟩ := made_lifts made (μ := μ) (its ▸ sub) limbed (does.small _ post _) bit
      (all ▸ forall_mem_append.2 ⟨fun n u => (ranged n u).2, forall_mem_append.2 ⟨forall_mem_map.2 fun q u => (owes q u).1, short⟩⟩)
    have fix q (u : q ∈ y.numbers) := (at_eq (k _ ((mem_append.1 (all ▸ mem_map_of_mem u)).elim (fun v => (old l₃ k (was _ v)).1) (fixed q.2))).2).1
    obtain ⟨a, right, gaps⟩ := gives _ _ (its ▸ limbs) (fun n u => (old l₃ k (was n u)).2.2)
      (closed _ _ { lifts with numbers q u := fix q u ▸ lifts.numbers q u }) (fun q u => (owes q u).2) (cells ▸ owed)
    exact ⟨a, fun q u => (mem_append.1 (parts.symm.subset u)).elim (fun v => ⟨(ranged _ (ret ▸ mem_append_left _ (mem_map_of_mem v))).1, right q v⟩)
      fun v => still l₃ k u (kept q v), fun _ => ⟨fun n u => (ranged n (ret ▸ mem_append_right _ u)).1, gaps⟩⟩
  · cases masks; swap; · exact wp_pure ((if_neg nofun).mp k)
    obtain ⟨rfl, rfl⟩ := (if_pos rfl).mp k; obtain ⟨a, rfl⟩ := none rfl
    refine (I.descend fine.rules).wp' fun _ _ _ ⟨alone, n₃, g₃, _, γ₃, l₃, f₃, u, _⟩ => ⟨γ₃, _, _, [], by rw [append_nil], l₃, f₃, n₃, g₃, alone,
      forall_mem_nil _, lasting_nil (μ := 0).1, fun q u => ⟨.inl u, (h.carried q u).imp_right (old l₃ .refl · |>.1)⟩, nofun, fun H => ⟨e₂ ▸ u (by simpa [riding, e₂] using H),
      fun μ t k _ owes _ => ⟨a ▸ forall_mem_nil _, fun q u => still l₃ k u (owes q u), nofun⟩⟩⟩
  rintro _ ⟨_, d₃, w₃⟩ ⟨γ₃, now, newest, new, rfl, l₃, f₃, n₃, g₃, alone, pages, ridden, known, late, gives⟩
  have l₀' := l₂.trans l₃; have com := (near_same (near.trans n₃)).1; dsimp only at *
  have serves : Provided γ₃ d₃ w₃ := fun n q m => l₃.same.1 ▸ (I.serving n q ((near_same n₃).1 ▸ m)).past l₃.low.past
  refine wp_bind (wp_lift (wp_get (wp_bind (wp_get (wp_bind (wp_lift (wp_lift (wp_fromP (wp_require fun ends => wp_then (wp_forM
    (fun _ p => ∃ w₄, p = (_, d₃, w₄) ∧ Astride _ γ₃ w₃ d₃ _ d₃ w₄) ⟨_, rfl, .refl, g₃, serves, by
      rw [Descent.V.readings, alone]; exact .start f₃ fun u => gives (by simpa only [l₀'.same.1] using u)⟩ ?_) ?_)))))))))
  · rintro _ _ _ _ - ⟨_, rfl, J⟩; exact J.close.wp' fun _ _ _ q => ⟨_, q.1 ▸ rfl, q.2⟩
  rintro _ _ ⟨w₄, rfl, -, -, -, γ₄, l₄, f₄, gives, -⟩
  obtain ⟨-, off, reads⟩ := of_decide_eq_true ends
  have l' := l₀'.trans l₄; obtain ⟨e₄, r₄, b₄, -⟩ := l'.same; have lasts := lasting.past (p₁.trans l'.low.past)
  have low i (u : lo i) : i ≺ γ₄.base := b₄ ▸ base (.inl (h.low i u))
  replace ridden := ridden.later (θ := γ₁.θ) fun i _ => l₄.low.keeps i
  replace serves := serves.later l₄
  refine wp_then (wp_endAdvised (lo := fun i => lo i ∨ l.Lets i) (r := d₃.owed γ₁.θ + (r + z.elim 0 fun z => z.1.pending z.2 γ₁.θ)) far f₄ (begun.later f₁ l') g₃
    { (paged_unlet paged unlet).later l'.low e₄ b₄ with newest := pages } serves (fun i u => low i (fine.stays i (.inl u)).1) (lasts.1.append ridden.1)) ?_
  rintro y ⟨⟨_, j⟩, d₅, w₅⟩ ⟨_, _, _, γ₅, rfl, after, rfl : d₅ = _, l₅, ⟨e₅, r₅, b₅⟩, f₅, between, L₅, P₅, rows, is, sources, pays⟩
  have k := l₄.low.trans l₅; have L := l'.low.trans l₅; replace e₅ := e₅.trans e₄
  refine wp_pure ⟨γ₅, γ₁.Ω, _, _, ⟨com, ⟨f₅, between, paged_left P₅, rfl, b₅ ▸ low, fun i u => (fine.stays i u).1, g₃, alone, fun n q m => ?_, fun _ u => .inr (com ▸ u),
    fun t a f b i u => ?_, fun i b z m => (rows i (b₅ ▸ b) z m).imp_left .inl, fun q u => (known q u).2.imp_right (k.keeps _ · |>.1)⟩, ?_,
    L₅, after, fun i u => have u := after.lets u; ⟨(unlet i u).1.trans_le L.count, fun y m o => (P₅.made y m).2.1 (.inr (o ▸ u))⟩,
    is, fun q u t its => ?_, fun q u => ⟨(known q u).1, fun t m a => ?_⟩,
    fun q u => (late q u).imp_right fun a n m => (k.keeps _ (a n m)).1⟩, told, (l₃.low.trans k).keeps, ?_⟩
  · exact e₅ ▸ e₄ ▸ (serves n q m).past l₅.past
  · exact com ▸ (of_decide_eq_true (all_eq_true.1 (all_eq_true.1 (all_eq_true.1 reads t a) f b) i u)).2
  · refine ⟨p₁.trans L.past, fun t m => L.past.hashed t ?_, by rw [e₅, r₅, r₄]; exact refs⟩
    obtain m | m := mem_append.1 m; · exact (p₁.hashed t m).1
    obtain ⟨t, o, rfl⟩ := mem_map.1 m; obtain ⟨m, k⟩ := mem_filter.1 o
    exact laid t (mem_append_left _ (mem_append_left _ m)) fun u => forall_mem_append.2 ⟨@of_decide_eq_true _ (_) k u, fun z a e =>
      let ⟨y, b, o⟩ := fits.keys _ u; (apart z a (e ▸ o ▸ (R.plain y b).2.1)).elim⟩
  · have free := (returned_from between L₅ (is ▸ u)).2.2.2.2.2 t its
    exact (mem_append.1 ((kinds t (sources q u t its)).resolve_right (by simp [free]))).resolve_right fun m => by simp [(masking _ m).2.2.1] at free
  · exact of_decide_eq_true (all_eq_true.1 (all_eq_true.1 off q u) _ (Dy.toP_reads ▸ a)) (by simp only [mem_append]; exact .inr (.inl (mem_map_of_mem m)))
  rw [e₅]; intro H sp limbed owes last
  obtain ⟨⟨⟨B, g⟩, zero⟩, rest⟩ := gives (by
    convert pays H (e₄ ▸ sp) using 1; rw [l₀'.same.1, e₄, ← ridden.2, ← lasts.2 γ₁.θ _ fun _ _ _ => rfl]; simp only [riding, map_append, sum_append]; clear * -; abel)
  obtain ⟨a, rest⟩ := rest _ _ k.keeps limbed owes last
  exact ⟨⟨fun t m => B.clean t ((mem_append.1 m).elim (mem_append_left _ <| mem_append_left _ ·) (mem_append_right _)), fun t m u k => (B.hashed t (mem_append_left _ m) u k).trans (same _ _ (R.plain t m).2.1),
    fun u => k₀ _ (B.holds u)⟩, zero, a, g, rest⟩
/-- **A stage.** -/
theorem stage (h : AtRest lo K γ s d w) (lodged : LodgedIn σ l γ w) (far : Distant) {x : Due.V} {ref after named} {first : First}
    (R : Refs K γ w x.closing x.laid ref) (fine : Fine l x lo d w)
    (sub : weightsOf x.named ⊆ weightsOf named) (bits : ∀ Ω i, x.stays i → ∀ l, Bit (ref Ω i l)) (G : _ → Tabs F → Prop)
    (during : ∀ γ w₁ d₁ A d w, Inside γ w₁ d₁ A d w → Goes after d w fun b => Inside γ w₁ d₁ (A ∧ G b γ.θ)) :
    wp (exactPlain.V x after first []) ((s, l), d, w) fun y p => ∃ γ' Ω, p.2.1.commitments = d.commitments ∧
      AtRest lo (fun i => x.stays i ∨ (d.commitments i).isSome) γ' p.1.1 p.2.1 p.2.2 ∧ LodgedIn σ p.1.2 γ' p.2.2 ∧ l.After p.1.2 ∧
      Unlet p.1.2 p.1.1 p.2.2.2.s.count ∧ Crossed lo γ w x.closing (rooting l x.closing x.laid) (ref Ω) Ω γ' p.2.2 ∧
      y.1 = p.1.2.returned p.2.2.1 ∧ (∀ k ∈ y.1, ∀ t ∈ k.source, t ∈ x.closing) ∧
      (∀ z ∈ p.1.1.carried, (z ∈ s.carried ∨ z.x ∈ x.named) ∧ ∀ t ∈ x.closing, t.id ∉ z.x.reads) ∧
      (γ'.Holds p.2.2 (p.2.1.owed γ'.θ) → l.Spelled σ γ'.θ → Limbed named γ'.θ → p.1.1.Owes (up named γ'.θ) γ'.μ →
        Back l γ (d.owed γ.θ) w x.closing (ref Ω) γ'.θ ∧ (∀ a ∈ x.rules, a.Zero γ'.θ) ∧ (∀ a ∈ x.exact, ∀ η, InRange η → a.val (up named γ'.θ) η = 0) ∧
        G y.2.1.1 γ'.θ ∧ s.Owes (up named γ'.θ) γ.μ) := by
  refine wp_mono (h.riders ▸ wide h lodged far R fine.1 fine.2.1 fine.2.2 sub bits lasting_nil (forall_mem_nil _) (fun _ _ _ => True) (fun b θ _ => G b θ) (r := 0)
    (fun _ _ _ _ I => ?_) (does_plain first)) fun y p ⟨γ', Ω, _, _, S, _, _, k⟩ => ⟨γ', Ω, S.same, S.rest, S.lodged, S.after, S.unlet, S.crossed,
      S.copies, S.sources, S.carried, fun a sp b o => ?_⟩
  · rw [add_zero] at I ⊢
    exact (during _ _ _ _ _ _ (astride_zero.1 I)).mono fun _ _ _ J => let ⟨γ₂, l, _, u⟩ := (astride_zero.2 J).anew; ⟨γ₂, l, J.near, trivial, u⟩
  have := k (by
    cases e : y.2.1.2; · simpa using a
    simpa [LateSum.V.pending, show LateSum.V.cells _ = [] from (S.late _ e).1.1] using a) sp b o fun _ _ => ⟨forall_mem_nil _, trivial⟩
  simp only [add_zero] at this; exact this.imp_right (.imp_right (.imp_right (.imp_right And.left)))
end Readable.Direct.Ho
