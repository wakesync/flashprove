-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Root A of a stage with houses. -/
import Mixed.Switch
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand
variable [Setting] [Unclassed] {σ : Sides} {l : Lodging.V} {d : Descent.V} {γ γ' : Ghost} {w w' : All} {r : F} {x : Stage.V}
local notation "c" => cardCount
theorem forIn_lift {M : Type → Type} [Monad M] [LawfulMonad M] {S α β} (l : List α) (f : α → M β) (g : α → β → M Unit) :
    (forIn l PUnit.unit fun a _ => StateT.lift (f a) >>= fun z => StateT.lift (g a z) >>= fun _ => pure (.yield ⟨⟩) : StateT S M PUnit) =
      StateT.lift (forIn l PUnit.unit fun a _ => f a >>= fun z => g a z >>= fun _ => pure (.yield ⟨⟩)) := by
  induction l with
  | nil => funext s; simp [StateT.lift]; rfl
  | cons a l ih => simp only [List.forIn_cons, bind_assoc, pure_bind, ih]; funext s; simp [StateT.lift, bind, StateT.bind]
theorem forIn_lift₂ {M : Type → Type} [Monad M] [LawfulMonad M] {S T α β} (l : List α) (f : α → M β) (g : α → β → M Unit) :
    (forIn l PUnit.unit fun a _ => StateT.lift (StateT.lift (f a)) >>= fun z => StateT.lift (StateT.lift (g a z)) >>= fun _ => pure (.yield ⟨⟩) :
      StateT S (StateT T M) PUnit) = StateT.lift (StateT.lift (forIn l PUnit.unit fun a _ => f a >>= fun z => g a z >>= fun _ => pure (.yield ⟨⟩))) := by
  rw [forIn_lift, forIn_lift]
theorem wp_inS [Judge] {β} {m : StateT Stages.V BV β} {k : β → StateT Lodging.V (StateT Descent.V (StateT Stages.V BV)) Stage.V} {P Q} (h : wp m w P)
    (g : ∀ b w', P b w' → wp (k b) (l, d, w') Q) : wp (StateT.lift (StateT.lift m) >>= k) (l, d, w) Q := wp_bind (wp_lift (wp_lift (wp_mono h g)))
theorem wp_giveBits {oracle part n sides} (fine : γ.Fine w) (σ) : wp (giveBits.V oracle part n sides) (⟨[], [], [], none, default, default, false, [], [], none⟩, d, w)
    fun _ p => ∃ μ b s, p = (⟨sides, [], [], some (oracle, part), b, default, false, [], [], none⟩, d, w.withO w.2.o s) ∧ b.shape = [n] ∧
      γ.Step w r { γ with μ } p.2.2 r ∧ p.1.Keys σ μ w.1.before.u s := by
  refine wp_bind (wp_lift (wp_lift (wp_fromP (wp_pure (wp_bind (wp_lift (wp_lift (wp_fromP (wp_require fun dvd => wp_bind (wp_lift (wp_lift (wp_fromP
    (wp_mono (wp_newSecret fine.low.o.state.1) fun b s ⟨g, shape, entry, odd, low, high⟩ => wp_modifyGet ?_)))))))))))))
  let μ := Function.update γ.μ b.key fun i => if InBox i [n] then σ.val (i.getD 0 0) 0 else 0
  have k : Keeps γ.μ w.2.s μ s := (g.toKeeps _).update (fun m => m.1.not_ge low) _
  have step := fine.stepP (r := r) (a := 0) (b := 0) (P := True) g k (fun k e => Function.update_of_ne (by rw [Nat.even_iff] at e; omega) ..)
    fun e => ⟨by rwa [g.worth, fine.low.o.state.1.worth k, Pi.zero_apply, add_zero] at e, trivial⟩
  exact ⟨μ, b, s, rfl, shape, by simpa using! step, nofun, fun _ => ⟨n, of_decide_eq_true dvd, ⟨Nat.odd_iff.2 odd,
    ⟨high, fun m => (fine.low.o.pending _ (g.pending ▸ m)).2.not_ge low⟩, entry, shape⟩, fun i => by simp only [μ, Function.update_self, shape]⟩,
    (absurd rfl ·), nofun, rfl⟩
/-- **Root A**, as wp_beginLoose. -/
theorem wp_housedBegin {tables laid} (fine : γ.Fine w) (h : Between γ w) (lodged : LodgedIn σ l γ w) (bits : l.bits.isSome) (ref : Hashes → Tabs F) (owed : Tabs F → F)
    (plain : (∀ t ∈ tables, t.Plain ∧ t.id ≺ γ.base) ∧ (tables.map (·.id)).Nodup ∧ ∀ t ∈ laid, t.paged = none)
    (refs : ∀ Ω : Hashes, (∀ h ∈ w.2.b.hashed, Ω.bits h = γ.Ω.bits h) → (∀ t ∈ tables, t.Refers Ω (ref Ω)) ∧
      ∀ id, id ≺ γ.base → ∀ y, w.1.Has id y → ref Ω id = γ.θ id) :
    wp (Housed.begin.V tables laid) (l, d, w) fun x p => ∃ γ' new, let w' := p.2.2
      p.1 = { l with houses := new ++ l.houses } ∧ p.2.1 = d ∧ w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω w'.2 ∧ γ'.Fine w' ∧ BegunIn σ p.1 x γ' w' ∧
      w'.1.Open (x.OpensIn p.1 γ'.base) ∧ (γ.base ⊆ γ'.base ∧ ∀ i, i ≺ γ'.base → i ≺ γ.base ∨ w.2.s.count ≤ i) ∧
      w'.1.copies = w.1.copies ∧ w'.2.d.queries.size = w.2.d.queries.size ∧
      (∀ X ∈ new, w.2.s.count ≤ X.id ∧ ∀ y ∈ X.tenants, y.toTable ∈ tables) ∧
      (∀ t ∈ x.tables, t.toTable ∈ tables ∨ t.toTable.hashed ∨ ∃ X ∈ new, X.toTable = t.toTable) ∧
      (∀ t ∈ tables, t ∈ x.tables.map (·.toTable) ∨ p.1.Has t.id) ∧
      (∀ t ∈ laid, l.tenancies.lookup t.id = none ∨ (∀ u ∈ tables, u.id = t.id → u.coded ≠ []) → Table.asHashed.V t ∈ w'.2.b.hashed) ∧
      (∀ id, id ≺ γ.base → γ'.ref id = ref γ'.Ω id ∧ ((∀ t ∈ tables, t.id ≠ id) → γ'.θ id = γ'.ref id) ∧ ∀ y, w'.1.Has id y → w.1.Has id y) ∧
      (γ'.Holds w' (r + owed γ'.θ) →
        (∀ t ∈ tables ++ w.1.copies.map (·.pieces) ++ l.all.map (·.toTable), t.Clean γ'.θ ∧ ∀ i, Bit (γ'.θ t.id i)) ∧
        (∀ t ∈ tables, t.hashed → l.Worded t → γ'.θ t.id = γ'.ref t.id) ∧
        ((∀ t ∈ tables, ∀ y, w.1.Has t.id y → γ'.θ t.id = γ'.ref t.id) → owed γ'.θ = owed γ.θ →
          (∀ y ∈ l.returned w.1, y.IsBy w.last γ'.θ γ.ref) → γ.Holds w (r + owed γ.θ))) := by
  have P {β} {m : V β} {k : β → StateT Lodging.V (StateT Descent.V (StateT Stages.V BV)) Stage.V} {l d} {w : All} {Q}
      (h : wp m w.2.s fun b s => wp (k b) (l, d, w.withO w.2.o s) Q) : wp (StateT.lift (StateT.lift (liftO (.lift m))) >>= k) (l, d, w) Q :=
    wp_bind (wp_lift (wp_lift (wp_fromP h)))
  unfold Housed.begin.V
  refine wp_bind (wp_get (P (wp_mono (wp_newHouses (xs := tenantsOf l tables) (tenantsOf_once plain.2.1) fun y m => (plain.1 _ (mem_tenantsOf m).1).1) ?_)))
  rintro new _ ⟨n, le, rfl, F⟩
  have s₀ : γ.Step w (r + owed γ.θ) γ (w.withO w.2.o { w.2.s with count := n }) (r + owed γ.θ) := by
    simpa using fine.gains (fine.low.o.state.1.more le) (r + owed γ.θ)
  refine wp_bind (wp_modifyGet (wp_bind (wp_get (P (wp_ghost (P (wp_require fun now => wp_bind (wp_get (wp_bind (wp_get (wp_bind (wp_get (wp_bind
    (wp_lift (wp_lift (wp_get (P (wp_require fun free => wp_inS (wp_commitSigns (r := r + owed γ.θ) s₀.fine) ?_))))))))))))))))))
  rintro _ ⟨_, w₁⟩ ⟨μ₁, s₁, rfl, -, -, signs⟩
  obtain ⟨now, once⟩ := of_decide_eq_true now
  have n₁ : n ≤ w₁.s.count := s₁.later.low.count
  replace s₁ := s₀.trans s₁
  refine P (wp_pure (wp_bind (wp_lift (wp_lift (wp_get (wp_bind (wp_lift (wp_lift (wp_modifyGet ?_)))))))))
  replace s₁ : γ.Step w _ _ ({ w.1 with begun := w.1.begun + 1 }, w₁) _ _ := ⟨{ s₁.later with }, { s₁.fine with onU := ?_ }, s₁.holds⟩
  swap; · have := s₁.fine.onU; exact this
  refine P (wp_mono wp_pickMatrix ?_); rintro A _ ⟨rfl, listed, room⟩
  refine P (wp_mono (wp_syndromeTable s₁.fine.low.o.state.1) ?_); rintro Y s ⟨g, Y₁, Y₂, Y₃, Y₄, Y₅, -⟩
  refine P (wp_require fun laid' => P (wp_ghost ?_)); replace laid' := (of_decide_eq_true laid').1
  have s₂ := s₁.trans (by simpa using s₁.fine.gains g (r + owed γ.θ))
  refine wp_inS (wp_hashRoot (r := r + owed γ.θ) s₂.fine) ?_; rintro _ _ ⟨Ω, b, s, rfl, s₄, held⟩
  replace Y₅ := Y₅.trans_le s₄.later.low.count
  replace s₄ := s₂.trans s₄
  set u := All.withB _ b _ s; set δ : Ghost := { γ with μ := μ₁, Ω }
  have k : Between δ u := h.later fine s₄.later fun id y m => .inr ⟨y, m⟩
  obtain ⟨r₁, r₂⟩ := refs Ω fun t m => Hashes.bits_congr (s₄.later.low.hashed t m).2
  obtain ⟨ok, cards, -⟩ := (wellLaid_ok laid' (.inr rfl)).1 _ rfl
  let ts := numbered.V (housedOf new tables ++ w.1.copies.map (·.pieces) ++ w.1.syndromes)
  have all : ts.map (·.toTable) = housedOf new tables ++ (w.1.copies.map (·.pieces) ++ w.1.syndromes) := by
    simp [ts, numbered.V, Function.comp_def]
  let x (p q) : Stage.V := ⟨ts, 2, roundUp (ts.map fun t => Table.chunks.V t.toTable * Table.blocks.V t.toTable * block).sum
    (c * 2 * block), Y.J2 * Table.rows.V Y / A.width, A, Y, none, p, q, []⟩
  have high := n₁.trans Y₄; have base := fine.base
  have riders t (m : t ∈ w.1.copies.map (·.pieces) ++ w.1.syndromes) : t.id < w.2.s.count := by
    obtain m | m := List.mem_append.1 m; swap; · exact (h.syndromes _ m).2.2.2.1
    obtain ⟨y, a, e⟩ := List.mem_map.1 m
    obtain ⟨-, ⟨-, -, -, -, ⟨_, -, p, -⟩, -⟩, -, -, lt, -⟩ := h.copies y a; rw [← e, p]; exact lt
  have z p q : Founding σ l δ u (x p q) new (ref Ω) tables w.2.s.count n := by
    have := of_decide_eq_true laid'
    refine ⟨s₄.fine, k, lodged.later fine s₄.later, F, ⟨⟨rfl, s₄.fine.bare.imp_right And.left⟩, ⟨laid', ok, cards, by simp [x]⟩, ⟨signs, listed, fits_of A listed _ this.2.2.2.1.1 this.1, room⟩,
      all, fun t m => (of_housed m).elim (fun a => (plain.1 t a.1).imp_right .inl) fun ⟨X, a, e⟩ => e ▸ ⟨(F.each X a).1.plain, .inr (List.mem_map.2 ⟨X, a, rfl⟩)⟩,
      nofun, fun t m => ?_, Y₁, Y₂, Y₃, (base.lacks (le.trans high)).union fun m => ?_, Y₅, held Y (by simp)⟩, rfl, plain.2.1,
      fun t m => ⟨(plain.1 t m).1, (plain.1 t m).2, r₁ t m⟩, base, riders, fun y m => (lodged.apart.2 y m).2.1, le, high⟩
    · refine Nat.lt_of_lt_of_le ?_ high
      obtain a | a := List.mem_append.1 (all ▸ List.mem_map_of_mem (f := Placed.V.toTable) m :); swap; · exact (riders _ a).trans_le le
      exact (of_housed a).elim (fun a => ((plain.1 _ a.1).2.trans_le base).trans_le le) fun ⟨X, a, e⟩ => e ▸ (F.each X a).2.2.2.2.1
    · obtain ⟨X, a, e⟩ := List.mem_map.1 m; exact ((F.each X a).2.2.2.2.1.trans_le high).ne e
  have z₀ := z default none
  let ε := δ.switchIn σ l u (x default none) new (ref Ω); have f : ε.Fine u := z₀.fineIn
  refine P (wp_mono (wp_drawChain (L := (x default none).layout) rfl cards (cards ▸ ok.cards) ((x default none).decoded ε u) (2 ^ 49)) ?_)
  rintro p _ ⟨⟨a, e, rfl⟩, drawn⟩
  have s₅ : ε.Step u (r + owed ε.θ) ε (u.withO u.2.o (u.2.s.at a e)) (r + owed ε.θ) := by
    simpa using f.gains ((Gains.refl f.low.o.state.1).to_at a e) (r + owed ε.θ)
  refine wp_inS (wp_print (r := r + owed ε.θ) s₅.fine ε.θ γ.ref (z₀.lodges.printed_once z₀.sized.apart) (fun t m => ?_) z₀.copies.1 z₀.copies.2.1
    z₀.copies.2.2) ?_
  · obtain m | ⟨X, a, y, b, rfl⟩ := of_printedIn m; swap; · exact z₀.clipped' a b
    exact ⟨(z₀.sized.cases z₀.between' m).elim (fun u => (z₀.sized.own _ u).1) (·.1), z₀.clipped m⟩
  rintro q _ ⟨s, rfl, s₆, printed, shows, held'⟩
  replace s₆ := s₅.trans s₆
  have keys : (l.with new).Keys σ ε.μ u.1.before.u u.2.s := by
    have := z₀.lodged.keys
    refine Lodging.V.Keys.congr (μ := δ.μ) { this with unhoused := fun e => by simp [show l.bits = none from e] at bits } fun key m =>
      ⟨m, fun e => e.elim (reread_even z₀.fine' _ _) fun e => dif_neg fun ⟨y, ⟨id, ys, a, b⟩, v⟩ => ?_⟩
    obtain ⟨_, _, a, -⟩ := List.lookup_eq_some_iff.1 a
    exact of_decide_eq_true (List.all_eq_true.1 free y (List.mem_flatten.2 ⟨ys, List.mem_map.2 ⟨(id, ys), (show w.1.rowValues.toList = _ from a) ▸ by simp, rfl⟩, b⟩)) (v ▸ e)
  have begun : BegunIn σ (l.with new) (x p q) ε u := ⟨⟨(z p q).lodges, keys, fun X => z₀.lodging, fun X => z₀.refers held'⟩,
    (z p q).within held' fun y m => held _ (List.mem_append_left _ (List.mem_map_of_mem m)), drawn, ⟨_, .rfl, shows.mono (· ∘ z₀.clean)⟩, fun f m y v =>
      let ⟨t, a, e⟩ := printed f m y v; (of_printedIn a).imp (⟨t, ·, e⟩) fun ⟨X, a, y, b, i⟩ => ⟨y, List.mem_flatMap.2 ⟨X, a, b⟩, (i ▸ e :)⟩⟩
  erw [forIn_lift₂]
  refine wp_inS (wp_foldCopies (r := r + owed ε.θ) s₆.fine fun y m => let ⟨a, b, _, _, _, e, _⟩ := k.copies y m; ⟨a, b, e⟩) ?_
  rintro _ w' ⟨μ', s₇, even, more⟩
  replace s₇ := s₆.trans s₇
  obtain ⟨j, last⟩ := s₄.later.last
  have mem (t : Table.V) (m : t ∈ ts.map (·.toTable)) : ∃ t' ∈ ts, t'.toTable.id = t.id := let ⟨s, a, e⟩ := List.mem_map.1 m; ⟨s, a, e ▸ rfl⟩
  refine wp_pure ⟨_, new, rfl, rfl, ⟨μ₁, s₄.later.low.trans { s₇.later.low with keeps k m := ⟨(s₇.later.low.keeps k m).1, rfl⟩ },
    fun k e => (even k e).trans (reread_even z₀.fine' _ k e)⟩, s₇.fine, begun.later f s₇.later, fun id y m => ?_,
    ⟨Set.subset_union_left, fun i => .imp_right fun m => let ⟨X, a, e⟩ := List.mem_map.1 m; e ▸ (F.each X a).2.2.2.1⟩, s₇.later.riders.2.1,
    s₇.later.riders.2.2.2.trans s₄.later.riders.2.2.2, fun X m => ⟨(F.each X m).2.2.2.1, fun y v => (F.tenant m v).1⟩,
    fun t m => (z₀.sized.cases z₀.between' m).elim (fun a => (of_housed a).elim (.inl ·.1) fun ⟨X, a, e⟩ => .inr (.inr ⟨X, a, e.symm⟩)) (.inr <| .inl ·.2.1),
    fun t m => (z₀.placed m).imp_right fun ⟨X, a, y, b, e⟩ => ⟨y, List.mem_flatMap.2 ⟨X, List.mem_append_left _ a, b⟩, congrArg _ e⟩,
    fun t m own => (s₇.later.low.hashed _ (held t (List.mem_append_right _ (.tail _ (housed_own ?_ m fun ⟨X, a, y, b, e⟩ => ?_))))).1,
    fun id lt => ⟨z₀.ref_low lt, z₀.stay lt, fun y m => (more id y m).resolve_right fun ⟨y, m, e⟩ => lt.not_ge (e ▸ (k.copies y m).2.2.2.1)⟩, fun a => ?_⟩
  · exact (more id y m).elim (fun m => (k.rows id y m).imp .inl fun ⟨t, m, e⟩ => .inl (e ▸ mem t (all ▸ by simp [show t ∈ w.1.syndromes from m])))
      fun ⟨y, m, e⟩ => .inr (.inl (e ▸ z₀.same m ▸ mem _ (z₀.sized.pieces m)))
  · exact once.sublist ((List.Sublist.refl _).append (List.filter_sublist.map _))
  · obtain ⟨a, hashed⟩ := List.mem_filter.1 a; obtain ⟨v, looked⟩ := F.tenant a b
    refine own.elim (fun n => by simp [← e, looked] at n) fun n => n _ v e ?_
    have := ((F.each X a).2.2.2.2.2 y b).2.1; simp_all
  · obtain ⟨a, -, picks⟩ := s₇.holds a
    obtain ⟨a₁, a₂, a₃⟩ := z₀.back r₂ a picks
    exact ⟨a₁, a₂, fun e o is => (s₄.holds (a₃ e o fun y m => last ▸ is y m)).1⟩
end Readable.Direct
