-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One root repeats the messages of all trees. -/
import Chain.Folded
import Chain.FoldedHonest
import Chain.Grows
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL hiding State Trees
open Readable.Chain
variable [Setting] [Unclassed]
theorem lift_bind {α β} (m : BV α) (f : α → BV β) : (StateT.lift (m >>= f) : StateT Stages.V BV β) = StateT.lift m >>= fun a => StateT.lift (f a) :=
  monadLift_bind (n := StateT Stages.V BV) m f
open Stand in
/-- **Step 5.** -/
theorem wp_repeatTrees {n r} {γ : Ghost} {w : All} {all : List Trees.V} (fine : γ.Fine w) (rows : γ.Rowed n w) (le : n ≤ w.2.s.count) (trees : ∀ x ∈ all, x.Fine) :
    wp (StateT.lift (repeatTrees.V all)) w fun own w' => ∃ γ', γ.Grows n w γ' w' ∧ γ'.Fine w' ∧ (w'.1 = w.1 ∧ w'.2.d = w.2.d) ∧ List.Forall₂ (·.Laid) all own ∧
      (∀ t ∈ own.flatten.flatten, γ'.Roots w' t) ∧ γ'.base = γ.base ∪ {i | i ∈ own.flatten.flatten.map (·.id)} ∧
      (γ'.Holds w' r → γ.Holds w r ∧ ∀ z ∈ all.zip own, z.1.Repeats z.2 γ'.θ z.1.table) := by
  simp only [repeatTrees.V, lift_bind]
  refine wp_bind (wp_fromP (wp_mono wp_allPieces ?_))
  rintro own _ ⟨laid, m, rfl, new⟩
  have g := fine.low.o.state.1.more new.1
  have one := fine.stepP (r := r) (a := 0) (b := 0) (P := True) g (g.toKeeps _) (fun _ _ => rfl) (⟨·, trivial⟩)
  refine wp_bind (wp_fromP (wp_ghost (wp_then (wp_hashNew (r := r) one.fine rows new.2.1 fun t u => ⟨let ⟨_, _, e⟩ := laid_piece laid t u; e ▸ rfl,
    le.trans (new.2.2 t u).1, (new.2.2 t u).2, fine.base.lacks (new.2.2 t u).1⟩) ?_)))
  rintro - w₂ ⟨γ₂, k, f, same, roots, base, back⟩
  refine wp_then (f.specB (spec_testTrees fun z u => ⟨trees _ (List.of_mem_zip u).1, List.forall₂_zip laid u⟩) r) ?_
  rintro - _ ⟨_, _, _, _, _, rfl, ⟨rfl, rfl, rfl, -⟩, two⟩
  have k' := two.later.grows (n := n) fun _ _ => .inl
  refine wp_lift (wp_pure ⟨γ₂, ((one.later.grows fun _ _ => .inl).trans k).trans k', two.fine, same, laid, fun t u => k'.roots (roots t u), base, fun y =>
    ⟨by simpa using one.holds (by simpa using! back (two.holds y).1), fun z u => (two.holds y).2 z u _ fun t v => ?_⟩⟩)
  have := roots t (List.flatten_flatten ▸ List.mem_flatten_of_mem (List.mem_map_of_mem (List.of_mem_zip u).2) v)
  exact this.2.2.2.trans (under_plain this.1 _)
attribute [-instance] Readable.Direct.decoded
theorem hp_repeatTrees {A n r g} {a : Spot'} {all : List Trees.V} {T : _ → _} (st : a.Stands g r) (rows : a.w.1.Open (· < a.s.count)) (le : n ≤ a.s.count)
    (trees : ∀ x ∈ all, a.L.KnowsTrees x (T x)) : hp A (StateT.lift (repeatTrees.V all)) a.w a.L fun own w L => ∃ Ω, let b : Spot' := ⟨w, L, a.ν⟩
      let g' : Aside := { g with Ω, base := g.base ∪ {i | i ∈ own.flatten.flatten.map (·.id)} }
      a.On g b { g with Ω } ∧ a.Grows n g b g' ∧ b.Stands g' r ∧ w.1 = a.w.1 ∧ List.Forall₂ (·.Laid) all own ∧ (∀ t ∈ own.flatten.flatten, b.Roots g' t) ∧
      ∀ z ∈ all.zip own, (∀ u ∈ z.2, L.Leafy (b.θ · u[2]!.id)) ∧ ∀ h, z.1.Repeats z.2 (b.θ h) (T z.1 · h) := by
  let _ := A.judge
  simp only [repeatTrees.V, lift_bind]
  hp_sure wp_allPieces
  rintro own _ ⟨laid, m, rfl, new⟩
  have ids := laidOut_ids (m := a.L.mind) laid
  have get {i} : (a.L.mind.pieces (all.zip own)).get "table" i = ((a.L.mind.laidOut (all.zip own)).lookup i).getD (a.L.mind.get "table" i) := by
    simp only [Mind.pieces, Function.update_self]
  have each {P : _ → Prop} : (∀ q ∈ a.L.mind.laidOut (all.zip own), P q) ↔ ∀ z ∈ all.zip own, ∀ u ∈ z.2.zipIdx, ∀ p ∈ u.1.zip [0, 352, 384],
      P (p.1.id, a.L.mind.treeBits z.1 u.2 p.1 p.2) := by simp only [Mind.laidOut, List.forall_mem_flatMap, List.forall_mem_map]
  have bits := each.1 fun q u => show (a.L.mind.pieces (all.zip own)).get "table" q.1 = q.2 by rw [get, KL.lookup_of_mem (ids ▸ new.2.1) u]; rfl
  have among z (u : z ∈ all.zip own) : z.2.flatten ⊆ own.flatten.flatten := fun _ v =>
    List.flatten_flatten ▸ List.mem_flatten_of_mem (List.mem_map_of_mem (List.of_mem_zip u).2) v
  have clean : ∀ t ∈ own.flatten.flatten, ∃ v : Hid → List ℕ → _, (a.L.mind.pieces (all.zip own)).get "table" t.id =
      fun h => clip (t.slab.shape cardCount) fun l => bitsOfE (v h l) (32 * (l[3]! % 2) + l[4]!) := fun t u => by
    obtain ⟨q, v, e⟩ := List.mem_map.1 (ids ▸ List.mem_map_of_mem u)
    revert e v q; refine each.2 fun z u y v p w e => ?_
    cases List.inj_on_of_nodup_map new.2.1 (among z u (List.mem_flatten_of_mem (List.fst_mem_of_mem_zipIdx v) (List.of_mem_zip w).1)) ‹_› e
    exact ⟨_, bits z ‹_› y v p w⟩
  have bit t (u : t ∈ own.flatten.flatten) h l : Bit ((a.L.mind.pieces (all.zip own)).get "table" t.id h l) := by
    obtain ⟨v, e⟩ := clean t u; rw [e]; dsimp only [clip]; split; exacts [bitsOfE_bit .., .inl rfl]
  have one := st.newTables (f := (·.pieces (all.zip own))) ((fineP st.1.sure).more new.1) (fun _ u => Function.update_of_ne (by simp_all) ..)
    (fun i lt => by
      rw [get, List.lookup_eq_none_iff.2 fun p u => ?_]; · rfl
      obtain ⟨t, u, e⟩ := List.mem_map.1 (ids ▸ List.mem_map_of_mem u); have : a.s.count ≤ _ := (new.2.2 t u).1; simp; omega)
    (fun h h' e => funext fun i => by
      simp only [Mind.tabs, get]
      cases u : List.lookup i _; · exact congrFun (st.1.tables h h' e) i
      obtain ⟨_, _, u, -⟩ := List.lookup_eq_some_iff.1 u
      exact (each (P := fun q => q.2 h = q.2 h')).2 (fun z u _ _ _ _ => by
        unfold Mind.treeBits; simp only [message_settled st.1.sure (trees _ (List.of_mem_zip u).1) h h' e]) (i, _) (by simp [u])) rows
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_ghost (hp_then (one.2.hashNew (n := n) (le.trans new.1) fun t u => ?_) ?_)))))))
  · have := bit t u; obtain ⟨v, e⟩ := clean t u; have lt := new.2.2 t u; obtain ⟨_, _, rfl⟩ := laid_piece laid t u
    exact ⟨rfl, le.trans lt.1, ⟨rfl, (absurd rfl ·), four_pos, Nat.zero_le _, nofun⟩, lt.2, fun h _ => ⟨(congrArg _ (congrFun e h)).trans ((by exact funext fun _ => by simp +contextual [clip] : _ = _).trans (congrFun e h).symm), fun _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ _ => this h _, by constructor <;> simp [pairsTable, Table.rows.V, roundUp, ceilDiv]; omega⟩⟩⟩
  rintro - w L ⟨Ω, on, after, grows, two, same, roots⟩
  have tables := after.registers "table" (by decide)
  have message x (u : x ∈ all) h : L.mind.message x h = a.L.mind.message x h := funext fun m => by
    cases e : x.made[m]?; · unfold Mind.message; rw [e]; rfl
    obtain ⟨w, mem, -⟩ := (trees x u).2 _ (List.mem_of_getElem? e)
    rw [message_tree st.1.sure e mem, message_tree two.1.sure e ((one.1.trans on).grown.le.words _ _ mem)]
  have spelt z (u : z ∈ all.zip own) h : Trees.V.Spelt (Ω h) z.2 (a.L.mind.message z.1 h) := fun y v j hj p m card hc i hi k hk => by
    have mem := among z u (List.mem_flatten_of_mem (List.fst_mem_of_mem_zipIdx v) (List.of_mem_zip m).1)
    have := (two.1.hashed _ (roots _ mem).2.2.2).2 h card hc; have e := (congrFun tables _).trans (bits z u y v p m)
    obtain ⟨_, _, is⟩ := laid_piece laid _ mem; rw [is] at this e hi ⊢
    exact (this 0 one_pos i hi _ (by rw [hashed_piece]; dsimp only; omega)).trans (piece_word e ⟨hc, hi, hj, hk⟩)
  refine hp_bind (hp_lift (hp_mono (serves_testTrees (fun z u => have v := (List.of_mem_zip u).1; ⟨⟨_, (trees _ v).imp_right fun k y m =>
    (k y m).mono (one.1.trans on).grown.le⟩, List.forall₂_zip laid u, fun h => message _ v h ▸ spelt z u h⟩) _ two.1.sure two.1.b.1) ?_))
  rintro _ _ L' ⟨b, Ω', _, _, rfl, goes, ⟨e, hashed⟩, holds⟩; subst Ω'
  have three := two.goes goes (fun _ _ _ => rfl) (fun t m => .inl (hashed ▸ m)) fun h D μ p v => holds h D μ p.1 v trivial
  have k := three.1.grows two.1 (le.trans (one.1.trans on).count) .refl rfl fun _ _ => .inl
  refine hp_lift (hp_pure ⟨Ω, (one.1.trans on).trans { three.1 with base := rfl }, ((one.1.grows st.1 le .refl rfl fun _ _ => .inl).trans grows).trans k, three.2, same,
    laid, fun t u => k.roots (roots t u), fun z u => ⟨fun y v => .mono (fun h h' p p' e => ?_) ((one.1.trans on).grown.trans k.grown).le,
      fun h => trees_repeated (List.forall₂_zip laid u) (spelt z u h) (fun t v l m => ?_) fun m y e card hc i hi => ?_⟩⟩)
  · obtain ⟨j, m⟩ := List.getElem?_of_mem v; obtain ⟨_, _, _, rfl⟩ := (List.forall₂_zip laid u).2.2 y v
    have is := ((congrFun (goes.after.registers "table" (by decide)) _).trans (congrFun tables _)).trans
      (bits z u (_, j) (List.mem_zipIdx_iff_getElem?.2 m) (_, 384) (.tail _ (.tail _ (.head _))))
    refine (congrFun is h).trans (.trans ?_ (congrFun is h').symm)
    simp only [Mind.treeBits, add_assoc, fun m k => message_leafy st.1.sure (trees _ (List.of_mem_zip u).1) m k h h' p p' e]
  · have words := (two.1.hashed _ (roots _ (among z u v)).2.2.2).2 h; have := bit t (among z u v) h
    rw [k.old _ (.inr (roots _ (among z u v)).2.2.1)]
    obtain ⟨_, _, rfl⟩ := laid_piece laid _ (among z u v); rw [hashed_piece] at words ⊢
    exact (Hashes.bits_eq (by simp) words (fun l _ => tables ▸ this l) l m).symm
  · obtain ⟨w, mem, -, -, -, table, -⟩ := (trees _ (List.of_mem_zip u).1).2 _ (List.mem_of_getElem? e)
    rw [message_tree st.1.sure e mem, table h _ hc _ hi]
end Readable.Direct
