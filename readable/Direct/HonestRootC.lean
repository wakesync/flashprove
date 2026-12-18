-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of root C. -/
import Direct.HonestStageKit
import Direct.HonestChain
import Direct.HonestRing
import Direct.HonestMasks
import Direct.FingerprintServes
import Direct.StageRootC
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL hiding State
open Finset Spot'
attribute [local irreducible] prime
variable [Setting] {A : Aim} {a a' a'' : Spot'} {g : Aside} {r : Hid → F} {x : Stage.V}
local notation "c" => cardCount

theorem Spot'.Within.bits (h : a.Within g x) {v} (p : a.L.path v) (t) (m : t ∈ x.tables) : BitsOf x t (a.θ v) (a.X x v) :=
  fun j1 h1 j2 h2 i hi card hc lane hl row hr => ⟨((h.laid.2.1.part_laid ⟨List.mem_map_of_mem m, h1, h2, hi⟩).trans (if_pos hr)).symm,
    (((h.tables t m).2.2 v p).2 j1 h1 j2 h2 i hi card hc lane hl).1 row hr⟩
/-- Steps under root C. -/
structure UnderC (x : Stage.V) (g : Aside) (r : Hid → F) (a a' : Spot') : Prop where
  (till : a.Till g a' g r) (onU : a'.w.1.onU = a.w.1.onU) (i : a'.w.2.i = a.w.2.i) (tables : a'.L.mind.get "table" = a.L.mind.get "table")
  rows : ∀ id z, a'.w.1.Has id z → a.w.1.Has id z ∨ ∃ t ∈ x.tables, t.toTable.id = id
namespace UnderC
theorem refl (st : a.Stands g r) : UnderC x g r a a := ⟨st.till, rfl, rfl, rfl, fun _ _ => .inl⟩
variable (k : UnderC x g r a a')
include k
theorem trans (l : UnderC x g r a' a'') : UnderC x g r a a'' :=
  ⟨k.till.trans l.till, l.onU.trans k.onU, l.i.trans k.i, l.tables.trans k.tables, fun id z m => (l.rows id z m).elim (k.rows id z) .inr⟩
theorem begun (h : a.Begun g x) : a'.Begun g x ∧ a'.X x = a.X x := ⟨h.on k.till.1 (k.i ▸ rfl), (h.toWithin.on k.till.1 (k.i ▸ rfl)).2⟩
theorem held {f : Fingerprint.V} (h : f.Held a.L) : f.Held a'.L := have u := k.till.1.grown
  ⟨h.room, h.odd.imp_right (.imp fun _ v => ⟨v.1.mono u.le, fun y D μ p => v.2 y D μ (u.allows p)⟩), fun y D μ p => by
    unfold Mind.tables; rw [k.tables]; exact h.laid y D μ (u.allows p)⟩
theorem boxed {G : SecretV} {v : Hid → Values} (m : a.s.Fixed G.key) (b : ∀ h, Boxed (a.ν h) G (v h)) : a'.s.Fixed G.key ∧ ∀ h, Boxed (a'.ν h) G (v h) :=
  ⟨k.till.1.fixed _ m, fun h l => (congrFun (k.till.1.odd h _ m) l).trans (b h l)⟩
theorem serves {β} {m : StateT Oracles.V V β} {facts Q} (h : Serves A m a'.o a'.s a'.L 0 0 facts) (next : ∀ b o s L, UnderC x g r a (a'.below o s L) →
    a'.o.After a'.s a'.L o s L → facts b o s L → Q b (a'.below o s L).w L) : hp A (liftO m) a'.w a'.L Q := letI := A.judge
  hp_lift (hp_lift (hp_lift (hp_lift (h.use k.till.2.1.sure fun b o s L w => next b o s L (k.trans
    ⟨k.till.2.went w (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl, rfl, rfl, w.after.registers _ (by decide), fun _ _ => .inl⟩) w.after))))
end UnderC
variable (st : a.Stands g r)
include st
theorem hp_keepClaims {f : Option Fingerprint.V} (ready : ∀ y ∈ f, (y.Formed a.w.2.b.hashed False ∧ y.Roomy ∧ ∀ θ, y.Codes θ (y.shown θ)) ∧ y.Held a.L ∧ y.Fixed a.s ∧
      ∀ z ∈ y.tables, (∃ t ∈ x.tables, t.toTable.id = z.toTable.id) ∧ ∀ h, a.L.path h → z.slab.Bits c (y.shown (a.θ h)) ∧ z.Agrees (g.Ω h) (y.shown (a.θ h))) :
    hp A (forIn f.toList PUnit.unit fun f _ => StateT.lift (Fingerprint.claimOnRows.V f) >>= fun out =>
      forIn out PUnit.unit (fun q _ => keep.V q.1 q.2 >>= fun _ => pure (.yield ⟨⟩)) >>= fun _ => pure (.yield ⟨⟩)) a.w a.L
      fun _ w L => ∃ ν, UnderC x g r a ⟨w, L, ν⟩ := by
  let _ := A.judge
  rcases f with _ | f
  · exact hp_pure ⟨_, .refl st⟩
  obtain ⟨formed, held, fixed, right⟩ := ready f rfl
  rw [Option.toList_some, List.forIn_cons]
  refine hp_bind (hp_bind (hp_lift (hp_mono (serves_claimOnRowsCoded formed.1 held fixed formed.2.1 formed.2.2 _ st.1.sure st.1.b.1) ?_)))
  rintro out _ _ ⟨b, _, _, s, rfl, goes, ⟨rfl, rfl, rfl, hashed, -, tables, new, apart⟩, pass⟩
  let ν h key := if e : ∃ q ∈ out, q.2.z.key = key then e.choose.2.read (a.θ h) else a.ν h key
  have read h q (m : q ∈ out) : ν h q.2.z.key = q.2.read (a.θ h) := have e : ∃ p ∈ out, p.2.z.key = q.2.z.key := ⟨q, m, rfl⟩
    (dif_pos e).trans (by rw [List.inj_on_of_nodup_map apart e.choose_spec.1 m e.choose_spec.2])
  have k := st.goes (ν := ν) goes (fun h key m => dif_neg fun ⟨q, u, e⟩ => (new q u).2.2.2.2.2.1 (e ▸ m)) (fun t m => .inl (hashed ▸ m))
    fun h D μ p v => pass h D μ p.1 v ⟨⟨List.forall_mem_map.2 fun z m => ((right z m).2 h p.1.path).1, fun z m => ((right z m).2 h p.1.path).2⟩,
      fun q m => (p.2 _ (Nat.odd_iff.2 (new q m).2.2.2.2.1) (new q m).2.2.2.2.2.2.2).trans (read h q m)⟩
  refine hp_then (hp_for (fun done w L => L = a.L ∧ w.2.s = s ∧ UnderC x g r a ⟨w, L, ν⟩ ∧ ∀ id z, w.1.Has id z → a.w.1.Has id z ∨ ∃ q ∈ done, q.2 = z)
    ⟨rfl, rfl, ⟨k, rfl, rfl, rfl, fun _ _ => .inl⟩, fun _ _ => .inl⟩ ?_) fun _ _ _ d => hp_pure (hp_pure ⟨ν, d.2.2.1⟩)
  rintro done q rest w _ e ⟨rfl, rfl, k', has⟩
  have m : q ∈ out := by simp [e]
  obtain ⟨table, early, whole, shape, odd, fresh, -, now⟩ := new q m
  refine hp_then (hp_keep k'.till.2 (congrArg _ table) (fun h => ⟨⟨whole, odd, now, table ▸ shape⟩, read h q m⟩) fun id y u same =>
    (has id y u).elim (fun u => fresh (same ▸ ((st.1.rows id y u).2.1 (Classical.choice ⟨st.1.sure.some.choose⟩)).z.2.2.1)) fun ⟨p, u, v⟩ => ?_) ?_
  · rw [e, List.map_append, List.nodup_append] at apart
    exact apart.2.2 _ (List.mem_map_of_mem u) _ (.head _) (v ▸ same)
  rintro _ w' _ ⟨rfl, low, S, has', till⟩
  obtain ⟨z, u, v⟩ := List.mem_map.1 (tables ▸ List.mem_map_of_mem (f := Prod.fst) m :)
  exact hp_pure ⟨rfl, rfl, congrArg (·.s) low, k'.trans ⟨till, S ▸ rfl, congrArg (·.i) low, rfl, fun id y n => ((has' id y).1 n).elim .inl fun n => .inr (n.1 ▸ v ▸ (right z u).1)⟩,
    fun id y n => ((has' id y).1 n).elim (fun n => (has id y n).imp_right (.imp fun _ => .imp_left (List.mem_append_left _))) fun n => .inr ⟨q, by simp, n.2.symm⟩⟩
theorem hp_gram (h : a.Within g x) {t} (m : t ∈ x.tables) : hp A (liftO (.lift (stageGrams x t))) a.w a.L fun l w L => ∃ ν, UnderC x g r a ⟨w, L, ν⟩ ∧
    List.Forall₂ (fun p G => Odd G.key ∧ w.2.s.Fixed G.key ∧ G.shape = [t.slab.rows, t.slab.rows] ∧
      ∀ v, Boxed (ν v) G fun l => x.layout.gramOf (a.X x v) p (l.getD 0 0) (l.getD 1 0)) (x.groups t) l := by
  let _ := A.judge
  obtain ⟨_, _, f⟩ := st.1.sure.shape
  obtain ⟨D, On, makes, means⟩ := makes_grams h.laid h.lodged.1 m (h.tables t m).1
  refine hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_of (makes _ f.state.1 (fun k m => Nat.even_iff.1 (f.pending k m).1) 0 0) ?_)))))
  rintro l s ⟨d, len, apart, new, gain, δ, k, is, zero, -⟩
  choose ν on off using fun v => exists_matches apart (a.ν v) (gramsAt x t (a.X x v))
  refine ⟨ν, ⟨st.gains k (fun v key u => off v _ fun n => let ⟨z, n, e⟩ := List.mem_map.1 n; (new z n).2.2.2.1 (e ▸ u)) fun v D μ p _ ok => ?_,
    rfl, rfl, rfl, fun _ _ => .inl⟩, (boxed_grams len new on).imp fun _ _ u => ⟨Nat.odd_iff.2 u.1.2.2.1, u.1.2.2.2.2, u.1.1, u.2⟩⟩
  have paged R n := h.lodged.2 R n v ok.1
  rw [is μ _ fun z n => have q := new _ (List.fst_mem_of_mem_zipIdx n); (p.2 _ (Nat.odd_iff.2 q.2.2.1) q.2.2.2.2).trans (on v z n),
    zero _ ((means d _ _ (h.bits ok.1 t m)).2 ((clean_iff h.laid h.lodged.1 (fun R n => ⟨(paged R n).2, (Fine.clean (h.lodged.1.each R n).1 (paged R n).1).2⟩)
      (h.bits ok.1)).1 ⟨fun t m => ((h.tables t m).2.2 v ok.1).2, fun R n => (paged R n).1⟩ t m)), add_zero]
omit st in
/-- A further array under root C has its values. -/
def Ledger.Shares (L : Ledger) (θ : Hid → Tabs F) (q : ℕ × (Tabs F → Values)) (U : SecretV) : Prop :=
  (U.entry = id ∧ Even U.key ∧ U.shape = [q.1]) ∧ L.Has U (q.2 <| θ ·)
omit st in
theorem Ledger.Shares.grown {L L' : Ledger} {θ q U} (h : L.Shares θ q U) (k : L.Grown L') : L'.Shares θ q U :=
  h.imp_right fun u _ _ _ p => u _ _ _ (k.allows p)
/-- **Root C.** -/
theorem hp_rootMore {sheet more} (h : a.Begun g x) : Treads A (Stage.rootC.V x sheet more) a g (fun _ => r) fun y a' g' => (a'.Rooted g' x y ∧
    ∀ id z, a'.w.1.Has id z → a.w.1.Has id z ∨ ∃ t ∈ x.tables, t.toTable.id = id) ∧ List.Forall₂ (a'.L.Shares a.θ) more y.more := by
  let _ := A.judge
  have fromP {β} {m : V β} {w : All} {L Q} (h : wpg m w.2.s L fun b s => Q b (w.withO w.2.o s)) : wpg (liftO (.lift m)) w L Q :=
    hp_lift (hp_lift (hp_lift (hp_lift (hp_lift h))))
  unfold Treads Stage.rootC.V
  refine hp_bind (hp_get (hp_bind (fromP (hp_wp (wp_require fun closed => hp_bind (fromP (hp_pure (hp_bind (hp_get (hp_bind ?_))))))))))
  replace closed : a.w.1.onU = none := by simpa using closed
  refine (UnderC.refl (x := x) st).serves serves_addPool fun _ o₁ s₁ L₁ k₁ _ _ => ?_
  have st₁ := k₁.till.2
  refine hp_bind (hp_lift (hp_mono (serves_layRootC (fun _ _ t _ => st₁.1.tables.map (· t.toTable.id)) _ st₁.1.sure st₁.1.b.1) ?_))
  rintro f₂ _ L₂ ⟨b, _, o₂, s₂, rfl, goes, ⟨rfl, hashed, -, -, rel₂⟩, pass⟩
  have k₂ : UnderC x g r a ⟨_, L₂, a.ν⟩ := k₁.trans ⟨st₁.goes goes (fun _ _ _ => rfl) (fun t m => .inl (hashed ▸ m)) fun h D μ p v => pass h D μ p.1 v trivial,
    rfl, rfl, goes.after.registers _ (by decide), fun _ _ => .inl⟩
  refine hp_bind (hp_get ?_)
  extract_lets rest
  have start := UnderC.refl (x := x) k₂.till.2
  suffices ∀ w L ν, UnderC x g r ⟨(a.w.1, b, a.w.2.d, a.w.2.i, o₂, s₂), L₂, a.ν⟩ ⟨w, L, ν⟩ → wpg (rest ()) w L _ by
    refine hp_ite (fun _ => hp_bind (hp_get (hp_bind (fromP (hp_pure (hp_bind ?_)))))) fun _ => this _ _ _ start
    exact start.serves serves_addSpare fun _ _ _ _ k _ _ => this _ _ _ k
  intro w₃ L₃ ν₃ k₃
  refine hp_then (hp_mapM (fun l us w L => UnderC x g r _ ⟨w, L, ν₃⟩ ∧ List.Forall₂ (L.Shares a.θ) l us) ⟨k₃, .nil⟩ fun _ q _ _ w L _ ⟨k, all⟩ => ?_) ?_
  · have θ : L.mind.tabs = a.θ := by unfold Mind.tabs; rw [show L.mind.get _ = _ from (k₂.trans k).tables]; rfl
    have k' : UnderC x g r ⟨w, L, ν₃⟩ ⟨w, L.think fun m => m.say (q.2 <| m.tabs ·), ν₃⟩ := ⟨k.till.2.think (fun n m => Mind.get_set_ne (by rintro rfl; simp at m))
      (.inl (congrFun (Mind.get_set_ne (by decide)) 5)), rfl, rfl, Mind.get_set_ne (by decide), fun _ _ => .inl⟩
    refine hp_bind (fromP (hp_ghost (k'.serves (serves_addShared fun i _ => ?_) fun U _ _ _ u _ z =>
      And.intro (k.trans u) (List.rel_append (all.imp fun _ _ z => Ledger.Shares.grown z u.till.1.grown) (.cons ⟨⟨z.2.2.1, z.2.2.2.1, z.2.2.2.2.1⟩,
        by have has := z.2.2.2.2.2; erw [Mind.next_say, θ] at has; exact has⟩ .nil)))))
    erw [Mind.next_say]; exact (k.till.2.1.tables.mono k'.till.1.grown.le).map (q.2 · [i])
  clear k₃ w₃ L₃; rintro us w₃ L₃ ⟨k₃, shares⟩
  set a₃ : Spot' := ⟨w₃, L₃, ν₃⟩
  obtain ⟨h₃, X₃⟩ := (k₂.trans k₃).begun h
  have settled : a₃.L.Settled (a₃.X x) := k₃.till.2.1.tables.map x.layout.laid
  have k₄ : UnderC x g r a₃ ⟨a₃.w, a₃.L.think (Mind.chainSums x), a₃.ν⟩ := ⟨k₃.till.2.think (fun n m => (Mind.get_set_ne (by rintro rfl; simp at m)).trans
    (Mind.get_set_ne (by rintro rfl; simp at m))) (.inl ((congrFun ((Mind.get_set_ne (by decide)).trans Mind.get_set) 5).trans (Function.update_of_ne (by decide) ..))),
    rfl, rfl, (Mind.get_set_ne (by decide)).trans (Mind.get_set_ne (by decide)), fun _ _ => .inl⟩
  refine hp_bind (fromP (hp_ghost (hp_bind ?_)))
  rw [show Sheet.addChain.V sheet x.tables = Sheet.addSums.V sheet [16 * 12 / c, 12]
    (8 * 10 * 32 * c * (x.tables.map fun t => Table.places.V t.toTable * Table.rows.V t.toTable).sum) from rfl]
  refine k₄.serves (serves_addSums ?_ fun v p l _ => ?_) ?_
  · exact Mind.next_say ▸ (settled.mono k₄.till.1.grown.le).map fun y (l : List ℕ) => (x.chain.sifting c).Z x.layout y (192 / c * l[0]! + l[1]!) l[2]!
  · erw [Mind.next_say]
    have := Sifting.Z_small h₃.chain.fits h₃.chain.bits (entries_iff.2 (List.forall_mem_map.2 fun t m _ a _ b _ d _ e _ f _ k =>
      have u := h₃.toWithin.bits p t m _ a _ b _ d _ (h₃.laid.2.2.1 ▸ e) _ f _ k; u.1 ▸ u.2)) (192 / c * l[0]! + l[1]!) l[2]!
    rwa [h₃.laid.2.2.1, show x.layout.tables = x.tables.map (·.slab) from rfl, List.map_map] at this
  rintro Z o₅ s₅ L₅ k₅ e₅ ⟨-, -, -, -, picks, -, shape, has⟩
  refine hp_bind (k₅.serves serves_commit fun _ o₆ s₆ L₆ k₆ e₆ _ => ?_)
  refine hp_then (P := fun f w L => L = L₆ ∧ ∃ s, w = (a₃.below o₆ s L₆).w ∧ UnderC x g r a₃ (a₃.below o₆ s L₆) ∧ ∀ y ∈ f, y.Held L₆ ∧ y.Fixed s ∧
    ∃ z ∈ x.fingerprint, y.tables = z.tables ∧ ∀ l, z.Formed l False → y.Formed l False) (hp_optionMapM (fun _ => ⟨rfl, _, rfl, k₆, fun _ m => by cases m⟩) fun y e => ?_) ?_
  · subst e; generalize x.fingerprint = z at rel₂
    cases rel₂; rename_i z rel
    refine fromP (hp_of (wp_printPoint (fineP k₆.till.2.1.sure) 0 0 0 b) fun y' s ⟨gain, e, fixed, _⟩ => ⟨rfl, s, rfl,
      k₆.trans ⟨k₆.till.2.gains gain (fun _ _ _ => rfl) fun _ _ _ _ _ _ => (add_zero _).symm, rfl, rfl, rfl, fun _ _ => .inl⟩, fun _ m => ?_⟩)
    cases m
    have := (k₃.trans k₆).held rel.2
    exact ⟨by rw [e]; exact { this with room := { this.room with } }, fixed, z, rfl, by rw [e, rel.1],
      fun l f => by rw [e, rel.1]; exact { f with sized := { f.sized with } }⟩
  rintro f₇ _ _ ⟨rfl, s₇, rfl, k₇, ready⟩
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (hp_mono (hp_chainTest rfl h.chain picks.linear (settled.mono k₇.till.1.grown.le) ?_
    (fun v D μ p card u l u' k u'' => (has.after e₆ v D μ p _ (shape ▸ .cons u (.cons u' (.cons u'' .nil)))).trans (congrFun₂ Mind.next_say ..)) k₇.till.2.1.sure) ?_)))))
  · unfold Mind.stacked
    rw [show _ = _ from (after_trans e₅ e₆).registers "stage" (by decide)]
    erw [Mind.get_set_ne (name := "next") (by decide), Mind.get_set, Function.update_self]; rfl
  rintro ⟨zs, onSums⟩ ⟨o₈, s₈⟩ L₈ ⟨u, w₈, new, named⟩
  choose ν off on using fun v => (named v (a₃.ν v)).2
  have each {P} (n : List.Forall₂ P x.tables zs) z (m : z ∈ zs) : ∃ t, P t z := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact ⟨_, n.get (n.length_eq ▸ hi) hi⟩
  have k₈ : UnderC x g r _ ⟨_, L₈, ν⟩ := ⟨k₇.till.2.went w₈ (fun v key m => off v key fun n => by
      obtain ⟨z, n', rfl⟩ := List.mem_map.1 n; obtain ⟨_, _, _, le, _⟩ := each new z n'; exact m.1.not_ge le)
    fun v D μ p _ _ => congrArg _ ((named v μ).1 (List.forall₂_iff_get.2 ⟨new.length_eq, fun i n n' =>
      (p.2 _ (new.get n n').2.1 (new.get n n').2.2.2).trans ((on v).get n n')⟩)), rfl, rfl, w₈.after.registers _ (by decide), fun _ _ => .inl⟩
  have h₈ := ((k₇.trans k₈).begun h₃).1
  refine hp_then (hp_keepClaims (x := x) k₈.till.2 fun y m => by
    obtain ⟨held, fixed, z, n, e, formed⟩ := ready y m
    have := h₈.print z n; unfold Fingerprint.V.Roomy Fingerprint.V.Codes Fingerprint.V.shown at this ⊢; rw [← e] at this
    exact ⟨this.1.imp_left (formed _), k₈.held held, fixed.imp_left (.imp (w₈.after.fixed _) (.imp (w₈.after.fixed _) (w₈.after.fixed _))), this.2⟩) ?_
  rintro _ w₉ L₉ ⟨ν₉, k₉⟩
  refine hp_then (hp_mapM (fun l ls w L => ∃ ν', UnderC x g r ⟨w₉, L₉, ν₉⟩ ⟨w, L, ν'⟩ ∧ List.Forall₂ (fun t => List.Forall₂ (fun p G => Odd G.key ∧ w.2.s.Fixed G.key ∧
    G.shape = [t.slab.rows, t.slab.rows] ∧ ∀ v, Boxed (ν' v) G fun l => x.layout.gramOf (a₃.X x v) p (l.getD 0 0) (l.getD 1 0)) (x.groups t)) l ls) ⟨_, .refl k₉.till.2, .nil⟩ ?_) ?_
  · rintro l t _ ls ⟨S, w⟩ L e ⟨ν', k, all⟩
    obtain ⟨h', X'⟩ := (((k₇.trans k₈).trans k₉).trans k).begun h₃
    refine lift_grams ▸ hp_mono (hp_gram k.till.2 h'.toWithin (by simp [e])) ?_
    rintro G _ _ ⟨_, k', new⟩
    exact ⟨_, k.trans k', List.rel_append
      (all.imp fun _ _ => .imp fun _ _ ⟨o, b, d, e⟩ => ⟨o, (k'.boxed b e).1, d, (k'.boxed b e).2⟩) (.cons (X' ▸ new) .nil)⟩
  rintro grams w L ⟨ν', k, grams⟩
  have late := ((k₇.trans k₈).trans k₉).trans k
  have all := (k₂.trans k₃).trans late
  obtain ⟨h', X'⟩ := late.begun h₃
  refine hp_pure ⟨ν', g, all.till.1, all.till.2, ⟨⟨h'.toWithin, all.onU.trans closed, X' ▸ grams, X' ▸ List.forall₂_iff_get.2 ⟨new.length_eq, fun i n n' => ?_⟩⟩, all.rows⟩,
    shares.imp fun _ _ z => Ledger.Shares.grown z late.till.1.grown⟩
  obtain ⟨shape, odd, -, fixed⟩ := new.get n n'
  exact ((k₉.trans k).boxed fixed fun v l => by rw [shape]; exact congrFun ((on v).get n n') l).elim (⟨odd, ·, shape, ·⟩)
theorem hp_rootC {sheet} (h : a.Begun g x) : Treads A (Stage.rootC.V x sheet []) a g (fun _ => r) fun y a' g' =>
    a'.Rooted g' x y ∧ ∀ id z, a'.w.1.Has id z → a.w.1.Has id z ∨ ∃ t ∈ x.tables, t.toTable.id = id :=
  letI := A.judge; hp_mono (hp_rootMore st h) fun _ _ _ => .imp fun _ => .imp fun _ => .imp_right (.imp_right And.left)
end Readable.Direct
