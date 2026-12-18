-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for the steps that sort terms by the advised arrays in them. -/
import Direct.Transcript
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
theorem overAll_tied {R} [CommRing R] (x : List ℕ → R) : ∀ ns a, overAll ns (fun l => if l = a then x l else 0) = if List.Forall₂ (· < ·) a ns then x a else 0
  | [], a => by cases a <;> simp [overAll]
  | n :: ns, [] => by
    have this (ns) : overAll ns (fun _ => (0 : R)) = 0 := by induction ns <;> simp [overAll, *]
    simp [overAll, this]
  | n :: ns, j :: a => by
    have this (i) := overAll_tied (fun l => if i = j then x (i :: l) else 0) ns a
    simp only [← ite_and, and_comm (b := _ = j)] at this
    simp only [overAll, List.cons.injEq, this]; simp [ite_and]
theorem overAll_hom {R} [CommRing R] {E} (φ : (E → R) →+ R) : ∀ (ns) (f : List ℕ → E → R), φ (fun e => overAll ns (f · e)) = overAll ns fun l => φ (f l)
  | [], _ => rfl
  | n :: ns, f => by simp only [overAll, ← overAll_hom φ ns, ← map_sum]; congr; funext; simp
theorem overAll_within {R} [CommRing R] : ∀ {ns} {f g : List ℕ → R}, (∀ l, List.Forall₂ (· < ·) l ns → f l = g l) → overAll ns f = overAll ns g
  | [], _, _, h => h _ .nil
  | _ :: _, _, _, h => sum_congr rfl fun _ m => overAll_within fun _ u => h _ (.cons (mem_range.1 m) u)
theorem sumT_parts {R} [CommRing R] {σ : Leaves R} {e ρ} (p : KL.Term → Bool) (ts) : sumT σ e ts ρ = sumT σ e (ts.filter p) ρ + sumT σ e (ts.filter (not ∘ p)) ρ :=
  (sumT_perm (List.filter_append_perm p ts).symm).trans (sumT_append ..)
theorem prodF_ties {R} [CommRing R] {σ : Leaves R} {e ρ} : ∀ {vs : List Var} {as : List Aff}, as.length = vs.length →
    prodF σ ρ (vs.zipWith (.tie 0, [var ·, ·]) as) e = if vs.map e = as.map (Aff.val e) then 1 else 0
  | [], [], _ => by simp
  | v :: vs, a :: as, h => by simp [prodF_ties (Nat.succ.inj h), ← ite_and, and_comm]
/-- The terms are the sum of the weights times the array. -/
theorem sumT_weights {R} [CommRing R] {σ : Leaves R} {ρ id ns} {vs : List Var} (apart : vs.Nodup ∧ vs.length = ns.length)
    (box : ∀ i, σ id i ≠ 0 → List.Forall₂ (· < ·) i ns) {ts : List KL.Term}
    (h : ∀ t ∈ ts, t.fs.countP (·.1 = .leaf id) = 1 ∧ t.free ⊆ [] ∧ ∀ v ∈ vs, v ∉ t.bound) :
    sumT σ (envAt [] []) ts ρ = overAll ns fun l => sumT σ (envAt vs l) (ts.filterMap (untied vs id)) ρ * σ id l := by
  induction ts with
  | nil => simpa using overAll_hom (0 : (Unit → R) →+ R) ns 0
  | cons t ts ih =>
    obtain ⟨one, shut, off⟩ := h t (.head _)
    obtain ⟨f, e⟩ := List.length_eq_one_iff.1 (List.countP_eq_length_filter ▸ one)
    have head : f.1 = .leaf id := of_decide_eq_true (List.mem_filter.1 (show f ∈ t.fs.filter _ from e ▸ List.mem_singleton_self f) :).2
    generalize r : t.fs.filter (not ∘ fun f => f.1 = .leaf id) = fs
    have perm : t.fs.Perm (f :: fs) := by have := List.filter_append_perm (·.1 = Head.leaf id) t.fs; rw [e] at this; exact r ▸ this.symm
    let φ : (Env → R) →+ R := ⟨⟨fun g => t.coef * sumOver t.bound g (envAt [] []), by simp [Pi.zero_def]⟩, fun a b => by simp [Pi.add_def, sumOver_add, mul_add]⟩
    have : t.val σ ρ (envAt [] []) = overAll ns fun l => φ fun e => if l = f.2.map (Aff.val e) then prodF σ ρ fs e * σ id l else 0 := by
      refine .trans (congrArg φ (funext fun e => ?_)) (overAll_hom φ ns _)
      rw [overAll_tied (prodF σ ρ fs e * σ id ·), prodF_perm perm, prodF_cons, head, mul_comm]
      split; exacts [rfl, mul_eq_zero_of_right _ (not_not.1 (mt (box _) ‹_›))]
    let ψ : (Bool → R) →+ R := Pi.evalAddMonoidHom (fun _ => R) true + Pi.evalAddMonoidHom (fun _ => R) false
    rw [sumT_cons, ih fun u m => h u (.tail _ m), this]
    refine (show _ = ψ _ from rfl).trans ((overAll_hom ψ ns fun l b => cond b _ _).trans (overAll_within fun l m => ?_))
    have len := m.length_eq.trans apart.2.symm
    simp only [List.filterMap_cons, untied, List.partition_eq_filter_filter, e, r]
    split_ifs with u; swap
    · have this (e) : l ≠ f.2.map (Aff.val e) := fun x => u (by simp [← len, x])
      simp [ψ, φ, this]
    rw [sumT_cons, add_mul, Term.val, mul_assoc, mul_comm (sumOver ..), ← sumOver_mul]
    refine congrArg₂ (HAdd.hAdd : R → R → R) (congrArg _ (.trans (sumOver_env t.vars (fun a b x => ?_) _ _ _ fun v c d => absurd (shut (Term.mem_free.2 ⟨c, d⟩)) nofun)
      (sumOver_ext _ _ (f := fun e => if l = f.2.map (Aff.val e) then prodF σ ρ fs e * σ id l else 0) fun a x => ?_))) rfl
    · have sub g (c : g ∈ f :: fs) := fun y d v u => x v (mem_varsOf.2 ⟨g, perm.mem_iff.2 c, y, d, u⟩)
      rw [prodF_env fs fun v c => let ⟨g, p, y, d, u⟩ := mem_varsOf.1 c; sub g (.tail _ p) y d v u,
        List.map_congr_left fun y d => Aff.congr y (sub f (.head _) y d)]
    · have : vs.map a = l := (List.map_congr_left fun v c => x v (off v c)).trans
        (List.ext_getElem (by simp [len]) fun i p q => by simp [envAt, apart.1.idxOf_getElem, q])
      simp [prodF_ties u, this, mul_comm]
variable [Setting] {ω : World} {name : String} {s : Transcript} {st : State} {ts : List KL.Term}
instance : Nonempty Point := ⟨0, 0, 0, 0, 0⟩
/-- The value of terms at a point of the world. -/
def World.sum (ω : World) (ts : List KL.Term) (e : Env) : F := let z := Classical.epsilon ω.has; sumT (overP.T z.τ) e ts (overP.C z.τ z.ρ)
def World.Closed (ω : World) (ts : List KL.Term) (vs : List Var) : Prop := ∀ t ∈ ts, (∀ f ∈ t.fs, overP.H ω.seen f) ∧ t.free ⊆ vs
theorem World.Closed.filter {vs} (h : ω.Closed ts vs) (p) : ω.Closed (ts.filter p) vs := fun t m => h t (List.mem_of_mem_filter m)
theorem den_ofTerms {vs} {g : Values} (h : ω.Closed ts vs) (v : ∀ z, ω.has z → ∀ l, sumT (overP.T z.τ) (envAt vs l) ts (overP.C z.τ z.ρ) = g l) :
    den ω (Ex.ofTerms ts vs) fun l => if l.length = vs.length then g l else 0 := fun _ le _ _ a =>
  Reads.ofTerms (fun t m => (h t m).imp_left fun u f c => overP.mono (fun _ _ => le.2.2.1 _) (u f c))
    (fun {_ f g} u e n => u.elim (fun ⟨c, x⟩ => .inl ⟨c, (n (x ▸ rfl)).trans x⟩) fun u => .inr (e ▸ u)) a fun z m => v z (le.2.1 z m) _
theorem overP_half (τ) : overP.T τ (2 ^ 40 + 6) = fun _ => 2⁻¹ := by funext; simp [overP, Itself, Advised, isAdvised, ints]
variable (m : Means ω s st)
include m
theorem Means.sum {vs} (h : ω.Closed ts vs) (z) (u : ω.has z) (e) : sumT (overP.T z.τ) e ts (overP.C z.τ z.ρ) = ω.sum ts e := by
  have k := m.steady z _ u (Classical.epsilon_spec ⟨z, u⟩)
  have w : (if classed then z.τ wordsNumber else 0) = if classed then _ else 0 :=
    ite_congr rfl (fun c => k.1 _ (ω.first _ (Setting.worded (by simpa [classed] using c)))) fun _ => rfl
  refine sumT_congr _ (fun i c => ?_) (fun n c => ?_) fun _ _ _ _ => rfl
  · obtain ⟨t, a, f, b, c⟩ := mem_ids.1 c
    obtain ⟨_, rfl⟩ | ⟨j, p, q, r⟩ | ⟨p, -⟩ := (h t a).1 f b
    · rw [List.mem_singleton.1 c, overP_half, overP_half]
    · rw [r] at c; cases List.mem_singleton.1 c; simp only [overP, w, q, if_true, if_neg fun x : Itself i => by have := x.range; omega]
    obtain p | p := p i c; · simp only [overP, if_pos p.1, k.1 i p.2]
    have same {τ τ' : Leaves F} {j} (e : τ (j / 8) = τ' (j / 8)) : ints τ (2⁻¹ : F) j = ints τ' 2⁻¹ j := by unfold ints; rw [e]
    simp only [overP, w, same (k.1 _ p.2.2.2), if_neg fun x : Itself i => by have := x.range; have := p.2; omega]
  · obtain ⟨t, a, f, b, c⟩ := mem_names.1 c
    obtain ⟨_, rfl⟩ | ⟨j, -, -, r⟩ | ⟨-, p⟩ := (h t a).1 f b
    · cases c
    · rw [r] at c; cases c
    obtain rfl | ⟨_, p⟩ := p n c; exacts [by simp only [overP, if_true], by simp only [overP, k.2 _ _ p]]
theorem Means.taken (p) : let ts := (total s.known.toList 0).1; ω.Closed ts [] ∧ ∀ c, (∀ z, ω.has z → ω.sum (ts.filter p) (envAt [] []) = c) →
    Means ω { s with known := #[.ofTerms (ts.filter (not ∘ p)) [] []] } { st with known := st.known - c } := by
  obtain ⟨l, d, e⟩ := m.known
  obtain ⟨a, b⟩ := den_total d 0 m.level.1.le
  intro ts
  have shut : ω.Closed ts [] := fun t u => ⟨(a.2 t u).1, fun v w => let ⟨x, y⟩ := Term.mem_free.1 w; (m.level.2 v (((a.2 t u).2.2 v x).2.resolve_left y)).elim⟩
  refine ⟨shut, fun c h => { m with known := ⟨[_], .cons (den_app (den_ofTerms (shut.filter _) (g := fun _ => st.known - c) fun z u _ => ?_) .nil) .nil, by simp⟩ }⟩
  have same {p e e'} : sumT (overP.T z.τ) e (ts.filter p) (overP.C z.τ z.ρ) = sumT _ e' _ _ :=
    sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun t a v b => nomatch (shut.filter p t a).2 b
  rw [← e, ← b z u, ← h z u, ← m.sum (shut.filter p) z u, sumT_parts p ts, same (e := z.e), add_sub_cancel_left]; exact same
theorem Means.weighed {a b} (h : den ω a b) : ∃ w c, ((∀ i, b.entry i ≠ 0 → List.Forall₂ (· < ·) i b.shape) → c = overAll b.shape fun i => clip (tops b.shape) w i * b i) ∧
    ∃ s' x, Means ω s' { st with known := st.known - c } ∧ s'.script = s.script ∧ den ω x ⟨b.shape, w⟩ ∧
      ∀ β (f : Leaf → W β), (monadLift (adviceWeights name a >>= f) : P β) s = (monadLift (Readable.define name x >>= f) : P β) s' := by
  obtain ⟨shut, take⟩ := m.taken (·.fs.countP (·.1 = .leaf a.id) = 1)
  replace shut := shut.filter (·.fs.countP (·.1 = .leaf a.id) = 1)
  generalize e : List.filter _ _ = ts at shut take
  let vs := a.shape.mapIdx fun i n => (⟨n - 1, unusedIn ts + i⟩ : Var)
  have named : vs.map (·.name) = .range' (unusedIn ts) a.shape.length := List.ext_getElem (by simp [vs]) (by simp [vs])
  have tied : ω.Closed (ts.filterMap (untied vs a.id)) vs := fun _ o => by
    obtain ⟨t, u, r⟩ := List.mem_filterMap.1 o
    rw [untied, List.partition_eq_filter_filter] at r; split at r <;> (try split at r) <;> cases r
    rename_i f fs r _; obtain ⟨p, rfl⟩ := Prod.mk.inj r
    have mem : f ∈ t.fs := List.mem_of_mem_filter (p ▸ List.mem_singleton_self f)
    have tie g (c : g ∈ vs.zipWith (Head.tie 0, [var ·, ·]) f.2) : ∃ v ∈ vs, ∃ y ∈ f.2, g = (.tie 0, [var v, y]) := by
      rw [← List.map_uncurry_zip_eq_zipWith] at c; obtain ⟨q, d, rfl⟩ := List.mem_map.1 c; exact ⟨_, (List.of_mem_zip d).1, _, (List.of_mem_zip d).2, rfl⟩
    refine ⟨fun g c => (List.mem_append.1 c).elim (fun c => let ⟨_, _, _, _, x⟩ := tie g c; x ▸ overP.tie) fun c => (shut t u).1 g (List.mem_of_mem_filter c), fun v c => ?_⟩
    obtain ⟨c, d⟩ := Term.mem_free.1 c; obtain ⟨g, c, y, p, q⟩ := mem_varsOf.1 c
    have no g c y p q : False := nomatch (shut t u).2 (Term.mem_free.2 ⟨mem_varsOf.2 ⟨g, c, y, p, q⟩, d⟩)
    obtain c | c := List.mem_append.1 c; swap; · exact (no g (List.mem_of_mem_filter c) y p q).elim
    obtain ⟨_, i, _, j, rfl⟩ := tie g c
    obtain _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ := p; exacts [List.mem_singleton.1 q ▸ i, (no f mem _ j q).elim]
  refine ⟨fun l => ite _ _ _, ite _ _ (ω.sum ts (envAt [] [])), (if_pos ·), _, weightsAmong ts a.id a.shape, take _ fun z u => ?_, rfl,
    ⟨h.1, den_ofTerms tied fun z u _ => m.sum tied z u _⟩, fun _ _ => by rw [← e]; simp only [adviceWeights, takeTermsOf, List.partition_eq_filter_filter]; rfl⟩
  split; swap; · rfl
  have is := (leaf_reads h).2 z u
  rw [← m.sum shut z u, sumT_weights (vs := vs) (ns := b.shape) ⟨.of_map _ (named ▸ List.nodup_range' ..), by simp [vs, h.1]⟩ (by rwa [is]) fun t c => ⟨?_, (shut t c).2, fun v p q => ?_⟩]
  · refine overAll_within fun l p => ?_
    rw [is, m.sum tied z u, clip, if_pos, if_pos (by simp [h.1, p.length_eq])]
    exact List.forall₂_map_right_iff.2 (p.imp fun _ _ => Nat.le_sub_one_of_lt)
  · subst e; simpa using (List.mem_filter.1 c).2
  · have : v.name + 1 ≤ unusedIn ts := le_foldr_max (List.mem_flatMap.2 ⟨t, c, List.mem_map_of_mem q⟩)
    have := List.mem_range'_1.1 (named ▸ List.mem_map_of_mem p); omega
omit m
@[den] theorem den_defineApart {a b} : den ω a b → den ω (defineApart name a) (V.define b >>= fun y => pure y.toArrV) := fun h => by
  intro ω le s st y s' k last result m run go
  have h := Sem.mono le h
  have leaf {ω} {x : Leaf} {y : LeafV} (h : den ω x y) : den ω (x : Arr) y.toArrV := ⟨h.1, den_leaf h⟩
  by_cases c : s.advised.isEmpty ∨ advisedIn a.body.2 = []
  · refine den_bind (M := W) (den_define (name := name) h) (fun _ _ _ _ d => den_pure (leaf d)) _ le_rfl _ _ _ _ _ _ _ m (.trans ?_ run) go
    simp only [defineApart, monadLift, MonadLift.monadLift, W.run_bind, W.run_get, if_pos c]
  obtain ⟨shape, -, shut, value⟩ := body_reads m.level h.2
  let v x l := ω.sum (a.body.2.filter fun t => (advisedIn [t]).isEmpty != x) (envAt a.body.1 l)
  have two : den ω (a.only true) ⟨b.shape, fun l => ite _ (v true l) _⟩ :=
    ⟨h.1, den_ofTerms (World.Closed.filter shut _) fun z u _ => m.sum (World.Closed.filter shut _) z u _⟩
  have one : den ω (a.only false) ⟨b.shape, fun l => ite _ (if In l (tops a.shape) then b l - v true l else v false l) _⟩ :=
    ⟨h.1, den_ofTerms (World.Closed.filter shut _) fun z u l => by
      split; swap; · exact m.sum (World.Closed.filter shut _) z u _
      have := congrFun (value z u) l
      rw [bodyVal, shape, clip, clip, if_pos ‹_›, if_pos ‹_›] at this
      rw [eq_sub_iff_add_eq, ← this, ← show _ = v true l from m.sum (World.Closed.filter shut _) z u _]
      convert (sumT_parts _ _).symm using 4; exacts [by funext; simp, rfl]⟩
  have := den_bind (M := W) (g := fun p => V.define _ >>= fun q => pure ⟨b.shape, p.entry + q.entry⟩) (den_define (name := name) one)
    (fun _ l x _ p => den_bind (den_define (name := name) (Sem.mono l two)) fun _ l y _ q => den_pure (show den _ (Arr.mk a.shape fun is => x is + y is) _ from
      ⟨h.1, den_funAdd (den_leaf (Sem.mono l p)) (den_leaf q)⟩)) _ le_rfl _ _ _ _ k _ _ m (.trans (by
    simp only [defineApart, monadLift, MonadLift.monadLift, W.run_bind, W.run_get, if_neg c]) run) go
  refine (congrArg (fun w => Acted _ _ _ _ (k ⟨b.shape, w⟩ st)) (funext fun l => ?_)).mp this
  simp only [Pi.add_apply, clip, h.1]; split; swap; · exact add_zero _
  rw [if_pos, if_pos, sub_add_cancel] <;> simpa [← h.1, ← shape, KL.tops] using List.Forall₂.length_eq ‹List.Forall₂ _ l (tops b.shape)›
@[den] theorem den_absorbKnown : den ω absorbKnown (V.absorb >>= fun _ => pure ()) := by
  intro ω _ s st y s' k last result m run go
  ran [absorbKnown, hasAdvice] at run; split at run; swap
  · exact den_discard den_absorb _ le_rfl _ _ _ _ _ _ _ m (by simpa using run) go
  obtain ⟨shut, take⟩ := m.taken (advisedIn [·] ≠ [])
  have waits := den_app (den_ofTerms (shut.filter (advisedIn [·] ≠ [])) fun z u _ => m.sum (shut.filter _) z u _) (List.Forall₂.nil)
  have := den_bind (M := P) (den_discard den_absorb) (fun _ l _ _ _ => show den _ (monadLift (addKnown _) : P _) _ from den_addKnown (Sem.mono l waits))
    _ le_rfl _ _ _ _ k _ _ (take _ fun _ _ => rfl) (by simp only [absorbAside, takeTermsOf, List.partition_eq_filter_filter] at run; exact run) go
  exact (congrArg (fun c => Acted _ _ _ _ (k () { st with known := c })) (sub_add_cancel ..)).mp this
/-- Some weights w leave the claim with their terms, if x is 0 outside its shape. -/
def V.adviceWeights (x : LeafV) : V LeafV := fun k s => .any fun l =>
  let w : Values := clip (tops x.shape) fun i => l.tail[flat (tops x.shape) i]!
  let c := if ∀ i, x.entry i ≠ 0 → List.Forall₂ (· < ·) i x.shape then overAll x.shape fun i => w i * x i else l.head!
  k { shape := x.shape, entry := w } { s with known := s.known - c }
@[den] theorem den_adviceWeights {a b} : den ω a b → den ω (adviceWeights name a) (V.adviceWeights b) := fun h => by
  intro ω le s st y s' k last result m run go
  obtain ⟨w, c, e, t, x, n, p, d, r⟩ := m.weighed (name := name) (Sem.mono le h)
  refine .any (c.val :: (box (tops b.shape)).map (w · |>.val)) ?_
  have : clip (tops b.shape) (fun i => (((box (tops b.shape)).map (w · |>.val))[flat (tops b.shape) i]! : F)) = clip (tops b.shape) w :=
    funext fun i => if_ctx_congr .rfl (fun u => by simp [box_flat u]) fun _ => rfl
  simp only [List.tail_cons, this, List.head!_cons, ZMod.natCast_zmod_val]
  rw [ite_eq_right_iff.2 fun u => (e u).symm, ← p]
  exact den_define d _ le_rfl _ _ _ _ _ _ _ n (by simpa only [bind_pure, run] using (r _ pure).symm) go
end Readable.Direct
