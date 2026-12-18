-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tenants' row values become those of their house. -/
import Mixed.HouseFold
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] [Unclassed] {x : Stage.V} {l : Lodging.V} {X : House.V} {w : All} {s : State} {first : ℕ} {cs : List Claims}
local notation "c" => cardCount
/-- The numbers of one tenant differ, and so do those of two sides. -/
def Numbered (X : House.V) (cs : List Claims) (first count : ℕ) : Prop := cs.length = X.tenants.length ∧ ∃ cut, ∀ p ∈ X.tenants.zip cs,
  (p.2.map (·.2)).Nodup ∧ ∀ q ∈ p.2, (first ≤ q.2 ∧ q.2 < first + count) ∧ (p.1.toTenancy.side = 0 ↔ q.2 < cut)
theorem shared_at {count σ L D t p q card j1 j2 row} (B : X.Built) (h : Numbered X cs first count) (m : p ∈ X.tenants.zip cs) (n : q ∈ p.2)
    (h1 : j1 < p.1.toTable.J1) (h2 : j2 < p.1.toTable.J2) : X.shared σ L D t cs q.2 card (House.V.page p.1 j1 j2) row =
      ∑ a ∈ range p.1.toTable.A, ∑ lane ∈ range 32, q.1.weight a lane * X.seen σ L D t true p.1 card j1 a j2 row lane := by
  obtain ⟨len, cut, h⟩ := h
  have once : ((X.tenants.zip cs).map (·.1)).Nodup := by rw [List.map_fst_zip len.ge]; exact B.apart.of_map _
  rw [House.V.shared, ← List.sum_toFinset _ (once.of_map _), sum_eq_single_of_mem p (List.mem_toFinset.2 m) fun p' m' ne => ?_,
    sum_eq_single_of_mem j1 (mem_range.2 h1) fun k1 _ ne => sum_eq_zero fun k2 u => if_neg fun e => ne
      (B.at_inj (b := 0) (List.of_mem_zip m).1 h2 (mem_range.1 u) (B.pos (List.of_mem_zip m).1).2.1 e rfl).1.symm,
    sum_eq_single_of_mem j2 (mem_range.2 h2) fun k2 u ne => if_neg fun e : House.V.page p.1 j1 j2 = House.V.page p.1 j1 k2 => ne (Nat.add_left_cancel e).symm, if_pos rfl]
  · refine sum_congr rfl fun a _ => sum_congr rfl fun lane _ => congrArg (· * _) ?_
    rw [Claims.named, ← List.sum_toFinset _ ((h p m).1.of_map _), sum_eq_single_of_mem q (List.mem_toFinset.2 n) fun q' n' ne => by
      rw [if_neg fun e => ne (List.inj_on_of_nodup_map (h p m).1 (List.mem_toFinset.1 n') n e.symm), zero_mul], if_pos rfl, one_mul]
  rw [List.mem_toFinset] at m'
  refine sum_eq_zero fun k1 u => sum_eq_zero fun k2 v => ite_eq_right_iff.2 fun e => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => mul_eq_zero_of_left
    (List.sum_eq_zero (List.forall_mem_map.2 fun q' n' => mul_eq_zero_of_left (if_neg fun same => ?_) _)) _
  have a := (List.of_mem_zip m).1; have b := (List.of_mem_zip m').1
  have side : p'.1.toTenancy.side = p.1.toTenancy.side := by
    have := ((h p m).2 q n).2; have := ((h p' m').2 q' n').2; have := (B.each _ a).2.1; have := (B.each _ b).2.1; omega
  have zero (y : Tenant.V) : X.place y 0 = 0 := by simp [House.V.place]
  refine @List.Pairwise.forall _ _ _ ⟨fun _ _ k u => k u.symm⟩ (B.alone (σ := fun _ => p.1.toTenancy.side = 0) (q := 0)) _ a _ b
    (fun e => ne (List.inj_on_of_nodup_map once m' m e.symm)) ⟨⟨?_, _, h1, _, (B.pos a).2.1, _, h2, rfl, (zero _).symm⟩, ?_,
      _, mem_range.1 u, _, (B.pos b).2.1, _, mem_range.1 v, e, (zero _).symm⟩ <;> simp [Tenant.V.here, Sides.at, side]
theorem shared_low {count σ L D t n card p row} (h : Numbered X cs first count) (lt : n < first) : X.shared σ L D t cs n card p row = 0 :=
  List.sum_eq_zero (List.forall_mem_map.2 fun q m => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ite_eq_right_iff.2 fun _ => sum_eq_zero fun _ _ =>
    sum_eq_zero fun _ _ => mul_eq_zero_of_left (List.sum_eq_zero (List.forall_mem_map.2 fun z n => by
      obtain ⟨-, _, h⟩ := h; rw [if_neg (lt.trans_le ((h q m).2 z n).1.1).ne, zero_mul])) _)
/-- New secrets since s. -/
def NewKeys (keys : List ℕ) (s s' : State) : Prop := keys.Nodup ∧ ∀ k ∈ keys, Odd k ∧ ¬s.Fixed k ∧ s'.Fixed k
def Stages.V.Shaped (S : Stages.V) : Prop := ∀ i z, S.Has i z → z.table.id = i ∧ z.z.entry = id ∧ z.z.shape = [c, z.table.J1, z.table.J2, Table.rows.V z.table]
/-- The row values lie on the table's own rows. -/
def OnRowsIn (z : RowValues.V) (t : Table.V) : Prop := z.table.slab = t.slab ∧ z.z.shape = [c, t.J1, t.J2, Table.rows.V t]
variable [Judge]
theorem wp_takeOwn (ts : List Placed.V) : wp (ts.mapM (takeRowValues.V ·.toTable)) w fun zs w' => (∃ v, w' = ({ w.1 with rowValues := v }, w.2)) ∧
    List.Forall₂ (fun t l => ∀ z ∈ l, w.1.Has t.toTable.id z ∧ (0 < t.slab.J2 → z.table.id = t.slab.id → Over z t.slab)) ts zs ∧
    ∀ id z, w'.1.Has id z → w.1.Has id z ∧ ∀ t ∈ ts, t.toTable.id ≠ id := by
  refine wp_mapM (fun (ts : List Placed.V) zs (w' : All) => (∃ v, w' = ({ w.1 with rowValues := v }, w.2)) ∧ List.Forall₂ _ ts zs ∧
    ∀ id z, w'.1.Has id z → w.1.Has id z ∧ ∀ t ∈ ts, t.toTable.id ≠ id) ⟨⟨_, rfl⟩, .nil, fun _ _ m => ⟨m, nofun⟩⟩ ?_
  rintro done t _ zs _ - ⟨⟨v, rfl⟩, a, b⟩
  refine wp_bind (wp_get (wp_bind (wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_lift (wp_require fun sized => wp_modifyGet ⟨⟨_, rfl⟩, List.rel_append a (.cons (fun z m => ?_) .nil),
    fun id z ⟨l, u, m⟩ => ?_⟩))))
  · replace m := List.mem_sortBy.1 m
    have := List.all_eq_true.1 sized z m
    simp only [decide_eq_true_eq, List.cons.injEq, and_true, List.mem_cons, List.not_mem_nil, or_false] at this
    obtain ⟨⟨e₁, e₂, e₃⟩, e₄⟩ := this
    refine ⟨(b _ z ?_).1, fun pos e => ⟨e, e₁, e₂, e₄.symm.imp (fun e : z.table.J2 = t.toTable.J2 => ⟨e, Nat.eq_of_mul_eq_mul_left pos (by rwa [e] at e₃)⟩)
      fun e : z.table.J2 = 1 => ⟨e, by rwa [e, one_mul] at e₃⟩⟩⟩
    unfold Assoc.getD at m
    cases k : v[t.toTable.id]? with
    | none => simp [k] at m
    | some l => exact ⟨l, k, by simpa [k] using m⟩
  · have : id ≠ t.toTable.id ∧ v[id]? = some l := by simpa [eq_comm] using u
    exact (b id z ⟨l, this.2, m⟩).imp_right fun k => List.forall_mem_append.2 ⟨k, by simpa using this.1.symm⟩
theorem wp_takeClaims (B : X.Built) (fine : w.2.s.Fine) (even : ∀ k ∈ w.2.s.pending, Even k) (shaped : Stages.V.Shaped w.1) :
    wp (House.takeClaims.V X first) w fun y w' => ∃ v s δ, w' = All.withO ({ w.1 with rowValues := v }, w.2) w.2.o s ∧ Gains w.2.s s δ ∧
      (∀ id z, w'.1.Has id z → w.1.Has id z ∧ ∀ t ∈ X.tenants, t.id ≠ id) ∧ Numbered X y.2 first y.1.length ∧
      (∀ p ∈ X.tenants.zip y.2, ∀ q ∈ p.2, w.1.Has p.1.id q.1 ∧ OnRowsIn q.1 p.1.toTable) ∧ NewKeys (y.1.map (·.z.key)) w.2.s s ∧
      (∀ z ∈ y.1, z.weight = 0 ∧ z.z.shape = [c, X.toTable.J1, X.toTable.J2, X.rows]) ∧ ∀ μ, (∀ p ∈ X.tenants.zip y.2, ∀ q ∈ p.2, ∀ z ∈ y.1[q.2 - first]?,
        Boxed μ q.1.z fun i => μ z.z.key [i[0]!, House.V.page p.1 i[1]! i[2]!, 0, i[3]!]) → δ μ = 0 := by
  unfold House.takeClaims.V
  have take := wp_takeOwn (w := w) (X.tenants.map fun y => ⟨y.toTable, 0⟩)
  rw [List.mapM_map] at take
  have e : X.tenants.mapM (fun y => takeRowValues.V y.toTable >>= fun a => pure (y, a)) =
      X.tenants.mapM (fun y => takeRowValues.V y.toTable) >>= fun a => pure (X.tenants.zip a) := by
    induction X.tenants with
    | nil => simp
    | cons _ _ ih => simp only [List.mapM_cons, ih, bind_assoc, pure_bind, List.zip_cons_cons]
  rw [e, bind_assoc]
  refine wp_then take ?_
  rintro own _ ⟨⟨v, rfl⟩, taken, left⟩
  rw [List.forall₂_map_left_iff] at taken
  rw [pure_bind]
  extract_lets most
  refine wp_then (wp_mapM (fun done zs w' => ∃ s, w' = All.withO ({ w.1 with rowValues := v }, w.2) w.2.o s ∧ Gains w.2.s s 0 ∧
    zs.length = done.length ∧ NewKeys (zs.map (·.z.key)) w.2.s s ∧ ∀ z ∈ zs, z.weight = 0 ∧ z.z.entry = id ∧ z.z.shape = [c, X.toTable.J1, X.toTable.J2, X.rows])
    ⟨_, rfl, .refl fine, rfl, ⟨.nil, nofun⟩, nofun⟩ ?_) ?_
  · rintro done _ _ zs _ - ⟨s, rfl, g, len, ⟨once, keys⟩, each⟩
    refine wp_bind (wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_bind (wp_pure (wp_then (wp_newSecret g.fine)
      fun z s' ⟨g', shape, whole, odd, low, high⟩ => wp_pure (wp_pure ⟨s', rfl, by simpa using g.trans g', by simp [len], ⟨?_, ?_⟩,
        List.forall_mem_append.2 ⟨each, List.forall_mem_singleton.2 ⟨by funext; simp, whole, shape⟩⟩⟩))))
    · rw [List.map_append, List.nodup_append]
      exact ⟨once, by simp, fun k m _ n e => (keys k m).2.2.1.not_ge (e ▸ List.mem_singleton.1 n ▸ low)⟩
    · rw [List.map_append]
      refine List.forall_mem_append.2 ⟨fun k m => (keys k m).imp_right (.imp_right (g'.keeps k)), List.forall_mem_singleton.2 ⟨Nat.odd_iff.2 odd,
        fun m => (g.keeps _ m).1.not_ge low, high, fun m => Nat.not_even_iff.2 odd (even _ (g.pending ▸ g'.pending ▸ m))⟩⟩
  rintro shared _ ⟨s, rfl, g, len, keys, each⟩
  rw [List.length_range] at len
  let P (μ : Meanings) (y : Tenant.V) (q : RowValues.V × ℕ) := ∀ z ∈ shared[q.2 - first]?,
    Boxed μ q.1.z fun i => μ z.z.key [i[0]!, House.V.page y i[1]! i[2]!, 0, i[3]!]
  let at' (s) : All := All.withO ({ w.1 with rowValues := v }, w.2) w.2.o s
  have room p (m : p ∈ X.tenants.zip own) : p.2.length ≤ most p.1.toTenancy.side :=
    Ring.le_largest (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨m, decide_eq_true rfl⟩, rfl⟩)
  rw [map_eq_pure_bind]
  refine wp_then (wp_mapM (fun done cs w' => ∃ s' δ, w' = at' s' ∧ Gains s s' δ ∧
    cs = done.map (fun p => (p.2.zipIdx (p.1.toTenancy.side * most 0)).map fun q => (q.1, first + q.2)) ∧
    (∀ p ∈ done, ∀ z ∈ p.2, z.table.J2 = p.1.toTable.J2) ∧
    ∀ μ, (∀ p ∈ done, ∀ q ∈ p.2.zipIdx (p.1.toTenancy.side * most 0), P μ p.1 (q.1, first + q.2)) → δ μ = 0)
    ⟨s, 0, rfl, .refl g.fine, rfl, nofun, fun _ _ => rfl⟩ ?_) ?_
  · rintro done p _ _ _ e ⟨s₁, δ₁, rfl, g₁, rfl, a₁, z₁⟩
    have m : p ∈ X.tenants.zip own := by simp [e]
    refine wp_mono (wp_mapM (fun done cl w' => ∃ s' δ, w' = at' s' ∧ Gains s₁ s' δ ∧ cl = done.map (fun q => (q.1, first + q.2)) ∧
      (∀ q ∈ done, q.1.table.J2 = p.1.toTable.J2) ∧ ∀ μ, (∀ q ∈ done, P μ p.1 (q.1, first + q.2)) → δ μ = 0)
      ⟨s₁, 0, rfl, .refl g₁.fine, rfl, nofun, fun _ _ => rfl⟩ ?_) ?_
    · rintro done q _ _ _ e ⟨s₂, δ₂, rfl, g₂, rfl, a₂, z₂⟩
      have n : q ∈ p.2.zipIdx (p.1.toTenancy.side * most 0) := by simp [e]
      have lt : q.2 < shared.length := by
        have := List.snd_lt_of_mem_zipIdx n; have := room p m; have two := (B.each _ (List.of_mem_zip m).1).2.1
        generalize p.1.toTenancy.side = k at *; interval_cases k <;> omega
      have whole := (each _ (List.getElem_mem lt)).2.1
      refine wp_bind (wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_require fun cut => wp_bind (wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_lift <|
        wp_mono (wp_weightsOn g₂.fine) fun W s₃ ⟨shape, g₃, _, is⟩ => wp_bind (wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_define fun θ same hθ =>
        wp_bind (wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_lift <| wp_mono (wp_claim g₃.fine ?_) fun _ s₄ ⟨g₄, _⟩ => wp_pure
          ⟨s₄, _, rfl, g₂.trans (g₃.trans g₄), by simp, List.forall_mem_append.2 ⟨a₂, by simpa using cut⟩, fun μ k => ?_⟩))))
      · rw [getElem!_pos shared _ lt, whole]; exact Lin.overAll fun _ => linear_entry ..
      · rw [List.forall_mem_append, List.forall_mem_singleton] at k
        have b := k.2 shared[q.2] (by simp [lt])
        simp only [Pi.add_apply, z₂ μ k.1, pow_one, b _, getElem!_pos shared q.2 lt, SecretV.at, whole, id, zero_add]
        rw [is, same, shape, neg_add_eq_zero]; exact overAll_congr fun l m => by rw [hθ l (shape ▸ m)]; rfl
    rintro _ _ ⟨s₂, δ₂, rfl, g₂, rfl, a₂, z₂⟩
    exact ⟨s₂, _, rfl, g₁.trans g₂, by simp, List.forall_mem_append.2 ⟨a₁, List.forall_mem_singleton.2 fun z u => by
      obtain ⟨i, u⟩ := List.mem_iff_getElem?.1 u; exact a₂ (z, _) (List.mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨Nat.le_add_right _ i, by simpa using u⟩)⟩,
      fun μ k => by rw [List.forall_mem_append, List.forall_mem_singleton] at k; rw [Pi.add_apply, z₁ μ k.1, z₂ μ k.2, add_zero]⟩
  rintro _ _ ⟨s', δ, rfl, g', rfl, cut, zero⟩
  have zip {β} (f : Tenant.V × List RowValues.V → β) : X.tenants.zip ((X.tenants.zip own).map f) = (X.tenants.zip own).map fun p => (p.1, f p) := by
    conv_lhs => arg 1; rw [← List.map_fst_zip (l₁ := X.tenants) taken.length_eq.le]
    exact List.zip_map'
  refine wp_pure ⟨v, s', _, rfl, g.trans g', fun i z m => (left i z m).imp_right fun k _ u => k _ (List.mem_map_of_mem u),
    ⟨by simp [taken.length_eq], first + most 0, ?_⟩, ?_, keys.imp_right fun k i m => (k i m).imp_right (.imp_right (g'.keeps i)),
    fun z m => (each z m).imp_right (·.2), fun μ k => (zero_add _).trans (zero μ fun p m q n => k _ (zip _ ▸ List.mem_map_of_mem m) _ (List.mem_map_of_mem n))⟩ <;>
    simp only [zip, List.forall_mem_map] <;> intro p m
  · refine ⟨?_, fun q n => ?_⟩
    · rw [List.map_map]; show (List.map ((first + ·) ∘ Prod.snd) _).Nodup; rw [← List.map_map, List.zipIdx_map_snd]
      exact (List.nodup_range' ..).map fun _ _ => Nat.add_left_cancel
    have := List.snd_lt_of_mem_zipIdx n; have := List.le_snd_of_mem_zipIdx n; have := room p m; have two := (B.each _ (List.of_mem_zip m).1).2.1
    generalize p.1.toTenancy.side = k at *; interval_cases k <;> omega
  · intro q n
    have n := List.fst_mem_of_mem_zipIdx n
    obtain ⟨has, cover⟩ := (List.forall₂_iff_zip.1 taken).2 m _ n
    obtain ⟨i, -, shape⟩ := shaped _ _ has; have two := cut p m _ n
    obtain ⟨a, b, d, e⟩ := cover (B.pos (List.of_mem_zip m).1).2.2.1 i
    replace e : Table.rows.V q.1.table = Table.rows.V p.1.toTable := e.elim (·.2) fun e => e.2.trans (by
      rw [show Slab.J2 _ = 1 from two.symm.trans e.1, one_mul]; rfl)
    exact ⟨has, by simp only [Table.V.slab, Slab.mk.injEq]; exact ⟨a, b, d, two, e, trivial⟩, by rw [shape, two, e]; exact congrArg ([_, ·, _, _]) b⟩
end Readable.Direct
