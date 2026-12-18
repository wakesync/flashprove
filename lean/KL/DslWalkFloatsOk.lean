-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslWalkFloatsOk.lean: a frame that the walk gives holds instances of the text alone, and has forms for all of them. -/
import KL.DslWalkFloats
namespace KL.Dsl
open Eval Value Walk
variable {ρ σ τ : String → Value}
theorem itemsAdmit_iff : ∀ {l own : List Value}, ItemsAdmit σ l own ↔ l.length = own.length ∧ ∀ i (h : i < own.length), Admits σ (l.getD i (.list [])) own[i]
  | [], own => by cases own <;> simp [ItemsAdmit]
  | a :: l, own => by
    cases own; · simp [ItemsAdmit]
    simp only [ItemsAdmit, List.cons.injEq, and_assoc, exists_and_left, exists_eq_left', itemsAdmit_iff (l := l), List.length_cons, Nat.add_right_cancel_iff]
    exact ⟨fun k => ⟨k.2.1, fun | 0, _ => k.1 | i + 1, h => k.2.2 i (by omega)⟩, fun k => ⟨k.2 0 (by omega), k.1, fun i h => k.2 (i + 1) (by omega)⟩⟩
/-- Layers are admitted by one stack, place by place. -/
theorem admitsLayers_iff {own : List Value} : ∀ s : Value, AdmitsLayers σ s own ↔ ∃ x ∈ s.alternatives, x.deep own.length ∧ ∀ i (h : i < own.length), Admits σ (x.place i) own[i]
  | .choice a b => by simp only [AdmitsLayers, admitsLayers_iff a, admitsLayers_iff b, alternatives, List.mem_append, or_and_right, exists_or]
  | .list l => by
    simp only [AdmitsLayers, alternatives, List.mem_singleton, exists_eq_left, deep, decide_eq_true_eq, itemsAdmit_iff, List.length_mapIdx]
    refine and_congr_right fun e => forall₂_congr fun i h => ?_
    simp [place, entry, e, h]
  | .times .. => by
    simp only [AdmitsLayers, alternatives, List.mem_singleton, exists_eq_left, deep, decide_eq_true_eq, Admits, place]
    refine and_congr (by simp [IsConstant, Value.parts]) ⟨fun k i h => k (own[i], i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem h)), fun k x m => ?_⟩
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m); exact (show _ = x.item from e) ▸ k _ h
  | .atom _ | .node .. | .byLayer _ | .size .. | .upTo .. | .secret | .once .. | .automaton .. => by simp [AdmitsLayers, alternatives, deep]
theorem Value.deep_le {n} : ∀ {x : Value}, x.deep n → n ≤ x.most := by
  intro x h; cases x <;> simp only [deep, decide_eq_true_eq, Bool.false_eq_true] at h <;> rw [most] <;> omega
theorem field_admits {name key} : ∀ {l own : List (String × Value)}, FieldsAdmit σ l own → Admits σ ((Value.node name l).field key) ((Value.node name own).field key)
  | [], _, h => by rw [FieldsAdmit] at h; subst h; simp [Value.field, Admits]
  | (k, _) :: l, _, h => by
    rw [FieldsAdmit] at h; obtain ⟨v, rest, rfl, a, b⟩ := h; have := field_admits (name := name) (key := key) b
    simp only [Value.field, List.lookup_cons] at this ⊢; cases key == k; exacts [this, a]
theorem span_ok {x : Value} {q} {n : ℕ} (h : x.span = some q) (k : Admits σ x (.int n)) : (q.1 ≤ n ∧ n ≤ q.2.1) ∧ (¬x.anew → Value.under σ x = .int n) := by
  obtain ⟨m, a, b, c, d, -⟩ := within_ok (low := q.1) (high := q.2.1) (step := 1) (by simp [within, h]) k
  obtain rfl : n = m := by simpa [IsConstant, Value.parts] using b
  exact ⟨⟨c, d⟩, a⟩
theorem int_inj {a b : ℕ} (h : Value.int a = .int b) : a = b := by injection h with h; injection h with h; omega
/-- A block of attention with these heads and key heads. -/
def Heads (v : Value) (H k : ℕ) : Prop := v.isNode "Attention" ∧ v.field "heads" = .int H ∧ v.field "kv_heads" = .int k
theorem Heads.admitted {v H k name l rest own} (h : Heads v H k) (a : Admits σ (.list (.node name l :: rest)) (.list (v :: own))) :
    name = "Attention" ∧ Admits σ ((Value.node name l).field "heads") (.int H) ∧ Admits σ ((Value.node name l).field "kv_heads") (.int k) := by
  rw [Admits] at a; obtain ⟨_, e, a⟩ := a; cases e; rw [ItemsAdmit] at a; obtain ⟨_, _, e, a, -⟩ := a; cases e; rw [Admits] at a; obtain ⟨m, rfl, a⟩ := a
  exact ⟨by simpa [isNode] using h.1, h.2.1 ▸ field_admits a, h.2.2 ▸ field_admits a⟩
theorem Heads.loose {F : Floats} {v H k i f own} (h : Heads v H k) (g : F.Z.groups) (m : f ∈ F.forms true F.Z.sources i) (a : Admits ρ f (.list (v :: own))) : H ≤ F.Z.heads ∧ (1 ≤ k ∧ k ≤ F.Z.sources) ∧ ρ "K" = .int k := by
  replace m := List.mem_flatMap.1 m; obtain ⟨x, m, y⟩ := m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 y; unfold Floats.mixers at m
  have main {p q r s} (e : x = F.attention true F.Z.sources p q r s) : H ≤ F.Z.heads ∧ (1 ≤ k ∧ k ≤ F.Z.sources) ∧ ρ "K" = .int k := by
    subst e; obtain ⟨-, b, c⟩ := h.admitted a; simp only [Value.field, g, and_self, if_true] at b c
    exact ⟨(span_ok rfl b).1.2, (span_ok rfl c).1, (span_ok rfl c).2 nofun⟩
  obtain m | m := List.mem_append.1 m <;> split at m <;> try cases m
  · unfold Floats.attentions at m; dsimp only at m; split_ifs at m
    exacts [main (List.mem_singleton.1 m), main (List.mem_singleton.1 m), let ⟨_, _, e⟩ := List.mem_map.1 m; main e.symm, let ⟨_, _, e⟩ := List.mem_map.1 m; main e.symm]
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact absurd (h.admitted a).1 (by decide)
namespace Model
theorem among_ok {v} : ∀ {l : List Value}, Admits σ (among l) (.list v) → ∃ x ∈ l, Admits σ x (.list v)
  | [], h => by simp [among, Admits] at h
  | [x], h => ⟨x, .head _, h⟩
  | x :: y :: l, h => by rw [among, Admits] at h; exacts [h.elim (⟨x, .head _, ·⟩) fun h => (among_ok h).imp fun _ k => ⟨.tail _ k.1, k.2⟩, nofun]
theorem pairs_ok {b l u} (h : pairs τ b l = .ok u) : ∀ q ∈ l, covers τ q.2.1 q.2.2 := fun q m => by have := forM_ok h q m; split at this; assumption; cases this
variable {model : Model} {F : Floats}
structure Fitting (model : Model) (F : Floats) : Prop where
  plain : model.scheme = .bf16 ∧ model.requires = [] ∧ model.variants = []
  fields : ∀ q ∈ model.fields, q.1 = "layers" ∨ q.1 ∈ (F.fields false).map (·.1) ∧ ∀ i ≤ F.Z.layers, q.2.inLayer i = q.2
  depths : model.longest ∈ model.layers.alternatives ∧ model.longest.deep F.Z.layers ∧ ∀ s ∈ model.layers.alternatives, s.most ≤ F.Z.layers
  limits : ∀ q ∈ F.limits, q.1 = true
  tidy : F.tidy
  offered : ∀ q ∈ model.offered F, covers model.laying q.2.1 q.2.2
  sized : model.Sized F
  grouped : model.grouped F
  served : ∀ k ∈ F.keys, ∃ τ, ∀ q ∈ model.served F k, covers τ q.2.1 q.2.2
theorem framed_ok (h : model.framed = .ok F) : Fitting model F := by
  obtain ⟨_, k, e⟩ := bind_ok h; clear h; rename' k => h; replace e : model.gathered = F := Except.ok.inj e; rw [e] at h
  obtain ⟨_, a, h⟩ := bind_ok h; obtain ⟨_, b, h⟩ := bind_ok h; obtain ⟨_, c, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, d, h⟩ := bind_ok h; obtain ⟨_, y, h⟩ := bind_ok h; obtain ⟨_, e, h⟩ := bind_ok h; obtain ⟨_, z, h⟩ := bind_ok h; obtain ⟨_, f, h⟩ := bind_ok h
  exact ⟨of_decide_eq_true (need_ok a), fun q m => of_decide_eq_true (List.all_eq_true.1 (need_ok b) q m), (of_decide_eq_true (need_ok c)).imp_right (·.imp_right fun k s m => of_decide_eq_true (List.all_eq_true.1 k s m)),
    fun q m => need_ok (forM_ok d q m), of_decide_eq_true (need_ok y), pairs_ok e, of_decide_eq_true (need_ok z), need_ok f, fun k m => ⟨_, pairs_ok (forM_ok h k m)⟩⟩
theorem floats_ok {U} (h : model.floats = .ok U) : ∃ F, Fitting model F ∧ U = F.lineup := by
  unfold floats at h; cases e : model.framed <;> rw [e] at h <;> cases h; exact ⟨_, framed_ok e, rfl⟩
namespace Fitting
variable (h : Fitting model F) {S : Eval.Scheme} {N : Network S}
include h
theorem steady {key i} (no : key ≠ "layers") (hi : i ≤ F.Z.layers) : (model.field key).inLayer i = model.field key := by
  unfold Model.field Model.value Value.field; dsimp only; cases e : model.fields.lookup key; · rfl
  obtain ⟨a, b, k, -⟩ := List.lookup_eq_some_iff.1 e
  exact ((h.fields (key, _) (k ▸ List.mem_append_right _ (.head _))).resolve_left no).2 i hi
theorem keys : F.keys ≠ [] ∧ ∀ k ∈ F.keys, 0 < k ∧ k ≤ F.Z.sources := by
  have := h.limits; simp only [Floats.limits, List.forall_mem_cons, decide_eq_true_eq, List.all_eq_true] at this; casesm* _ ∧ _; exact ⟨‹_›, ‹_›⟩
omit h in
theorem unlayered {loose q} (m : q ∈ F.fields loose) : q.1 ≠ "layers" := by simp only [Floats.fields, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
/-- **What the frame holds is an instance of the text.** -/
theorem instantiates (name : S.numerics = .bf16) (all : (F.fields false).map (·.1) ⊆ (S.endFields N.ends).map (·.1)) {k} (hk : k ∈ F.keys) (deep : N.layers.length = F.Z.layers)
    (layers : ∀ i (hi : i < N.layers.length), ∃ f ∈ F.forms false k i, Admits ρ f (.list (N.layers[i].map S.written)))
    (ends : ∀ x ∈ S.endFields N.ends, ∃ f, (x.1, f) ∈ F.fields false ∧ Admits ρ f x.2)
    (own : ∀ layer ∈ N.layers, ∀ b ∈ layer, ∀ x ∈ S.modelFields b, ∃ f, (x.1, f) ∈ F.fields false ∧ Admits ρ f x.2) : N.Instantiates model := by
  obtain ⟨τ, c⟩ := h.served k hk
  have field {x : String × Value} {i} (hi : i ≤ F.Z.layers) (y : ∃ f, (x.1, f) ∈ F.fields false ∧ Admits ρ f x.2) : Admits (Value.under ρ <| τ ·) ((model.field x.1).inLayer i) x.2 := by
    obtain ⟨f, m, a⟩ := y; rw [h.steady (unlayered m) hi]; exact covers_ok _ (c _ (List.mem_append_left _ (List.mem_map_of_mem m))) a
  refine ⟨⟨h.plain.1.trans name.symm, List.forall_mem_map.2 fun q m => (h.fields q m).elim (fun e => (show q.name = _ from e) ▸ .head _) (.tail _ <| all ·.1)⟩, (Value.under ρ <| τ ·), (admitsLayers_iff _).2 ⟨_, h.depths.1, by rw [List.length_map, deep]; exact h.depths.2.1, fun i hi => ?_⟩, fun x m => field deep.le (ends x m), fun l m b y x z => ?_⟩
  · rw [List.length_map] at hi; obtain ⟨f, m, a⟩ := layers i hi; rw [List.getElem_map]
    exact covers_ok _ (c _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (deep ▸ hi), List.mem_map_of_mem m⟩))) a
  · obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m); exact field (deep ▸ hi.le) (own _ ((show _ = l.item from e) ▸ List.getElem_mem hi) b y x z)
/-- **Each instance of the text has forms of the frame**, at the text's values σ of its variables. -/
theorem laid (inst : N.Instantiates model) : N.layers.length ≤ F.Z.layers ∧ ∃ σ, let ρ := (Value.under σ <| model.laying ·)
    (∀ i (hi : i < N.layers.length), let own := Value.list (N.layers[i].map S.written); (∃ f ∈ F.forms true F.Z.sources i, Admits ρ f own) ∧ ∃ s ∈ model.layers.alternatives, i < s.most ∧ Admits σ (s.place i) own) ∧
    (∀ x ∈ S.endFields N.ends, ∀ f, (x.1, f) ∈ F.fields true → Admits ρ f x.2) ∧ ∀ layer ∈ N.layers, ∀ b ∈ layer, ∀ x ∈ S.modelFields b, ∀ f, (x.1, f) ∈ F.fields true → Admits ρ f x.2 := by
  obtain ⟨-, σ, a, b, c⟩ := inst; obtain ⟨s, m, deep, a⟩ := (admitsLayers_iff _).1 a; rw [List.length_map] at deep; have le := (deep_le deep).trans (h.depths.2.2 s m)
  have field {x : String × Value} {i f} (hi : i ≤ F.Z.layers) (y : Admits σ ((model.field x.1).inLayer i) x.2) (m : (x.1, f) ∈ F.fields true) : Admits (Value.under σ <| model.laying ·) f x.2 := by
    rw [h.steady (unlayered m) hi] at y; exact covers_ok _ (h.offered _ (List.mem_append_left _ (List.mem_map_of_mem m))) y
  refine ⟨le, σ, fun i hi => ?_, fun x y _ => field le (b x y), fun l y v z x u _ => ?_⟩
  · have k := a i (by rwa [List.length_map]); rw [List.getElem_map] at k; obtain ⟨x, y, z⟩ := some_way _ k
    exact ⟨among_ok (covers_ok _ (h.offered _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, m, List.mem_flatMap.2 ⟨i, List.mem_range.2 (hi.trans_le (deep_le deep)), List.mem_map_of_mem y⟩⟩))) z), s, m, hi.trans_le (deep_le deep), k⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem y; exact field (hi.le.trans le) (c (_, i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)) v z x u)
/-- An allowed number of key heads has room for the heads of an instance. -/
theorem keyed (inst : N.Instantiates model) (g : F.Z.groups) (whole : ∀ x ∈ N.layers, ∀ b ∈ x.head?, ∀ H k, Heads (S.written b) H k → k ∣ H) :
    ∃ K ∈ F.keys, ∀ x ∈ N.layers, ∀ b ∈ x.head?, ∀ H k, Heads (S.written b) H k → k ≤ K ∧ H / k * K ≤ F.Z.heads := by
  obtain ⟨-, σ, a, -⟩ := h.laid inst
  have one (x) (m : x ∈ N.layers) (b) (e : b ∈ x.head?) (H k) (y : Heads (S.written b) H k) : Value.under σ (model.laying "K") = .int k ∧ H ≤ F.Z.heads ∧ (k ∈ F.keys ∨ H = k ∧ F.Z.heads ∈ F.keys ∧ k ≤ F.Z.heads) := by
    have dvd := whole x m b e H k y; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; obtain ⟨⟨f, p, q⟩, s, u, lt, w⟩ := a i hi
    obtain ⟨rest, z⟩ := List.head?_eq_some_iff.1 e; rw [z, List.map_cons] at q w; obtain ⟨c, d, j⟩ := y.loose g p q; obtain ⟨way, p, q⟩ := some_way _ w
    refine ⟨j, c, ((of_decide_eq_true h.grouped g k d.2).resolve_left (by omega)).imp_right fun all => ?_⟩
    have o := List.all_eq_true.1 all way (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨s, u, List.mem_flatMap.2 ⟨i, List.mem_range.2 lt, p⟩⟩))
    split at o; swap; · cases o
    obtain ⟨n, q₁, q₂⟩ := y.admitted q; obtain ⟨r₁, s₁, o⟩ := (Option.any_eq_true ..).1 (of_decide_eq_true o n); obtain ⟨r₂, s₂, o⟩ := (Option.any_eq_true ..).1 o
    have t₁ := span_ok s₁ q₁; have t₂ := span_ok s₂ q₂
    have : H ≤ r₁.2.1 / k * k := (Nat.div_mul_cancel dvd).symm.trans_le (Nat.mul_le_mul_right _ (Nat.div_le_div_right t₁.1.2))
    obtain o | o := of_decide_eq_true o; · omega
    exact ⟨int_inj ((t₁.2 o.1.2).symm.trans (o.1.1 ▸ t₂.2 (o.1.1 ▸ o.1.2))), o.2⟩
  by_cases none : ∃ x ∈ N.layers, ∃ b ∈ x.head?, ∃ H k, Heads (S.written b) H k; swap
  · obtain ⟨K, m⟩ := List.exists_mem_of_ne_nil _ h.keys.1
    exact ⟨K, m, fun x a b c H k y => (none ⟨x, a, b, c, H, k, y⟩).elim⟩
  obtain ⟨x, m, b, e, H, K, y⟩ := none; have first := one x m b e H K y
  have same := fun x m b e H k y => int_inj ((one x m b e H k y).1.symm.trans first.1)
  by_cases own : K ∈ F.keys
  · exact ⟨K, own, fun x m b e H k y => by cases same x m b e H k y; exact ⟨le_rfl, (Nat.div_mul_le_self ..).trans (one x m b e H _ y).2.1⟩⟩
  refine ⟨_, (first.2.2.resolve_left own).2.1, fun x m b e H k y => ?_⟩
  cases same x m b e H k y; obtain ⟨rfl, -, le⟩ := (one x m b e H _ y).2.2.resolve_left own
  exact ⟨le, (Nat.mul_le_mul_right _ (Nat.div_le_of_le_mul (Nat.mul_one _).ge)).trans_eq (Nat.one_mul _)⟩
end Fitting
end Model
end KL.Dsl
