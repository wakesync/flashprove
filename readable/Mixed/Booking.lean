-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The committed tensors' names in the rules (KL.Bf16), with the axes of each index, and what the stacks hold of them. -/
import Mixed.Laid
import Mixed.Groups
namespace Readable.Mixed
open KL Direct List Bfloat
open Model hiding piece heads state
variable [M : Mixed]
abbrev declared : List Shape := (oracles.map (·.2)).flatten
def layerGroups := Bfloat.layerGroups ++ furtherGroups
def endGroups := Bfloat.endGroups ++ [("all/tenants", [tenants.rows ++ tenants.columns])]
theorem mem_booking {q} : q ∈ booking ↔ (∃ x ∈ endGroups, (x.1, ⟨.weight, 0, x.1⟩, x.2) = q) ∨
    ∃ i < layers, ∃ x ∈ layerGroups, (s!"layer{i}/{x.1}", ⟨.weight, i, x.1⟩, x.2) = q := by
  simp only [booking, Bfloat.booking, endGroups, layerGroups, mem_append, mem_cons, mem_flatMap, mem_map, mem_range, or_and_right, exists_or,
    and_or_left, not_mem_nil, or_false, exists_eq_left, eq_comm (a := q)]
  exact or_or_or_comm
theorem booked_end {q} (m : q ∈ endGroups) : (q.1, ⟨.weight, 0, q.1⟩, q.2) ∈ booking := mem_booking.2 (.inl ⟨q, m, rfl⟩)
theorem booked_layer {i q} (h : i < layers) (m : q ∈ layerGroups) : (s!"layer{i}/{q.1}", ⟨.weight, i, q.1⟩, q.2) ∈ booking :=
  mem_booking.2 (.inr ⟨i, h, q, m, rfl⟩)
theorem booked_kind : ∀ q ∈ booking, q.2.1.kind = .weight := fun _ m => by
  obtain ⟨_, -, rfl⟩ | ⟨_, -, _, -, rfl⟩ := mem_booking.1 m <;> rfl
theorem further_axes {P : String → Axes → Prop} : (∃ q ∈ Bfloat.matrixGroups ++ furtherGroups, P q.1 q.2.flatten) ↔
    (∃ q ∈ matrices, P q.1.name (q.1.rows ++ q.1.columns)) ∨ ∃ q ∈ layerWords.drop 5, P q.1 q.2 := by
  have l (y) : latent.dropLast ++ latent.getLast! :: y = latent ++ y := by simp [latent, splitAxis]
  simp only [Bfloat.matrixGroups, furtherGroups, scanGroups, stepGroups, manyGroups, xGroups, bcGroups, matrices, Bfloat.matrices, layerWords,
    Bfloat.layerWords, Bfloat.small, ofX, ofBC, scanHeads, take_append_drop, splitAt_eq, map_cons, map_nil, cons_append, nil_append, List.take, List.drop,
    exists_mem_cons_iff, flatten_cons, flatten_nil, append_nil, append_assoc, not_mem_nil, false_and, exists_false, or_false, l]
  constructor <;> (intro h; casesm* _ ∨ _ <;> simp only [*, true_or, or_true])
theorem words_axes {P : String → Axes → Prop} : ((∃ q ∈ layerWords.take 5, P q.1 q.2) → ∃ q ∈ wordGroups, P q.1 q.2.flatten) ∧
    (M.frame.bound = false → (∃ q ∈ wordGroups, P q.1 q.2.flatten) → ∃ q ∈ layerWords.take 5, P q.1 q.2) := by
  unfold wordGroups layerWords Bfloat.layerWords; cases M.frame.bound <;> simp [angles] <;> tauto
theorem declared_iff {P : String → Axes → Prop} : (∃ x ∈ declared, P x.name (x.rows ++ x.columns)) ↔ (∃ q ∈ endGroups, P q.1 q.2.flatten) ∨
    ∃ i < layers, (∃ q ∈ layerWords.take 5, P s!"layer{i}/{q.1}" q.2) ∨ P s!"layer{i}/{"dense"}" [quantity, piece] ∨
      ∃ q ∈ Bfloat.matrixGroups ++ furtherGroups, P s!"layer{i}/{q.1}" q.2.flatten := by
  have e {α β : Type} (l : List α) (f : α → β) (P : β → Prop) : (∃ y ∈ l.map f, P y) ↔ ∃ x ∈ l, P (f x) := by simp
  have c {α : Type} (l : List (ℕ × α)) (x) : x ∈ ((l.map (·.1)).eraseDups.map
      fun n => (l.filter (·.1 = n)).map (·.2)).flatten ↔ x ∈ l.map (·.2) := by
    simp only [mem_flatten, mem_map, mem_eraseDups]
    exact ⟨fun ⟨_, ⟨_, _, e⟩, m⟩ => let ⟨q, u, v⟩ := mem_map.1 (e ▸ m :); ⟨q, mem_of_mem_filter u, v⟩,
      fun ⟨q, m, e⟩ => ⟨_, ⟨_, ⟨q, m, rfl⟩, rfl⟩, mem_map.2 ⟨q, mem_filter.2 ⟨m, by simp⟩, e⟩⟩⟩
  have d {α β : Type} (l : List α) (f : α → List β) (P : β → Prop) : (∃ y ∈ l.flatMap f, P y) ↔ ∃ x ∈ l, ∃ y ∈ f x, P y := by
    simp only [mem_flatMap]; tauto
  have w {Q : String × Axes → Prop} : (∃ q ∈ layerWords, Q q) ↔ (∃ q ∈ layerWords.take 5, Q q) ∨ ∃ q ∈ layerWords.drop 5, Q q := by
    conv_lhs => rw [← take_append_drop 5 layerWords]
    simp only [mem_append, or_and_right, exists_or]
  simp only [fun i : ℕ => further_axes (P := fun k B => P s!"layer{i}/{k}" B)]
  simp only [declared, oracles, Bfloat.oracles, endGroups, Bfloat.endGroups, map_cons, map_append, map_map, Function.comp_def,
    flatten_cons, flatten_append, cons_append, nil_append, append_nil, map_nil, flatten_nil, exists_mem_cons_iff, mem_append, or_and_right,
    exists_or, c, d, e, Bfloat.small, take_append_drop, and_or_left, ← append_assoc, not_mem_nil, false_and, exists_false, or_false, ← drop_one,
    mem_range, w, show tenants.name = "all/tenants" from rfl]
  clear e c d w; constructor <;> (intro h; casesm* _ ∨ _ <;> simp only [*, true_or, or_true])
theorem booked_iff {P : String → Axes → Prop} : (∃ q ∈ booking, P q.1 q.2.2.flatten) ↔ (∃ q ∈ endGroups, P q.1 q.2.flatten) ∨
    ∃ i < layers, (∃ q ∈ wordGroups, P s!"layer{i}/{q.1}" q.2.flatten) ∨ P s!"layer{i}/{"dense"}" [quantity, piece] ∨
      ∃ q ∈ Bfloat.matrixGroups ++ furtherGroups, P s!"layer{i}/{q.1}" q.2.flatten := by
  simp only [mem_booking, layerGroups, Bfloat.layerGroups, mem_append, or_and_right, exists_or, mem_singleton, exists_eq_left, and_or_left,
    ← exists_and_right, and_assoc, exists_comm (α := String × Spec.Nm × List Axes), exists_and_left, exists_eq_left', flatten_cons, flatten_nil,
    cons_append, nil_append]
  constructor <;> (intro h; casesm* _ ∨ _ <;> simp only [*, true_or, or_true])
theorem declared_booked : ∀ x ∈ declared, ∃ q ∈ booking, q.1 = x.name ∧ q.2.2.flatten = x.rows ++ x.columns := fun x m =>
  (booked_iff (P := fun n A => n = x.name ∧ A = x.rows ++ x.columns)).2 (((declared_iff (P := fun n A => n = x.name ∧ A = x.rows ++ x.columns)).1 ⟨x, m, rfl, rfl⟩).imp_right
    (.imp fun i => .imp_right (.imp_left (words_axes (P := fun k A => s!"layer{i}/{k}" = x.name ∧ A = _)).1)))
/-- The declared tensors are the booked ones, on the axes of their groups. -/
theorem mem_declared (near : M.frame.bound = false) {name A} : (∃ x ∈ declared, x.name = name ∧ x.rows ++ x.columns = A) ↔
    ∃ q ∈ booking, q.1 = name ∧ q.2.2.flatten = A :=
  ⟨fun ⟨x, m, a, b⟩ => a ▸ b ▸ declared_booked x m, fun h => (declared_iff (P := fun n B => n = name ∧ B = A)).2 (((booked_iff (P := fun n B => n = name ∧ B = A)).1 h).imp_right
    (.imp fun i => .imp_right (.imp_left ((words_axes (P := fun k B => s!"layer{i}/{k}" = name ∧ B = A)).2 near))))⟩
theorem bare_booked : ∀ q ∈ booking ++ guardBooking, Bare q.2.2.flatten := by
  have this s n l : Bare (splitAxis s n l) := fun a m => by obtain ⟨_, _, rfl⟩ := mem_mapIdx.1 m; exact ⟨rfl, rfl⟩
  have drop s n l k : Bare ((splitAxis s n l).drop k) := fun a m => this s n l a (mem_of_mem_drop m)
  have old := forall_mem_append.1 Bfloat.bare_booked
  refine forall_mem_append.2 ⟨forall_mem_append.2 ⟨old.1, forall_mem_cons.2 ⟨by simp [Bare, tenants, axis],
    forall_mem_flatMap.2 fun _ _ => forall_mem_map.2 ?_⟩⟩, old.2⟩
  simp only [Bare] at *
  simp +contextual only [furtherGroups, scanGroups, stepGroups, manyGroups, xGroups, bcGroups, forall_mem_cons, forall_mem_append, flatten_cons,
    channels, heads, members, headChannels, states, pool, latent, pickedNeurons, sharedNeurons, turns, fun s n l => eq_true (this s n l),
    fun s n l k => eq_true (drop s n l k), true_and, cons_append, nil_append, flatten_nil, not_mem_nil, false_imp_iff, implies_true, and_true]
  repeat' constructor
theorem bare_declared : ∀ x ∈ declared ++ guardOracle, Bare (x.rows ++ x.columns) := forall_mem_append.2
  ⟨fun x m => let ⟨q, a, _, b⟩ := declared_booked x m; b ▸ bare_booked q (mem_append_left _ a),
    fun x m => Bfloat.bare_declared x (mem_append_right _ m)⟩
/-- What supported gives. -/
def Even : Prop := let S := M.sizes; (Bfloat.supported ∧ M.frame.bound = false) ∧ (S.scan.ok ∧ S.experts.ok) ∧
  128 ∣ S.pool ∧ 128 ∣ S.latent ∧ 128 ∣ S.picked ∧ 128 ∣ S.shared
theorem booked_named (s : Even) : ∀ q ∈ booking, (q.1, q.2.1, q.2.2.map volume ++ [4]) ∈ Bfloat.weightNames kinds more := by
  obtain ⟨⟨s, near⟩, ⟨scan, many⟩, p, l, k, h⟩ := s
  have v {s n l} := volume_splitAxis (name := s) (n := n) (limits := l)
  have t := of_decide_eq_true s
  refine forall_mem_append.2 ⟨fun q m => ?_, forall_mem_cons.2 ⟨named_end (q := (_, _)) (mem_append_right _ ?_),
    forall_mem_flatMap.2 fun i h => forall_mem_map.2 fun q m => ?_⟩⟩
  · have := Bfloat.booked_named s (fun m => t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by revert m; simp; tauto)) q m
    simp only [Bfloat.weightNames, Bfloat.kinds, Bf16.words, near, append_nil, Bool.false_eq_true, if_false, mem_append] at this ⊢
    refine this.imp (map_subset _ (subset_append_left ..) ·) fun u => ?_
    obtain ⟨i, a, b⟩ := mem_flatMap.1 u; exact mem_flatMap.2 ⟨i, a, map_subset _ (subset_append_left ..) b⟩
  · simp [tenants, axis]
  suffices ∃ r ∈ kinds i, r.1 = q.1 ∧ r.2.map (·.top + 1) = q.2.map volume by
    obtain ⟨r, a, b, c⟩ := this; exact b ▸ c ▸ named_layer (mem_range.1 h) a
  replace scan := of_decide_eq_true scan
  simp only [Bf16.Mix.Scan.members, Bf16.Mix.Experts.ok, Bf16.Mix.Sizes.scan, Bf16.Mix.Sizes.experts] at scan many
  suffices ∃ r ∈ (kinds i).drop (Bf16.shapes M.frame i).length, r.1 = q.1 ∧ r.2.map (·.top + 1) = q.2.map volume from
    this.imp fun _ => .imp_left mem_of_mem_drop
  have cards : M.cards = 8 := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp only [mem_cons, not_or, ne_comm (a := 0), ← Nat.one_le_iff_ne_zero] at z
  have a : volume (turns.drop 2) = 32 := by decide
  have b : volume (sharedNeurons.drop 3) = 32 := (mul_one _).trans (Direct.largestDivisor_eq (Nat.dvd_of_mod_eq_zero many.2.2.2.2.2))
  have c : volume sharedNeurons = M.sizes.shared := v (by simp)
  revert q; unfold kinds Bf16.Mix.Plan.shapes; erw [drop_left]; clear t
  simp [Bf16.Mix.Sizes.plan, Bf16.Mix.Scan.part, Bf16.Mix.Experts.part, Bf16.Mix.Scan.shapes, Bf16.Mix.Scan.matrices,
    Bf16.Mix.Scan.channels, Bf16.Mix.Scan.sides, Bf16.Mix.Scan.heads', Bf16.Mix.Experts.fellows, Bf16.Mix.Scan.members,
    Bf16.Mix.Sizes.scan, Bf16.Mix.Sizes.experts, Direct.volume_append, a, b, c, z, cards,
    Bf16.Mix.Experts.shapes, furtherGroups, scanGroups, stepGroups, manyGroups, xGroups, bcGroups, Spec.Ix.top, KL.volume, KL.tops, Nemotron.each,
    channels, heads, members, headChannels, states, pool, latent, pickedNeurons, v, axis, group, tap, either, quantity, piece, owner, member, cardAxis]
  rw [show Outline.cards = 8 from cards]; omega
/-- **What a batch or a commit proof reads** of tensor j of oracle i. -/
theorem booked_limbs (fit : Fit) {i j : ℕ} {o x k n gs} (ho : oracles[i]? = some o) (hx : o.2[j]? = some x)
    (hk : (layout oracles)[i]? = some k) (m : (x.name, n, gs) ∈ booking)
    (named : (x.name, n, gs.map volume ++ [4]) ∈ Bfloat.weightNames kinds more) :
    x.rows ++ x.columns = gs.flatten ∧ ∀ w η, InRange η → ∀ l < 4, (weightsIn w n.layer n.key (gs.map (index · η) ++ [l]) : F) =
      limbsIn k o.2 M.cards Bfloat.run w j (index gs.flatten η) l := by
  have f := fitted fit.1
  have nd : (declared.map (·.name)).Nodup := by simpa [outline, declared, Function.comp_def] using f.all.nodup_iff.1 f.nodup
  obtain ⟨y, a, b, c⟩ := (mem_declared fit.2.2).2 ⟨_, m, rfl, rfl⟩
  obtain rfl := inj_on_of_nodup_map nd a (mem_flatten.2 ⟨_, mem_map_of_mem (mem_of_getElem? ho), mem_of_getElem? hx⟩) b
  obtain ⟨v, r⟩ := limbs_read fit ho hx hk named
  refine ⟨c, fun w η s l lt => ?_⟩
  have p : ∀ {g : List Axes}, 0 < volume g.flatten → ∀ n ∈ g.map volume, 0 < n := fun {g} => by
    induction g with
    | nil => simp
    | cons A g ih =>
      simp only [flatten_cons, Direct.volume_append, CanonicallyOrderedAdd.mul_pos, map_cons, forall_mem_cons]
      exact .imp_right ih
  obtain ⟨u, e, -⟩ := groups_flat (g := gs) s
    (p (by rw [← show _ = gs.flatten from c, Direct.volume_append, ← v]; exact KL.volume_pos _))
  rw [r w _ u l lt, e]
theorem names_apart : ∀ q ∈ booking, ∀ u ∈ guardBooking, q.1 ≠ u.1 := by
  refine forall_mem_append.2 ⟨Bfloat.names_apart, forall_mem_cons.2 ⟨by simp [guardBooking],
    forall_mem_flatMap.2 fun i _ => forall_mem_map.2 fun q _ u m e => ?_⟩⟩
  replace e := congrArg (·.toList.head?) e; revert u; simp [guardBooking, toString]
/-- The oracles of a batch, with their places. -/
def stock : List (List Shape × Kept) := (guardOracle, guardLayout) :: (oracles.map (·.2)).zip (layout oracles)
theorem layout_stack : ∀ k ∈ layout oracles, k.stack = 0 := forall_mem_map.2 (forall_mem_map.2 fun _ _ => rfl)
theorem bare_stock : ∀ q ∈ stock, ∀ y ∈ q.1, Bare (y.rows ++ y.columns) :=
  forall_mem_cons.2 ⟨fun y m => bare_declared y (mem_append_right _ m),
  fun _ m y u => bare_declared y (mem_append_left _ (mem_flatten.2 ⟨_, (of_mem_zip m).1, u⟩))⟩
theorem stock_at {q} (m : q ∈ (oracles.map (·.2)).zip (layout oracles)) : ∃ i : ℕ, ∃ o ∈ oracles[i]?, o.2 = q.1 ∧ (layout oracles)[i]? = some q.2 := by
  obtain ⟨i, e⟩ := getElem?_of_mem m; obtain ⟨a, c⟩ := getElem?_zip_eq_some.1 e
  obtain ⟨o, a, d⟩ := Option.map_eq_some_iff.1 (getElem?_map.symm.trans a); exact ⟨i, o, a, d, c⟩
theorem cutOff_eq (fit : Fit ∧ guardFits) {q y} {j : ℕ} (m : q ∈ stock) (h : q.1[j]? = some y) : 0 < volume (y.rows ++ y.columns) ∧
    ∀ x n l, cutOff q M.cards x j n l = if n < volume (y.rows ++ y.columns) then x j n l else 0 := by
  suffices 0 < volume y.rows * volume y.columns ∧ volume y.rows = M.cards * q.2.tensors[j]!.rows by
    rw [Direct.volume_append]; exact this.imp_right fun e _ _ _ => by rw [cutOff, getElem!_def q.1, h, e, mul_assoc]
  rcases m with _ | ⟨_, m⟩
  · obtain ⟨⟨a, -⟩, ⟨c, -⟩, -⟩ := of_decide_eq_true fit.2
    have k x (m : x ∈ guardSpots) : 0 < x.rows.prod * x.columns.prod ∧ x.rows.prod = M.cards * x.kept.tensors[x.number]!.rows := by
      obtain ⟨-, ⟨p, -⟩, ⟨r, -⟩, -⟩ := of_decide_eq_true (all_eq_true.1 a x (mem_append_left _ m))
      rw [← prod_append, show M.cards = 8 from c]
      exact ⟨prod_pos fun _ u => Nat.pos_of_ne_zero fun e => p (mem_append_left _ (e ▸ u)), r⟩
    rcases j with _ | _ | _ <;> cases h; exacts [k _ (.tail _ (.head _)), k _ (.head _)]
  · obtain ⟨i, o, a, d, c⟩ := stock_at m; obtain ⟨r, _, _, u⟩ := rows_cut fit.1 a (d ▸ h :) c
    exact ⟨(limbs_read fit.1 a (d ▸ h :) c u).1 ▸ KL.volume_pos _, r⟩
/-- **The commitments hold the function's tensors.** named is booked_named. -/
theorem stocked_reads (fit : Fit ∧ guardFits)
    (named : ∀ q ∈ booking, (q.1, q.2.1, q.2.2.map volume ++ [4]) ∈ Bfloat.weightNames kinds more)
    {q j x n gs} (m : q ∈ stock) (hx : q.1[j]? = some x) (w g) :
    ((x.name, n, gs) ∈ booking → x.rows ++ x.columns = gs.flatten ∧ q.2.stack = 0 ∧ ∀ η, InRange η → ∀ l < 4,
      weightsIn w n.layer n.key (gs.map (index · η) ++ [l]) = (stocked w g q [j, index gs.flatten η, l]).valMinAbs) ∧
    ((x.name, n, gs) ∈ guardBooking → x.rows ++ x.columns = gs.flatten ∧ q.2.stack = 1 ∧ n.kind = .guard ∧ ∀ η, InRange η →
      guardIn g n.layer n.key (gs.map (index · η)) = (stocked w g q [j, index gs.flatten η]).valMinAbs) := by
  have k {a b : F} (e : (a.valMinAbs : F) = b) : a.valMinAbs = b.valMinAbs := by rw [← e, ZMod.coe_valMinAbs]
  obtain ⟨pos, box⟩ := cutOff_eq fit m hx
  rcases m with _ | ⟨_, m⟩
  · refine ⟨fun b => absurd (names_apart _ b) ?_, fun b => ?_⟩
    · rcases j with _ | _ | _ <;> cases hx <;> simp [guardBooking]
    obtain ⟨u, rfl, v⟩ := booked_guard fit.2 hx b
    refine ⟨u, rfl, rfl, fun η r => k ((v g η r).trans ?_)⟩
    rw [stocked, held_first (List.getElem?_eq_some_iff.1 hx).1, box, if_pos (u ▸ index_lt r pos), if_neg nofun,
      limbsIn_zero, getElem!_def, hx]
  obtain ⟨i, o, a, d, c⟩ := stock_at m
  refine ⟨fun b => ?_, fun b => ?_⟩
  · obtain ⟨u, v⟩ := booked_limbs fit.1 a (d ▸ hx :) c b (named _ b); have z := layout_stack _ (of_mem_zip m).2
    refine ⟨u, z, fun η r l lt => k ((v w η r l lt).trans ?_)⟩
    rw [stocked, held_units.1, box, if_pos (u ▸ index_lt r pos), if_pos z, d]
  · obtain ⟨y, u, v, -⟩ := declared_booked x (mem_flatten.2 ⟨_, (of_mem_zip m).1, mem_of_getElem? hx⟩)
    exact absurd v (names_apart _ u _ b)
end Readable.Mixed
