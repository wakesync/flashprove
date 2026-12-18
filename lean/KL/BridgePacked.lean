-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgePacked.lean: the debts of each line-up when requests share slots, at every layout. -/
import KL.BridgeKlv
namespace KL.Bridge
open _root_.KL.Even Spec Ends Klv
variable (T : Papers) (L : Setup)
def packedBatch : Batch := ⟨8, T.slots / T.spans / 8, T.spans, true⟩
/-- **The branches**, with 32, 48 or 64 spans a slot, or up to 256 where a request may fill its slot. -/
def packedPair : List Player := pairAt T L (packedBatch T)
def leaner (S : Player) : Branch := kept L (packedBatch T) S.branch
def maps : List Maps.Pick := L.lineup.maps (packedBatch T) T.terms.toManner
def packedMeaning : Meaning := meaning L.toLayout ((packedPair T L).map (leaner T L)) (guards T L)
def listFiles : Files := { files T L with free := T.lists.map fun q => (⟨.data, 0, if q.2.1 then "layout/depth" else "layout/first"⟩, q.1, [⟨T.slots - 1, 0⟩, ⟨T.spans - 1, 2⟩]) }
def packedFiles : Files := { listFiles T L with free := (listFiles T L).free ++ Maps.found T.part (listed T.data) (maps T L) }
/-- A layout with runs as long as can be. -/
def longRuns : ByteArray := ⟨(Array.range (4 * T.slots)).map fun i => if i % 4 = 0 ∧ T.spans ≤ 64 ∧ 32 ≤ i / 4 % T.spans then 32 else 0⟩
def packedSizes : List String :=
  need ((T.classes = 42 ∧ T.Fits (longRuns T) ∧ ∀ j < reach T L, (Papers.entries (longRuns T))[j]! = 0) ∧ 0 < T.slots ∧ T.slots % (T.spans * 8) = 0 ∧ ((T.spans = 32 ∨ (T.spans = 48 ∨ T.spans = 64) ∨ (64 < T.spans ∧ L.lineup.lengthy) ∧ T.spans ≤ 256) ∧ (¬T.part.door.lets True → ∀ q ∈ maps T L, ∃ x ∈ (packedFiles T L).free.lookup q.name, q.lies T.part (listed T.data) x.1 ∧ q.lies T.part (listed T.data) (q.place T.part (listed T.data)))) ∧ T.terms.question ≠ 0 ∧ sized T L (packedBatch T) ∧ T.lists.map (·.2.1) = [false, true] ∧ (T.lists.map (·.1)).Nodup ∧
    ∀ q ∈ T.lists, (¬T.part.door.lets True → q.1 ∉ publicOf T.part (listed T.data)) ∧ T.part.data.lookup q.1 = some [T.slots - 1, T.spans - 1] ∧ ∀ j < T.spans, T.spans ≤ 64 → q.2.2[j]! = Spec.least j) fun _ => "sizes" ++ L.lineup.why (packedBatch T) false
def PackedDebts : Prop := Debts (T.packed (pairMeaning T L))
theorem packedDebts_thin : PackedDebts T.thin L ↔ PackedDebts T L := Iff.rfl
def packedFaults (once batch : List Named) : List String := packedSizes T L ++ ruleFaults T L (packedBatch T) (packedFiles T L) once batch (PackedDebts T.thin L) ++ sideFaults T L once
def starts (b : ByteArray) : Starts := fun a s j => let i := T.spans * (T.slots / T.spans / 8 * a + s) + j; i < T.slots → (Papers.entries b)[i]! = j
theorem first_entry {b} (h : T.Fits b) {a s} : ∀ j < T.spans, let i := T.spans * (T.slots / T.spans / 8 * a + s) + j; (packedBatch T).first (starts T b) a s j = if i < T.slots then (Papers.entries b)[i]! else j
  | 0, k => by
    simp only [Batch.first, Nat.findGreatest_zero, ite_self]; split_ifs with g; swap; rfl
    have := (h.2.resolve_left (by omega) _ g).1; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt k] at this; omega
  | j + 1, k => by
    have := h.2.resolve_left (by omega) (T.spans * (T.slots / T.spans / 8 * a + s) + (j + 1)); have i := first_entry (a := a) (s := s) h j (by omega); rw [Nat.mul_add_mod, Nat.mod_eq_of_lt k] at this
    simp only [Batch.first, packedBatch, if_true, Nat.findGreatest_succ, starts, decide_eq_true_eq, ← add_assoc, Nat.add_sub_cancel] at *; split_ifs at * <;> omega
abbrev layouts : Modes HashCore.F128.p128 := ⟨{b // T.Fits b}, fun b => (T.under b.1).describe, fun b => (T.under b.1).data.leaves T.part, fun b r => r.ownIn T.terms T.spans (T.under b.1).room⟩
theorem own_old (zero : T.spans ≠ 0) (m r) : (layouts T).own m r = r.ownAt T.terms T.spans := by simp only [Papers.under, if_neg zero, Request.ownIn_empty]
theorem packed_sizes (c : packedSizes T L = []) : let B := packedBatch T; let E (m : (layouts T).Mode) := B.layout (starts T m.1) ++ (maps T L).map (·.datum)
    ((T.spans = 32 ∨ (T.spans = 48 ∨ T.spans = 64) ∨ (64 < T.spans ∧ L.lineup.lengthy) ∧ T.spans ≤ 256) ∧ B.broad ∧ B.cards * B.slots * B.spans = T.slots ∧ T.terms.question ≠ 0 ∧ sized T L (packedBatch T) ∧ ∀ m : (layouts T).Mode, B.admits (starts T m.1)) ∧
    (¬T.part.door.lets True → ∀ m, Even.Pub ((layouts T).data m) (packedFiles T L).batchData ∧ Gives ((layouts T).data m) (packedFiles T L).free (E m)) ∧ ∀ S ∈ L.models, Owes (kept L B (S.at B T.terms.toManner).branch) (layouts T) E T.terms T.slots T.verdicts := by
  simp only [packedSizes, need_nil, decide_eq_true_eq] at c
  obtain ⟨-, a, b, ⟨sp, big⟩, v, z, kinds, nd, fresh⟩ := c
  have ok : (packedBatch T).broad := ⟨by simp [packedBatch], by simp [packedBatch], by rw [packedBatch, Nat.div_div_eq_div_mul]; exact (Nat.div_pos (Nat.le_of_dvd a (Nat.dvd_of_mod_eq_zero b)) (by omega) : 0 < T.slots / (T.spans * 8)), by simp only [packedBatch]; omega, by simp only [packedBatch, true_and]; omega⟩
  have n : 8 * (T.slots / T.spans / 8) * T.spans = T.slots := by rw [Nat.div_div_eq_div_mul, mul_right_comm, mul_comm 8]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero b)
  have ad (m : (layouts T).Mode) : (packedBatch T).admits (starts T m.1) := fun x y j k short => by
    rw [first_entry T m.2 j k]; split_ifs with g; swap; · rw [Spec.least, Reach.short_spans]; split_ifs <;> omega
    obtain ⟨q, p⟩ := List.exists_mem_of_ne_nil T.lists (by rintro e; simp [e] at kinds)
    have := (m.2.2.resolve_left (by omega) _ g).2 q p; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (b := T.spans) k] at this; exact ((fresh q p).2.2 j k (by have := (packedBatch T).longest_is; simp only [packedBatch] at *; omega)).ge.trans this
  refine ⟨⟨sp, ok, n, v, z, ad⟩, fun shut m => ?_, fun S m => ?_⟩
  · replace big := big shut
    obtain ⟨⟨i, _, x⟩, ⟨i', _, x'⟩, e, ⟨⟩, ⟨⟩⟩ : ∃ p q, T.lists = [p, q] ∧ p.2.1 = false ∧ q.2.1 = true := by
      rcases h : T.lists with _ | ⟨p, _ | ⟨q, _ | _⟩⟩ <;> simp [h] at kinds
      exact ⟨p, q, rfl, kinds⟩
    simp only [e, List.forall_mem_cons, List.map, List.nodup_cons, List.mem_singleton, forall_eq] at nd fresh
    have pub : Even.Pub ((layouts T).data m) (packedFiles T L).batchData := fun j f h => .trans (by
      have k : j ∈ publicOf T.part (listed T.data) := Std.HashMap.mem_iff_isSome_getElem?.2 (congrArg Option.isSome h)
      simp [Data.leaves, Data.rep, Papers.under, e, List.lookup_cons, beq_false_of_ne (ne_of_mem_of_not_mem k (fresh.1.1 shut)), beq_false_of_ne (ne_of_mem_of_not_mem k (fresh.2.1 shut))]) (pub_leaves T.data T.part j f h)
    suffices s : Gives ((layouts T).data m) (listFiles T L).free ((packedBatch T).layout (starts T m.1)) from ⟨pub, List.forall_mem_append.2 ⟨fun q k => (s.1 q k).imp_right fun ⟨x, u, w⟩ => ⟨x, by
      rw [packedFiles, List.lookup_append, u]; rfl, w⟩, List.forall_mem_map.2 fun q k => let ⟨x, u, w, _⟩ := big q k; ⟨Lineup.maps_data z.1 q k, x, u, Maps.Pick.gives (by decide) pub w⟩⟩,
      List.forall_mem_append.2 ⟨fun q k => by simpa only [packedFiles, listFiles, e, List.map, List.cons_append, List.head?_cons] using s.2 q k, List.forall_mem_map.2 fun q k => let ⟨_, _, _, w⟩ := big q k; ⟨Maps.Pick.hot pub w, nofun⟩⟩⟩
    have size : (Papers.entries m.1).size = T.slots := by simp [Papers.entries, m.2.1, show T.spans ≠ 0 by omega]
    have f (y) (h : y ≤ T.slots - 1) : (packedBatch T).first (starts T m.1) (y / T.spans / (T.slots / T.spans / 8)) (y / T.spans % (T.slots / T.spans / 8)) (y % T.spans) = (Papers.entries m.1)[y]'(by omega) := by
      rw [first_entry T m.2 _ (Nat.mod_lt _ (by omega)), Nat.div_add_mod, Nat.div_add_mod, if_pos (by omega)]; exact getElem!_pos ..
    refine ⟨?_, fun q k => ⟨fun a x y => ?_, fun u two key g o a y => ?_⟩⟩; rotate_left
    · simp only [listFiles, e, List.map, List.mem_cons, List.not_mem_nil, or_false] at k
      rcases k with rfl | rfl <;> simp [Data.leaves, Data.rep, Papers.under, e, List.lookup_cons, beq_false_of_ne (Ne.symm nd.1), fresh, Act.seen, Run.Rep.val, show ∀ n a x, flat [n] [a, x] = flat [n] [a] from fun _ _ _ => rfl] <;>
        split_ifs <;> simp only [Act.toZ0, Act.toZ1, mul_one, mul_zero] <;> omega
    · simp only [listFiles, e, List.map, List.mem_cons, List.not_mem_nil, or_false] at k o
      cases o; rcases k with rfl | rfl; · simp at key
      cases two
      simp [Data.leaves, Data.rep, Papers.under, e, List.lookup_cons, beq_false_of_ne (Ne.symm nd.1), fresh, Act.seen, Run.Rep.val, Run.inB, flat, apply_ite Word.toZ, Act.toZ0, Act.toZ1, show T.spans - 1 + 1 = T.spans by omega]
      by_cases h : a ≤ T.slots - 1; swap; · simp [h]
      have le := (f a h).ge.trans Batch.first_le; have := Nat.mod_lt a (show 0 < T.spans by omega)
      rw [Array.getElem?_eq_getElem (by omega), Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 (le.trans_lt this)) fun _ _ n => by simp [n]]
      simp only [Option.map_some, Option.getD_some]; split_ifs <;> first | rfl | omega
    simp only [Fill, Batch.layout, show (packedBatch T).packed = true from rfl, if_true, List.forall_mem_cons, listFiles, e]
    refine ⟨⟨trivial, _, rfl, ?_⟩, ⟨trivial, _, rfl, ?_⟩, nofun⟩ <;> rintro _ (_ | ⟨h1, _ | ⟨h2, _ | _⟩⟩) <;> simp only [packedBatch, n] at h1 h2 f <;>
      simp [Data.leaves, Data.rep, Papers.under, e, List.lookup_cons, beq_false_of_ne (Ne.symm nd.1), fresh, Act.seen, Run.Rep.val, Run.inB, h1, h2, packedBatch, f _ h1, flat, size, Nat.lt_of_le_sub_one a h1] <;>
      split_ifs <;> simp [Act.toZ0, Act.toZ1] <;> decide
  obtain ⟨x, y, s⟩ := z.2.1 _ (model_mem T L m)
  have h := (congr (congrArg _ x) y).mp ((Lineup.agrees S m).packs s (Lineup.packs ok (Lineup.suits_ok z.1 (.inr rfl)) S m) (Lineup.limited _ (fun _ => ⟨ok, Lineup.suits_ok z.1 (.inr rfl)⟩) nofun S m))
  have all := fun E W => (Lineup.covers (B := packedBatch T) (q := T.terms.toManner) z.1 S m).based (E := E) (W := W)
  exact ⟨h.format, fun _ t k W W' e o D D' => h.one _ (ad _) t k W W' e o (all _ _ D) (all _ _ D'), fun _ W i p r k u w D => h.claim _ W i p r (ad _) (k.trans_eq n.symm) u (own_old T (by omega) .. ▸ w) (all _ _ D),
    fun _ W W' i p r x k y u w w' s D D' => h.right _ W W' i p r x (ad _) (k.trans_eq n.symm) y u (own_old T (by omega) .. ▸ w) w' s (all _ _ D) (all _ _ D')⟩
theorem packed_facts {once batch} (c : packedFaults T L once batch = []) : type_of% (packed_sizes T L (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).1) := packed_sizes T L (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).1
theorem sized.near {T L} (z : sized T L (packedBatch T)) : L.lineup.spread = false := by have := Lineup.suits_ok z.1 (.inr rfl); revert this; cases L.lineup <;> simp [Lineup.ok, Lineup.spread]; exact fun c _ _ => Menu.checked.near c
theorem whole_all {W} (k : W ∈ L.lineup.whole (packedBatch T) T.terms.toManner) (E V) (D : Spec.Based ((keptLate L (packedBatch T) W.late).data ++ (E ++ (maps T L).map (·.datum))) V) : Spec.Based (W.late.data ++ E) V :=
  (Lineup.whole_covers k).2.based (b := W.late.toBranch) D
theorem blend_all {X} (k : X ∈ L.lineup.blend (packedBatch T) T.terms.toManner) (E V) (D : Spec.Based ((keptLate L (packedBatch T) X.late).data ++ (E ++ (maps T L).map (·.datum))) V) : Spec.Based (X.late.data ++ E) V :=
  (Lineup.blend_covers k).2.based (b := X.late.toBranch) D
theorem whole_lawful_kept {q W} (k : W ∈ L.lineup.whole (packedBatch T) q) (E) : (keptLate L (packedBatch T) W.late).Lawful (E ++ (maps T L).map (·.datum)) :=
  ⟨fun _ => And.left, Bf16.Whole.late_plates _, nofun⟩
theorem packed_debts {once batch} (shut : ¬T.part.door.lets True) (c : packedFaults T L once batch = []) : (T.packed (packedMeaning T L)).Settled ∧ (T.packed (packedMeaning T L)).Forces :=
  have ⟨a, b⟩ := List.append_eq_nil_iff.1 c
  rules_ok T L (h := (T.packed (packedMeaning T L)).prime) (Gr := (T.packed (packedMeaning T L)).toGround) (M := layouts T) shut (List.append_eq_nil_iff.1 a).2 b ((packed_facts T L c).2.1 shut) (packed_facts T L c).2.2 fun W k => by
    obtain ⟨sp, -, n, -, z, ad⟩ := (packed_facts T L c).1
    obtain ⟨W, j, rfl⟩ | ⟨X, j, rfl⟩ := Lineup.late_near k z.near <;> replace k := j; swap
    · obtain ⟨⟨e, o, x, y⟩, -⟩ := blend_sized T L z k
      have h := Bf16.Mix.Whole.packs o (e ▸ rfl); rw [e, x, y] at h
      have all := blend_all T L k
      exact ⟨⟨h.format, fun _ t k => Bf16.Mix.Whole.tabs_one o t k, fun _ V i p r k u w D => h.claim _ V i p r (ad _) (k.trans_eq n.symm) u (own_old T (by omega) .. ▸ w) (all _ _ D),
        fun _ V V' i p r x k y u w w' s D D' => h.right _ V V' i p r x (ad _) (k.trans_eq n.symm) y u (own_old T (by omega) .. ▸ w) w' s (all _ _ D) (all _ _ D')⟩, fun _ => ⟨h.sets, fun t m => (h.single t m).on, nofun⟩⟩
    obtain ⟨e, o, x, y⟩ := whole_sized T L z k
    have h := Bf16.Whole.late_packs o (e ▸ rfl); rw [e, x, y] at h
    have all := whole_all T L k
    exact ⟨⟨fun W D H s => ⟨s, W, D, rfl, H⟩, fun _ t k => Bf16.Whole.late_tabs t k _, fun _ V i p r k u w D => h.1 _ V i p r (ad _) (k.trans_eq n.symm) u (own_old T (by omega) .. ▸ w) (all _ _ D),
      fun _ V V' i p r x k y u w w' s D D' => h.2 _ V V' i p r x (ad _) (k.trans_eq n.symm) y u (own_old T (by omega) .. ▸ w) w' s (all _ _ D) (all _ _ D')⟩, fun _ => whole_lawful_kept T L k _⟩
theorem long_members {U : Lineup} (near : U.spread = false) {t s s' n q} : let f (S : Player) := (S.branch.Format, S.branch.claim, S.branch.IsRight)
    (U.members t ⟨8, s, n + (64 + 1), true⟩ q).map f = (U.members t ⟨8, s', n + (64 + 1), false⟩ q).map f :=
  Lineup.map_members _ (h' := fun _ _ _ _ _ => show (Bf16.Whole.Format _, Bf16.Whole.claim _, Bf16.Whole.IsRight _) = (Bf16.Whole.Format _, Bf16.Whole.claim _, Bf16.Whole.IsRight _) from rfl) (h'' := .inl near)
/-- A yes means what it means without a layout. -/
theorem packed_meaning (sp : T.spans = 32 ∨ (T.spans = 48 ∨ T.spans = 64) ∨ (64 < T.spans ∧ L.lineup.lengthy) ∧ T.spans ≤ 256) (near : L.lineup.spread = false) : packedMeaning T L = pairMeaning T L := by
  have k {α} (f : Branch → α) (h : (packedPair T L).map (f <| leaner T L ·) = (pair T L).map (f ·.branch)) (i : ℕ) (P : α → Prop) :
      (∃ b ∈ ((packedPair T L).map (leaner T L))[i]?, P (f b)) = ∃ b ∈ ((pair T L).map (·.branch))[i]?, P (f b) := by
    have := congrArg (∃ x ∈ ·[i]?, P x) h; simpa using this
  have e : (packedPair T L).map (fun S => ((leaner T L S).Format, (leaner T L S).claim, (leaner T L S).IsRight)) = (pair T L).map fun S => (S.branch.Format, S.branch.claim, S.branch.IsRight) := by
    show (packedPair T L).map (fun S => (S.branch.Format, S.branch.claim, S.branch.IsRight)) = _
    unfold packedPair packedBatch pair unshared reach Lineup.cards; rw [if_neg (show ¬(_ ∨ _ ∧ T.spans ≤ 1) by simp [near]; omega)]; simp only [near, Bool.false_eq_true, if_false]
    rcases sp with s | (s | s) | ⟨u, -⟩; iterate 3 rw [s]; exact Lineup.map_members _ (h' := fun _ _ _ _ _ => show (Bf16.Whole.Format _, Bf16.Whole.claim _, Bf16.Whole.IsRight _) = (Bf16.Whole.Format _, Bf16.Whole.claim _, Bf16.Whole.IsRight _) from rfl) (h'' := .inl near)
    rw [if_pos u]; obtain ⟨n, s⟩ := Nat.exists_eq_add_of_lt u.1; rw [s, add_right_comm, add_comm]; exact long_members near
  replace e {α} (f : _ → α) := (List.map_map.symm.trans (congrArg (List.map f) e)).trans List.map_map
  unfold packedMeaning pairMeaning meaning; congr 1
  exacts [funext fun w => congrArg (fun x => (x ∧ _) ∧ _) (k (·.Format) (e (·.1)) _ (· (L.at .weight w w))), funext₃ fun w p r => k (·.claim) (e (·.2.1)) _ (· (L.at .weight w w) p r),
    funext₂ fun w s => funext₃ fun p r v => k (·.IsRight) (e (·.2.2)) _ (· (L.at .weight w w) (L.at .guard w s) p r v)]
/-- **The check** for shared slots. -/
abbrev sharedFaults := packedFaults T L
theorem shared_classes {once batch} (c : sharedFaults T L once batch = []) : T.classes = 42 := (of_decide_eq_true (need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).1)).1.1
theorem shared_debts {once batch} (c : sharedFaults T L once batch = []) : (T.packed (pairMeaning T L)).Settled ∧ (T.packed (pairMeaning T L)).Forces :=
  if shut : T.part.door.lets True then (packedDebts_thin T L).1 ((Door.spares_open shut).1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).2).2).1 else
  packed_meaning T _ (packed_facts T L c).1.1 (packed_facts T L c).1.2.2.2.2.1.near ▸ packed_debts T L shut c
end KL.Bridge
