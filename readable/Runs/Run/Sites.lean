-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A faster test that suffices for the order of stages in bf16. -/
import Run.Laid
noncomputable section
namespace Readable.Kernel
open List Bfloat
def distinct (l : List ℕ) : ℕ → Bool := List.rec (fun _ => true) (fun i _ r m => !has m i && now (m.lor (Nat.shiftLeft 1 i)) r) l
theorem distinct_ok : ∀ {l m}, distinct l m → l.Nodup ∧ ∀ i ∈ l, ¬has m i
  | [], _, _ => ⟨.nil, nofun⟩
  | j :: l, m, h => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨u, v⟩ := distinct_ok (l := l) ((congrFun₂ now_eq _ _).symm.trans b); simp only [has_cons] at v
    exact ⟨nodup_cons.2 ⟨fun k => by simpa using v j k, u⟩, forall_mem_cons.2 ⟨by simpa using a, fun i k c => by simpa [c] using v i k⟩⟩
variable {α : Type}
/-- Untrusted: for each key a place in the list. -/
def book (keys : α → List ℕ) (l : List α) : ℕ := List.rec (fun _ => 0) (fun a _ r j => (keys a).foldr (fun k m => m.lor (j.shiftLeft (16 * k))) (now (j + 1) r)) l 0
def found (l : List α) (B k : ℕ) (p : α → Bool) : Bool := now ((B.shiftRight (16 * k)).land 65535) fun j => ((Quick.past l (j / 32)).drop (j % 32)).head?.any p
theorem found_ok {l : List α} {B k p} (h : found l B k p) : ∃ a ∈ l, p a := by
  simp only [found, now_eq, Quick.past_eq] at h; obtain ⟨a, m, h⟩ := (Option.any_eq_true ..).1 h
  exact ⟨a, mem_of_mem_drop (mem_of_mem_drop (mem_of_mem_head? m)), h⟩
def allReads (a : Tensor) : List ℕ := a.terms.flatMap fun t => t.factors.flatMap (·.1.reads)
theorem mem_raw {a : Tensor} {i} : i ∈ a.reads ↔ i ∈ allReads a := mem_eraseDups
def reading (l : List Tensor) (p : ℕ → Bool) : Bool := l.all (allReads · |>.all p)
theorem reading_ok {l p m} (h : reading l p) (k : ∀ i, p i → i ∈ m) : l.flatMap (·.reads) ⊆ m := fun i u =>
  let ⟨a, b, c⟩ := mem_flatMap.1 u; k i (all_eq_true.1 (all_eq_true.1 h a b) i (mem_raw.1 c))
def formOf (width first : ℕ) (f : KL.Spec.Lin) : Form := (Bfloat.formAt { (default : Grid) with table.width := width } first f).form?.get!.2
def entered (e : KL.Bf16.Entry) (width first : ℕ) (rules : List EntryRule) (coded : List Form) : Bool := let form := formOf width first
  e.rules.all (rules.contains <| ·.map (.map form form)) ∧ (coded.isEmpty ∨ coded == e.hashed.map form)
def opened {β : Type} (l : List α) (k : List α → β) : β := List.rec (k []) (fun a l _ => k (a :: l)) l
/-- Sites of all layers ask the kernel the same few questions. -/
def lies (x : Site) (t : Ruled) : Bool := (x.table.frame = t.frame ∧ x.table.table.hashed = t.table.hashed ∧ t.table.align = 4 ∧
    (t.table.coded.isEmpty ∨ t.table.hashed ∧ x.entry.width = t.table.width)) && KL.Bf16.Entry.rec (fun s a b c d => now x.table.table.width fun w => now x.first fun n =>
  opened t.table.rules fun r => opened t.table.coded fun u => Bool.rec false true (entered ⟨s, a, b, c, d⟩ w n r u)) x.entry
theorem lies_ok {x t} (h : lies x t) : x.liesIn t := by
  have o {α β} (l : List α) (k : _ → β) : opened l k = k l := by cases l <;> rfl
  have f : (fun f => (x.form f).form?.get!.2) = formOf x.table.table.width x.first := by funext; simp [formOf, Site.form, Bfloat.formAt, Grid.form, Tensor.form?]
  unfold Site.liesIn; rw [f]; obtain ⟨_, ⟨⟩, _⟩ := x
  simp only [lies, now_eq, o, Quick.both, entered, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; tauto
variable (all : List Site) (P B : ℕ)
def prescribed : ℕ := bits ((all.filter (!·.table.table.hashed)).map (·.id))
def unseeing : ℕ → List Term → Bool
  | 0, _ => false
  | fuel + 1, terms => terms.all (·.factors.all fun (a, _) => a.reads.all (!has P ·) ||
    found all B a.id (fun x => [x.value, x.highest, x.masked].any (· == a)) || a.kind matches .named _ && unseeing fuel a.parts)
def ordered (x : Site) : Bool := now x.id fun n => (x.mask.isSome ↔ x.entry.shape = .decay ∧ !x.table.table.hashed) ∧
  (x.S :: x.mask.toList).all fun a => unseeing all P B 8 a.terms ∧ within a.axes x.table.axes ∧
    (x.table.table.hashed ∨ (allReads a).all fun i => i ≤ n ∨ !has P i) ∧ a.terms.all (·.factors.all fun (b, vs) =>
      n ∉ b.reads ∨ vs = x.table.axes ∧ within vs a.axes ∧ found all B b.id fun y => y.id = n ∧ y.first < x.first ∧ y.value == b)
def following [Bfloat] (x : Plan) (weights integers rooted loose : List ℕ) : Bool :=
  let (hashed, prescribed) := (x.closing.partition (·.table.hashed)).map (map (·.table.id)) (map (·.table.id))
  let rooted := (x.ahead ++ x.behind).map (·.id) ++ rooted; let left := weights ++ x.stays ++ x.loose
  let here := hashed ++ prescribed ++ left; let sums (y : Site) := y.S :: y.mask.toList
  now (bits here) fun H => now (bits left) fun L => now (bits (prescribed ++ x.loose)) fun Q => now (bits (integers ++ rooted)) fun I =>
  now (bits (rooted ++ prescribed)) fun R => now (bits (x.closing.map (·.table.id))) fun C => let near := all.filter (has C ·.id)
  distinct here 0 ∧ rooted.isPerm (hashed ++ x.stays) ∧ loose.all (has Q) ∧ reading (x.due ++ x.outputs.flatMap (·.parts.map (·.2.2))) (has I) ∧
  x.exact.all (fun a => unseeing all P B 8 a.terms ∧ (allReads a).all (has H)) ∧ x.sites.all (fun y => has R y.id ∧ reading (sums y) (has H)) ∧
  all.all (fun y => has Q y.id → reading (sums y) fun i => i = y.id ∨ has L i) ∧
  x.closing.all (fun t => let own := Site.on near t.toGrid; let widths := own.map (·.entry.width)
    t.card = Model.card ∧ t.rules.isEmpty ∧ t.wholes.isEmpty ∧ own.all (lies · t) ∧
    (t.table.hashed ∧ t.decodes ∨ widths ≠ [] ∧ own.map (·.first) = starts widths ∧ widths.sum = t.table.width))
def allFollowing [Bfloat] (weights integers rooted loose : List ℕ) : List Plan → Bool
  | [] => rooted ++ loose = []
  | x :: later => following all P B x weights integers rooted loose && allFollowing weights integers x.stays x.loose later
def planned [Bfloat] (s : Sites) (kept : List (ℕ × Kept × List Model.Shape)) (marks : List Table) (plans : List Plan) : Bool :=
  let tables := plans.flatMap (·.closing.map (·.table)); let sites := plans.flatMap (·.sites); let code (y : Site) := 512 * y.id + y.first
  now (prescribed s.all) fun P => now (book (fun y => [y.value.id, y.highest.id, y.masked.id]) s.all) fun B => now (book ([·.id]) tables) fun T =>
  distinct (tables.map (·.id)) 0 ∧ (marks ++ plans.flatMap fun x => x.ahead ++ x.behind).all (fun a => found tables T a.id (·.asHashed = a.asHashed)) ∧
  (distinct (sites.map code) 0 ∧ s.all.length ≤ sites.length ∧ sites.all fun y => found s.all B y.value.id fun z => z.id = y.id ∧ z.first = y.first) ∧
  s.all.all (ordered s.all P B) ∧ unseeing s.all P B 8 [⟨1, s.named.map (·, [])⟩] ∧
  allFollowing s.all P B (kept.map (·.1)) ((kept.filter (·.2.1.stack ≠ 0)).map (·.1)) (marks.map (·.id)) [] plans
variable {all B}
theorem unread {i} (h : ¬has (prescribed all) i) : ∀ y ∈ all, y.table.table.hashed ∨ y.id ≠ i := fun y m => or_iff_not_imp_left.2 fun n e =>
  h (has_bits.2 (e ▸ mem_map_of_mem (mem_filter.2 ⟨m, by simpa using n⟩)))
theorem unseeing_ok : ∀ {fuel terms}, unseeing all (prescribed all) B fuel terms → blind all fuel terms
  | 0, _, h => h
  | _ + 1, _, h => by
    simp only [unseeing, blind, all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true] at h ⊢
    exact fun t m q k => (h t m q k).imp (.imp (fun a y u => or_iff_not_imp_right.2 fun r => (unread (a _ (not_not.1 r)) y u).resolve_right (· rfl))
      fun a => any_eq_true.2 (found_ok a)) (.imp_right unseeing_ok)
theorem ordered_ok {x} (h : ordered all (prescribed all) B x) : x.inOrder all := by
  simp only [ordered, now_eq, Site.inOrder, all_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true] at h ⊢
  refine h.imp_right fun h a m => (h a m).imp unseeing_ok (.imp_right (.imp (fun c y u => c.imp_right fun c => ?_) fun c t v q w =>
    (c t v q w).imp_right (.imp_right (.imp_right fun f => any_eq_true.2 (found_ok f)))))
  by_cases r : y.id ∈ a.reads; swap; · exact .inr (.inr r)
  exact (c _ (mem_raw.1 r)).elim (.inr <| .inl ·) fun n => .inl ((unread n y u).resolve_right (· rfl))
variable [Bfloat]
theorem following_ok {x : Plan} {w i r l} (h : following all (prescribed all) B x w i r l) : x.follows all w i r l := by
  simp only [following, now_eq, Plan.follows, all_eq_true, decide_eq_true_eq, has_bits] at h ⊢
  obtain ⟨a, b, c, d, e, f, g, k⟩ := h
  refine ⟨(distinct_ok a).1, b, c, reading_ok d fun _ => has_bits.1, fun t m => (e t m).imp unseeing_ok fun u _ v => u _ (mem_raw.1 v),
    fun y m => (f y m).imp_right (reading_ok · fun _ => has_bits.1), fun y m u => reading_ok (g y m u) fun _ v => mem_cons.2 (of_decide_eq_true v), fun t m => ?_⟩
  have := k t m; rw [Site.on, filter_filter, filter_congr (q := (·.table.table.id = t.table.id)) fun y _ => by
    simpa using fun e => has_bits.2 (mem_map.2 ⟨t, m, e.symm⟩)] at this
  exact this.imp_right (.imp_right (.imp_right (.imp_left fun c y u => lies_ok (c y u))))
theorem allFollowing_ok {w i} : ∀ {plans r l}, allFollowing all (prescribed all) B w i r l plans → inOrder all w i r l plans
  | [], _, _, h => h
  | _ :: _, _, _, h => Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 h).imp following_ok allFollowing_ok)
theorem planned_ok {s kept marks plans} (h : planned s kept marks plans) : wellPlanned s kept marks plans := by
  simp only [planned, now_eq, wellPlanned, all_eq_true, decide_eq_true_eq, isPerm_iff, ← map_flatMap] at h ⊢
  obtain ⟨a, b, ⟨c, d, e⟩, f, g, k⟩ := h
  have n : ((plans.flatMap (·.sites)).map fun y => (y.id, y.first)).Nodup := .of_map (fun q => 512 * q.1 + q.2) (map_map ▸ (distinct_ok c).1)
  have p := (n.subperm (l₂ := s.all.map fun y => (y.id, y.first)) (fun _ a => let ⟨y, m, r⟩ := mem_map.1 a
    let ⟨z, u, v⟩ := found_ok (e y m); mem_map.2 ⟨z, u, r ▸ Prod.ext (of_decide_eq_true v).1 (of_decide_eq_true v).2⟩)).perm_of_length_le (by simpa only [length_map] using d)
  exact ⟨(distinct_ok a).1, fun _ m => let ⟨y, u, v⟩ := mem_map.1 m; let ⟨z, w, t⟩ := found_ok (b y u); mem_map.2 ⟨z, w, (of_decide_eq_true t).trans v⟩,
    p.nodup_iff.1 n, p, fun x m => ordered_ok (f x m), unseeing_ok g, allFollowing_ok k⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``planned]
end Readable.Kernel
open Readable
def Readable.Bfloat.wellPlanned.quick : type_of% @Bfloat.wellPlanned := fun s k m p => Bool.rec (Bfloat.wellPlanned s k m p) true (Kernel.planned.quick s k m p)
theorem Readable.Bfloat.wellPlanned.quick_eq : @Bfloat.wellPlanned = @wellPlanned.quick := by
  funext _ s k m p; unfold quick; rw [← Kernel.planned.quick_eq]; cases h : Kernel.planned s k m p; exacts [rfl, Kernel.planned_ok h]
end
