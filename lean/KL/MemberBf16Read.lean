-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Read.lean: tensors that show a network's laid numbers are read as a network that runs alike. -/
import KL.MemberBf16Seen
import KL.MemberBf16Text
import KL.ReadBf16Frame
namespace KL.Eval.Bf16
open Finset
open KL.Bf16 (Layer Frame numbers firstShapes expertShapes loneShapes shapes words)
open KL.Bf16.Mix (Sizes)
open Spec (Tensors Among)
open Says Says.Floats
variable {X : KL.Bf16.Whole} {S : Sizes} {E : Ends} {K i : ℕ} {s : ℕ → Seat} {w : Tensors} {p : ℕ → String → Prop} {far : Bool}
/-- The tensors are in the format and show what is laid, under the names p. -/
structure Shown (X : KL.Bf16.Whole) (S : Sizes) (E : Ends) (K : ℕ) (s : ℕ → Seat) (p : ℕ → String → Prop) (w : Tensors) : Prop where
  fits : Fits X.Z S E K s
  format : X.Format w
  ready : X.Ready
  words : Words.formed X.Z ∧ plainRows X.Z
  shows : ∀ i < X.Z.layers, ∀ q ∈ KL.Bf16.words X.Z i, p i q.1 → ¬X.given q.1 → ∀ l, List.Forall₂ (· ≤ ·) l (q.2.map Spec.Ix.top) → numbers w i q.1 l = lay X.Z E K s i q.1 l
  last : Has (numbers w 0) (lay X.Z E K s 0) (KL.Bf16.lastShapes X.Z ++ X.endShapes)
  laid : ∀ i < X.Z.layers, p i "q" → X.fixed i → X.Z.Laid (numbers w i) (s i).row
  ends : E.vocab = X.ends.lines ∧ (X.Z.fixes = [] → E.context = X.Z.turns)
  worded : ∀ i < X.Z.layers, (s i).Worded X.Z E.context i
theorem indexed {α β} (f : ℕ → α → β) (g : ℕ → α) (n) : ((List.range n).map g).mapIdx f = (List.range n).map fun k => f k (g k) := List.ext_getElem (by simp) (by simp)
namespace Shown
variable (h : Shown X S E K s p w)
include h
omit h in
theorem free {k} (f : k ∉ ["turn_q", "turn_k", "far", "heat"]) : ¬X.given k := by simp at f; simp [f]
theorem layer (hi : i < X.Z.layers) {l} (sub : l ⊆ KL.Bf16.words X.Z i) (all : ∀ q ∈ l, p i q.1) : Has (numbers w i) (lay X.Z E K s i) l := fun _ _ m f => h.shows i hi _ (sub m) (all _ m) (free f)
theorem first (hi : i < X.Z.layers) (on : ∀ k ∈ ["q", "k", "v", "o", "sources", "turn_q", "turn_k"], p i k) : Has (numbers w i) (lay X.Z E K s i) (headShapes X.Z) := h.layer hi (by simp [headShapes, KL.Bf16.words, shapes]) (by simp at on; simp [headShapes, on])
theorem width : (E.d_model ≤ Strict.width X w ∧ Strict.width X w ≤ X.Z.width) ∧ (X.Z.narrow → Strict.width X w = E.d_model) := by
  have few := h.fits.few; have f := h.fits.ends.2
  have (t : X.Z.narrow) : Strict.width X w = E.d_model := by
    have d := f.2; rw [if_pos t] at d
    rw [Strict.width, if_pos t, Floats.held, four (f.1.sums few.1).1 fun j m => has h.last "last/numbers", RMSNorm.divisor, d.1, Nat.ceil_natCast, min_eq_left few.2.2]
  exact ⟨⟨if t : X.Z.narrow then (this t).ge else few.2.2.trans_eq (if_neg t).symm, Strict.width_le X w⟩, this⟩
variable (hi : i < X.Z.layers) (on : ∀ k ∈ ["q", "k", "v", "o", "sources", "turn_q", "turn_k"], p i k) (bound : far → X.Z.bound ∧ p i "heard") {v : Layer} (own : ∀ key ≠ "o", v key = Strict.numbers X w i key) (out : ∀ d < X.Z.width, ∀ p < Strict.heads X w, ∀ c < 128, v "o" [d, p, c] = Strict.numbers X w i "o" [d, p, c])
include hi own
section
include on bound out
theorem heads {c x} : let W := Strict.width X w; ∃ σ, (Attention.read W c X.Z.bound (Floats.heads (Strict.heads X w) (Strict.keyHeads X w) (if X.Z.groups then .even else Strict.listed X w far i) x) v).Pads W W ((s i).A.framed X.Z K W (numbers w i)) σ := by
  intro W; have le : W ≤ _ := h.width.1.2; have f := h.first hi on
  have kv (key) (m : key ∈ ["k", "v"]) : v key = numbers w i key := (own key (by revert key; decide)).trans (Strict.kept i (by revert key; decide))
  have src (p) (a : p < X.Z.heads) (g) (b : g < X.Z.sources) : numbers w i "sources" [p, g] = 1 ↔ g = (s i).A.source X.Z K p := by rw [show numbers w i "sources" [p, g] = bit (g = _) from has f "sources"]; simp [bit]
  simp only [List.forall_mem_cons] at kv; by_cases g : X.Z.groups
  · obtain ⟨⟨one, few⟩, fit⟩ := Strict.keyHeads_fit h.format ⟨h.ready.ok, h.ready.few.1⟩; obtain ⟨-, even⟩ := fit g
    simp only [Strict.heads, g, if_true] at out ⊢; generalize e : Strict.keyHeads X w = k at *
    have lt (p) (a : p < X.Z.heads / k * k) := (Strict.place_lt a).1.trans_le (Nat.div_mul_le_self ..)
    have o (d) (a : d < W) (p b c m) : v "o" [d, p, c] = numbers w i "o" [d, Strict.place k (X.Z.heads / k) p, c] := (out d (a.trans_le le) p b c m).trans (by simp [Strict.numbers, g, e])
    refine ⟨Strict.place k (X.Z.heads / k), lt, fun p a q b z => ?_, fun p a c m => ⟨fun d b => o d b p a c m, fun _ _ _ => by omega⟩, fun p a => (even i hi _ (lt p a)).symm.imp (fun z d b c m => (o d b p a c m).trans (z d (b.trans_le le) c m)) fun z c m d b => ?_,
      fun p a z d b c m => (even i hi p a).resolve_left (fun y => ?_) d (b.trans_le le) c m⟩
    · have t := Strict.place_lt a; have u := Strict.place_lt b; rw [← Nat.div_add_mod p (X.Z.heads / k), ← t.2.1, ← t.2.2, z, u.2.1, u.2.2, Nat.div_add_mod]
    · have y := (src _ (lt p a) _ ((Nat.mod_lt _ one).trans_le few)).1 z.2.1; rw [(Strict.place_lt a).2.1] at y
      simp [Attention.read, Attention.framed, Attention.group, Floats.heads, cubeOf, matOf, vecOf, kv, own, Strict.numbers, g, e, Nat.mul_div_cancel _ one, ← y]
    · have t := Strict.place_lt (mul_comm _ k ▸ y.1); exact z _ (mul_comm _ k ▸ t.1) (by rw [Strict.place, t.2.1, t.2.2, Nat.div_add_mod'])
  have q (key) (m : key ∈ ["q", "o"]) : Strict.numbers X w i key = numbers w i key := by funext l; revert key; simp [Strict.numbers, g]
  simp only [List.forall_mem_cons] at q; simp only [Strict.heads, g, Bool.false_eq_true, if_false, q] at out ⊢
  have grp (p) (a : p < X.Z.heads) : let y := (Strict.listed X w far i).group X.Z.heads (Strict.keyHeads X w) p; y = some ((s i).A.source X.Z K p) ∨ y = none ∧ ¬(s i).A.head X.Z K p < (s i).A.heads := by
    have lt := h.fits.source_lt i p
    simp only [Strict.listed, StatementLanguage.Grouping.group, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a, Option.map_some, Option.getD_some]; split
    · have b := h.layer hi (l := [("heard", Nemotron.each [X.Z.head, X.Z.source])]) (by simp [KL.Bf16.words, (bound ‹_›).1, KL.Bf16.farShapes]) (by simpa using (bound ‹_›).2)
      have u (g) (m : g < X.Z.sources) : numbers w i "heard" [p, g] = 1 ↔ (s i).A.head X.Z K p < (s i).A.heads ∧ g = (s i).A.source X.Z K p := by rw [show numbers w i "heard" [p, g] = bit (_ ∧ g = _) from has b "heard"]; simp [bit]
      rcases e : Remote.sourceOf .. with _ | j
      exacts [.inr ⟨rfl, fun z => List.find?_eq_none.1 e _ (List.mem_range.2 lt) (decide_eq_true ((u _ lt).2 ⟨z, rfl⟩))⟩, .inl (congrArg _ ((u j (List.mem_range.1 (List.mem_of_find?_eq_some e))).1 (by simpa using List.find?_some e)).2)]
    exact .inl (congrArg _ ((List.findIdx_eq (by simpa)).2 ⟨by simp [src p a _ lt], fun j m => by simp [src p a j (m.trans lt), m.ne]⟩))
  refine ⟨id, fun _ => id, fun _ _ _ _ => id, fun p a c m => ⟨fun d b => ?_, fun _ _ _ => by omega⟩, fun p a => (grp p a).symm.imp (fun z d b c m => if_neg (z.1 ▸ nofun)) fun z c m d b => ?_, fun p a z => absurd rfl (z p a)⟩
  · obtain z | z := grp p a; · exact (if_pos (z ▸ rfl)).trans (out d (b.trans_le le) p a c m)
    exact (if_neg (z.1 ▸ nofun)).trans ((f.out (b.trans_le le) a m).trans (when (P := (· = 0)) rfl fun _ => if_neg z.2)).symm
  · have : Strict.listed X w far i ≠ .even := nofun
    simp [Attention.read, Attention.framed, Attention.group, Floats.heads, cubeOf, matOf, vecOf, kv, own, q, this, z]
omit out in
theorem turns (some : 0 < (s i).A.heads) : let x := Words.at X.Z (numbers w i) i 1; let c := contextOf X.Z far; let T := (s i).A.pos.rotaryTables c; let T' := (Position.read c X.Z.bound x v).rotaryTables c
    (s i).A.mask = chunkOf x.span ∧ ∀ t < c, ∀ p < 64, T.1 t p = T'.1 t p ∧ T.2 t p = T'.2 t p := by
  obtain ⟨mask, pos⟩ := h.worded i hi some; have few := (of_decide_eq_true h.words.1).2.1
  have u (key) (m : key ∈ ["turn_q", "turn_k"]) : v key = numbers w i key := (own key (by revert key; decide)).trans (Strict.kept i (by revert key; decide))
  simp only [List.forall_mem_cons] at u
  intro x c T T'; rw [show T' = (Position.read c X.Z.bound x (numbers w i)).rotaryTables c by simp only [T', Position.read, u]]
  obtain ⟨b, e⟩ | ⟨b, ⟨f, e⟩ | ⟨f, ⟨e, -⟩, -, y⟩⟩ := Words.at_cases h.format hi h.words.1 1
  · rw [if_neg (h.ready.bound b.1)] at pos; rw [wordsAt, if_pos b, ← e] at mask pos; exact ⟨mask, fun _ _ _ _ => by simp only [T, pos c (numbers w i), x, and_self]⟩
  · have near : X.Z.bound = false := Bool.eq_false_iff.2 (h.ready.bound · f)
    have z : c = E.context := by simp [c, contextOf, near, h.ends.2 f, show far = false from Bool.eq_false_iff.2 fun y => by simpa [near] using (bound y).1]
    rw [if_pos f] at pos; obtain ⟨q, k, p, r⟩ := pos; simp only [List.forall_mem_cons] at r
    refine ⟨by simpa [x, e, wordsAt, near, Frame.rows, Fix.rowsOf, f] using mask, fun t a j m => ?_⟩
    have g (n) (a : t < E.context) (k l) (b : k ≤ 1 ∧ l ≤ 1) := h.shows i hi _ (List.mem_append_left _ (KL.Bf16.Whole.turn_mem n)) (on _ (by unfold KL.Bf16.turnKey; split <;> simp)) (by unfold KL.Bf16.turnKey; split <;> simp [f]) [t, j, k, l]
      (by have := h.ends.2 f; simp [Nemotron.each, Spec.Ix.top, tops, volume]; omega)
    have y {x} (k : IsSum 2 (|·| ≤ 7) x) := k.piece; simp only [sum_range_succ, sum_range_zero, zero_add] at y
    have g₀ := g 0 (z ▸ a); have g₁ := g 1 (z ▸ a); rw [z] at a
    simp only [KL.Bf16.turnKey, if_true, one_ne_zero, if_false] at g₀ g₁
    simp [T, x, e, p, z, Words.loose, near, Position.read, Position.rotaryTables, pieces, table, a, m, g₀, g₁, lay, split, on₄, y (r.1 t a j m).1, y (r.1 t a j m).2, y (r.2.1 t a j m).1, y (r.2.1 t a j m).2]
  have lt := (h.fits.seats i).row.1 f; rw [if_neg f] at pos; rw [wordsAt, if_neg b, List.getElem?_eq_getElem lt, Option.elim_some] at mask pos
  refine ⟨e ▸ mask, fun t a p m => ?_⟩
  have none (b : X.Z.bound) := (lone (h.words.2.2 b)).2
  have one {y : Words} (ok : Bf16.worded y) (k : Fix.Turns y.position y.scale y.factor (numbers w i) X.Z.turns) (e : y.span = (Words.loose X.Z).span) (z : X.Z.bound → y.factor = .none) :=
    turns_eq (rows := c) (apart := X.Z.bound) (c := c) (t := t) (j := t % X.Z.turns) ok (fun _ => k) ⟨a, Nat.mod_lt _ few, a⟩ ?_ (fun b => z b ▸ nofun) ((em _).symm.imp ?_ z) m
  · have k := one (row_worded h.words.2 (List.getElem_mem lt) _) (Frame.laid_turns f (of_decide_eq_true h.words.1).2.2 lt (h.laid i hi (on _ (.head _)) ⟨f, b⟩)) rfl fun b => none b _ (List.getElem_mem lt)
    have k' := one (words_fine h.format h.words.1 h.words.2 hi).1 y e fun n => by
      obtain ⟨c, -⟩ | ⟨-, c | ⟨r, m, c⟩⟩ := at_row X.Z (numbers w i) i; exacts [absurd c b, by rw [c]; simp [Words.loose, n], by rw [c]; exact none n r m]
    simp only [T, pos c (numbers w i)]; exact ⟨k.1.trans k'.1.symm, k.2.trans k'.2.symm⟩
  all_goals have near (n : ¬X.Z.bound) : t % X.Z.turns = t := Nat.mod_eq_of_lt (by simpa [c, contextOf, n, show far = false from Bool.eq_false_iff.2 fun y => n (bound y).1] using a)
  exacts [by rw [e, Words.loose]; split; exacts [rfl, near ‹_›], near]
variable {c b} {F : Ends} (e : F.d_model = Strict.width X w ∧ F.context = c ∧ c = contextOf X.Z far ∧ b = X.Z.bound)
include e
theorem attends : Sublayer.Adds { E with context := c, softmax := F.softmax } F (.attention (s i).A) (.read F.d_model F.context b v (Strict.parts X w far i 0)) := fun x y t a tw => by
  have le := h.width.1; obtain ⟨σ, p⟩ := h.heads hi on bound own out (c := contextOf X.Z far) (x := .at X.Z (numbers w i) i 1); have q := h.fits.framed le (h.first hi on)
  simp only [Strict.parts, if_true, Sublayer.read, Sublayer.apply, e] at tw a ⊢
  obtain z | some := (s i).A.heads.eq_zero_or_pos
  · have := fun d b j k c u => ((p.out j k c u).1 d b).trans (q.idle _ (p.into j k) (by omega) d b c u)
    exact ⟨fun d b => (Attention.idle (by omega) d b).trans (Attention.idle this d (b.trans_le le.1)).symm, fun d _ => Attention.idle this d⟩
  have r := h.turns hi on bound own some
  exact (q.apply le.1 rfl (fun j b => r.2 j (b.trans_lt a)) tw).back le.1 (p.apply le_rfl (congrArg (Option.elim · _ _) r.1.symm) (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ => ⟨.rfl, rfl, .rfl⟩)
end
theorem gates (on : ∀ k ∈ ["router", "gate", "up", "down", "routed_gate", "routed_up", "routed_down", "dense"], p i k) {E' F : Ends} (e : E'.d_model = E.d_model ∧ F.d_model = Strict.width X w) {c b} : Sublayer.Adds E' F (.moe (s i).G) (.read F.d_model c b v (Strict.parts X w far i 1)) := fun x y t a tw => by
  have le := h.width.1; have tw := (tw t le_rfl).normed; rw [e.1, e.2] at tw
  have same (j : ¬Strict.joined X w i) {l} (k : Has (numbers w i) (lay X.Z E K s i) l) (n : ∀ q ∈ l, q.1 ∉ ["q", "o"]) : Has v (lay X.Z E K s i) l := fun key a m f x u => by
    have := n _ m; simp at this; rw [own key this.2, ← k key a m f x u]; simp only [Strict.numbers, this, j, and_false, false_and, if_false]
  by_cases z : X.Z.hidden i = 0; swap
  · have j : ¬Strict.joined X w i := (z ·.1.2)
    simp only [Strict.parts, one_ne_zero, if_false, j, Strict.halves, halves, z, Sublayer.read, Sublayer.apply, rows_get, e]
    exact h.fits.lone le z (same j (h.layer hi (fun _ m => List.mem_append_left _ (List.mem_append_right _ (by rwa [if_neg z]))) (by simp at on; simp [on])) (by simp)) tw
  have k : Has _ _ (expertShapes X.Z) := h.layer hi (fun _ m => List.mem_append_left _ (List.mem_append_right _ (by rwa [if_pos z]))) (by simp at on; simp [on])
  by_cases j : Strict.joined X w i; swap
  · have := (h.fits.moe le z (same j k (by simp))).apply le.1 tw; rw [own _ (by decide), Strict.kept i (by decide)] at this
    simpa only [Strict.parts, one_ne_zero, if_false, j, Strict.halves, halves, z, if_true, Sublayer.read, Floats.gated, Sublayer.apply, rows_get, e] using this
  rw [Strict.parts, if_neg one_ne_zero, if_pos j]; simp only [Sublayer.read, Sublayer.apply, rows_get, e, Floats.gated]
  rw [← funext (MLP.halves_apply _ X.Z.neurons _ _)]; have g := (h.fits.seats i).gated
  have r := g.2.2.1 j.1.1 (by by_contra c; exact one_ne_zero (j.2.symm.trans (Eq.trans (has k "dense") (if_neg c))))
  refine ((h.fits.moe le z k).apply le.1 tw).back le.1 (MoE.Pads.apply ?_ le_rfl .rfl)
  refine ⟨⟨one_pos, g.1.1.1.trans_le g.1.2, by simp [MLP.halves, MoE.read, routed, j.2]⟩, fun x (a : x < X.Z.experts) d b => Eq.trans (has k "router") ?_,
    fun x a => MLP.pads le_rfl ?_ fun n (u : n < X.Z.neurons) d b => ?_, MLP.pads le_rfl ?_ fun n (u : n < X.Z.neurons) d b => ?_⟩
  · simp [lay, on₂, r, cut₂, cut₁, MLP.halves]
  on_goal 2 => obtain rfl : x = 0 := Nat.lt_one_iff.1 a
  all_goals simp [MoE.expert, MLP.halves, MoE.read, MLP.read, routed, Floats.gated, two_mul, cut₂, cut₁, cubeOf, matOf, vecOf, own, Strict.numbers, *]
omit hi own
theorem alike {l L c n last apart m} {o : ℕ → ℕ → List StatementLanguage.Operation} {count : ℕ → ℕ → Option ℕ} {depth : ℕ → ℕ} {v : ℕ → Layer} (own : ∀ i, ∀ key ≠ "o", v i key = Strict.numbers X w i key) (cnt : (∀ i k, ∃ x, count i k = if X.Z.narrow then none else some x) ∧ ∃ x, last = if X.Z.narrow then none else some x)
    (seated : ∀ context softmax, Seated { E with context, softmax } l (s · |>.block)) (deep : l.length ≤ X.Z.layers ∧ [] ∉ l ∧ ∀ i, (l.getD i []).length ≤ 2)
    (two : ∀ i < X.Z.layers, (0 < depth i ∧ (l.getD i []).length ≤ depth i ∧ depth i ≤ 2) ∧ ∀ k < depth i, p i ("numbers" ++ side k) ∧ p i ("gain" ++ side k)) :
    let N := network c apart m (Floats.shape X.ends.vocabulary (Strict.width X w) n ((List.range X.Z.layers).map fun i => (List.range (depth i)).map fun k => block (o i k) (count i k)) last) v; let F : Ends := N.ends; let E' := { E with context := c, softmax := F.softmax }
    (∀ i < X.Z.layers, ∀ k < depth i, ((s i).block k).sublayer.Adds E' F (.read F.d_model F.context apart (v i) (o i k))) → (Network.run (S := scheme) ⟨E', l⟩ L).Equivalent (N.run L) := by
  intro N F E' adds; obtain ⟨le, thin⟩ := h.width; have z := h.last; have voc := h.ends.1
  have u (i key) (m : key ∉ ["q", "o", "gate", "up", "down"]) : v i key = numbers w i key := (own i key (by rintro rfl; simp at m)).trans (Strict.kept i m)
  obtain ⟨l', e'⟩ : ∃ l' : List (List Block), l' = List.mapIdx _ _ ∧ N = ⟨F, l'⟩ := ⟨_, rfl, rfl⟩; rw [e'.2]
  have lay' (i y) (a : y ∈ l'[i]?) : i < X.Z.layers ∧ y = (List.range (depth i)).map fun k => (⟨.read F.d_model (norm (count i k)) (v i ("numbers" ++ side k)) (v 0 "last/numbers") (v i ("gain" ++ side k)), .read F.d_model F.context apart (v i) (o i k)⟩ : Block) := by
    simp only [e'.1, Floats.shape, List.getElem?_mapIdx, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range] at a
    obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩ := a; exact ⟨b, (indexed ..).trans (List.map_congr_left fun _ _ => by simp [block, Function.comp_def]; and_intros <;> rfl)⟩
  simp only [KL.Bf16.lastShapes, KL.Bf16.Whole.endShapes, List.cons_append, List.nil_append] at z
  have top : X.ends.word.top = E.vocab - 1 := voc ▸ rfl
  refine Bf16.alike ⟨⟨voc, rfl⟩, ⟨?_, le.1⟩, fun x (a : x < E.vocab) => ⟨Cut.of (W := Strict.width X w) le.1 fun d b => ?_, fun d (b : d < E.d_model) => ⟨h.fits.ends.1.2.2.1 x a d b, ?_⟩⟩, ?_⟩ (deep.1.trans_eq (by simp [e'.1, Floats.shape]))
    ⟨deep.2.1, fun i y a => by obtain ⟨hi, rfl⟩ := lay' i y a; simpa [Nat.pos_iff_ne_zero] using (two i hi).1⟩ (seated _ _) fun i y a k b c => ?_
  · have t := mem_Icc.1 h.fits.ends.1.1.2
    have (x) (a : x < E.vocab) : v 0 "head/unused" [x] = 1 ↔ E.used_tokens ≤ x := by rw [u 0 _ (by decide), show numbers w 0 "head/unused" [x] = bit (_ ≤ x) from has z "head/unused"]; simp [bit]
    show E.used_tokens = List.findIdx _ (List.range X.ends.lines); rw [← voc]; obtain e | e := t.2.eq_or_lt
    exacts [e.trans ((List.findIdx_eq_length.2 fun x a => by have a := List.mem_range.1 a; simpa [this x a, e]).trans List.length_range).symm, ((List.findIdx_eq (by simpa)).2 ⟨by simp [this _ e], fun j a => by simpa [this j (a.trans e)]⟩).symm]
  · exact (congrFun (u 0 _ (by decide)) _).trans (Eq.trans (has z "embedding/lines") (if_pos a))
  · exact ((congrFun (u 0 _ (by decide)) [x, d]).trans (Eq.trans (has z "head/lines") (cut₂_in a b))).symm
  · obtain ⟨x, rfl⟩ := cnt.2; refine h.fits.norm le h.fits.ends.2 thin (fun k a j b => ?_) fun d a => ?_ <;> rw [u 0 _ (by decide)]; exacts [⟨has z "last/numbers", has z "last/numbers"⟩, has z "last/gain"]
  obtain ⟨hi, rfl⟩ := lay' i y a; obtain ⟨x, e⟩ := cnt.1 i k; obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 c; simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at lt ⊢
  have f := h.layer hi (l := [("numbers" ++ side k, Nemotron.each [KL.Bf16.number, KL.Bf16.piece]), ("gain" ++ side k, Nemotron.each [X.Z.d])]) (by unfold side; split <;> simp [KL.Bf16.words, shapes]) (by simpa using (two i hi).2 k lt)
  have := lt.trans_le (two i hi).1.2.2; refine ⟨?_, adds i hi k lt⟩
  interval_cases k <;> dsimp only <;> rw [e, u i _ (by decide), u i _ (by decide), u 0 _ (by decide)]
  exacts [h.fits.norm le (h.fits.seats i).norms.1 thin (fun k a j b => ⟨has f "numbers1", has z "last/numbers"⟩) fun d a => has f "gain1", h.fits.norm le (h.fits.seats i).norms.2 thin (fun k a j b => ⟨has f "numbers2", has z "last/numbers"⟩) fun d a => has f "gain2"]
variable {l L} (seated : ∀ context softmax, Seated { E with context, softmax } l (s · |>.block)) (deep : l.length ≤ X.Z.layers ∧ [] ∉ l ∧ ∀ i, (l.getD i []).length ≤ 2)
include seated deep
/-- **Exact and rounded scores**, on the same tensors. -/
theorem read (all : ∀ i k, p i k) (bound : far → X.Z.bound) (usual : ∀ i < X.Z.layers, (s i).attends ∧ (s i).gated) :
    ((variant ⟨E, l⟩ (contextOf X.Z far) (if far then .rounded_scores else .exact_scores)).run L).Equivalent ((read X far w).run L) :=
  h.alike (depth := fun _ => 2) (o := Strict.parts X w far) (count := fun i k => Strict.count X w i (numbersKey k)) (fun _ _ _ => rfl) ⟨fun _ _ => ⟨_, rfl⟩, _, rfl⟩ seated deep (fun i _ => ⟨⟨two_pos, deep.2.2 i, le_rfl⟩, fun _ _ => ⟨all .., all ..⟩⟩) fun i hi k _ => by
    interval_cases k <;> simp only [Seat.block, usual i hi, if_true, one_ne_zero, if_false]
    exacts [h.attends hi (fun _ _ => all ..) (⟨bound ·, all ..⟩) (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ⟨rfl, rfl, rfl, rfl⟩, h.gates hi (fun _ _ => rfl) (fun _ _ => all ..) (by exact ⟨rfl, rfl⟩)]
/-- **Further kinds**, in layers of one block or two. -/
theorem mixed {depth : ℕ → ℕ} (ok : S.scan.ok ∧ S.experts.ok) (strict : X.Z.groups ∧ X.Z.narrow ∧ X.Z.bound = false) (two : ∀ i < X.Z.layers, (0 < depth i ∧ (l.getD i []).length ≤ depth i ∧ depth i ≤ 2) ∧ ∀ k < depth i, p i ("numbers" ++ side k) ∧ p i ("gain" ++ side k))
    (kinds : ∀ i < X.Z.layers, let u := numbers w i; let T := lay X.Z E K s i; ((Blend.usual w i 0 ↔ (s i).attends) ∧
      if (s i).attends then (∀ k ∈ ["q", "k", "v", "o", "sources", "turn_q", "turn_k"], p i k) ∧ Has u T [("awake", Nemotron.each [X.Z.head])] else Has u T (S.scan.shapes X.Z)) ∧
      (1 < depth i → (Blend.usual w i 1 ↔ (s i).gated) ∧ if (s i).gated then ∀ k ∈ ["router", "gate", "up", "down", "routed_gate", "routed_up", "routed_down", "dense"], p i k else Has u T (S.experts.shapes X.Z))) :
    ((variant ⟨E, l⟩ X.Z.turns .exact_scores).run L).Equivalent ((network X.Z.turns false false (Floats.shape X.ends.vocabulary (Strict.width X w) X.Z.turns
      ((List.range X.Z.layers).map fun i => (List.range (depth i)).map fun k => block (Blend.parts X S w i k)) none) (Blend.numbers X w)).run L) := by
  refine h.alike (c := X.Z.turns) (n := X.Z.turns) (o := Blend.parts X S w) (count := fun _ _ => none) (apart := false) (m := false) (fun i _ => Blend.kept i) ⟨fun _ _ => ⟨0, (if_pos strict.2.1).symm⟩, 0, (if_pos strict.2.1).symm⟩ seated deep two fun i hi k lt => ?_
  have le := h.width.1; obtain ⟨⟨kind, first⟩, second⟩ := kinds i hi; have := lt.trans_le (two i hi).1.2.2
  have part {q} (a : Has (numbers w i) (lay X.Z E K s i) q) (n : ∀ y ∈ q, y.1 ∉ ["q", "o", "gate", "up", "down"]) : Has (Blend.numbers X w i) (lay X.Z E K s i) q := fun key b y => Blend.own i (n _ y) ▸ a key b y
  have c : contextOf X.Z false = X.Z.turns := by simp [contextOf, strict.2.2]
  interval_cases k <;> [skip; obtain ⟨kind, second⟩ := second lt] <;> simp only [Seat.block, Blend.parts, kind, if_true, one_ne_zero, if_false] <;> split <;> rename_i y
  · rw [if_pos y] at first; obtain ⟨on, awake⟩ := first
    refine h.attends (far := false) hi on (fun z => nomatch z) (fun _ => Blend.kept i) (fun d a q b j m => ite_eq_right_iff.2 fun z => ?_) ⟨rfl, rfl, c.symm, strict.2.2.symm⟩
    rw [Strict.heads, if_pos strict.1] at b; have lt := (Strict.place_lt b).1.trans_le (Nat.div_mul_le_self ..)
    exact .symm (Eq.trans (by simp [Strict.numbers, strict.1]) (((h.first hi on).out a lt m).trans (when (P := (· = 0)) rfl fun _ => if_neg fun y => z.2 (Eq.trans (has awake "awake") (if_pos y)))))
  · rw [if_neg y] at first; exact fun _ _ _ _ => (h.fits.mamba le (part first (by simp [KL.Bf16.Mix.Scan.shapes, KL.Bf16.Mix.Scan.matrices])) ok.1).apply le.1
  · exact h.gates hi (fun _ => Blend.kept i) (by simpa only [if_pos y] using second) (by exact ⟨rfl, rfl⟩)
  · rw [if_neg y] at second
    exact fun _ _ t _ tw => (h.fits.latent le (part second (by simp [KL.Bf16.Mix.Experts.shapes])) ok.2 (Blend.own i (by decide)).symm).apply le.1 (tw t le_rfl)
end Shown
end KL.Eval.Bf16
