-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Sheet: steps that only lay out. -/
import Direct.Oracle
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
/-- Nothing but sheets, pools and what waits for a commitment has changed. -/
def Quiet (o o' : Oracles.V) : Prop := o'.closing = o.closing ∧ o'.rowClaims = o.rowClaims ∧ o'.ending = o.ending ∧ o'.bounded = o.bounded ∧
  o'.folded = o.folded ∧ o'.words = o.words ∧ o'.openWords = o.openWords ∧ o'.tie = o.tie
def key (o : Oracles.V) (sheet : Sheet) : ℕ := o.sheets[sheet.number]!.all.key
theorem Quiet.refl : Quiet o o := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Quiet.trans {o' o''} (a : Quiet o o') (b : Quiet o' o'') : Quiet o o'' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := a; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := b
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8⟩
theorem SecretV.Picks.linear {x : SecretV} (h : x.Picks) : x.Linear :=
  let ⟨_, e⟩ := h; ⟨fun _ _ => funext fun _ => by simp [e], fun _ _ => funext fun _ => by simp [e]⟩
theorem SecretV.Picks.part {x : SecretV} (h : x.Picks) (first shape) : (Secret.part.V x first shape).Picks := let ⟨_, e⟩ := h; ⟨_, fun _ _ => e ..⟩
/-- What Sheet.add gives. -/
abbrev area (x : SecretV) (first : ℕ) (shape : List ℕ) : SecretV := { Secret.part.V x first shape with stop := first + shape.prod }
theorem area_stops {x : SecretV} (h : x.entry = id ∧ x.shape = [c, 0]) (first shape) : (area x first shape).Stops shape := fun card l m y y' e => by
  simp only [Secret.part.V, Secret.view.V, h.1, h.2]; exact e _ (by simpa using digitsV_lt m)
theorem SecretV.Picks.power {x : SecretV} (h : x.Picks) (n l) : x.at μ n l = x.at μ 1 l ^ n := let ⟨_, e⟩ := h; by simp [SecretV.at, e]
theorem picks_id {x : SecretV} (h : x.entry = id) : x.Picks := ⟨id, fun _ _ => by rw [h]; rfl⟩
theorem list_split {α} {y : α} : ∀ {l : List α} {n}, l[n]? = some y → ∃ a b, l = a ++ y :: b ∧ ∀ f, l.modify n f = a ++ f y :: b
  | _ :: l, 0, h => ⟨[], l, by simpa using h, by simp_all⟩
  | x :: l, n + 1, h => let ⟨a, b, e, g⟩ := list_split (l := l) (n := n) h; ⟨x :: a, b, by simp [← e], by simp [g]⟩
abbrev keys (y : SheetState.V) : List ℕ := y.all.key :: y.dealt.map (·.2.key)
section
variable [Decoding] {μ' : Meanings} {o' : Oracles.V} {s' : State} {y : SheetState.V} {n : ℕ} {f : SheetState.V → SheetState.V}
theorem keys_named (h : y.Fine μ s) : ∀ k ∈ keys y, Even k ∧ k < 2 * s.count :=
  List.forall_mem_cons.2 ⟨h.all.2.2, List.forall_mem_map.2 fun q m => let ⟨_, _, _, a, b, _⟩ := h.dealt q m; ⟨a, b⟩⟩
theorem owes_of (a : o'.valued = o.valued := by rfl) (b : o'.folded = o.folded := by rfl) (d : o'.stack = o.stack := by rfl)
    (e : o'.tie = o.tie := by rfl) (g : o'.bounded = o.bounded := by rfl) : o'.Owes μ s ↔ o.Owes μ s :=
  ⟨fun h => ⟨a ▸ b ▸ h.1, d ▸ e ▸ h.2, g ▸ h.3⟩, fun h => ⟨a ▸ b ▸ h.1, d ▸ e ▸ h.2, g ▸ h.3⟩⟩
theorem keys_nodup (h : o.Fine μ s) (m : o.sheets[n]? = some y) : (keys y).Nodup :=
  (List.nodup_flatMap.1 h.apart).1 y (by simpa using Array.mem_of_getElem? m)
/-- One sheet changes. -/
theorem Stays.modify (K : Stays μ s μ' s') (h : o.Fine μ s) (fine : s'.Fine) (pending : ∀ k ∈ s'.pending, Even k ∧ k < 2 * s'.count)
    (m : o.sheets[n]? = some y) (new : (f y).Fine μ' s') (back : ∀ k < 2 * s.count, k ∉ keys y → s'.Fixed k → s.Fixed k)
    (same : s.Fixed y.all.key → (f y).all = y.all ∧ (f y).last = y.last ∧ (f y).oracle = y.oracle)
    (apart : (keys (f y)).Nodup ∧ ∀ k ∈ keys (f y), k ∈ keys y ∨ 2 * s.count ≤ k) :
    Oracles.V.Fine μ' { o with sheets := o.sheets.modify n f } s' := by
  obtain ⟨a, b, e, g⟩ := list_split (Array.getElem?_toList.trans m)
  have old := h.apart
  rw [e, (List.perm_middle.flatMap_right _).nodup_iff, List.flatMap_cons, List.nodup_append] at old
  have each z (u : z ∈ a ++ b) := h.sheets.1 z (by rw [← Array.mem_toList_iff, e, List.perm_middle.mem_iff]; exact .tail _ u)
  refine K.fine h fine pending (fun z u => ?_) (fun i z u v => ?_) ?_
  · rw [← Array.mem_toList_iff, Array.toList_modify, g, List.perm_middle.mem_iff, List.mem_cons] at u
    refine u.elim (· ▸ new) fun u => K.sheet (each z u) (back _ (each z u).all.2.2.2 fun w => ?_)
    exact old.2.2 _ w _ (List.mem_flatMap_of_mem u (.head _)) rfl
  · rw [Array.getElem?_modify, show o.sheets[i]? = some z from u]; split
    · subst i; cases m.symm.trans u; exact ⟨_, rfl, same v⟩
    · exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rw [Array.toList_modify, g, (List.perm_middle.flatMap_right _).nodup_iff, List.flatMap_cons, List.nodup_append]
    refine ⟨apart.1, old.2.1, fun k u j v => (apart.2 k u).elim (old.2.2 _ · _ v) fun w => ?_⟩
    obtain ⟨z, u, v⟩ := List.mem_flatMap.1 v; have := (keys_named (each z u) j v).2; omega
theorem Stays.refl : Stays μ s μ s := ⟨le_rfl, fun _ _ m => ⟨m, rfl⟩⟩
theorem modified (m : o.sheets[n]? = some y) (f) : (o.sheets.modify n f)[n]? = some (f y) := by simp [Array.getElem?_modify, m]
theorem later_modify (k : Keeps μ s μ' s') (odd : ∀ key, Odd key → μ' key = μ key)
    (e : ∃ n f, o'.sheets = o.sheets.modify n f ∧ ∀ y, (f y).all = y.all ∧ (f y).maskedWeights = y.maskedWeights ∧ (f y).grain = y.grain := by
      dsimp only; refine ⟨_, _, rfl, ?_⟩; exact fun _ => ⟨rfl, rfl, rfl⟩)
    (a : o'.stack = o.stack := by rfl) (b : o'.tie = o.tie := by rfl) : o.Later μ s μ' o' s' := ⟨k, odd, a ▸ rfl, fun _ => b, fun i z u => by
  obtain ⟨n, f, e, same⟩ := e; rw [e, Array.getElem?_modify, show o.sheets[i]? = some z from u]; split; exacts [⟨_, rfl, same z⟩, ⟨_, rfl, rfl, rfl, rfl⟩]⟩
theorem fine_held (h : o.Fine μ s) (g : ℕ → ℕ) : Oracles.V.Fine μ { o with sheets := o.sheets.modify n fun y => { y with held := g y.held } } s := by
  cases m : o.sheets[n]? with
  | none => rw [show o.sheets.modify n _ = o.sheets from Array.ext_getElem? fun i => by rw [Array.getElem?_modify]; split <;> simp_all]; exact h
  | some y => exact Stays.refl.modify h h.state.1 h.pending m { h.sheets.1 y (Array.mem_of_getElem? m) with } (fun _ _ _ => id)
                (fun _ => ⟨rfl, rfl, rfl⟩) ⟨(keys_nodup h m :), fun _ => .inl⟩
/-- What newPending leaves. -/
theorem pending_more (h : o.Fine μ s) {k} (fine : s'.Fine) (keeps : Keeps μ s μ s' ∧ s'.worth μ = s.worth μ) (even : k % 2 = 0)
    (a : 2 * s.count ≤ k) (b : k < 2 * s'.count) (e : s'.pending = k :: s.pending) :
    o.Fine μ s' ∧ (∀ r, o.Holds μ s' r ↔ o.Holds μ s r) ∧ ∀ j < 2 * s.count, s'.Fixed j → s.Fixed j := by
  have K : Stays μ s μ s' := ⟨by omega, fun k _ => keeps.1 k⟩
  have back j (_ : j < 2 * s.count) (m : s'.Fixed j) : s.Fixed j := ⟨‹_›, fun u => m.2 (e ▸ .tail _ u)⟩
  exact ⟨K.fine h fine (e ▸ List.forall_mem_cons.2 ⟨⟨Nat.even_iff.2 even, b⟩, fun k m => (h.pending k m).imp_right K.named⟩)
    (fun y m => K.sheet (h.sheets.1 y m) (back _ (h.sheets.1 y m).all.2.2.2)) (fun _ y m _ => ⟨y, m, rfl, rfl, rfl⟩) h.apart,
    fun r => and_congr (by rw [keeps.2]) ⟨K.owes h, K.owes_on h back⟩, back⟩
end
section
variable [Judge]
theorem wp_state_of {Q} (h : ∀ y, o.sheets[sheet.number]? = some y → o.sheets[sheet.number]! = y → Q y (o, s)) :
    wp (Sheet.state.V sheet) (o, s) Q := by
  unfold Sheet.state.V; wp_steps; rename_i a; exact h _ (by simp [of_decide_eq_true a]) rfl
theorem wp_change {f Q} (h : Q () ({ o with sheets := o.sheets.modify sheet.number f }, s)) : wp (Sheet.change.V sheet f) (o, s) Q :=
  wp_modifyGet h
/-- An exact lemma, and what follows it. -/
theorem Exact.use [Decoding] {β} {m : StateT Oracles.V V β} {taken : [Decoding] → _} {left : [Decoding] → _} {facts Q}
    (a : Exact m o s @taken @left facts) (h : o.Fine μ s) (g : ∀ b o' s', o'.Fine μ s' → facts b o' s' →
      (∀ [Decoding] μ, o.Fine μ s → o.Later μ s μ o' s' ∧ o'.Fine μ s' ∧ ∀ r, (o'.Holds μ s' (r + left b μ) ↔ o.Holds μ s (r + taken μ))) →
      Q b (o', s')) : wp m (o, s) Q :=
  wp_mono (a μ h) fun b _ q => g b _ _ (q μ h).2.1 (q μ h).2.2.1 fun μ h => ⟨(q μ h).1, (q μ h).2.1, (q μ h).2.2.2⟩
theorem wp_newSmall {shape} (fine : s.Fine) : wp (V.newPending shape) s fun x s' => x.key < 2 ^ 41 ∧ s'.Fine ∧ (∀ μ, Keeps μ s μ s' ∧ s'.worth μ = s.worth μ) ∧
    x.shape = shape ∧ x.entry = id ∧ x.key % 2 = 0 ∧ 2 * s.count ≤ x.key ∧ x.key < 2 * s'.count ∧ s'.pending = x.key :: s.pending :=
  fun _ _ a => Judge.any fun l => holds_ite fun le =>
    have k key (a : s.Fixed key) : State.Fixed { s with count := l.sum + 1, pending := 2 * l.sum :: s.pending } key :=
      ⟨by have := a.1; dsimp only; omega, List.not_mem_cons_of_ne_of_not_mem (by have := a.1; omega) a.2⟩
    a _ _ ⟨by dsimp only; omega, fun key => (fine key).imp_right (.imp_left (k _) ∘ ·), fun _ => ⟨fun _ a => ⟨k _ a, rfl⟩, rfl⟩, rfl, rfl,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩
theorem exact_newSheet {name grain masked} : Exact (newSheet.V name grain masked) o s 0 0 fun x o' s' => x.number = o.sheets.size ∧
    ∃ y : SheetState.V, o' = { o with sheets := o.sheets.push y } ∧ y.size = 0 ∧ y.grain = grain ∧ y.maskedWeights = masked ∧
      2 * s.count ≤ y.all.key ∧ y.held = 0 ∧ y.dealt = [] ∧ y.oracle.rows = 0 ∧ y.all.key < 2 ^ 41 ∧ s'.pending = y.all.key :: s.pending := by
  intro _ _ h₀; unfold newSheet.V; wp_use wp_newSmall h₀.state.1
  rintro x s' ⟨small, fine, keeps, shape, entry, even, a, b, e⟩; wp_step; intro _ μ h
  obtain ⟨g, holds, -⟩ := pending_more h fine (keeps μ) even a b e
  have old (z) (i : ℕ) y (m : y ∈ o.sheets[i]?) : y ∈ (o.sheets.push z)[i]? := by
    rw [Array.getElem?_push, if_neg (Array.getElem?_eq_some_iff.1 m).1.ne]; exact m
  refine ⟨⟨(keeps μ).1, fun _ _ => rfl, rfl, fun _ => rfl, fun i y m => ⟨y, old _ i y m, rfl, rfl, rfl⟩⟩,
    Stays.refl.fine g fine g.pending (fun y m => (Array.mem_push.1 m).elim (g.sheets.1 y) ?_) (fun i y m _ => ⟨y, old _ i y m, rfl, rfl, rfl⟩) ?_,
    ⟨rfl, _, rfl, rfl, rfl, rfl, a, rfl, rfl, rfl, small, e⟩, fun r => .trans (and_congr .rfl owes_of) (holds _)⟩
  · rintro rfl; exact ⟨⟨entry, shape, Nat.even_iff.2 even, b⟩, nofun, nofun, fun m => absurd (e ▸ .head _) m.2⟩
  · rw [Array.toList_push, List.flatMap_append, List.nodup_append]
    refine ⟨h.apart, by simp, fun k m j n => ?_⟩
    obtain ⟨z, u, v⟩ := List.mem_flatMap.1 m; have := (keys_named (h.sheets.1 z (by simpa using u)) k v).2
    simp at n; omega
theorem exact_add {shape} : Exact (Sheet.add.V sheet shape) o s 0 0 fun x o' s' => s' = s ∧ x.Picks ∧ Even x.key ∧ x.key < 2 * s.count ∧
    ¬ s.Fixed x.key ∧ x.shape = c :: shape ∧ ∃ y ∈ o.sheets[sheet.number]?, ∃ first,
      (first = roundUp y.size ((unit shape.prod 512).lcm (shape.prod.gcd y.grain)) ∧ y.size ≤ first) ∧ (y.size = 0 → first = 0) ∧
      x = area y.all first shape ∧ o' = { o with sheets := o.sheets.modify sheet.number ({ · with size := first + shape.prod }) } := by
  intro _ _ _; unfold Sheet.add.V; refine wp_bind (wp_state_of fun y m _ => ?_); wp_steps; rename_i a
  refine wp_change ?_; wp_step; intro _ μ h
  have g := h.sheets.1 y (Array.mem_of_getElem? m)
  have no (u : s.Fixed y.all.key) : False := (g.committed u).2.1 (of_decide_eq_true a).1
  refine ⟨later_modify .refl (fun _ _ => rfl), Stays.refl.modify h h.state.1 h.pending m
    { g with committed := (no · |>.elim) } (fun _ _ _ => id) (fun _ => ⟨rfl, rfl, rfl⟩) ⟨(keys_nodup h m :), fun _ => .inl⟩,
    ⟨rfl, ((picks_id g.all.1).part _ shape :), g.all.2.2.1, g.all.2.2.2, no, by simp [Secret.part.V, Secret.view.V, g.all.2.1], y, m, _, ⟨rfl, (of_decide_eq_true a).2⟩, fun e => ?_, rfl, rfl⟩,
    fun r => and_congr .rfl owes_of⟩
  rw [e, roundUp, ceilDiv]; generalize Nat.lcm _ _ = n; cases n <;> simp
theorem exact_share {n} : Exact (Sheet.share.V sheet n) o s 0 0 fun q o' s' => q.2.entry = id ∧ Even q.2.key ∧ q.2.shape = [n] ∧
    2 * s.count ≤ q.2.key ∧ q.2.key < 2 * s'.count ∧ s'.pending = q.2.key :: s.pending ∧ c ∣ n ∧ ∃ y ∈ o.sheets[sheet.number]?, ∃ first,
      (y.size ≤ first ∧ q.2.key < 2 ^ 41) ∧ q.1 = area y.all first [n / c] ∧ ¬ s.Fixed y.all.key ∧
      o' = { o with sheets := o.sheets.modify sheet.number fun y => { y with size := first + [n / c].prod, dealt := y.dealt ++ [q] } } := by
  intro _ _ h₀; unfold Sheet.share.V; wp_steps; rename_i dvd
  refine exact_add.use h₀ ?_
  rintro _ o' _ h₁ ⟨rfl, picks, -, -, no, shape', y, m, first, at', -, rfl, rfl⟩ step
  wp_use wp_newSmall h₀.state.1
  rintro x s' ⟨small, fine, keeps, shape, entry, even, a, b, e⟩; wp_step; refine wp_change ?_; wp_step; intro _ μ h
  obtain ⟨later, h', holds⟩ := step μ h
  obtain ⟨g, holds', back⟩ := pending_more h' fine (keeps μ) even a b e
  have m' := modified m ({ · with size := first + [n / c].prod })
  have u := g.sheets.1 _ (Array.mem_of_getElem? m')
  refine ⟨later_trans later (later_modify (keeps μ).1 (fun _ _ => rfl)),
    Stays.modify ⟨by omega, fun k _ => (keeps μ).1 k⟩ h' fine g.pending m' { u with dealt := List.forall_mem_append.2 ⟨u.dealt, ?_⟩ }
      (fun k a _ => back k a) (fun _ => ⟨rfl, rfl, rfl⟩) ?_,
    ⟨entry, Nat.even_iff.2 even, shape, a, b, e, of_decide_eq_true dvd, y, m, first, ⟨at'.2, small⟩, rfl, no, by congr 1; ext1; simp; simp [Array.getElem_modify]; split <;> rfl⟩,
    fun r => .trans (and_congr .rfl owes_of) ((holds' _).trans (holds r))⟩
  · refine List.forall_mem_singleton.2 ⟨picks, rfl, entry, Nat.even_iff.2 even, b, _, shape', ?_, fun v => ?_⟩
    · rw [Nat.mul_div_cancel' (of_decide_eq_true dvd)]; exact shape
    · exact (no (back _ (h.sheets.1 y (Array.mem_of_getElem? m)).all.2.2.2 v)).elim
  · simp only [keys, List.map_append, ← List.cons_append, List.nodup_append, List.mem_append]
    refine ⟨⟨(keys_nodup h m :), by simp, fun k v j w => ?_⟩, fun k v => v.imp_right fun v => ?_⟩
    · have := (keys_named (h.sheets.1 y (Array.mem_of_getElem? m)) k v).2; simp at w; omega
    · simp at v; omega
theorem exact_held (g : ℕ → ℕ) : Exact (Sheet.change.V sheet fun y => { y with held := g y.held }) o s 0 0 fun _ o' s' =>
    s' = s ∧ o' = { o with sheets := o.sheets.modify sheet.number fun y => { y with held := g y.held } } := fun _ _ => wp_change fun _ h =>
  ⟨later_modify .refl (fun _ _ => rfl), fine_held h g, ⟨rfl, rfl⟩, fun _ => and_congr .rfl owes_of⟩
theorem exact_bound {x : SecretV} {width} (linear : x.Linear) (even : Even x.key) (named : x.key < 2 * s.count) [Decoding] (h : o.Fine μ s) {Q}
    (g : ∀ o', o.Later μ s μ o' s → o'.Fine μ s → o' = { o with sheets := o'.sheets, bounded := o.bounded ++ [⟨sheet, x, width, none⟩] } →
      Q () (o', s)) : wp (bound.V sheet x width) (o, s) Q := by
  unfold bound.V underPrime.V; wp_steps; rename_i a _; refine wp_change ?_; wp_step
  refine g _ (later_modify .refl (fun _ _ => rfl))
    { fine_held h (· + 1) with bounded := List.forall_mem_append.2 ⟨h.bounded, List.forall_mem_singleton.2 ⟨linear, even, named, ?_, nofun⟩⟩ } rfl
  exact (Nat.pow_le_pow_right two_pos (of_decide_eq_true a)).trans_lt (by decide)
end
theorem exact_addShared {n masks} : Exact (Sheet.addShared.V sheet n masks) o s 0 0 fun x o' s' => x.entry = id ∧ Even x.key ∧ x.shape = [n] ∧
    x.key < 2 * s'.count ∧ ∃ f, o' = { o with sheets := o.sheets.modify sheet.number f } ∧ ∀ y, (f y).all = y.all ∧ x.key ∈ keys (f y) := by
  intro _ _ h₀; unfold Sheet.addShared.V; wp_steps; refine exact_share.use h₀ ?_
  rintro q _ s' - ⟨a, b, d, -, e, -, -, -, -, first, -, -, -, rfl⟩ step; wp_steps
  exact fun μ h => ⟨(step μ h).1, (step μ h).2.1, ⟨a, b, d, e, _, rfl, fun _ => ⟨rfl, by simp⟩⟩, (step μ h).2.2⟩
theorem exact_addPool {n} : Exact (Sheet.addPool.V sheet n) o s 0 0 fun _ o' _ =>
    ∃ f x, o' = { o with sheets := o.sheets.modify sheet.number f, pool := x } ∧ ∀ y, (f y).all = y.all := by
  intro _ _ h₀; unfold Sheet.addPool.V; wp_step; refine exact_addShared.use h₀ ?_
  rintro x _ s' - ⟨entry, even, shape, -, f, rfl, all⟩ step; wp_step; intro _ μ h
  obtain ⟨later, g, holds⟩ := step μ h
  exact ⟨later_trans later (later_of .refl), { g with pools := List.forall_mem_cons.2 ⟨⟨picks_id entry, even, by rw [shape]; rfl⟩,
    fun z m => g.pools z (List.mem_append_right _ m)⟩ }, ⟨f, _, rfl, (all · |>.1)⟩, fun r => .trans (and_congr .rfl owes_of) (holds r)⟩
theorem exact_addSpare {n} : Exact (Sheet.addSpare.V sheet n) o s 0 0 fun _ o' _ =>
    ∃ f x, o' = { o with sheets := o.sheets.modify sheet.number f, spare := x } ∧ ∀ y, (f y).all = y.all := by
  intro _ _ h₀; unfold Sheet.addSpare.V; wp_step; refine exact_addShared.use h₀ ?_
  rintro x _ s' - ⟨entry, even, shape, -, f, rfl, all⟩ step; wp_step; intro _ μ h
  obtain ⟨later, g, holds⟩ := step μ h
  exact ⟨later_trans later (later_of .refl), { g with pools := List.forall_mem_append.2 ⟨fun z m => g.pools z (List.mem_append_left _ m),
    List.forall_mem_singleton.2 ⟨picks_id entry, even, by rw [shape]; rfl⟩⟩ }, ⟨f, _, rfl, (all · |>.1)⟩,
    fun r => .trans (and_congr .rfl owes_of) (holds r)⟩
theorem exact_layBits : Exact (layBits.V sheet) o s 0 0 fun _ o' s' => s' = s ∧ o' = { o with sheets := o'.sheets, bounded := o'.bounded } := by
  intro D μ₀ h₀; unfold layBits.V
  wp_use wp_mapM_each (fun p : Oracles.V × State => p.2 = s ∧ p.1 = { o with sheets := p.1.sheets } ∧
      ∀ [Decoding] μ, o.Fine μ s → o.Later μ s μ p.1 s ∧ p.1.Fine μ s)
    (fun z z' : Bounded.V => z'.numbers = z.numbers ∧ z'.width = z.width ∧ ∀ b ∈ z'.bits, b.Picks ∧ Even b.key ∧
      b.Stops (z'.numbers.shape.tail ++ [z'.width]))
    ⟨rfl, rfl, fun _ h => ⟨later_refl, h⟩⟩ ?_
  · rintro z m ⟨o', _⟩ ⟨rfl, e, on⟩
    refine wp_ite (fun _ => wp_pure ⟨⟨rfl, rfl, (h₀.bounded z m).2.2.2.2⟩, rfl, e, on⟩) fun _ => wp_bind (wp_getDM (fun _ => wp_bind (exact_add.use (on μ₀ h₀).2 ?_)) fun b u => wp_pure ⟨⟨rfl, rfl, ?_⟩, rfl, e, on⟩)
    · rintro x _ _ - ⟨rfl, a, b, -, -, -, y, u, first, -, -, d, rfl⟩ step
      have v := ((on μ₀ h₀).2.sheets.1 y (Array.mem_of_getElem? u)).all
      wp_steps; exact ⟨⟨rfl, rfl, by rintro _ ⟨⟩; exact ⟨a, b, d ▸ area_stops ⟨v.1, v.2.1⟩ _ _⟩⟩, rfl, by rw [show o' = _ from e],
        fun μ h => (step μ (on μ h).2).imp (later_trans (on μ h).1) (·.1)⟩
    · simpa using (h₀.bounded z m).2.2.2.2 b u
  · rintro l ⟨o', s⟩ ⟨rel, rfl, e, on⟩; wp_step; intro _ μ h
    obtain ⟨later, g⟩ := on μ h
    have both (p : SecretV → ℕ → Prop) : (∀ z ∈ l, p z.numbers z.width) ↔ ∀ z ∈ o.bounded, p z.numbers z.width := by
      clear * - rel; generalize o.bounded = l' at rel; induction rel <;> simp_all
    have bits : ∀ z ∈ l, ∀ b ∈ z.bits, b.Picks ∧ Even b.key ∧ b.Stops (z.numbers.shape.tail ++ [z.width]) := by
      clear * - rel; generalize o.bounded = l' at rel; induction rel with | nil => nofun | cons a _ b => exact List.forall_mem_cons.2 ⟨a.2.2, b⟩
    generalize o'.sheets = sheets at e; subst e
    refine ⟨later_trans later (later_of .refl), { g with bounded := fun z m => ?_ }, ⟨rfl, rfl⟩, fun r => and_congr .rfl ?_⟩
    · obtain ⟨a, b, d, e⟩ := (both fun x w => x.Linear ∧ Even x.key ∧ x.key < 2 * s.count ∧ 2 ^ w < prime).2
        (fun z m => let ⟨a, b, d, e, _⟩ := h.bounded z m; ⟨a, b, d, e⟩) z m
      exact ⟨a, b, d, e, bits z m⟩
    · have := both fun x w => s.Fixed x.key → Bounded.V.Holds μ ⟨sheet, x, w, none⟩
      exact ⟨fun a => ⟨a.1, a.2, this.1 a.3⟩, fun a => ⟨a.1, a.2, this.2 a.3⟩⟩
end Readable.Direct
