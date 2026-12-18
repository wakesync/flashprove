-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecTotal.lean: what a body and a branch owe for completeness, and how their cells are filled. -/
import KL.SpecLayout
namespace KL.Spec
open Finset Ends

/-- The tensors so named have values such that every world with these values is as wanted. -/
def Fills (names : Nm → Prop) (wanted : World → Prop) : Prop := ∃ V : World, (∀ n l, 2 * |V n l| < prime) ∧ ∀ W : World, (∀ n, names n → W n = V n) → wanted W
def Keyed (keys : List String) (n : Nm) : Prop := n.kind = .cell ∧ n.key ∈ keys
def KeyedAt (layer : ℕ) (keys : List String) (n : Nm) : Prop := n.layer = layer ∧ Keyed keys n
/-- A whole tensor has the planner's bits. -/
def honest (n : Nm) (ixs : List Ix) (bits : ℕ) : Nm × List Ix × ℤ × ℤ := (n, ixs, -2 ^ bits, 2 ^ bits)

/-- The weights that an honest prover has, the keys of its cells, the sizes of whole tensors, and the length of the head's input. -/
structure Body.Honest where
  Valid : Tensors → Prop
  (keys onceKeys : List String)
  promised : Batch → Rules
  length : ℕ
/-- **What a body owes for completeness.** The embedded rows are given by card and slot. -/
structure Body.Total (M : Body) (H : Body.Honest) (B : Batch) : Prop where
  format : ∀ w, H.Valid w → M.Format w
  once : ∀ w, H.Valid w → Fills (Keyed H.onceKeys) fun W => Based M.onceData W → W.weights = w → M.once.Hold W
  batch : ∀ w (u : ℕ → ℕ → ℕ → ℕ → ℤ), H.Valid w → (∀ a s t c, |u a s t c| ≤ (M.most : ℤ)) → Fills (Keyed H.keys) fun W => Based (M.data B) W → W.weights = w →
    (∀ a < B.cards, ∀ s < B.slots, ∀ t < 32 * B.spans, ∀ c ≤ M.channel.top, W embedded [a, s, t, c] = u a s t c) → (M.rules B).Hold W ∧ (H.promised B).Hold W
  short : ∀ w u t, H.Valid w → (∀ t c, |u t c| ≤ (M.most : ℤ)) → t < 32 * B.spans → ∑ c ∈ range (M.inputs.top + 1), M.out w u t c ^ 2 ≤ (H.length : ℤ) ^ 2
/-- **The same under any layout.** -/
structure Body.PacksTotal (M : Body) (H : Body.Honest) (B : Batch) : Prop where
  format : ∀ w, H.Valid w → M.Format w
  once : ∀ w, H.Valid w → Fills (Keyed H.onceKeys) fun W => Based M.onceData W → W.weights = w → M.once.Hold W
  batch : ∀ L w (u : ℕ → ℕ → ℕ → ℕ → ℤ), B.admits L → H.Valid w → (∀ a s t c, |u a s t c| ≤ (M.most : ℤ)) → Fills (Keyed H.keys) fun W => Based (M.data B ++ B.layout L) W → W.weights = w →
    (∀ a < B.cards, ∀ s < B.slots, ∀ t < 32 * B.spans, ∀ c ≤ M.channel.top, W embedded [a, s, t, c] = u a s t c) → (M.rules B).Hold W ∧ (H.promised B).Hold W
  short : ∀ w u t, H.Valid w → (∀ t c, |u t c| ≤ (M.most : ℤ)) → t < 32 * B.longest → ∑ c ∈ range (M.inputs.top + 1), M.out w u t c ^ 2 ≤ (H.length : ℤ) ^ 2
theorem Body.PacksTotal.whole {M H B} (h : Body.PacksTotal M H B) (hB : B.broad) (flat : B.packed = false) : M.Total H B :=
  ⟨h.format, h.once, fun w u => by simpa [Batch.layout, flat] using h.batch (fun _ _ _ => false) w u (hB.admits flat _), by simpa only [hB.whole flat] using h.short⟩

structure Branch.Honest where
  (Valid Shaped : Tensors → Prop)
  promised : Rules
  verdict : (weights safeguard : Tensors) → List ℕ × List ℕ → ℕ
/-- Nobody's numbers, those of a client whose claim is true, or a bit check's with the verdict. -/
def Branch.Asks (b : Branch) (H : Branch.Honest) (Z : Terms) (slots : ℕ) (w g : Tensors) (texts : List (List ℕ × List ℕ)) (own : String → List ℕ → ℤ) : Prop :=
  own = 0 ∨ (∃ slot, ∃ text ∈ texts[slot]?, b.claim w text.1 text.2 ∧ own = (request text.1 text.2).own Z slot) ∨
    ∃ slot < slots, own = unveilOwn slot (H.verdict w g (texts.getD slot ([], [])))
/-- **What a branch owes for completeness.** One filling serves all clients and bit checks. -/
structure Branch.Total (b : Branch) (H : Branch.Honest) (Z : Terms) (slots verdicts : ℕ) : Prop where
  format : ∀ w, H.Valid w → b.Format w
  once : ∀ w, H.Valid w → Fills (·.kind = .cell) fun W => Based b.onceData W → W.weights = w → b.once.Hold W
  batch : ∀ w g texts, H.Valid w → H.Shaped g → texts.length ≤ slots → (∀ text ∈ texts, (request text.1 text.2).Valid Z) → Fills (·.kind = .cell) fun W =>
    Based b.data W → W.weights = w → W.guard = g → ∀ own, b.Asks H Z slots w g texts own → Owns Z W own → b.rules.Hold W ∧ H.promised.Hold W
  verdict : ∀ w g text, H.verdict w g text < verdicts

/-! ## The kit -/
variable {N N' : Nm → Prop} {Q Q' : World → Prop} {W : World} {e : Env} {i : ℕ} {k k' : List String}
theorem Fills.mono (h : Fills N Q) (hn : ∀ n, N n → N' n) (hq : ∀ W, Q W → Q' W) : Fills N' Q' := h.imp fun _ v => ⟨v.1, fun W a => hq W (v.2 W fun n m => a n (hn n m))⟩
theorem Fills.imp (h : Fills N Q) (hq : ∀ W, Q W → Q' W) : Fills N Q' := h.mono (fun _ => id) hq
theorem Fills.none (h : ∀ W, Q W) : Fills N Q := ⟨0, by simp [prime], fun W _ => h W⟩
theorem Fills.all {ι} {N : ι → Nm → Prop} {Q : ι → World → Prop} (h : ∀ i, Fills (N i) (Q i)) (apart : ∀ i j n, N i n → N j n → i = j) : Fills (∃ i, N i ·) (∀ i, Q i ·) := by
  classical
  choose V s v using h
  refine ⟨fun n => if c : ∃ i, N i n then V c.choose n else 0, fun n l => by dsimp only; split_ifs; exacts [s .., by simp [prime]], fun W a i => v i W fun n m => ?_⟩
  rw [a n ⟨i, m⟩]; dsimp only; rw [dif_pos ⟨i, m⟩, apart _ i n (Exists.choose_spec (p := (N · n)) _) m]
theorem Fills.and (h : Fills N Q) (h' : Fills N' Q') (apart : ∀ n, N n → ¬N' n) : Fills (fun n => N n ∨ N' n) fun W => Q W ∧ Q' W :=
  (Fills.all (N := fun b : Bool => cond b N N') (Q := fun b => cond b Q Q') (by rintro (_ | _); exacts [h', h]) (by rintro (_ | _) (_ | _) n a b <;> simp_all)).mono
    (by rintro n ⟨_ | _, a⟩; exacts [.inr a, .inl a]) fun _ a => ⟨a true, a false⟩
theorem Fills.append (h : Fills (Keyed k) Q) (h' : Fills (Keyed k') Q') (apart : ∀ x ∈ k, x ∉ k' := by decide +kernel) : Fills (Keyed (k ++ k')) fun W => Q W ∧ Q' W :=
  (h.and h' fun _ a b => apart _ a.2 b.2).mono (by rintro n (a | a) <;> simp [Keyed, a.1, a.2]) fun _ => id
theorem Fills.appendAt (h : Fills (KeyedAt i k) Q) (h' : Fills (KeyedAt i k') Q') (apart : ∀ x ∈ k, x ∉ k' := by decide +kernel) : Fills (KeyedAt i (k ++ k')) fun W => Q W ∧ Q' W :=
  (h.and h' fun _ a b => apart _ a.2.2 b.2.2).mono (by rintro n (a | a) <;> simp [KeyedAt, Keyed, a.1, a.2.1, a.2.2]) fun _ => id
theorem Fills.list {α} {k : α → List String} {Q : α → World → Prop} : ∀ {L : List α}, (∀ r ∈ L, Fills (KeyedAt i (k r)) (Q r)) → (L.flatMap k).Nodup → Fills (KeyedAt i (L.flatMap k)) (∀ r ∈ L, Q r ·)
  | [], _, _ => .none nofun
  | _ :: _, h, n => ((h _ (.head _)).appendAt (list (fun r m => h r (.tail _ m)) n.of_append_right) fun _ a b => List.disjoint_of_nodup_append n a b).imp fun W => (List.forall_mem_cons (p := (Q · W))).2
theorem Fills.layers {Q : ℕ → World → Prop} (h : ∀ i, Fills (KeyedAt i k) (Q i)) : Fills (Keyed k) (∀ i, Q i ·) :=
  (Fills.all h fun _ _ _ a b => a.1.symm.trans b.1).mono (fun _ ⟨_, a⟩ => a.2) fun _ => id
theorem Fills.more (h : Fills (KeyedAt i k) Q) (sub : k ⊆ k' := by decide +kernel) : Fills (KeyedAt i k') Q := h.mono (fun _ a => ⟨a.1, a.2.1, sub a.2.2⟩) fun _ => id
/-- A tensor has the given values wherever these are small. -/
theorem Fills.tensor (key : String) (f : List ℕ → ℤ) : Fills (KeyedAt i [key]) fun W => ∀ l, |f l| ≤ 2 ^ 126 → W ⟨.cell, i, key⟩ l = f l :=
  ⟨fun _ l => if |f l| ≤ 2 ^ 126 then f l else 0, fun _ l => by dsimp only; rw [prime_val]; split_ifs; exacts [by omega, by decide],
    fun W a l m => by rw [a _ (by simp [KeyedAt, Keyed])]; exact if_pos m⟩
/-- A table has, at each index, some bits that are as wanted there. -/
theorem Fills.table (key : String) {P : List ℕ → (ℕ → ℤ) → Prop} (h : ∀ l, ∃ b, (∀ k, b k = 0 ∨ b k = 1) ∧ P l b) :
    Fills (KeyedAt i [key]) fun W => ∀ l, (∀ k, W ⟨.cell, i, key⟩ (k :: l) = 0 ∨ W ⟨.cell, i, key⟩ (k :: l) = 1) ∧ P l fun k => W ⟨.cell, i, key⟩ (k :: l) := by
  choose b p q using h
  refine (Fills.tensor key fun l => b l.tail (l.headD 0)).imp fun W a l => ?_
  have : (fun k => W ⟨.cell, i, key⟩ (k :: l)) = b l := funext fun k => a _ (by have := p l k; simp only [List.tail_cons, List.headD_cons, abs_le]; omega)
  exact ⟨fun k => (congrFun this k).symm ▸ p l k, this ▸ q l⟩
/-- The filled world beside weights, data and own numbers. -/
theorem Fills.world {D} (h : Fills N Q) (hn : ∀ q ∈ D, ¬N q.1) : ∃ fill : World → World, ∀ W, Based D W → Based D (fill W) ∧ Q (fill W) ∧ (∀ n, ¬N n → fill W n = W n) ∧ ∀ W' n, N n → fill W n = fill W' n := by
  classical
  obtain ⟨V, s, v⟩ := h
  exact ⟨fun W n => if N n then V n else W n, fun W b => ⟨⟨fun n l => by dsimp only; split_ifs; exacts [s .., b.small ..], fun q m l hl => by dsimp only; rw [if_neg (hn q m), b.data q m l hl]⟩,
    v _ fun _ m => if_pos m, fun _ m => if_neg m, fun _ _ m => by simp only [if_pos m]⟩⟩
theorem Rules.At.all {l : List Rules} (h : ∀ R ∈ l, R.At W e) : (Rules.all l).At W e :=
  ⟨fun a m => have ⟨R, p, q⟩ := List.mem_flatMap.1 m; (h R p).zero a q, fun a m => have ⟨R, p, q⟩ := List.mem_flatMap.1 m; (h R p).bits a q, fun a m => have ⟨R, p, q⟩ := List.mem_flatMap.1 m; (h R p).within a q⟩
theorem Rules.Hold.all {l : List Rules} (h : ∀ R ∈ l, R.Hold W) : (Rules.all l).Hold W := fun e he => .all fun R m => h R m e he

/-- Fields side by side: each number in so many planes. -/
def pack : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | (n, x) :: l, k => if k < n then bit x k else pack l (k - n)
theorem pack_bit : ∀ l k, pack l k = 0 ∨ pack l k = 1
  | [], _ => .inl rfl
  | (n, x) :: l, k => by unfold pack; split_ifs; exacts [bit_bits x (k + 1) k k.lt_succ_self, pack_bit l _]
theorem spell_bit (x : ℤ) (n) : spell (bit x) 0 n = x % 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Int.emod_nonneg x (two_pow_pos n).ne'; have := Int.emod_lt_of_pos x (two_pow_pos n)
    refine (floor_eq (q := x / 2 ^ n / 2) ?_ ((bit_bits x _).spell 0 _ le_rfl).1 ((bit_bits x _).spell 0 _ le_rfl).2).2.symm
    rw [spell_succ, ih, zero_add, bit, pow_succ]; linear_combination -Int.mul_ediv_add_emod x (2 ^ n) - 2 ^ n * Int.mul_ediv_add_emod (x / 2 ^ n) 2
theorem spell_pack_head {n x l} : spell (pack ((n, x) :: l)) 0 n = x % 2 ^ n := (spell_congr fun k hk => by simp [pack, hk]).trans (spell_bit x n)
theorem spell_pack_tail {n x l f m} (h : n ≤ f) : spell (pack ((n, x) :: l)) f m = spell (pack l) (f - n) m :=
  spell_congr fun k _ => by rw [pack, if_neg (by omega), show f + k - n = f - n + k by omega]
end KL.Spec
