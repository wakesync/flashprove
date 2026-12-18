-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecLateTotal.lean: what a branch with exact rules owes for completeness, and how long tensors are filled. -/
import KL.SpecLate
import KL.SpecPackedTotal
namespace KL.Spec
open Ends

/-- As Fills, but long tensors may be large. -/
def Fill (names : Nm → Prop) (wanted : World → Prop) : Prop := ∃ V : World, (∀ n l, n.kind ≠ .long → 2 * |V n l| < prime) ∧ ∀ L : World, (∀ n, names n → L n = V n) → wanted L
/-- All rules, and more: those of copies and codes, and what the blocks' numbers need. -/
def Late.Kept (b : Late) (H : Branch.Honest) (more : Both) (W L : World) : Prop := b.rules.Hold W ∧ H.promised.Hold W ∧ b.exact.Hold L ∧ more.Hold L
/-- **What it owes for completeness.** One filling serves all clients and bit checks. -/
structure Late.Total (b : Late) (H : Branch.Honest) (more : Both) (Z : Terms) (slots verdicts : ℕ) : Prop where
  format : ∀ w, H.Valid w → b.Format w
  once : ∀ w, H.Valid w → Fills (·.kind = .cell) fun W => Based b.onceData W → W.weights = w → b.once.Hold W
  batch : ∀ w g texts, H.Valid w → H.Shaped g → texts.length ≤ slots → (∀ text ∈ texts, (request text.1 text.2).Valid Z) → Fill (fun n => n.kind = .cell ∨ n.kind = .long ∧ n ∉ b.longData.map (·.1)) fun L =>
    ∀ W, Beside b.longData W L → Based b.data W → W.weights = w → W.guard = g → ∀ own, b.Asks H Z slots w g texts own → Owns Z W own → b.Kept H more W L
  verdict : ∀ w g text, H.verdict w g text < verdicts
/-- **The same under any layout.** -/
structure Late.PacksTotal (b : Late) (H : Branch.Honest) (more : Both) (said : Starts → (weights safeguard : Tensors) → List (List ℕ × List ℕ) → ℕ → ℕ) (B : Batch) (Z : Terms) (verdicts : ℕ) : Prop where
  format : ∀ w, H.Valid w → b.Format w
  once : ∀ w, H.Valid w → Fills (·.kind = .cell) fun W => Based b.onceData W → W.weights = w → b.once.Hold W
  batch : ∀ P w g texts, B.admits P → H.Valid w → H.Shaped g → B.places P Z texts → Fill (fun n => n.kind = .cell ∨ n.kind = .long ∧ n ∉ b.longData.map (·.1)) fun L =>
    ∀ W, Beside b.longData W L → Based (b.data ++ B.layout P) W → W.weights = w → W.guard = g → ∀ own,
    (own = 0 ∨ (∃ i, ∃ text ∈ texts[i]?, b.claim w text.1 text.2 ∧ own = (request text.1 text.2).ownAt Z B.spans i) ∨ ∃ i < B.cards * B.slots * B.spans, own = unveilOwn i (said P w g texts i)) →
    Owns Z W own → b.Kept H more W L
  verdict : ∀ P w g texts i, said P w g texts i < verdicts

/-! ## The kit -/
abbrev Tags := List (Kind × String)
def Tagged (k : Tags) (n : Nm) : Prop := (n.kind, n.key) ∈ k
/-- In layer i, if no name comes twice. -/
def FillAt (i : ℕ) (k : Tags) (wanted : World → Prop) : Prop := k.Nodup → Fill (fun n => n.layer = i ∧ Tagged k n) wanted
variable {N N' : Nm → Prop} {Q Q' : World → Prop} {L : World} {e : Env} {i : ℕ} {k k' : Tags}
theorem Fills.fill (h : Fills N Q) : Fill N Q := Exists.imp (fun _ v => ⟨fun n l _ => v.1 n l, v.2⟩) h
theorem Fill.mono (h : Fill N Q) (hn : ∀ n, N n → N' n) (hq : ∀ L, Q L → Q' L) : Fill N' Q' := h.imp fun _ v => ⟨v.1, fun W a => hq W (v.2 W fun n m => a n (hn n m))⟩
theorem Fill.all {ι} {N : ι → Nm → Prop} {Q : ι → World → Prop} (h : ∀ i, Fill (N i) (Q i)) (apart : ∀ i j n, N i n → N j n → i = j) : Fill (∃ i, N i ·) (∀ i, Q i ·) := by
  classical
  choose V s v using h
  refine ⟨fun n => if c : ∃ i, N i n then V c.choose n else 0, fun n l m => by dsimp only; split_ifs; exacts [s _ _ _ m, by simp [prime]], fun W a i => v i W fun n m => ?_⟩
  rw [a n ⟨i, m⟩]; dsimp only; rw [dif_pos ⟨i, m⟩, apart _ i n (Exists.choose_spec (p := (N · n)) _) m]
theorem Fill.and (h : Fill N Q) (h' : Fill N' Q') (apart : ∀ n, N n → ¬N' n) : Fill (fun n => N n ∨ N' n) fun W => Q W ∧ Q' W :=
  (Fill.all (N := fun b : Bool => cond b N N') (Q := fun b => cond b Q Q') (by rintro (_ | _); exacts [h', h]) (by rintro (_ | _) (_ | _) n a b <;> simp_all)).mono
    (by rintro n ⟨_ | _, a⟩; exacts [.inr a, .inl a]) fun _ a => ⟨a true, a false⟩
theorem Fill.append (h : Fill (Tagged k) Q) (h' : Fill (Tagged k') Q') (apart : ∀ x ∈ k, x ∉ k' := by decide +kernel) : Fill (Tagged (k ++ k')) fun W => Q W ∧ Q' W :=
  (h.and h' fun _ => apart _).mono (fun _ => List.mem_append.2) fun _ => id
theorem FillAt.imp (h : FillAt i k Q) (hq : ∀ L, Q L → Q' L) : FillAt i k Q' := fun n => (h n).mono (fun _ => id) hq
theorem FillAt.and (h : FillAt i k Q) (h' : FillAt i k' Q') : FillAt i (k ++ k') fun W => Q W ∧ Q' W := fun n =>
  ((h n.of_append_left).and (h' n.of_append_right) fun _ a b => List.disjoint_of_nodup_append n a.2 b.2).mono (by rintro n (a | a); exacts [⟨a.1, List.mem_append_left _ a.2⟩, ⟨a.1, List.mem_append_right _ a.2⟩]) fun _ => id
theorem FillAt.fill (h : FillAt i k Q) (n : k.Nodup := by decide +kernel) : Fill (Tagged k) Q := (h n).mono (fun _ a => a.2) fun _ => id
theorem FillAt.layers {Q : ℕ → World → Prop} (h : ∀ i, FillAt i k (Q i)) (n : k.Nodup := by decide +kernel) : Fill (Tagged k) (∀ i, Q i ·) :=
  (Fill.all (h · n) fun _ _ _ a b => a.1.symm.trans b.1).mono (fun _ ⟨_, a⟩ => a.2) fun _ => id
theorem FillAt.long (key : String) (f : List ℕ → ℤ) : FillAt i [(.long, key)] (· ⟨.long, i, key⟩ = f) := fun _ =>
  ⟨fun n => if n.kind = .long then f else 0, fun n l m => by simp [m, prime], fun L a => by simpa using a ⟨.long, i, key⟩ ⟨rfl, .head _⟩⟩
theorem FillAt.longs {α} (key : α → String) (f : α → List ℕ → ℤ) : ∀ l : List α, FillAt i (l.map fun x => (.long, key x)) (∀ x ∈ l, · ⟨.long, i, key x⟩ = f x)
  | [] => fun _ => (Fills.none fun _ => nofun).fill
  | x :: l => ((long _ (f x)).and (longs key f l)).imp fun _ a => List.forall_mem_cons.2 a
/-- A table with these planes. -/
theorem FillAt.table (key : String) {b : List ℕ → ℕ → ℤ} (h : ∀ l k, |b l k| ≤ 2 ^ 126) : FillAt i [(.cell, key)] fun L => ∀ ixs e, Cell.bits ⟨⟨.cell, i, key⟩, ixs⟩ L e = b (vals e ixs) := fun _ =>
  (Fills.tensor key fun l => b l.tail (l.headD 0)).fill.mono (fun n a => ⟨a.1, by simpa [Tagged, Keyed] using a.2⟩) fun _ a _ _ => funext fun _ => a _ (h ..)
theorem Both.At.all {l : List Both} (h : ∀ R ∈ l, R.At L e) : (Both.all l).At L e :=
  have h' : ∀ X ∈ l.map (·.exact), X.At L e := List.forall_mem_map.2 fun R m => (h R m).exact
  ⟨.all (List.forall_mem_map.2 fun R m => (h R m).plain), List.forall_mem_flatMap.2 fun R m => (h' R m).zero, List.forall_mem_flatMap.2 fun R m => (h' R m).sized, List.forall_mem_flatMap.2 fun R m => (h' R m).limbs⟩
theorem Both.Hold.all {l : List Both} (h : ∀ R ∈ l, R.Hold L) : (Both.all l).Hold L := fun e he => .all fun R m => h R m e he
end KL.Spec
