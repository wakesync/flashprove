-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A run of the text and an honest tree give the prover's messages. -/
import Direct.HonestPathStep
import Direct.HonestLedger
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
variable [Setting] {A : Aim} {last c : Script} {K : ℕ → Option Rows} {has : Point → Prop} {L : Ledger} {id : ℕ} {ω : World}

theorem not_brought {i} (h : i ≠ 7 ∧ (i < 2 ^ 24 + 16 ∨ 2 ^ 25 ≤ i)) : ¬Brought i := fun ⟨n, _, e⟩ => by
  unfold ownNumber mask at e; split at e <;> omega
theorem next_range (b) : 2 ^ 25 ≤ c.next b ∧ c.next b < 2 ^ 34 ∧ b = decide (width (c.next b) ≠ 16) := by
  have := Nat.mod_lt c.counts.numbers (show 0 < 2 ^ 31 by decide)
  unfold Script.next width; generalize c.counts.numbers % 2 ^ 31 = k at *
  cases b
  · exact ⟨by simp, by simp; omega, by rw [if_pos (by simp; omega)]; rfl⟩
  · exact ⟨by omega, by simp; omega, by rw [if_neg (by rw [if_pos rfl]; omega)]; try rfl⟩
theorem next_free (b) : ¬Brought (c.next b) := not_brought (by have := next_range (c := c) b; omega)
theorem computed_free : ¬Brought c.computed := not_brought (by unfold Script.computed; omega)
theorem one_step (apart : last.nums.Nodup) {s s'} (a : s ∈ last.loud) (b : s' ∈ last.loud) (e : s.num = some id) (e' : s'.num = some id) : s' = s := by
  by_contra ne
  have := List.pairwise_filterMap.1 apart
  exact List.Pairwise.forall_of_forall_of_flip (R := fun a b : Step => a ≠ b → ∀ i, a.num = some i → ∀ j, b.num = some j → i ≠ j) (fun _ _ n => (n rfl).elim) (by refine this.imp ?_; exact fun h _ => h) 
    (by refine this.imp ?_; exact fun h _ i x j y => (h j y i x).symm) b a ne _ e' _ e rfl
theorem said_num {s : Step} (h : s.said = some id) : s.num = some id := by cases s <;> first | exact h | cases h
theorem covered_step (keyed : last.Keyed) {v} (h : last.Covers id v) : ∃ s ∈ last.loud, s.said = some id :=
  List.mem_filterMap.1 (keyed ▸ List.mem_map_of_mem (f := (·.1)) h)
theorem one_cover (apart : last.nums.Nodup) (keyed : last.Keyed) {u v} (a : last.Covers id u) (b : last.Covers id v) : v = u := by
  have : (last.covers.toList.map (·.1)).Nodup := keyed ▸ List.pairwise_filterMap.2 ((List.pairwise_filterMap.1 apart).imp fun h i x j y => h i (said_num x) j (said_num y))
  exact congrArg Prod.snd (List.inj_on_of_nodup_map this b a rfl)
theorem num_at {c' : Script} (g : c'.Grows last) (e : c'.nums = c.nums ++ [id]) : last.nums[c.nums.length]? = some id := by
  obtain ⟨l, u⟩ : c'.nums <+: last.nums := g.loud.filterMap _
  simp [← u, e]
/-- A message or columns. -/
theorem Proved.told {s : Step} (sealed : Bool) (m : Hid → Values) (covered : List ℕ → Prop) {c' : Script} {L' : Values → Ledger} {t : Tree} {t' : Values → Tree}
    (rest : ∀ k, (¬sealed → ∃ h, L.path h ∧ m h = k) → Proved A last K c' (ω.shows id k sealed).has (L' k) (t' k)) (num : s.num = some id ∧ s.told = some id)
    (same : c'.loud = c.loud ++ [s] ∧ c'.revealed = c.revealed ∧ c'.owed = c.owed ∧ c'.tosses = c.tosses) (grows : c'.Grows last) (apart : last.nums.Nodup)
    (going : ¬L.ended) (shaped : ShapedPath last (fun _ _ => m) (· = id))
    (led : ∀ k, ((L' k).words = L.words ∧ ((L' k).valid = L.valid ∨ ∀ x h, ω.has x → Script.Served A last L x h → (L' k).valid h) ∧ (L' k).mind = L.mind) ∧ L.Masking (L' k) ∧
      (∀ h, L.path h → (¬sealed → m h = k) → (L' k).path h) ∧ (∀ h, (L' k).path h → L.path h) ∧ ∀ i, ∀ q ∈ (L' k).sealed i, q ∈ L.sealed i ∨ i = id ∧ q = (m, covered))
    (go : ∀ x h, On last ω.has L x h → Follows last K L (fun _ _ => m) (· = id) x h → x.τ id = m h ∧ (∀ k, Backed last (fun _ _ => m) (· = id) (L' k) x h) ∧
      (∀ now run k, last.nums[k]? = some id → (∀ cover, last.Covers id cover → SaysOn last x h id (m h) t now run k L.mind L.words) ∧
        ∀ i v, SaysOn last x h i v (t' ((if sealed then x.hid else x.τ) id)) now run (k + 1) L.mind L.words → SaysOn last x h i v t now run k L.mind L.words) ∧
      ∀ y, BesidePoint last c ω.has L x y → BareSaid last (fun _ _ => m) (· = id) x y → (∀ l, covered l → x.τ id l = y.τ id l) ∧ (¬sealed ∨ id ∉ last.revealed → x.τ id = y.τ id)) :
    Proved A last K c ω.has L t := by
  have N : (· ∈ [s].filterMap Step.num) = (· = id) := by simp [num.1]
  refine .step (fun x => (if sealed then x.hid else x.τ) id) [s] m (has' := fun k x => (ω.shows id k sealed).has x ∧ (¬sealed → ∃ h, L.path h ∧ m h = k))
    (L' := L') (t' := t') (fun k => ?_) same.1 le_rfl grows.loud apart same.2.1 (fun a x y pre e => ?_) (N ▸ shaped) (absurd · going)
    (fun k => ⟨⟨fun _ _ => (led k).1.1 ▸ _root_.id, (led k).2.1⟩, (led k).1.2.1.elim (fun e _ _ _ s => e ▸ s.1) _root_.id, fun _ _ u => .inl ((led k).1.1 ▸ u)⟩) fun x h a fol => ?_
  · by_cases u : ¬sealed → ∃ h, L.path h ∧ m h = k
    · simpa only [eq_true u, and_true] using rest k u
    · exact .void fun _ _ a => u a.has.2
  · cases sealed
    · exact e.told id ((pre.sublist.filterMap _).subset (by simp [same.1, num.2]))
    · exact congrFun e.hid id
  obtain ⟨v, backed, tells, two⟩ := go x h a (N ▸ fol)
  have k : ¬sealed → m h = (if sealed then x.hid else x.τ) id := fun u => by rw [if_neg u, v]
  obtain ⟨l1, -, l3, -, l5⟩ := led ((if sealed then x.hid else x.τ) id)
  refine ⟨⟨⟨⟨a.has, rfl⟩, fun u => ⟨h, a.path, k u⟩⟩, a.meets, l3 h a.path k, fun i q u => (l5 i q u).elim (a.held i q) fun u => by rw [u.1, u.2, v]⟩,
    N ▸ backed _, fun _ _ u => .inl (same.2.2.1 ▸ u), fun i cover u v w => ?_, fun y b bare => ?_⟩
  · have nums : c'.nums = c.nums ++ [id] := by simp [Script.nums, same.1, num.1]
    by_cases e : i = id
    · rw [if_pos (by simp [num.1, e])] at w; exact e ▸ w ▸ (tells _ _ _ (num_at grows nums)).1 cover (e ▸ u)
    · rw [if_neg (by simp [num.1, e]), l1.1, l1.2.2, Script.last, same.2.2.2, nums, List.length_append] at w; exact (tells _ _ _ (num_at grows nums)).2 i v w
  obtain ⟨part, all⟩ := two y b (N ▸ bare)
  have e : (if sealed then x.hid else x.τ) id = (if sealed then y.hid else y.τ) id := by cases sealed; exacts [all (.inl nofun), congrFun b.alike.hid id]
  refine ⟨e, ⟨⟨b.has, e.symm⟩, fun u => ⟨h, a.path, k u⟩⟩, b.meets, b.alike, fun i u n => ?_, fun i q u => (l5 i q u).elim (b.sealed i q) fun u => by rw [u.1, u.2]; exact part⟩
  simp only [same.1, List.filterMap_append, List.mem_append, List.filterMap_cons, num.2, List.filterMap_nil, List.mem_singleton] at u
  exact u.elim (b.equal i · n) fun u => u ▸ all (.inr (u ▸ n))

variable (last c ω) in
/-- What holds of script and world all along. -/
structure KeptPath : Prop where
  draws : c.tosses.size = draws c.loud
  coin : ∀ k n, ω.seen (.coin k n) → k.1 < c.tosses.size
  leaf : ∀ i, ω.seen (.leaf i) ∨ ω.seen (.sealed i) → ¬Brought i
  made : ∀ M how, ω.seen (.made M how) → ∀ x, ω.has x → ∃ y, x.τ M = how.val Setting.ground.gen y
  index : ∀ n rows, ω.seen (.word indexWord n rows) → last.Indexed n rows
theorem KeptPath.more (a : KeptPath last c ω) {c' : Script} {new p} (d : c'.tosses.size = Direct.draws c'.loud) (le : c.tosses.size ≤ c'.tosses.size)
    (ok : ∀ s ∈ new, match s with
      | .coin k _ => k.1 < c'.tosses.size | .leaf i | .sealed i => ¬Brought i | .word i n rows => i = indexWord → last.Indexed n rows
      | .made M how => ∀ x : Point, p x.τ x.hid x.ρ x.raw → ∃ y, x.τ M = how.val Setting.ground.gen y | _ => True) : KeptPath last c' (ω.and new p) :=
  ⟨d, fun k n u => u.elim (fun u => (a.coin k n u).trans_le le) (ok _), fun i u => u.elim (·.elim (a.leaf i ∘ .inl) (ok _)) (·.elim (a.leaf i ∘ .inr) (ok _)),
    fun M how u x m => u.elim (a.made M how · x m.1) (ok _ · x m.2), fun n r u => u.elim (a.index n r) (ok _ · rfl)⟩
theorem KeptPath.shows (a : KeptPath last c ω) {c' : Script} {x sealed} (e : c'.tosses = c.tosses) (d : Direct.draws c'.loud = Direct.draws c.loud) (free : ¬Brought id) :
    KeptPath last c' (ω.shows id x sealed) := a.more (by rw [e, d, a.draws]) (e ▸ le_rfl) (List.forall_mem_singleton.2 (by cases sealed <;> exact free))
structure BookedPath (last : Script) (K : ℕ → Option Rows) (c : Script) (L : Ledger) : Prop where
  tidy : L.Tidy
  barred : (∀ x, L.masks x → L.barred x) ∧ ∀ key w, L.masksLate (longCell key w) → L.own.spent key
  used : ∀ i, 2 ^ 25 ≤ i ∧ i < 2 ^ 34 → i ∉ c.nums → (L.words i = none ∧ L.masked i = none ∧ L.sealed i = none) ∧ L.masked (2 ^ 34 + i) = none ∧ L.late i = none
  kept : ∀ f, ∀ w ∈ K f, w ∈ L.words f
  veil : ∀ f, ∀ w ∈ L.words f, ∀ v, last.Covers f (.oracle v) → w.toVeil = v
theorem shows_late (sealed shape w m k) : (L.shows sealed id shape w m k).own = L.own := by cases sealed <;> rfl
theorem BookedPath.more (a : BookedPath last K c L) {c' : Script} {L' : Ledger} (sub : c'.nums = c.nums ++ [id]) (w : L'.words = L.words) (m : L'.masked = L.masked)
    (b : L'.barred = L.barred) (s : ∀ i ≠ id, L'.sealed i = L.sealed i) (t : L'.own = L.own := by first | rfl | exact (shows_late ..)) : BookedPath last K c' L' :=
  ⟨⟨by simpa only [m, Ledger.masksLate, Ledger.late, t] using a.1.1, m ▸ a.1.2, w ▸ a.1.3, by simpa only [m, Ledger.late, t] using a.1.4⟩,
    by simpa only [Ledger.masks, m, b, Ledger.masksLate, Ledger.late, t] using a.2, fun i le n => by
    rw [sub, List.mem_append, not_or, List.mem_singleton] at n; rw [w, m, Ledger.late, t, s i n.2]; exact a.3 i le n.1, w ▸ a.4, w ▸ a.5⟩
export Ledger (of_update)
/-- Unused cells mask under a new number. -/
theorem BookedPath.mask (b : BookedPath last K c L) {shape cells} (inj : Set.InjOn cells {l | In l (tops shape)}) (fr : ∀ l, In l (tops shape) → ¬L.masks (cells l)) :
    ∀ j j', ∀ q ∈ (L.mask id shape cells).masked j, ∀ q' ∈ (L.mask id shape cells).masked j', ∀ l l', In l (tops q.1) → In l' (tops q'.1) →
      q.2 l = q'.2 l' → j = j' ∧ l = l' := fun j j' q m q' m' l l' u u' e => by
  rcases of_update m with a | ⟨rfl, rfl⟩ <;> rcases of_update m' with a' | ⟨rfl, rfl⟩
  exacts [b.1.2 j j' q a q' a' l l' u u' e, absurd ⟨_, _, a, _, u, e⟩ (fr _ u'), absurd ⟨_, _, a', _, u', e.symm⟩ (fr _ u), ⟨rfl, inj u u' e⟩]
theorem narrowed_short (shape x l) : (clip shape (narrowed true x) l).val < 2 ^ 64 := by
  unfold clip narrowed; split; swap; · simp
  rw [if_pos rfl, ZMod.val_natCast]; exact (Nat.mod_le ..).trans_lt (Nat.mod_lt _ (by decide))
theorem eq_of_clip {shape} {x y : Values} (a : clip shape x = x) (b : clip shape y = y) {l} (n : ¬In l shape) : x l = y l := by
  rw [← a, ← b]; exact (if_neg n).trans (if_neg n).symm
/-- What an oracle's rows show of two points that are alike. -/
theorem shown_alike {f : ℕ} {w : Rows} {sealed : Bool} {shape} {u v : Values} (b : BookedPath last K c L) (m : w ∈ L.words f) (whole : sealed ∨ ∀ r, w.covers r)
    (cu : clip shape u = u) (cv : clip shape v = v) (e : ∀ l, last.veils f (l.getD 1 0) → u l = v l)
    (must : id ∈ last.revealed ∨ ∀ r, last.veils f r) : (∀ l, w.covers (l.getD 1 0) ∨ ¬In l shape → u l = v l) ∧ (¬sealed ∨ id ∉ last.revealed → u = v) :=
  have part l (a : w.covers (l.getD 1 0) ∨ ¬In l shape) : u l = v l := a.elim (fun a => e l fun y z => b.veil f w m y z ▸ a) (eq_of_clip cu cv)
  ⟨part, fun a => funext fun l => a.elim (fun a => part l (.inl (whole.resolve_left a _))) fun a => e l (must.resolve_left a _)⟩
theorem shows_led {sealed shape w m} {p : Prop} (k) : let L' := L.shows sealed id shape w m k
    ((L'.words = L.words ∧ (L'.valid = L.valid ∨ p) ∧ L'.mind = L.mind) ∧ L.Masking L' ∧
      (∀ h, L.path h → (¬sealed → m h = k) → L'.path h) ∧ (∀ h, L'.path h → L.path h) ∧
      ∀ i, ∀ q ∈ L'.sealed i, q ∈ L.sealed i ∨ i = id ∧ q = (m, fun l => w.covers (l.getD 1 0) ∨ ¬In l (tops shape))) ∧
    L'.masked = L.masked ∧ L'.barred = L.barred ∧ ∀ i ≠ id, L'.sealed i = L.sealed i := by
  cases sealed
  · exact ⟨⟨⟨rfl, .inl rfl, rfl⟩, .of, fun _ a b => ⟨a, b nofun⟩, fun _ => And.left, fun _ _ => .inl⟩, rfl, rfl, fun _ _ => rfl⟩
  · exact ⟨⟨⟨rfl, .inl rfl, rfl⟩, .of, fun _ a _ => a, fun _ => _root_.id, fun _ _ => of_update⟩, rfl, rfl, fun _ n => update_of_ne n ..⟩
end Readable.Direct
