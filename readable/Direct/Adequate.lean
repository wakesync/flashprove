-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A sound tree that the steps play makes them sound. Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Apache-2.0) for a part. -/
import Direct.Later
import Direct.Enforced
import Direct.Runs
import KL.Codes
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical ENNReal
namespace Readable.Direct
open KL Function FlashProve FlashProve.Compiler FlashProve.Iop.Proof Script

section
variable {G : Ground prime} {K K' : Leaves F → Coins F → Prop}
theorem Enforced.carry {l ts now D σ ρ} (h : Enforced G K l ts now D σ ρ) (imp : ∀ σ' ρ', D.EqOn σ' σ → Ext now ρ ρ' → K σ' ρ' → K' σ' ρ') :
    Enforced G K' l ts now D σ ρ := by
  induction l generalizing ts now D σ ρ with
  | nil => exact fun σ' e => imp _ _ e (.refl _ _) (h σ' e)
  | cons x l ih =>
    have go {D' σ' id v} (a : D' ⊇ D) (b : D.EqOn σ' σ) (c : id ∉ D') (h : Enforced G K l ts now (insert id D') (update σ' id v) ρ) :=
      ih h fun τ r e => imp τ r fun i m => (e (.inr (a m))).trans ((update_of_ne (by rintro rfl; exact c (a m)) ..).trans (b m))
    cases x
    case draw =>
      cases ts; · trivial
      exact fun D' a σ' b c d => (Pr_mono fun raw => mt fun g => ih g fun τ r e u => imp τ r
        (fun i m => (e (.inl (a m))).trans ((make_old fun n => d i n (a m)).trans (b m))) u.draw).trans (h D' a σ' b c d)
    case send | commit => exact fun D' a σ' b c y => go a b c (h D' a σ' b c y)
    all_goals exact fun D' a σ' b c => (h D' a σ' b c).imp fun _ => go a b c
theorem Enforced.always : ∀ {l ts now D σ ρ}, Enforced G ⊤ l ts now D σ ρ
  | [], _, _, _, _, _ => fun _ _ => trivial
  | .draw :: _, [], _, _, _, _ => trivial
  | .draw :: _, _ :: _, _, _, _, _ => fun _ _ _ _ _ _ => (Pr_mono fun _ h => h always).trans (Pr_false.trans_le zero_le)
  | .send .. :: _, _, _, _, _, _ | .commit .. :: _, _, _, _, _, _ => fun _ _ _ _ _ _ => always
  | .query .. :: _, _, _, _, _, _ | .define .. :: _, _, _, _, _, _ | .ghost .. :: _, _, _, _, _, _ => fun _ _ _ _ _ => ⟨0, always⟩
end

variable [Setting] (last : Script) (result : List ℕ) (T : List Toss) (inputs : List Var × List KL.Term)
/-- A reader with these arrays passes all checks. -/
def Passing (σ : Leaves F) (ρ : Coins F) (mine : Holder) : Prop :=
  ∃ τ : Leaves F, (∀ i, ¬Brought i → τ i = σ i) ∧ (∀ c ∈ last.checks, c.check τ ρ) ∧ mine = fun n => τ (ownNumber n)
def Reached (goal : List Values → (Holder → Prop) → Prop) (σ : Leaves F) (ρ : Coins F) : Prop :=
  (∃ mine, Passing last σ ρ mine) → ∃ S, goal (result.map σ) S ∧ Passing last σ ρ ≤ S
/-- The public arrays are fixed, and right. -/
structure Public (D : Set ℕ) (σ : Leaves F) : Prop where
  own : ∀ i, Brought i → i ∈ D
  start : ∀ i, i ∈ Setting.shown ∨ (∃ q ∈ Setting.words, q.1 = i) ∨ last.indexSteps ≠ #[] ∧ i ∈ [indexZ, indexErrors] →
    (i ∈ D ∧ ¬Brought i) ∧ σ i = Setting.start i
  data : ∀ q ∈ last.data, (q.1 ∈ D ∧ ¬Brought q.1) ∧ σ q.1 = listed q.2.1 q.2.2
  drawn : ∀ q ∈ last.drawn, (q.1 ∈ D ∧ ¬Brought q.1) ∧ σ q.1 = q.2.2.val Setting.ground.gen (Setting.string q.2.1)
/-- What the setting and the finished program owe. -/
structure Right : Prop where
  tosses : ∀ t < last.tosses.size, ∃ y ∈ T[t]?, last.tosses[t]!.counts <+: y.counts ∧ y.risks = last.tosses[t]!.risks ∧ y.made = last.tosses[t]!.made
  future : ∀ k, ∀ x ∈ last.foretold k, Setting.future k = x
  kinds : Generates last.kinds ∧ last.Sized
  law : ∀ q ∈ last.delegated, q.2.inputs.head! ∉ ids inputs.2 ∧ (Setting.parameters.direct ∨ ∀ τ ρ, (∀ q ∈ last.data, τ q.1 = listed q.2.1 q.2.2) →
    (∀ id vs body, .define id vs body ∈ last.steps.toList.take q.1 ++ [.define q.2.inputs.head! inputs.1 inputs.2] → τ id = bodyVal τ ρ vs [] body) →
    q.2.Holds (q.2.inputs.map τ) (τ q.2.outputs))

def Agree (D : Set ℕ) (now : ℕ) (x y : Point) : Prop :=
  (∀ i ∈ D, ¬Brought i → y.τ i = x.τ i ∧ y.hid i = x.hid i) ∧ (∀ k, k.1 < now → y.ρ k = x.ρ k ∧ y.raw k = x.raw k) ∧ y.e = x.e
/-- A state of the run that the world has. -/
structure PointFits (now : ℕ) (steps : Array Step) (ω : World) (D : Set ℕ) (x : Point) : Prop extends Public last D x.τ where
  has : ∀ y, Agree D now x y → ω.has y
  hid : x.hid = x.τ
  leaf : ∀ i, ω.seen (.leaf i) ∨ ω.seen (.sealed i) → i ∈ D ∧ ¬Brought i
  coin : ∀ k n, ω.seen (.coin k n) → k.1 < now
  coins : ∀ k, k.1 < now → x.ρ k = coinOf prime ∘ x.raw k
  made : ∀ t < now, ∀ y ∈ T[t]?, ∀ q ∈ y.made, (q.1 ∈ D ∧ ¬Brought q.1) ∧ x.τ q.1 = q.2.2.val Setting.ground.gen (x.raw (t, q.2.1))
  defined : ∀ id vs body, .define id vs body ∈ steps → id ∈ D ∧ (∀ i ∈ ids body, i ∈ D) ∧ closedIn now vs [] body ∧ x.τ id = bodyVal x.τ x.ρ vs [] body
variable {last result T inputs} {now : ℕ} {steps : Array Step} {ω : World} {D D' : Set ℕ} {x : Point} {σ : Leaves F}
theorem PointFits.self (h : PointFits last T now steps ω D x) : ω.has x := h.has x ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
def Point.on (x : Point) (σ : Leaves F) : Point := { x with τ := σ, hid := σ }
theorem PointFits.move (h : PointFits last T now steps ω D x) (a : D ⊆ D') (b : D.EqOn σ x.τ) {now' ρ raw} (c : now ≤ now')
    (d : ∀ k, k.1 < now → ρ k = x.ρ k ∧ raw k = x.raw k) (coins : ∀ k, k.1 < now' → ρ k = coinOf prime ∘ raw k)
    (made : ∀ t < now', now ≤ t → ∀ y ∈ T[t]?, ∀ q ∈ y.made, (q.1 ∈ D' ∧ ¬Brought q.1) ∧ σ q.1 = q.2.2.val Setting.ground.gen (raw (t, q.2.1))) :
    PointFits last T now' steps ω D' ⟨σ, ρ, raw, x.e, σ⟩ :=
  have keep {i v} (g : (i ∈ D ∧ ¬Brought i) ∧ x.τ i = v) : (i ∈ D' ∧ ¬Brought i) ∧ σ i = v := ⟨⟨a g.1.1, g.1.2⟩, (b g.1.1).trans g.2⟩
  { own i m := a (h.own i m), start i m := keep (h.start i m), data i m := keep (h.data i m), drawn i m := keep (h.drawn i m), hid := rfl, coins
    has y g := h.has y ⟨fun i m n => ⟨(g.1 i (a m) n).1.trans (b m), h.hid ▸ (g.1 i (a m) n).2.trans (b m)⟩,
      fun k m => ⟨(g.2.1 k (m.trans_le c)).1.trans (d k m).1, (g.2.1 k (m.trans_le c)).2.trans (d k m).2⟩, g.2.2⟩
    leaf i m := ⟨a (h.leaf i m).1, (h.leaf i m).2⟩, coin k n m := (h.coin k n m).trans_le c
    made t m y u q v := (lt_or_ge t now).elim (fun w => keep (by dsimp only; rw [show raw _ = _ from (d (t, q.2.1) w).2]; exact h.made t w y u q v)) (made t m · y u q v)
    defined id vs body m := let ⟨p, q, r, s⟩ := h.defined id vs body m
      ⟨a p, fun i m => a (q i m), ⟨fun k m => (r.1 k m).imp_left (·.trans_le c), r.2⟩,
        (b p).trans (s.trans (bodyVal_congr r (fun i m => (b (q i m)).symm) fun k m => (d k m).1))⟩ }
theorem PointFits.on (h : PointFits last T now steps ω D x) (a : D ⊆ D') (b : D.EqOn σ x.τ) : PointFits last T now steps ω D' (x.on σ) :=
  h.move a b le_rfl (fun _ _ => ⟨rfl, rfl⟩) h.coins fun _ u v => absurd u (not_lt.2 v)
theorem PointFits.and (h : PointFits last T now steps ω D x) {new} {p : _ → _ → _ → _ → Prop} (holds : ∀ y, Agree D now x y → p y.τ y.hid y.ρ y.raw)
    (leaf : ∀ i, .leaf i ∈ new ∨ .sealed i ∈ new → i ∈ D ∧ ¬Brought i) (coin : ∀ k n, .coin k n ∈ new → k.1 < now) : PointFits last T now steps (ω.and new p) D x :=
  { h with
    has y g := ⟨h.has y g, holds y g⟩, coin k n m := m.elim (h.coin k n) (coin k n)
    leaf i m := by rcases m with (m | m) | m | m; exacts [h.leaf i (.inl m), leaf i (.inl m), h.leaf i (.inr m), leaf i (.inr m)] }
theorem PointFits.shows (h : PointFits last T now steps ω D x) {id v} (g : (id ∈ D ∧ ¬Brought id) ∧ x.τ id = v) (sealed) : PointFits last T now steps (ω.shows id v sealed) D x :=
  h.and (fun y u => by have := u.1 id g.1.1 g.1.2; cases sealed; exacts [this.1.trans g.2, this.2.trans (h.hid ▸ g.2)])
    (by cases sealed <;> simp [g.1]) (by cases sealed <;> simp)
theorem PointFits.hides (h : PointFits last T now steps ω D x) {id v a} (g : (id ∈ D ∧ ¬Brought id) ∧ x.τ id = v) (e : a matches .word .. | .picked _) :
    PointFits last T now steps (ω.and [a] fun _ hid _ _ => hid id = v) D x :=
  h.and (fun y u => (u.1 id g.1.1 g.1.2).2.trans (h.hid ▸ g.2)) (by cases a <;> simp at e ⊢) (by cases a <;> simp at e ⊢)
theorem PointFits.fix (h : PointFits last T now steps ω D x) (a : D ⊆ D') (b : D.EqOn σ x.τ) {id} (new : id ∉ D') (v) :
    PointFits last T now steps ω (insert id D') (x.on (update σ id v)) ∧ (id ∈ insert id D' ∧ ¬Brought id) ∧ (x.on (update σ id v)).τ id = v :=
  ⟨h.on (a.trans (Set.subset_insert ..)) fun i m => (update_of_ne (by rintro rfl; exact new (a m)) ..).trans (b m),
    ⟨.inl rfl, fun m => new (a (h.own _ m))⟩, update_self ..⟩
theorem PointFits.push (h : PointFits last T now steps ω D x) {s} (g : ∀ id vs body, s = .define id vs body → id ∈ D ∧ ω.Scopes vs body ∧ x.τ id = bodyVal x.τ x.ρ vs [] body) :
    PointFits last T now (steps.push s) ω D x :=
  { h with defined id vs body m := (Array.mem_push.1 m).elim (h.defined id vs body) fun e => let ⟨p, q, r⟩ := g _ _ _ e.symm
      ⟨p, fun i m => (h.leaf i (.inl ((q.1 i m).resolve_right nofun))).1, ⟨fun k m => let ⟨n, u⟩ := q.2.1 k m; .inl (h.coin k n u), q.2.2.1⟩, r⟩ }
theorem PointFits.bare (h : Public last D x.τ) (hid : x.hid = x.τ) : PointFits last T 0 #[] .bare D x :=
  { h with
    hid, coin := nofun, coins := nofun, made := nofun, defined := by simp
    has y g := ⟨fun i m => let a := h.start i (.inl m); (g.1 i a.1.1 a.1.2).1.trans a.2,
      fun q m => let a := h.start q.1 (.inr (.inl ⟨q, m, rfl⟩)); (g.1 _ a.1.1 a.1.2).2.trans (hid ▸ a.2)⟩
    leaf i m := (h.start i (.inl (m.resolve_right id))).1 }
/-- At the end a passing reader is in the world. -/
theorem PointFits.passing (h : PointFits last T now steps ω D x) {ρ mine} (a : D.EqOn σ x.τ) (b : Ext now x.ρ ρ) (c : Passing last σ ρ mine) :
    ∃ y, ω.has y ∧ (∀ c ∈ last.checks, c.check y.τ y.ρ) ∧ mine = fun n => y.τ (ownNumber n) :=
  let ⟨τ, u, v⟩ := c; ⟨{ x with τ, ρ }, h.has _ ⟨fun i m n => ⟨(u i n).trans (a m), rfl⟩, fun k m => ⟨b k m, rfl⟩, rfl⟩, v⟩

variable (last result T) in
/-- With these strings for the rest of the toss, the goal isn't enforced. -/
def Bad (goal : List Values → (Holder → Prop) → Prop) (c : Script) (ω : World) (l : List Step) (raw : Raw) : Prop := ∃ x D, PointFits last T c.tosses.size c.steps ω D x ∧
  (c.hot → ∀ i, x.raw (c.tosses.size - 1, c.last.runs.size + i) = raw i) ∧
  ¬Enforced Setting.ground (Reached last result goal) l (T.drop c.tosses.size) c.tosses.size D x.τ x.ρ
variable (T) in
def Script.toCome (c : Script) : List ℕ × ℚ≥0 := let y := T[c.tosses.size - 1]!
  if c.hot then (y.counts.drop c.last.runs.size, (y.risks.toList.drop c.last.risks.size).sum) else ([], 0)
theorem Pr_none {E : Raw → Prop} (h : Pr [] E ≤ 0 + up 0) : ¬E 0 := fun a => by
  rw [Pr_meanOf, show meanOf [] _ = meanOf [] fun _ => 1 from congrArg (mean _) (funext fun c => if_pos (by convert a; funext l i; simp [rawOf])), meanOf_nil] at h
  simp [up] at h
theorem Pr_le_one {ns} {E : Raw → Prop} : Pr ns E ≤ 1 := by
  rw [Pr_meanOf]; exact (mean_le fun _ => by dsimp only; split <;> simp).trans (mean_fixed ..).le
theorem narrow_read {c : Script} {narrow shape bytes} : Narrow narrow (readAt (width (c.next narrow)) shape bytes) := by
  rintro rfl l
  rw [show width (c.next true) = 8 from if_neg (by simp [next]), readAt, clip]
  split; swap; · simp
  refine (ZMod.val_natCast ..).trans_lt ((Nat.mod_le ..).trans_lt ?_)
  rw [CodesKit.number_take]; exact Nat.mod_lt _ (by norm_num)

theorem given_le {fact : Values → Prop} {next goal y} (h : fact y) : (next y).loss goal ≤ (Tree.given fact next).loss goal :=
  le_iSup₂ (f := fun y (_ : fact y) => (next y).loss goal) y h
theorem ghost_value {id ρ} {q : Ghost} (h : ((Fact.is 0 q).told fun _ => true).isSome) : Step.value σ ρ 0 (.ghost id q) = q.val σ := by
  cases q; case such => simp [Fact.told, Ghost.plain] at h
  all_goals simp only [Step.value]
theorem mean_plus (l : List ℕ) (f g : List Bytes → ℝ≥0∞) : mean l (fun s => f s + g s) = mean l f + mean l g := by
  simp only [mean, mul_add, ENNReal.tsum_add]
theorem coded_eq {n len rows z ρ more errors} (pos : 0 < len) (h : ∀ e : Env, ∀ _ : Unit, sumT σ e more ρ = errors [e ⟨n - 1, 0⟩, e ⟨rows - 1, 1⟩]) :
    bodyVal σ ρ [⟨n - 1, 0⟩, ⟨rows - 1, 1⟩] [] (Public.encoding z ⟨len - 1, 2⟩ ⟨n - 1, 0⟩ ⟨rows - 1, 1⟩ :: more) =
      coded n len rows (σ z) (σ indexRows) errors := funext fun l => by
  refine if_ctx_congr .rfl (fun m => ?_) fun _ => rfl
  obtain _ | ⟨-, _ | ⟨-, ⟨⟩⟩⟩ := m
  simp [h _ (), Public.encoding, Term.val, sumOver, leaf, envAt, Nat.sub_add_cancel pos]
set_option maxHeartbeats 400000 in
theorem Plays.bad (right : Right last T inputs) {c t} (h : Plays last result c ω t) (placed : c.Placed) :
    ∀ goal l, last.lines inputs = c.lines inputs ++ l → Pr (c.toCome T).1 (Bad last result T goal c ω l) ≤ t.loss goal + up (c.toCome T).2 := by
  have le1 {ns} {E : Raw → Prop} {P : Prop} [Decidable P] {r} (h : P → ∀ raw, ¬E raw) : Pr ns E ≤ (if P then 0 else 1) + r := by
    split
    · exact (Pr_mono (h ‹_›)).trans (Pr_false.trans_le zero_le)
    · exact Pr_le_one.trans le_self_add
  have none {ns} {E : Raw → Prop} {r} (h : ∀ raw, ¬E raw) : Pr ns E ≤ r := (Pr_mono h).trans (Pr_false.trans_le zero_le)
  have cut {c d : Script} {ω t l new} (g : Plays last result d ω t) (p : d.Placed) (e : d.lines inputs = c.lines inputs ++ new)
      (hl : last.lines inputs = c.lines inputs ++ l) : ∃ l', l = new ++ l' ∧ last.lines inputs = d.lines inputs ++ l' :=
    let ⟨l', u⟩ := (g.later p).lines inputs; ⟨l', List.append_cancel_left (by rw [← hl, ← u, e, List.append_assoc]), u.symm⟩
  have cold {d : Script} {ω goal l a} (b : d.hot = false) (z : a = 0) (h : Pr (d.toCome T).1 (Bad last result T goal d ω l) ≤ a + up (d.toCome T).2) {x D}
      (f : PointFits last T d.tosses.size d.steps ω D x) : Enforced Setting.ground (Reached last result goal) l (T.drop d.tosses.size) d.tosses.size D x.τ x.ρ := by
    rw [z, toCome] at h; simp only [b] at h
    by_contra no; exact Pr_none h ⟨x, D, f, by simp [b], no⟩
  have pe {c : Script} (p : c.Placed) (x) : (c.emit x).Placed := (Later.emit p x).1
  have silent {c : Script} {x} (h : (c.emit x).hot = c.hot) : (c.emit x).toCome T = c.toCome T := by
    unfold toCome; rw [h]; rfl
  induction h with
  | accept a =>
    intro goal l hl; obtain rfl : l = [] := by simpa using hl
    refine le1 fun g raw ⟨x, D, f, _, no⟩ => no fun σ e _ => ⟨⊤, ?_, le_top⟩
    have m := (f.on subset_rfl e).self
    convert g; clear * - a m
    induction a with
    | nil => rfl
    | cons u _ ih => exact congrArg₂ _ (u.elim (·.2 _ m) fun u => (u _ rfl).2 _ m) ih
  | any y _ ih => exact fun goal l hl => (ih placed goal l hl).trans (add_le_add_left (le_iSup (fun y => Tree.loss goal _) y) _)
  | tag _ _ ih => exact fun goal l hl => (Pr_mono fun _ ⟨x, D, f, b⟩ => ⟨x, D, { f with }, b⟩).trans (ih placed goal l hl)
  | hint _ ih | note _ ih | feed _ _ ih | vouch _ _ ih | mark _ _ ih | list _ _ ih => exact ih placed
  | tie _ _ ih => exact fun goal l hl => (Pr_mono fun _ ⟨x, D, f, b⟩ => ⟨x, D, f.and (fun _ _ => trivial) (by simp) (by simp), b⟩).trans (ih placed goal l hl)
  | @send c _ shape narrow _ _ _ _ _ _ g ih =>
    intro goal l hl; obtain ⟨l, rfl, hl'⟩ := cut (g 0) (pe placed _) (lines_emit _ placed _) hl; clear hl; have hl := hl'
    refine le1 fun all raw ⟨x, D, f, _, no⟩ => no fun D' a σ b new y => ?_
    have u := f.fix a b new (readAt (width (c.next narrow)) (tops shape) y)
    exact cold (hot_emit ..) (all _ _ narrow_read) (ih _ (pe placed _) goal l hl) ((u.1.push (by nofun)).shows u.2 _)
  | @commit c _ n rows _ narrow _ _ _ g ih =>
    intro goal l hl; obtain ⟨l, rfl, hl'⟩ := cut (g 0) (pe placed _) (lines_emit _ placed _) hl; clear hl; have hl := hl'
    refine le1 fun all raw ⟨x, D, f, _, no⟩ => no fun D' a σ b new y => ?_
    have u := f.fix a b new (KL.oracleAt (width (c.next narrow)) n rows y)
    refine cold (hot_emit ..) (all _ _ fun e l => ?_) (ih _ (pe placed _) goal l hl) ((u.1.push (by nofun)).hides u.2 rfl)
    rw [KL.oracleAt, clip]; split; exacts [narrow_read e _, by simp]
  | @pick _ _ _ shape _ h0 _ _ g ih =>
    intro goal l hl; obtain ⟨l, rfl, hl'⟩ := cut (g 0) (pe placed _) (lines_emit _ placed _) hl; clear hl; have hl := hl'
    refine le1 fun ⟨y, z⟩ raw ⟨x, D, f, _, no⟩ => no fun D' a σ b new => ⟨y, ?_⟩
    have u := f.fix a b new (clip (tops shape) y)
    exact cold ((hot_emit ..).trans (by simpa using h0)) z (ih _ (pe placed _) goal l hl) ((u.1.push (by nofun)).hides u.2 rfl)
  | @query c ω o M how w m t n rows sealed next pos _ hw _ hM _ _ g ih =>
    intro goal l hl; obtain ⟨l, rfl, hl'⟩ := cut (g 0) (pe placed _) (lines_emit _ placed _) hl; clear hl; have hl := hl'
    have := ih (V.columns w m t n rows) (pe placed _) goal l hl
    erw [silent (hot_emit ..)] at this
    refine (Pr_mono fun raw ⟨x, D, f, ah, no⟩ => by_contra fun nb => no fun D' a σ b new => ⟨0, by_contra fun ne => ?_⟩).trans
      (this.trans (add_le_add_left (le_iSup (fun id => Tree.loss goal (next id _)) _) _))
    have u := f.fix a b new (V.columns w m t n rows); have v := (f.on a b).self
    refine nb ⟨_, _, (u.1.push (by nofun)).shows u.2 _, fun e => ah ((hot_emit ..).symm.trans e), ?_⟩
    rwa [Step.value, show σ o = w from hw _ v, show σ M = m from hM.2 _ v, Nat.sub_add_cancel pos.2.1] at ne
  | @define c ω vs body w next sc val g ih =>
    intro goal l hl; obtain ⟨l, rfl, hl'⟩ := cut g (pe placed _) (lines_emit _ placed _) hl; clear hl; have hl := hl'
    have := ih (pe placed _) goal l hl
    erw [silent (hot_emit ..)] at this
    refine (Pr_mono fun raw ⟨x, D, f, ah, no⟩ => by_contra fun nb => no fun D' a σ b new => ⟨0, by_contra fun ne => ?_⟩).trans this
    have u := f.fix a b new w
    refine nb ⟨_, _, (u.1.push ?_).shows u.2 _, fun e => ah ((hot_emit ..).symm.trans e), ?_⟩
    · rintro _ _ _ ⟨⟩; exact ⟨u.2.1.1, sc, u.2.2.trans (val _ u.1.self).symm⟩
    · rwa [Step.value, show bodyVal σ x.ρ vs [] body = w from val _ (f.on a b).self] at ne
  | @ghost c ω q w next _ told val g ih =>
    intro goal l hl; obtain ⟨l, rfl, hl'⟩ := cut g (pe placed _) (lines_emit _ placed _) hl; clear hl; have hl := hl'
    have := ih (pe placed _) goal l hl
    erw [silent (hot_emit ..)] at this
    refine (Pr_mono fun raw ⟨x, D, f, ah, no⟩ => by_contra fun nb => no fun D' a σ b new => ⟨0, by_contra fun ne => ?_⟩).trans this
    have u := f.fix a b new w
    refine nb ⟨_, _, (u.1.push (by nofun)).shows u.2 _, fun e => ah ((hot_emit ..).symm.trans e), ?_⟩
    have e := val _ (f.on a b).self; dsimp only [Point.on] at e
    rwa [ghost_value told, e] at ne
  | reveal s val _ ih =>
    exact fun goal l hl => (Pr_mono fun _ ⟨x, D, f, b⟩ => ⟨x, D, f.shows ⟨f.leaf _ (.inr s), f.hid ▸ val _ f.self⟩ _, b⟩).trans (ih _ placed goal l hl)
  | foretell _ g ih =>
    intro goal l hl
    rw [Tree.loss, if_pos (right.future _ _ ((g.later placed).foretold _ _ (update_self ..)))]; exact ih placed goal l hl
  | own _ val g ih =>
    refine fun goal l hl => (Pr_mono fun _ ⟨x, D, f, ah, no⟩ => ⟨x, D, f, ah, fun e => no (e.carry fun σ ρ a b k some => ?_)⟩).trans (ih placed _ l hl)
    obtain ⟨S, u, v⟩ := k some
    refine ⟨_, u, fun mine m => ⟨v _ m, ?_⟩⟩
    obtain ⟨y, hy, all, rfl⟩ := f.passing a b m
    exact (val y hy).1 (all _ ((g.later placed).checks _ Array.mem_push_self))
  | check _ val g ih =>
    intro goal l hl; rw [Tree.loss]; split; · exact ih placed goal l hl
    refine none fun _ ⟨x, D, f, _, no⟩ => no (Enforced.always.carry fun σ ρ a b _ ⟨_, m⟩ => ?_)
    obtain ⟨y, hy, all, -⟩ := f.passing a b m
    exact absurd ((val y hy).1 (all _ ((g.later placed).checks _ Array.mem_push_self))) ‹_›
  | @know _ _ P _ fact _ ih =>
    exact fun goal l hl => (em P).elim (fun p => (ih placed goal l hl).trans (add_le_add_left (given_le (by exact ⟨p, rfl⟩)) _))
      fun p => none fun _ ⟨x, D, f, _⟩ => p (fact _ f.self)
  | listed m g ih =>
    exact fun goal l hl => (Pr_mono fun _ ⟨x, D, f, b⟩ => ⟨x, D, f.shows (f.data _ (((g 0).later placed).data _ m)) _, b⟩).trans
      ((ih _ placed goal l hl).trans (add_le_add_left (given_le (by exact rfl)) _))
  | drawn _ g ih =>
    exact fun goal l hl => (Pr_mono fun _ ⟨x, D, f, b⟩ => ⟨x, D, f.shows (f.drawn _ (((g 0).later placed).drawn _ Array.mem_push_self)) _, b⟩).trans
      ((ih _ placed goal l hl).trans (add_le_add_left (given_le (by exact rfl)) _))
  | @made c ω n k how y next s _ _ val g ih =>
    intro goal l hl
    have := ih placed goal l hl
    have far := g.later placed
    generalize hd : Script.mk .. = d at this far
    have size : d.tosses.size = c.tosses.size := by simp [← hd]
    have same : d.last.runs = c.last.runs ∧ d.last.risks = c.last.risks := by
      rw [Script.last, size, ← hd]; dsimp only; rw [get_modify]; split <;> exact ⟨rfl, rfl⟩
    have hot : d.hot = c.hot := by rw [← hd]; rfl
    rw [show d.toCome T = c.toCome T by simp only [toCome, size, same, hot]] at this
    refine (Pr_mono fun _ ⟨x, D, f, b⟩ => ⟨x, D, ?_, by simpa only [size, same, hot] using b⟩).trans this
    have lt := f.coin _ _ s
    obtain ⟨z, hz, -, -, e⟩ := right.tosses k.1 (lt.trans_le (size ▸ far.size))
    have u := f.made _ lt z hz (c.next, k.2, how) (e ▸ (far.toss _ (size ▸ lt)).2.2 _ (by rw [← hd]; dsimp only; rw [get_modify, if_pos ⟨rfl, lt⟩]; simp))
    rw [size, show d.steps = c.steps by rw [← hd]; rfl]
    exact f.and (fun p q => (q.1 _ u.1.1 u.1.2).1.trans (u.2.trans (congrArg (how.val _ ·) (val _ f.self)))) (by simpa using u.1) (by simp)
  | @draw c ω work next _ g ih =>
    intro goal l hl; obtain ⟨l, rfl, hl'⟩ := cut g (pe placed _) (lines_emit _ placed _) hl; clear hl; have hl := hl'
    have := ih (pe placed _) goal l hl
    obtain ⟨z, hz, -⟩ := right.tosses c.tosses.size (Array.size_push (xs := c.tosses) _ ▸ (g.later (pe placed _)).size :)
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hz
    generalize hd : Script.mk .. = d at this
    have size : d.tosses.size = c.tosses.size + 1 := by simp [← hd]
    have new : d.last = { work } := by rw [Script.last, size, ← hd]; simp
    have hot : d.hot = true := by rw [← hd]; exact hot_emit c .draw
    refine le1 fun zero raw ⟨x, D, f, _, no⟩ => no ?_
    rw [List.drop_eq_getElem_cons lt]
    intro D' a σ b _ apart fresh
    simp only [zero, toCome, size, new, hot, zero_add, if_true, Nat.add_sub_cancel, getElem!_pos T c.tosses.size lt] at this
    refine (Pr_mono fun raw ne => ⟨⟨make Setting.ground raw T[c.tosses.size].made.toList σ, drawAt x.ρ c.tosses.size (coinsOf prime raw),
      fun k => if k.1 = c.tosses.size then raw k.2 else x.raw k, x.e, make Setting.ground raw T[c.tosses.size].made.toList σ⟩, _, ?_, ?_, by rw [size]; exact ne⟩).trans this
    · rw [size, show d.steps = c.steps.push .draw by rw [← hd]; rfl]
      refine (f.move (a.trans Set.subset_union_left) (fun i m => (make_old fun n => fresh i n (a m)).trans (b m)) (Nat.le_succ _)
        (fun k m => ⟨if_neg m.ne, if_neg m.ne⟩) (fun k m => ?_) fun t u v y hy q m => ?_).push (by nofun)
      · split; exacts [rfl, f.coins k (by omega)]
      · obtain rfl : t = c.tosses.size := by omega
        cases hz.symm.trans hy
        have m' := List.mem_map_of_mem (f := (·.1)) (Array.mem_toList_iff.2 m)
        exact ⟨⟨.inr m', fun o => fresh _ m' (a (f.own _ o))⟩, (make_new apart (Array.mem_toList_iff.2 m)).trans (by simp)⟩
    · simp [size, new]
  | @strings c ω n use risk next hot some _ _ _ g ih =>
    intro goal l hl
    have far := (g 0).later placed
    have pos : c.tosses.size - 1 < c.tosses.size := by have := Array.size_pos_iff.2 some; omega
    have size : (c.run n use risk).tosses.size = c.tosses.size := by simp [Script.run]
    have new : (c.run n use risk).tosses[c.tosses.size - 1]! = { c.last with runs := c.last.runs.push (n, use), risks := c.last.risks.push risk } := by
      rw [Script.run]; dsimp only; rw [get_modify, if_pos ⟨rfl, pos⟩]; rfl
    obtain ⟨z, hz, u, v, -⟩ := right.tosses _ (pos.trans_le (size ▸ far.size))
    obtain ⟨⟨ns, e⟩, ⟨rs, e'⟩, -⟩ := (far.toss _ (size ▸ pos)).imp_left (·.trans u)
    rw [← v, new] at e'; rw [new] at e
    have hz : T[c.tosses.size - 1]! = z := by simp [hz.out]
    have a : c.toCome T = (n :: ns, risk + rs.sum) := by
      simp only [toCome, hot, hz, ← e, ← e', if_true]; simp [Toss.counts]
    have a' : (c.run n use risk).toCome T = (ns, rs.sum) := by
      simp only [toCome, show (c.run n use risk).hot = true from hot, Script.last, size, new, hz, ← e, ← e', if_true]; simp [Toss.counts, List.drop_append, List.drop_of_length_le]
    simp only [a'] at ih
    rw [a, Tree.loss, up_add, ← add_assoc]
    refine (Pr_mono (E' := fun raw => Bad last result T goal _ _ l fun i => raw (i + 1)) fun raw ⟨x, D, f, ah, no⟩ =>
      ⟨x, D, size ▸ f.and (p := fun _ _ ρ r => r _ = raw 0 ∧ ρ _ = coinOf prime ∘ raw 0) (fun p q => have := q.2.1 (_, c.last.runs.size) pos
        ⟨this.2.trans (ah hot 0), this.1.trans (ah hot 0 ▸ f.coins _ pos)⟩) (new := [.coin (c.tosses.size - 1, c.last.runs.size) n]) (by simp) (by simpa using pos),
        fun _ i => by dsimp only; rw [Script.last, size, new, ← ah hot]; simp [add_assoc, add_comm], size ▸ no⟩).trans ?_
    rw [Pr_meanOf, meanOf_cons n ns fun y raw => if Bad last result T goal _ (ω.and _ fun _ _ ρ r => r _ = y ∧ ρ _ = coinOf prime ∘ y) l raw then 1 else 0]
    refine le_trans (mean_le fun y => le_trans (by rw [Pr_meanOf, size]) (ih (rawOf [n] y 0) placed goal l hl)) ?_
    rw [mean_plus, mean_fixed]; exact add_le_add_left le_tsub_add _
  | @index c ω ω₀ n len rows body v kinds next em le defs pos val g ih =>
    intro goal l hl
    have p : Placed { c with steps := #[], indexSteps := c.steps.push (.define indexRows [⟨len - 1, 0⟩, ⟨rows - 1, 1⟩] body), kinds, positions := n } := by
      simp [Placed, em]
    obtain ⟨l, rfl, hl'⟩ := cut (g 0 0) p (lines_index _ em.2.1 em.2.2.2.2) hl; clear hl; have hl := hl'
    have far := ((g 0 0).later p).kinds (by simp)
    have := ih (coded n len rows (Setting.start 0) v (Setting.start indexErrors)) (coded 2 len rows (Setting.start indexZ) v 0) p goal l hl
    rw [show c.toCome T = ([], 0) by simp [toCome, Script.cold defs]]
    refine (Pr_mono fun raw ⟨x, D, f, _, no⟩ => by_contra fun nb => no fun D₁ a₁ σ₁ b₁ n₁ => ⟨0, fun D₂ a₂ σ₂ b₂ n₂ => ⟨0, fun D₃ a₃ σ₃ b₃ n₃ => ⟨0, by_contra fun ne => ?_⟩⟩⟩).trans
      (this.trans (add_le_add_left (le_trans (by exact given_le rfl) (given_le (by exact ⟨rfl, (show last.kinds = kinds from far.2) ▸ right.kinds.1,
        (right.kinds.2 _ _ _ (by rw [far.1]; exact Array.back?_push ..)).trans (Nat.sub_add_cancel pos.2.2.1)⟩))) _))
    have u₂ := fun v => (f.fix a₁ b₁ n₁ _).1.fix a₂ b₂ n₂ v; have u₃ := fun v => (u₂ _).1.fix a₃ b₃ n₃ v
    have w₂ := (f.fix a₁ b₁ n₁ _).1.on a₂ b₂; have w₃ := (u₂ _).1.on a₃ b₃
    replace u₃ := u₃ (bodyVal σ₃ x.ρ [⟨1, 0⟩, ⟨rows - 1, 1⟩] [] [Public.encoding indexZ ⟨len - 1, 2⟩ ⟨1, 0⟩ ⟨rows - 1, 1⟩]); replace u₂ := u₂ 0
    have st {D x} (f : PointFits last T c.tosses.size c.steps ω D x) i m := (f.start i (.inr (.inr ⟨by simp [far.1], m⟩))).2
    have r₂ : σ₂ indexRows = v := (b₂ (.inl rfl)).trans ((update_self ..).trans (val.2 _ (f.on a₁ b₁).self))
    have r₃ : σ₃ indexRows = v := (b₃ (.inr (a₂ (.inl rfl)))).trans ((update_of_ne (by decide) ..).trans r₂)
    refine nb ⟨_, _, PointFits.and { u₃.1 with
      has y m := le.1.2.1 y (u₃.1.has y m), leaf i m := u₃.1.leaf i (m.imp (le.1.2.2.1 _) (le.1.2.2.1 _))
      coin k n m := u₃.1.coin k n (le.1.2.2.1 _ m), defined := by simp } (fun y q => ⟨?_, ?_⟩) (by simpa using u₃.2.1.2) (by simp), nofun, ne⟩
    · refine (q.1 _ (.inr (a₃ (.inl rfl))) u₂.2.1.2).2.trans ((update_of_ne (show indexWord ≠ indexAns by decide) 0 σ₃).trans ((b₃ (.inl rfl)).trans ((update_self indexWord _ σ₂).trans ?_)))
      rw [← r₂, ← st w₂ indexErrors (by simp), ← (w₂.start 0 (.inl Setting.dom.1)).2]
      exact coded_eq pos.2.1 fun _ _ => by simp [leaf, Point.on]
    · refine (q.1 _ (.inl rfl) u₃.2.1.2).1.trans (u₃.2.2.trans ?_)
      rw [← r₃, ← st w₃ indexZ (by simp)]
      exact coded_eq (n := 2) pos.2.1 fun _ _ => rfl
  | @handOver c ω X ids more o next em _ h0 ins hm ho g ih =>
    intro goal l hl
    have p : Placed { c.named with delegated := some (c.steps.size, X), record.ahead := c.record.said } := by rintro _ ⟨⟩; rfl
    obtain ⟨l, rfl, hl'⟩ := cut (g 0) p (lines_handOver _ em) hl; clear hl; have hl := hl'
    have far := ((g 0).later p).delegated _ rfl
    have law := right.law _ far.1
    have h0 : c.hot = false := by simpa using h0
    rw [show c.toCome T = ([], 0) by simp [toCome, h0]]
    by_cases bad : Bad last result T goal c ω ([Step.define X.inputs.head! inputs.1 inputs.2] ++ l) 0; swap
    · exact none fun raw ⟨x, D, f, _, no⟩ => bad ⟨x, D, f, by simp [h0], no⟩
    obtain ⟨x, D, f, -, no⟩ := bad
    simp only [ins, List.head!_cons] at no law ⊢
    by_contra big
    refine no fun D' a σ b new => ⟨0, by_contra fun ne => big ?_⟩
    have u := f.fix a b new (bodyVal σ x.ρ inputs.1 [] inputs.2)
    have := ih (bodyVal σ x.ρ inputs.1 [] inputs.2) p goal l hl
    rw [show toCome T { c.named with delegated := some (c.steps.size, X), record.ahead := c.record.said } = ([], 0) from if_neg (Bool.eq_false_iff.1 h0)] at this
    refine (Pr_mono fun _ _ => ⟨_, _, u.1.shows u.2 _, fun e => absurd e (Bool.eq_false_iff.1 h0), ne⟩).trans
      (this.trans (add_le_add_left (given_le ?_) _))
    refine law.2.imp_right fun k => ?_
    have := k _ x.ρ (fun q m => (u.1.data q m).2) fun id vs body m => (List.mem_append.1 m).elim
      (fun m => (u.1.defined id vs body (by obtain ⟨_, e⟩ := far.2; simpa [← e, named] using m)).2.2.2) fun m => by
        cases List.mem_singleton.1 m
        exact u.2.2.trans (congrArg _ (funext fun _ => sumT_congr _ (fun i m => (update_of_ne (by rintro rfl; exact law.1 m) ..).symm) (fun _ _ => rfl) fun _ _ _ _ => rfl))
    rw [List.map_cons, u.2.2, ho.2 _ u.1.self] at this
    convert this
    have m := u.1.self
    clear * - hm m
    induction hm with
    | nil => rfl
    | cons u _ ih => exact congrArg₂ _ (u.2 _ m).symm ih
/-- **Adequacy.** -/
theorem Plays.enforced (right : Right last T inputs) {c t goal ρ} (h : Plays last result c .bare t)
    (empty : c.steps = #[] ∧ c.tosses = #[] ∧ c.indexSteps = #[] ∧ c.delegated = none) (sound : t.Sound goal) (start : Public last D σ) :
    Enforced Setting.ground (Reached last result goal) (last.lines inputs) T 0 D σ ρ := by
  have cold : c.hot = false := by simp [hot, empty]
  have := h.bad right (by simp [Placed, empty]) goal (last.lines inputs) (by simp [lines, front, empty])
  rw [sound, toCome] at this; simp only [cold] at this
  by_contra no
  exact Pr_none this ⟨⟨σ, ρ, 0, 0, σ⟩, D, by simpa [empty] using PointFits.bare start rfl, by simp [cold], by simpa [empty] using no⟩
end Readable.Direct
