-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the honest prover knows of the binary claim. -/
import Direct.BinaryState
import Direct.BinaryRootHonest
import Direct.HonestCommit
import Direct.HonestMasks
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable
open KL hiding State
open Finset Direct
variable [Setting]
local notation "c" => Setting.parameters.cards
/-- x has the bits of the elements v on (card, i). -/
def Direct.Ledger.Spells (L : Ledger) (x : SecretV) (v : Hid → ℕ → ℕ → E) : Prop := L.Has x fun h l => bitsOfE (v h l[0]! l[1]!) l[2]!
/-- Settled, but for random words under this key. -/
def Direct.Ledger.SettledWords {α} (L : Ledger) (key : ℕ) (v : Hid → α) : Prop :=
  ∀ h h', L.Same h h' → (∀ i, h.tape (maskCell true key i) = h'.tape (maskCell true key i)) → v h = v h'
/-- Sheets are held no less, and held ones keep their random words. -/
def Oracles.V.Holding (o : Oracles.V) (L : Ledger) (o' : Oracles.V) (L' : Ledger) : Prop := ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, ∀ y' ∈ o'.sheets[i]?,
  y.held + o'.bounds i ≤ y'.held + o.bounds i ∧ (o.bounds i < y.held → ∀ j, L'.barred (maskCell true y.all.key j) → L.barred (maskCell true y.all.key j))
theorem Oracles.V.Frame.holding {o o' : Oracles.V} {L s' L'} (f : o.Frame L o' s' L') : o.Holding L o' L' :=
  fun i y m y' m' => ⟨(f i y m y' m').2.1.ge, fun u => (f i y m y' m').2.2 u true⟩
theorem Direct.Ledger.KnowsRoot.later {L L' : Ledger} {x} (k : L.KnowsRoot x) (g : L.Grown L') : L'.KnowsRoot x ∧ ∀ h, L'.mind.under h x = L.mind.under h x :=
  let ⟨_, m, _⟩ := k; ⟨(k.grown g).1, fun _ => by unfold Mind.under; rw [g.old _ (.inl (Option.isSome_of_mem m))]⟩
namespace Binary.V
variable (b : Binary.V) (Ω : Hid → Hashes) (o : Oracles.V) (s : State) (L : Ledger)
def holds (i : ℕ) : ℕ := b.held.countP (·.number = i)
/-- Unused masks for K messages, in a held sheet. -/
def Fresh (K : ℕ) (m : ℕ × ℕ) : Prop := ∃ x ∈ b.spelled[m.1]?.map (·.bits), let n := x.shape[1]!
  (m.1 < 2 ^ 20 ∧ m.2 + 27 * K ≤ c * n ∧ c * n < 2 ^ 40) ∧ L.Spells x (fun h card i => h.maskE x.key m.1 (n * card + i)) ∧
  (∃ i : ℕ, ∃ y ∈ o.sheets[i]?, y.all.key = x.key ∧ 0 < b.holds i) ∧ ∀ t < 27 * K, ∀ j ≤ 1, ¬L.barred (maskWord x.key m.1 (m.2 + t) j)
def _root_.Readable.Direct.Ahead (K : ℕ) (m m' : ℕ × ℕ) : Prop := m.1 ≠ m'.1 ∨ m.2 + 27 * K ≤ m'.2
/-- **The invariant.** -/
structure Sure : Prop extends b.Shaped s where
  (known : ∀ x ∈ b.roots, L.KnowsRoot x) (laid : ∀ h, b.Laid (Ω h) (L.mind.under h))
  spelt : ∀ x ∈ b.spelled.toList.map (·.bits), (∃ n, x.shape = [c, n, 128]) ∧ ∃ v, L.Spells x v ∧ L.SettledWords x.key v
  odd : ∀ q ∈ b.parities, q.1.shape = [c, 128 / c, 1] ∧ ∃ v, L.Settled v ∧ L.Has q.1 v
  (masks : ∀ m ∈ b.masks, b.Fresh o L 2 m) (ahead : b.masks.Pairwise (Ahead 2))
  held : ∀ i : ℕ, b.holds i = 0 ∨ ∃ y ∈ o.sheets[i]?, o.bounds i + b.holds i ≤ y.held
def worthAt (h : Hid) (μ : Meanings) : E := b.worth μ (Ω h) (L.mind.under h)
/-- **The claim of this layer** in the state h. -/
def Owes (h : Hid) (μ : Meanings) : Prop := b.worthAt Ω L h μ = 0 ∧ b.Bits μ False
/-- A step on B. -/
structure Goes (b' : Binary.V) (Ω' : Hid → Hashes) (o' : Oracles.V) (s' : State) (L' : Ledger) : Prop where
  (below : o'.Sure s' L') (after : o.After s L o' s' L') (sure : b'.Sure Ω' o' s' L') (later : ∀ h, b.Later (Ω h) b' (Ω' h))
  frame : ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, ∀ y' ∈ o'.sheets[i]?, y'.held + o.bounds i + b.holds i = y.held + o'.bounds i + b'.holds i ∧
    (¬s'.Fixed y.all.key → ∀ lo hi, hi ≤ y.size → L.mind.Blank y.all.key lo hi → L'.mind.Blank y.all.key lo hi)
/-- A step that keeps both claims, with riders in E. -/
structure Carries (R : Hid → E) (b' : Binary.V) (Ω' : Hid → Hashes) (o' : Oracles.V) (s' : State) (L' : Ledger) (R' : Hid → E) : Prop
    extends b.Goes Ω o s L b' Ω' o' s' L' where
  parities : b'.parities = b.parities
  keeps : ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → (∀ r, o.Holds μ s r → o'.Holds μ s' r) ∧ b'.worthAt Ω' L' h μ + R' h = b.worthAt Ω L h μ + R h

variable {b Ω o s L} {b' b'' : Binary.V} {Ω' Ω'' : Hid → Hashes} {o' o'' : Oracles.V} {s' s'' : State} {L' L'' : Ledger} {R R' R'' : Hid → E} {K m}
theorem Goes.trans (f : b.Goes Ω o s L b' Ω' o' s' L') (g : b'.Goes Ω' o' s' L' b'' Ω'' o'' s'' L'') : b.Goes Ω o s L b'' Ω'' o'' s'' L'' :=
  ⟨g.below, after_trans f.after g.after, g.sure, fun h => (f.later h).trans (g.later h), fun i y m y'' m'' => by
    obtain ⟨y', m', e, le⟩ := f.after.sheets i y m
    obtain ⟨f1, f2⟩ := f.frame i y m y' m'; obtain ⟨g1, g2⟩ := g.frame i y' m' y'' m''
    rw [e] at g2
    exact ⟨by omega, fun n lo hi u w => g2 n lo hi (u.trans le) (f2 (mt (g.after.fixed _) n) lo hi u w)⟩⟩
theorem Carries.trans (f : b.Carries Ω o s L R b' Ω' o' s' L' R') (g : b'.Carries Ω' o' s' L' R' b'' Ω'' o'' s'' L'' R'') :
    b.Carries Ω o s L R b'' Ω'' o'' s'' L'' R'' := ⟨f.toGoes.trans g.toGoes, g.parities.trans f.parities, fun h D μ a v =>
  have x := f.keeps h D μ (g.after.allows h D μ a).1 (g.after.le.good h ⟨a.path, v⟩).2; have y := g.keeps h D μ a v
  ⟨fun r z => y.1 r (x.1 r z), y.2.trans x.2⟩⟩
theorem Carries.owes (f : b.Carries Ω o s L 0 b' Ω' o' s' L' 0) {h} {D : Decoding} {μ} (a : L'.Allows h D μ) (v : L'.valid h) (r) :
    o.Holds μ s r ∧ b.Owes Ω L h μ → o'.Holds μ s' r ∧ b'.Owes Ω' L' h μ := fun ⟨x, y, z⟩ =>
  ⟨(f.keeps h D μ a v).1 r x, by simpa [y] using (f.keeps h D μ a v).2, fun q m => z.1 q (f.parities ▸ m), nofun⟩
theorem Carries.riders {S S'} (f : b.Carries Ω o s L R b' Ω' o' s' L' R') (e : ∀ h (D : Decoding) μ, L'.Allows h D μ → S' h + R h = S h + R' h) :
    b.Carries Ω o s L S b' Ω' o' s' L' S' := { f with keeps h D μ a v := (f.keeps h D μ a v).imp_right fun x => by linear_combination x + e h D μ a }
theorem Fresh.mono (f : b.Fresh o L K m) (a : o.After s L o' s' L') (free : ∀ x ∈ b.spelled[m.1]?.map (·.bits), m.1 < 2 ^ 20 → m.2 + 27 * K < 2 ^ 40 →
    ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, y.all.key = x.key → 0 < b.holds i → ∀ t < 27 * K, ∀ j ≤ 1, L'.barred (maskWord x.key m.1 (m.2 + t) j) →
      L.barred (maskWord x.key m.1 (m.2 + t) j)) : b.Fresh o' L' K m :=
  let ⟨x, e, f1, f2, ⟨i, y, u, k, p⟩, f4⟩ := f; let ⟨y', u', w, _⟩ := a.sheets i y u
  ⟨x, e, f1, f2.after a, ⟨i, y', u', w ▸ k, p⟩, fun t v j z => mt (free x e f1.1 (by omega) i y u k p t v j z) (f4 t v j z)⟩
theorem Fresh.holding (f : b.Fresh o L K m) (ok : b.Sure Ω o s L) (a : o.After s L o' s' L') (g : o.Holding L o' L') : b.Fresh o' L' K m :=
  f.mono a fun x _ _ _ i y u k p t _ j _ => by
    obtain ⟨y', u', -⟩ := a.sheets i y u; obtain ⟨_, v, le⟩ := (ok.held i).resolve_left p.ne'; cases u.symm.trans v
    exact k ▸ (g i y u y' u').2 (by omega) _
theorem worthAt_congr (e : ∀ x ∈ b.roots, ∀ h, L'.mind.under h x = L.mind.under h x) (h μ) : b.worthAt Ω L' h μ = b.worthAt Ω L h μ := by
  unfold worthAt worth BinaryRoot.V.islandsWorth; rw [List.map_congr_left fun x m => by rw [e x m h]]
/-- All but the masks and the holds. -/
theorem Sure.grown (ok : b.Sure Ω o s L) (below : o'.Sure s' L') (a : o.After s L o' s' L') (masks : ∀ m ∈ b.masks, b.Fresh o' L' 2 m)
    (held : ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, ∀ y' ∈ o'.sheets[i]?, y.held + o'.bounds i ≤ y'.held + o.bounds i) :
    b.Sure Ω o' s' L' ∧ ∀ h μ, b.worthAt Ω L' h μ = b.worthAt Ω L h μ :=
  have g x m := (ok.known x m).later (a.grown below)
  ⟨⟨ok.mono fun k _ => a.fixed k, fun x m => (g x m).1, fun h x m t u => (g x m).2 h ▸ ok.laid h x m t u,
    fun x m => (ok.spelt x m).imp_right (.imp fun _ v => ⟨v.1.after a, fun h h' e => v.2 h h' (a.le.same h h' e)⟩),
    fun q m => (ok.odd q m).imp_right (.imp fun _ v => ⟨v.1.mono a.le, v.2.after a⟩), masks, ok.ahead, fun i => (ok.held i).imp_right fun ⟨y, u, le⟩ =>
      let ⟨y', u', _⟩ := a.sheets i y u; ⟨y', u', by have := held i y u y' u'; omega⟩⟩, worthAt_congr fun x m => (g x m).2⟩
/-- **Steps of other layers** keep the invariant and the claim. -/
theorem Sure.stable (ok : b.Sure Ω o s L) (below : o'.Sure s' L') (a : o.After s L o' s' L') (g : o.Holding L o' L') :
    b.Sure Ω o' s' L' ∧ ∀ h μ, b.Owes Ω L' h μ ↔ b.Owes Ω L h μ :=
  (ok.grown below a (fun m u => (ok.masks m u).holding ok a g) fun i y u y' u' => (g i y u y' u').1).imp_right fun e h μ => by rw [Owes, e]; rfl
theorem Sure.goes (ok : b.Sure Ω o s L) (below : o'.Sure s' L') (a : o.After s L o' s' L') (f : o.Frame L o' s' L') : b.Goes Ω o s L b Ω o' s' L' :=
  ⟨below, a, (ok.stable below a f.holding).1, fun _ => .refl, fun i y u y' u' => ⟨by rw [(f i y u y' u').2.1], (f i y u y' u').1⟩⟩
theorem Sure.carries (ok : b.Sure Ω o s L) (below : o'.Sure s' L') (a : o.After s L o' s' L') (f : o.Frame L o' s' L')
    (keeps : ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → ∀ r, o.Holds μ s r → o'.Holds μ s' r) (R) : b.Carries Ω o s L R b Ω o' s' L' R :=
  ⟨ok.goes below a f, rfl, fun h D μ u v => ⟨keeps h D μ u v, by
    rw [worthAt_congr fun x m => ((ok.known x m).later (a.grown below)).2]⟩⟩
/-- B's own state changes. -/
theorem Sure.changes (below : o.Sure s L) (ok : b'.Sure Ω' o s L) (later : ∀ h, b.Later (Ω h) b' (Ω' h)) (held : b'.held = b.held) : b.Goes Ω o s L b' Ω' o s L :=
  ⟨below, after_refl.1, ok, later, fun i y u y' u' => by cases u.symm.trans u'; exact ⟨by rw [holds, holds, held], fun _ _ _ _ => id⟩⟩
theorem Sure.of_empty (e : Binary.empty.V b) (masks : b.masks = []) (held : b.held = []) : b.Sure Ω o s L ∧ ∀ h μ, b.Owes Ω L h μ := by
  simp only [Binary.empty.V, decide_eq_true_eq, List.isEmpty_iff, Array.isEmpty_iff] at e
  refine ⟨?_, by simp [Owes, worthAt, worth, onBits, termsWorth, Bits, e]⟩
  constructor; constructor; all_goals simp [e, masks, held, holds, Laid]
end Binary.V
/-- **The form of an honest lemma on B.** -/
def Direct.ServesB (A : Aim) {β} (m : BV β) (b : Binary.V) (Ω : Hid → Hashes) (q : QueryState.V) (o : Oracles.V) (s : State) (L : Ledger)
    (facts : β → Binary.V → (Hid → Hashes) → Oracles.V → State → Ledger → Prop) (needs : [Decoding] → β → Hid → Meanings → Prop := fun _ _ _ => True) : Prop :=
  ∀ i, o.Sure s L → b.Sure Ω o s L → hp A m (b, q, i, o, s) L fun x p L' => ∃ b' Ω' o' s', p = (b', q, i, o', s') ∧ b.Goes Ω o s L b' Ω' o' s' L' ∧
    facts x b' Ω' o' s' L' ∧ ∀ h (D : Decoding) μ, L'.Allows h D μ → L'.valid h → needs x h μ → ∀ r,
      o.Holds μ s r ∧ b.Owes Ω L h μ → o'.Holds μ s' r ∧ b'.Owes Ω' L' h μ
end Readable
