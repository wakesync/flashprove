-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The monad of G's claim, and what a transcript means in it. -/
import Third.World
noncomputable section
open scoped Classical
namespace Readable.Direct.Thd
open KL Function
variable [Setting] {β : Type}
structure State where
  (known : F) (terms : ℕ × ℕ →₀ (Values → F)) (count work : ℕ) (unread : Option ℕ) (opened : Bool) (pending : List ℕ)
def State.outer (s : State) : Direct.State := { s with known := 0, terms := 0 }
def State.with (s : State) (t : Direct.State) : State := { s with count := t.count, unread := t.unread, opened := t.opened, pending := t.pending }
def V (β : Type) := (β → State → Tree) → State → Tree
instance : Monad V where
  pure b k := k b
  bind m f k := m fun a => f a k
abbrev Mind := Registers F
def ArrV.stored (a : ArrV) : LeafV := ⟨⟨a.shape, clip (tops a.shape) a⟩, none, pairsOf a.shape a⟩
def number (c : F) : LeafV := ArrV.stored ⟨[], onNone c⟩
def inPairs : CoverV → CoverV | .masked => .late (Setting.start 0) | c => c
namespace V
def fail : V β := fun _ _ => .fail
def choice : V (List ℕ) := fun k s => .any (k · s)
def require (b : Prop) : V Unit := fun k s => if b then k () s else .fail
def fresh : V ℕ := fun k s => .any fun l => if s.count ≤ l.sum ∧ l.sum < 2 ^ 40 then k l.sum { s with count := l.sum + 1 } else .fail
def send (shape : List ℕ) (_narrow : Bool) (cover : CoverV) : V LeafV := fun k s => if 0 ∈ shape then .fail else
  .send (shape ++ [2]) true false (inPairs cover) fun _ x =>
    k (.of { shape, entry := x }) { s with unread := none }
def fixedArray (shape : List ℕ) (fact : Direct.Values → Prop) : V LeafV := fun k s => .given fact fun x => k (.of { shape, entry := x }) s
def given (shape : List ℕ) (x : Main.Given) : V LeafV := fixedArray shape (· = listed shape x)
/-- Steps of the prover alone, on all registers and on those over G. -/
def think (f : Direct.Mind → Direct.Mind) : V Unit := fun k s => .ghost f (k () s)
def ghost (f : Mind → Mind) : V Unit := think fun m => { m with third := f m.third }
def toss : V Unit := fun k s => .toss (k () { s with unread := none, opened := false })
def newWork (bits : ℕ) : V Unit := fun k s => .toss (k () { s with unread := bits, opened := false })
def work (bits : ℕ) (pastOpenings : Bool) : V Unit := fun k s =>
  if s.unread.any (bits ≤ ·) && (pastOpenings || !s.opened) then k () s else newWork bits k s
def strings (n : ℕ) (risk : ℚ≥0) : V CoinV := fun k s =>
  if 0 < n ∧ n ≤ 2 ^ 60 then .strings n (2 * risk) fun x => k { size := n, raw := x } s else .fail
def coins (n : ℕ) (risk : ℚ≥0) : V CoinV := fun k s => (choice >>= fun pause =>
  (if pause = [] then work s.work false else newWork s.work) >>= fun _ => strings n risk) k s
def define (a : ArrV) : V LeafV := pure a.stored
def addKnown (c : F) : V Unit := fun k s => k () { s with known := s.known + c }
def fixed (x : SecretV) : V Unit := fun k s => if x.key ∈ s.pending then .fail else k () { s with count := max s.count (x.key / 2 + 1) }
def claim (x : SecretV) (w : Values → F) (power : ℕ) (_upTo := x.stop) : V Unit := fixed x >>= fun _ k s =>
  k () { s with terms := s.terms + .single (x.key, power) fun y => w (x.entry y) }
def weightsOn (x : SecretV) (shape : List ℕ) (power : ℕ) : V ArrV := fun k s =>
  k ⟨shape, fun l => s.terms (x.key, power) (sameAll l)⟩ { s with terms := s.terms.erase (x.key, power) }
def absorb : V LeafV := fun k s => k (number s.known) s
def noTermsLeft : V Unit := fun k s => if s.terms = 0 then k () s else .fail
def divideBy (c : F) : V F := pure (c ^ (2 ^ 127 - 2))
end V

/-- The transcript without G's claim. -/
def outer (s : Transcript) : Transcript :=
  { s with late := none, modulus := none, known := #[], terms := {}, reached := {}, work := Setting.parameters.work }
def Sums (ω : World) (ws : List ((List Ix → Ex) → Ex)) (w : Values → F) : Prop := ∃ l, den ω ws l ∧ ∀ y, (l.map (· y)).sum = w y
abbrev Parked.V := Gf × (ℕ × ℕ →₀ ((List ℕ → Gf) → Gf))
instance : Sem Chain.Parked Parked.V := ⟨fun ω a b => (∃ l, den ω a.known.toList l ∧ l.sum = b.1) ∧ ∀ k, Sums ω (a.terms.getD k #[]).toList (b.2 k),
  fun le => .imp (.imp fun _ => .imp_left (Sem.mono le)) fun h k => (h k).imp fun _ => .imp_left (Sem.mono le)⟩
def InThird (s : Transcript) : Prop := s.late = some { q := domain, third := true } ∧ s.modulus = some ⟨2, []⟩
structure Inner (ω : World) (s : Transcript) (st : State) : Prop where
  (late : InThird s) (work : s.work = st.work)
  known : ∃ l, den ω s.known.toList l ∧ l.sum = st.known
  terms : ∀ k, Sums ω (s.terms.getD k #[]).toList (st.terms k)
def Means (ω : World) (s : Transcript) (st : State) : Prop := Direct.Means ω (outer s) st.outer ∧ Inner ω s st
def Acts {α} [Sem α β] (ω : World) (m : P α) (v : V β) : Prop :=
  ∀ ω', ω ≤ ω' → ∀ s st a s' k last result, Means ω' s st → m s = .ok a s' →
    (∀ ω'', ω' ≤ ω'' → ∀ b st', den ω'' a b → Means ω'' s' st' → Acted last result s'.script ω'' (k b st')) →
    Acted last result s.script ω' (v k st)
instance : MonadSem P V where
  sem _ _ := ⟨Acts, fun h g _ h' => g _ (h.trans h')⟩
  pure h ω' le s st a s' k _ _ means run go := by cases run; exact go _ le_rfl _ _ (Sem.mono le h) means
  bind {_ _ _ _ _ _ _ x _ f _} h g ω' le s st a s' k _ _ means run go := let ⟨_, _, e, run⟩ := ok_bind.1 run
    h _ le _ _ _ _ _ _ _ means e fun _ le' _ _ d m => g _ (le.trans le') _ _ d _ le_rfl _ _ _ _ _ _ _ m run fun _ l => go _ (le'.trans l)
instance : MonadSem W V where
  sem _ _ := ⟨fun ω m => Acts ω (monadLift m), fun h g _ h' => g _ (h.trans h')⟩
  pure h := MonadSem.pure (m := P) h
  bind h g := MonadSem.bind (m := P) h g
instance : LawfulMonad V := .mk' _ (fun _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl
end Readable.Direct.Thd
