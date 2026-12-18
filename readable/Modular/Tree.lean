-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The monad of a late claim, and what a transcript means in it. -/
import Modular.World
import Protocol.Floats.Field
noncomputable section
open scoped Classical
namespace Readable.Direct.Mod
open KL Function
variable [Setting] {β : Type}
/-- aged are the terms from before the last sum-check, with what they have gained; gains are the factors since each. -/
structure State where
  known : F
  (terms aged : ℕ × ℕ →₀ (Values → F))
  gains : List LeafV
  count : ℕ
  (unread : Option ℕ) (opened : Bool) (pending : List ℕ)
def State.outer (s : State) : Direct.State := { s with known := 0, terms := 0 }
def State.with (s : State) (t : Direct.State) : State := { s with count := t.count, unread := t.unread, opened := t.opened, pending := t.pending }
def V (β : Type) := (β → State → Tree) → State → Tree
instance : Monad V where
  pure b k := k b
  bind m f k := m fun a => f a k
abbrev Mind := Registers F
def lateParameters : Parameters := { Setting.parameters with work := Setting.parameters.work + 2 }
/-- An array of residues. -/
def ArrV.residue (a : ArrV) : LeafV := ⟨⟨a.shape, clip (tops a.shape) a⟩, none, fun l => (clip (tops a.shape) a l).val⟩
def number (c : F) : LeafV := ArrV.residue ⟨[], onNone c⟩
/-- A sum-check multiplies all terms by c. -/
def State.scale (s : State) (c : F) : State :=
  { s with known := c * s.known, terms := 0, aged := c • (s.aged + s.terms), gains := s.gains.map (number <| c * · []) ++ [number c] }
def State.since (s : State) (k : ℕ) : F := s.gains[k]?.elim 1 (· [])
namespace V
def fail : V β := fun _ _ => .fail
def choice : V (List ℕ) := fun k s => .any (k · s)
def require (b : Prop) : V Unit := fun k s => if b then k () s else .fail
def fresh : V ℕ := fun k s => .any fun l => if s.count ≤ l.sum ∧ l.sum < 2 ^ 40 then k l.sum { s with count := l.sum + 1 } else .fail
def send (shape : List ℕ) (narrow : Bool) (cover : CoverV) : V LeafV := fun k s => if 0 ∈ shape then .fail else
  .send shape narrow false (if cover matches .masked then .late Setting.modulus else cover) fun _ x => k (.of { shape, entry := x }) { s with unread := none }
def foretell (key numbers : List ℕ) : V Unit := fun k s => .foretell key numbers (k () s)
def fixedArray (shape : List ℕ) (fact : Direct.Values → Prop) : V LeafV := fun k s => .given fact fun x => k (.of { shape, entry := x }) s
def given (shape : List ℕ) (x : Main.Given) : V LeafV := fixedArray shape (· = listed shape x)
def know (P : Prop) : V Unit := fun k s => .given (P ∧ · = 0) fun _ => k () s
def newTag (x : Values → Values) : V TagV := fresh >>= fun n => pure ⟨some n, x⟩
/-- Steps of the prover alone, on all registers and on those modulo q. -/
def think (f : Direct.Mind → Direct.Mind) : V Unit := fun k s => .ghost f (k () s)
def ghost (f : Mind → Mind) : V Unit := think fun m => { m with late := update m.late Setting.q (f (m.late Setting.q)) }
def toss : V Unit := fun k s => .toss (k () { s with unread := none, opened := false })
def newWork (bits : ℕ) : V Unit := fun k s => .toss (k () { s with unread := bits, opened := false })
def work (bits : ℕ) (pastOpenings : Bool) : V Unit := fun k s =>
  if s.unread.any (bits ≤ ·) && (pastOpenings || !s.opened) then k () s else newWork bits k s
def strings (n : ℕ) (risk : ℚ≥0) : V CoinV := fun k s =>
  if 0 < n ∧ n ≤ 2 ^ 60 then .strings n (8 * risk) fun x => k { size := n, raw := x } s else .fail
def coins (n : ℕ) (risk : ℚ≥0) : V CoinV := choice >>= fun pause =>
  (if pause = [] then work lateParameters.work false else newWork lateParameters.work) >>= fun _ => strings n risk
def define (a : ArrV) : V LeafV := pure a.residue
def addKnown (c : F) : V Unit := fun k s => k () { s with known := s.known + c }
def fixed (x : SecretV) : V Unit := fun k s => if x.key ∈ s.pending then .fail else k () { s with count := max s.count (x.key / 2 + 1) }
def claim (x : SecretV) (w : Values → F) (power : ℕ) (_upTo := x.stop) : V Unit := fixed x >>= fun _ k s =>
  k () { s with terms := s.terms + .single (x.key, power) fun y => w (x.entry y) }
def weightsOn (x : SecretV) (shape : List ℕ) (power : ℕ) : V ArrV := fun k s =>
  k ⟨shape, fun l => s.terms (x.key, power) (sameAll l)⟩ { s with terms := s.terms.erase (x.key, power) }
def absorb : V LeafV := fun k s => k (number s.known) s
def takeKnown : V LeafV := fun k s => k (number s.known) { s with known := 0 }
def divideBy (c : F) : V F := fun k s => k 1 (s.scale c)
def lateFactors : V (Option (List LeafV)) := fun k s => k s.gains s
def since (n : ℕ) : V F := fun k s => k (s.since n) s
def gatherAges : V Unit := fun k s => k () { s with terms := s.terms + s.aged, aged := 0 }
end V

/-- The transcript without its late claim. -/
def outer (s : Transcript) : Transcript :=
  { s with late := none, modulus := none, known := #[], terms := {}, reached := {}, work := s.work - 2 }
def Sums (ω : World) (ws : List ((List Ix → Ex) → Ex)) (w : Values → F) : Prop := ∃ l, den ω ws l ∧ ∀ y, (l.map (· y)).sum = w y
structure Inner (ω : World) (s : Transcript) (st : State) (x : Late) : Prop where
  late : s.late = some x ∧ s.modulus = some x.q ∧ 2 ≤ s.work
  q : x.q.id = Setting.number ∧ 4 ≤ x.q.id ∧ ω.Holds x.q.id Setting.modulus
  known : ∃ l, den ω s.known.toList l ∧ l.sum = st.known
  terms : ∀ k, Sums ω (s.terms.getD k #[]).toList (st.terms k)
  older : ∃ l : List (LeafV × (ℕ × ℕ →₀ (Values → F))), l.map (·.1) = st.gains ∧ (l.map fun y => y.1 [] • y.2).sum = st.aged ∧
    List.Forall₂ (fun a b => den ω a.1 b.1 ∧ ∀ k, Sums ω (a.2.getD k #[]).toList (b.2 k)) x.older l
  shape : x.q.shape = [1] ∧ x.third = false
def Means (ω : World) (s : Transcript) (st : State) : Prop := Direct.Means ω (outer s) st.outer ∧ ∃ x, Inner ω s st x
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
end Readable.Direct.Mod
