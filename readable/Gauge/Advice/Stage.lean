-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The gauge of stages and the descent. -/
import Gauge.Advice.Tensor
import Protocol.Large
import Gauge.Advice.Readers
import Gauge.Advice.Late
set_option linter.unusedSectionVars false
namespace Readable.Advised
twin_pageA Protocol.Queries
section
variable [Setting] {ω : World}
twinA Grid.parted Grid.shared Grid.drawn copiedAxes linked copyTerm copyLevel copyRules
abbrev CopyingV := StateT (List ((Atom.V × Axes) × Atom.V)) V
def _root_.Readable.Advised.copyAtom.V (link : Atom.V) (t source : Grid.V) (inClass : Bool) : ℕ → Axes → Atom.V → CopyingV Atom.V
  | 0 => fun _ _ _ => V.fail
  | fuel + 1 => copyLevel.V link t source inClass (V link t source inClass fuel)
@[denA] theorem den_copyAtom {a b t u s r c n} (ha : den ω a b) (ht : den ω t u) (hs : den ω s r) :
    den ω (copyAtom a t s c n) (copyAtom.V b u r c n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run => nomatch run
  | succ n ih => rw [copyAtom, copyAtom.V]; exact den_app (den_app (den_app (den_app (den_app copyLevel.den ha) ht) hs) rfl) ih
end
twin_pageA Protocol.Copies
twin_pageA Protocol.Hiding.Labels
twin_pageA Protocol.Wholes
twin_pageA Protocol.Rows
twin_pageA Protocol.Fold
twin_pageA Protocol.Hiding.Pages
twin_pageA Protocol.Hiding.PagedQueries
instance : Plain FoldPlan := {}
twin_pageA Protocol.ForProofs.BinaryCode
twin_pageA Protocol.Floats.Coded
twin_pageA Protocol.BinaryLayout
twin_pageA Protocol.ForProofs.RootLayout
twin_pageA Protocol.BinaryRoot
@[denA] theorem den_weighed [Setting] {ω} {m n : ℕ} {w : RowWeights} {v} (g : den ω m n) (h : den ω w v) :
    den ω (m, w) (n, onPoint (atPoint v (log2 n))) := ⟨g, den_onPoint _ h⟩
twin_pageA Protocol.BinaryClaim
section
variable [Setting] {ω : World} {α β α' β' : Type} [Sem α β] [Sem α' β'] {k : Factors α} {l : Factors β}
instance : Sem (Factors α) (Factors β) := ⟨fun ω k l => den ω (k.b1, k.b2, k.d, k.c1, k.c2) (l.b1, l.b2, l.d, l.c1, l.c2), Sem.mono⟩
@[denA] theorem den_fiveFactors {a b c d e : α} {a' b' c' d' e' : β} : den ω a a' → den ω b b' → den ω c c' → den ω d d' → den ω e e' →
    den ω (Factors.mk a b c d e) ⟨a', b', c', d', e'⟩ := fun a b c d e => ⟨a, b, c, d, e⟩
@[denA] theorem den_b1 : den ω k l → den ω k.b1 l.b1 := (·.1)
@[denA] theorem den_b2 : den ω k l → den ω k.b2 l.b2 := (·.2.1)
@[denA] theorem den_d : den ω k l → den ω k.d l.d := (·.2.2.1)
@[denA] theorem den_c1 : den ω k l → den ω k.c1 l.c1 := (·.2.2.2.1)
@[denA] theorem den_c2 : den ω k l → den ω k.c2 l.c2 := (·.2.2.2.2)
def _root_.Readable.Advised.Factors.mapV (k : Factors β) (f : β → V β') : V (Factors β') :=
  return ⟨← f k.b1, ← f k.b2, ← f k.d, ← f k.c1, ← f k.c2⟩
@[denA] theorem den_factorsMapM {f : α → P α'} {g} (h : den ω k l) (u : den ω f g) : den ω (k.mapM f) (Factors.mapV l g) := by
  unfold Factors.mapM Factors.mapV; twinA
end
twin_pageA Protocol.Fingerprint
twin_pageA Protocol.BinaryEnd
twin_pageA Protocol.Syndromes
/-- The chain's terms on u, as data. -/
structure Chained where (chain : Chain) (onSums : Ix → Ix → Ex) (onLane : Arr) (cards sides : ℕ) (left : List (Placed × LeftOnU))
@[reducible] def Chained.run (x : Chained) (r : Reduced) (point : PointOfU) : W Unit := do
  let v ← x.chain.byBlock x.onSums x.onLane r.weights[0]! (r.points[2]!.take (log2 (block / x.cards)))
  for (t, w) in x.left do
    addKnown (sum side < x.sides, j1 < t.J1, j2 < t.J2, b < t.blocks;
      r.coef 1 * w.onChunk side j1 j2 * w.onChain * point.high [side, t.blockAt j1 j2 b] * v [b])
twin_structureA Chained
twinA Chained.run
structure OnU.V where (stage : ℕ) (chain : Chained.V) (syndromes : Owed.V) (pages : List OnPages.V)
section
variable [Setting] {ω : World} {x : OnU} {y : OnU.V}
instance : Sem OnU OnU.V := ⟨fun ω x y => den ω (x.stage, x.chain, x.syndromes, x.pages) (y.stage, Chained.run.V y.chain, y.syndromes, y.pages), Sem.mono⟩
@[denA] theorem den_onU {m n a b c d e f z s t p q} : den ω m n → den ω (Chained.mk a b c d e f) z → den ω s t → den ω p q →
    den ω (OnU.mk m (Chained.run ⟨a, b, c, d, e, f⟩) s p) ⟨n, z, t, q⟩ := fun a b c d => ⟨a, (den_app Chained.run.den b :), c, d⟩
@[denA] theorem den_uStage : den ω x y → den ω x.stage y.stage := (·.1)
@[denA] theorem den_uChain : den ω x y → den ω x.chain (Chained.run.V y.chain) := (·.2.1)
@[denA] theorem den_uSyndromes : den ω x y → den ω x.syndromes y.syndromes := (·.2.2.1)
@[denA] theorem den_uPages : den ω x y → den ω x.pages y.pages := (·.2.2.2)
end
twin_pageA Protocol.Stage
twin_pageA Protocol.Layout
twin_pageA Protocol.Hiding.Tiles
twinA sizeOfSum
def _root_.Readable.Advised.Atom.size.V [Setting] : ℕ → Atom.V → ℕ
  | 0, _ => 2 ^ 16
  | fuel + 1, a => a.kind.casesOn (fun t f => 191 + t.table.width.size + Readable.largest ((f.const :: f.coefs.map (·.2)).map numberSize)) (fun _ _ _ => 2 ^ 16)
    (fun _ _ _ _ => 190) (fun _ => sizeOfSum.V (V fuel) a.parts) (fun _ => 127 + a.bits) (sizeOfSum.V (V fuel) a.parts) (fun _ _ => 0) fun _ _ _ _ _ => 0
@[denA] theorem den_atomSize [Setting] {ω n} : den ω (Atom.size n) (Atom.size.V n) := by
  induction n with | zero => exact fun _ _ _ _ _ => rfl | succ n ih => ?_
  intro ω' le s t g; replace ih := Sem.mono le ih
  rw [Atom.size, Atom.size.V]; generalize Atom.size n = x at ih ⊢; show den _ _ _; twinA
twin_pageA Protocol.Floats.Field
@[denA] theorem den_endToss [Setting] {ω} : den ω endToss (modify ({ · with unread := none })) := acts fun ω _ _ _ _ _ _ _ m u v => by
  cases u; cases v; exact ⟨ω, le_rfl, rfl, { m with same := by simp [m.same] }⟩
twin_pageA Protocol.Descent
def _root_.Readable.Advised.follow.V [Setting] (ways : List TermV → V (List TermV)) (script : List (List ℕ)) (rules : List Tensor.V) (wholes : List (Atom.V × ℕ)) :=
  LiftSem.lift P F V.scriptKey >>= fun _ => script.foldlM (followLine.V ways rules wholes 0) [] >>= fun _ => LiftSem.lift P F (pure ())
@[denA] theorem den_follow [Setting] {ω a b c d x y z} (h : den ω a x) (g : den ω c y) (k : den ω d z) : den ω (follow a b c d) (follow.V x b y z) :=
  (den_bind (M := F) (g := fun _ => follow.V x b y z) (den_monadLift (den_unasked _)) fun _ l _ _ _ => Sem.mono l <|
    @MonadSem.bind _ F _ _ _ _ _ _ _ _ anyNumber _ _ _ _ _ _ (@LiftSem.den _ P F _ _ _ _ _ _ _ _ _ _ _ _ anyNumber _ _ _ den_scriptKey) fun _ l n _ _ => Sem.mono l <| by
      show den ω (b.foldlM (followLine a c d n) [] >>= fun r => (require r.isEmpty "a move without its sum-check" : F Unit)) (b.foldlM (followLine.V x y z n) [] >>= _); twinA :)
twin_pageA Protocol.Descent
twin_pageA Protocol.Large
end Readable.Advised
