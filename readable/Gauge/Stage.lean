-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The gauge of stages and the descent. -/
import Gauge.Tensor
import Protocol.Large
import Gauge.Readers
set_option linter.unusedSectionVars false
namespace Readable.Gauge
twin_pageG Protocol.Queries
section
variable [Setting] {ω : World}
twinG Grid.parted Grid.shared Grid.drawn copiedAxes linked copyTerm copyLevel copyRules
abbrev CopyingV := StateT (List ((Atom.V × Axes) × Atom.V)) V
def _root_.Readable.Gauge.copyAtom.V (link : Atom.V) (t source : Grid.V) (inClass : Bool) : ℕ → Axes → Atom.V → CopyingV Atom.V
  | 0 => fun _ _ _ => V.fail
  | fuel + 1 => copyLevel.V link t source inClass (V link t source inClass fuel)
@[denG] theorem den_copyAtom {a b t u s r c n} (ha : den ω a b) (ht : den ω t u) (hs : den ω s r) :
    den ω (copyAtom a t s c n) (copyAtom.V b u r c n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run => nomatch run
  | succ n ih => rw [copyAtom, copyAtom.V]; exact den_app (den_app (den_app (den_app (den_app copyLevel.den ha) ht) hs) rfl) ih
end
twin_pageG Protocol.Copies
twin_pageG Protocol.Hiding.Labels
twin_pageG Protocol.Wholes
twin_pageG Protocol.Rows
twin_pageG Protocol.Fold
twin_pageG Protocol.Hiding.Pages
twin_pageG Protocol.Hiding.PagedQueries
instance : Plain FoldPlan := {}
twin_pageG Protocol.ForProofs.BinaryCode
twin_pageG Protocol.Floats.Coded
twin_pageG Protocol.BinaryLayout
twin_pageG Protocol.ForProofs.RootLayout
twin_pageG Protocol.BinaryRoot
@[denG] theorem den_weighed [Setting] {ω} {m n : ℕ} {w : RowWeights} {v} (g : den ω m n) (h : den ω w v) :
    den ω (m, w) (n, onPoint (atPoint v (log2 n))) := ⟨g, den_onPoint _ h⟩
twin_pageG Protocol.BinaryClaim
section
variable [Setting] {ω : World} {α β α' β' : Type} [Sem α β] [Sem α' β'] {k : Factors α} {l : Factors β}
instance : Sem (Factors α) (Factors β) := ⟨fun ω k l => den ω (k.b1, k.b2, k.d, k.c1, k.c2) (l.b1, l.b2, l.d, l.c1, l.c2), Sem.mono⟩
@[denG] theorem den_fiveFactors {a b c d e : α} {a' b' c' d' e' : β} : den ω a a' → den ω b b' → den ω c c' → den ω d d' → den ω e e' →
    den ω (Factors.mk a b c d e) ⟨a', b', c', d', e'⟩ := fun a b c d e => ⟨a, b, c, d, e⟩
@[denG] theorem den_b1 : den ω k l → den ω k.b1 l.b1 := (·.1)
@[denG] theorem den_b2 : den ω k l → den ω k.b2 l.b2 := (·.2.1)
@[denG] theorem den_d : den ω k l → den ω k.d l.d := (·.2.2.1)
@[denG] theorem den_c1 : den ω k l → den ω k.c1 l.c1 := (·.2.2.2.1)
@[denG] theorem den_c2 : den ω k l → den ω k.c2 l.c2 := (·.2.2.2.2)
def _root_.Readable.Gauge.Factors.mapV (k : Factors β) (f : β → V β') : V (Factors β') :=
  return ⟨← f k.b1, ← f k.b2, ← f k.d, ← f k.c1, ← f k.c2⟩
@[denG] theorem den_factorsMapM {f : α → P α'} {g} (h : den ω k l) (u : den ω f g) : den ω (k.mapM f) (Factors.mapV l g) := by
  unfold Factors.mapM Factors.mapV; twinG
end
twin_pageG Protocol.Fingerprint
twin_pageG Protocol.BinaryEnd
twin_pageG Protocol.Syndromes
/-- The chain's terms on u, as data. -/
structure Chained where (chain : Chain) (onSums : Ix → Ix → Ex) (onLane : Arr) (cards sides : ℕ) (left : List (Placed × LeftOnU))
@[reducible] def Chained.run (x : Chained) (r : Reduced) (point : PointOfU) : W Unit := do
  let v ← x.chain.byBlock x.onSums x.onLane r.weights[0]! (r.points[2]!.take (log2 (block / x.cards)))
  for (t, w) in x.left do
    addKnown (sum side < x.sides, j1 < t.J1, j2 < t.J2, b < t.blocks;
      r.coef 1 * w.onChunk side j1 j2 * w.onChain * point.high [side, t.blockAt j1 j2 b] * v [b])
twin_structureG Chained
twinG Chained.run
structure OnU.V where (stage : ℕ) (chain : Chained.V) (syndromes : Owed.V) (pages : List OnPages.V)
section
variable [Setting] {ω : World} {x : OnU} {y : OnU.V}
instance : Sem OnU OnU.V := ⟨fun ω x y => den ω (x.stage, x.chain, x.syndromes, x.pages) (y.stage, Chained.run.V y.chain, y.syndromes, y.pages), Sem.mono⟩
@[denG] theorem den_onU {m n a b c d e f z s t p q} : den ω m n → den ω (Chained.mk a b c d e f) z → den ω s t → den ω p q →
    den ω (OnU.mk m (Chained.run ⟨a, b, c, d, e, f⟩) s p) ⟨n, z, t, q⟩ := fun a b c d => ⟨a, (den_app Chained.run.den b :), c, d⟩
@[denG] theorem den_uStage : den ω x y → den ω x.stage y.stage := (·.1)
@[denG] theorem den_uChain : den ω x y → den ω x.chain (Chained.run.V y.chain) := (·.2.1)
@[denG] theorem den_uSyndromes : den ω x y → den ω x.syndromes y.syndromes := (·.2.2.1)
@[denG] theorem den_uPages : den ω x y → den ω x.pages y.pages := (·.2.2.2)
end
twin_pageG Protocol.Stage
twin_pageG Protocol.Layout
twin_pageG Protocol.Hiding.Tiles
@[denG] theorem den_formWeights [Setting] {ω} {f : Form} {n} : den ω (f.weights n) (dense.V [n] ((List.range n).map (residue <| f.coef ·))) :=
  fun ω _ s _ _ _ m run => by
    rw [show f.weights n s = dense [n] ((List.range n).map (residue <| f.coef ·)) s by
      simp [Form.weights, lateFactors, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, m.plain.1]]
    exact (den_app (den_app dense.den (den_refl ω _)) (den_refl ω _) :) ω le_rfl s _ _ _ m run
@[denG] theorem den_endToss [Setting] {ω} : den ω endToss (V.spoken ()) := acts fun ω _ _ _ _ _ _ _ m u v => by
  cases u; cases v; exact ⟨ω, le_rfl, rfl, { m with same := by simp [m.same] }⟩
@[denG] theorem den_notLate [Setting] {ω α β} [Sem α β] {x : P α} {v} (h : den ω x v) : den ω (notLate x) v :=
  den_reads fun _ le _ _ m => by rw [m.plain.1]; exact Sem.mono le h
@[denG] theorem den_scriptKey [Setting] {ω} : den ω scriptKey V.fresh := den_reads fun _ _ _ _ m => by rw [m.plain.1]; exact den_fresh
twin_pageG Protocol.Descent
twin_pageG Protocol.Large
end Readable.Gauge
