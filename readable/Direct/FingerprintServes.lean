-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of the fingerprint's steps on B. -/
import Direct.FingerprintHonest
import Direct.Fingerprint
import Direct.BinaryClaimHonest
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Binary.V
variable [Setting] {A : Aim} {Ω : Hid → Hashes} {b b' : Binary.V} {q : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {L : Ledger}
  {sheet : Sheet} {f : Fingerprint.V}
local notation "c" => Setting.parameters.cards
/-- The prover's tables are bits, and agree with the words. -/
def _root_.Readable.Fingerprint.V.Right (f : Fingerprint.V) (Ω : Hashes) (θ : Tabs F) : Prop := (∀ t ∈ f.slabs, t.Bits c θ) ∧ ∀ t ∈ f.tables, t.Agrees Ω θ
section
variable (below : o.Sure s L) (ok : b.Sure Ω o s L)
include below ok
theorem hp_lay {Q} (settled : f.Settled L) (h : ∀ (f' : Fingerprint.V) o' s' L', f' = { f with N := f'.N, parities := f'.parities, halves := f'.halves } →
    f'.Held L' → s.pending ⊆ s'.pending → o' = { o with sheets := o'.sheets, bounded := o'.bounded } →
    b.Carries Ω o s L 0 { b with held := sheet :: b.held } Ω o' s' L' 0 → Q f' ({ b with held := sheet :: b.held }, q, i, o', s') L') :
    hp A (Fingerprint.lay.V f sheet) (b, q, i, o, s) L Q := by
  let _ := A.judge
  delta Fingerprint.lay.V
  hp_use Serves.carries below ok (serves_layNumbers settled) 0
  rintro f' ⟨o₁, s₁⟩ L₁ ⟨one, -, e, held, gentle, same, _, mem⟩
  refine hp_bind (hp_holdToEnd one.below one.sure mem fun o₂ e₂ two => hp_pure (h f' _ _ _ e (held.after (two 0).after) gentle.pending ?_ (one.trans (two 0))))
  dsimp only at same e₂; rw [e₂, same]
/-- Step 4. -/
theorem goes_weighed {plainly} (weighed : f.Weighed b b') (formed : f.Formed b.hashed plainly) (held : f.Held L) (fixed : f.Fixed s) : b.Goes Ω o s L b' Ω o s L ∧
    ∀ h (D : Decoding) μ, L.Allows h D μ → f.Right (Ω h) (f.shown (L.mind.tables h)) → b.Owes Ω L h μ → b'.Owes Ω L h μ := by
  refine ⟨Sure.changes below ?_ (fun _ _ m => ⟨weighed.same ▸ m, rfl⟩) (by rw [weighed.same]), fun h D μ u right owes => ⟨?_, weighed.bits.2 ⟨owes.2, fun j hj => ?_⟩⟩⟩
  · have := weighed.shaped ok.toShaped held.room fixed
    rw [weighed.same] at this ⊢
    exact { ok with toShaped := this, odd := List.forall_mem_append.2 ⟨ok.odd, List.forall_mem_singleton.2 held.odd⟩ }
  · rw [worthAt, weighed.worth_eq, Fingerprint.V.gap, (held.laid h D μ u).spell formed.bits right.1 held.room.narrow, Fingerprint.V.aim_of_agrees right.2,
      sub_self, mul_zero, add_zero]
    exact owes.1
  · exact ((held.laid h D μ u).2 j hj).1 ▸ digit_bit ..
end

theorem serves_layRootC {x : Option Fingerprint.V} {last} (settled : ∀ f ∈ x, f.Settled L) : ServesB A (layRootC.V x sheet last) b Ω q o s L
    fun y b' Ω' o' s' L' => Ω' = Ω ∧ b'.hashed = b.hashed ∧ s.pending ⊆ s'.pending ∧ o' = { o with sheets := o'.sheets, bounded := o'.bounded } ∧
      Option.Rel (fun f f' => f' = { f with N := f'.N, parities := f'.parities, halves := f'.halves } ∧ f'.Held L') x y := fun i below ok => by
  let _ := A.judge
  delta layRootC.V
  refine hp_then (P := fun y p L' => ∃ b' o' s', p = (b', q, i, o', s') ∧ b.Carries Ω o s L 0 b' Ω o' s' L' 0 ∧ b'.hashed = b.hashed ∧ s.pending ⊆ s'.pending ∧
      o' = { o with sheets := o'.sheets, bounded := o'.bounded } ∧
      Option.Rel (fun f f' => f' = { f with N := f'.N, parities := f'.parities, halves := f'.halves } ∧ f'.Held L') x y)
    (hp_optionMapM (fun e => ⟨_, _, _, rfl, carries_gains below ok (.refl (fineP below)) 0, rfl, fun _ => id, rfl, by rw [e]; exact .none⟩) fun f e =>
      hp_lay below ok (settled f e) fun f' _ _ _ a d g k l => ⟨_, _, _, rfl, l, rfl, g, k, by rw [e]; exact .some ⟨a, d⟩⟩) ?_
  rintro y _ L₁ ⟨b₁, o₁, s₁, rfl, one, hashed, pending, same, rel⟩
  hp_step
  refine hp_ite (fun _ => hp_bind (hp_addMasksE one.below one.sure fun z o₂ L₂ e₂ fresh two => ?_)) fun _ => ?_
  · have all := (one.trans (two 0)).trans (carries_masks (two 0).below (two 0).sure (masks_lt (b := b₁) one.sure) fresh 0)
    hp_step
    exact ⟨_, _, _, _, rfl, all.toGoes, ⟨rfl, hashed, pending, by rw [e₂, same], by
      rcases rel with ⟨a, d⟩ | _; exacts [.some ⟨a, d.after (two 0).after⟩, .none]⟩,
      fun h D μ u v _ => all.owes u v⟩
  · hp_step
    exact ⟨_, _, _, _, rfl, one.toGoes, ⟨rfl, hashed, pending, same, rel⟩, fun h D μ u v _ => one.owes u v⟩

theorem serves_claimOnRowsCoded {plainly} (formed : f.Formed b.hashed plainly) (held : f.Held L) (fixed : f.Fixed s) (roomy : f.Roomy)
    (codes : ∀ θ, f.Codes θ (f.shown θ)) : ServesB A (Fingerprint.claimOnRows.V f) b Ω q o s L
    (fun out b' Ω' o' s' L' => Ω' = Ω ∧ o' = o ∧ L' = L ∧ b'.hashed = b.hashed ∧ (∃ δ, Gains s s' δ) ∧ out.map (·.1) = f.tables.map (·.toTable) ∧
      (∀ x ∈ out, x.2.New x.1 s s') ∧ (out.map (·.2.z.key)).Nodup)
    fun out h μ => f.Right (Ω h) (f.shown (L.mind.tables h)) ∧ ∀ x ∈ out, x.2.Read μ (L.mind.tables h) := fun i below ok => by
  let _ := A.judge
  delta Fingerprint.claimOnRows.V
  refine hp_bind (hp_of (wp_weighWords formed) ?_)
  rintro _ _ ⟨b', rfl, weighed⟩
  obtain ⟨one, owes⟩ := goes_weighed below ok weighed formed held fixed
  hp_sure Fingerprint.V.wp_rowClaimsCoded 0 (fineP below) formed.sized roomy held.room.reads (codes 0) 0
  rintro out s' ⟨-, tables, new, apart, ⟨δ, g⟩, -, honest⟩
  obtain ⟨sure, after, frame, -⟩ := sure_gains below g
  exact ⟨_, _, _, _, rfl, one.trans (one.sure.goes sure after frame), ⟨rfl, rfl, rfl, by rw [weighed.same], ⟨δ, g⟩, tables, new, apart⟩,
    fun h D μ u _ ⟨right, read⟩ r ⟨a, d⟩ => ⟨⟨by rw [honest μ _ _ read (codes _) ((held.laid h D μ u).tested formed.bits right.1)]; exact a.1,
      (owes_gains (below.fine h D μ u).1 g).2 a.2⟩, owes h D μ u right d⟩⟩
theorem serves_claimOnRows (formed : f.Formed b.hashed) (held : f.Held L) (fixed : f.Fixed s) : ServesB A (Fingerprint.claimOnRows.V f) b Ω q o s L
    (fun out b' Ω' o' s' L' => Ω' = Ω ∧ o' = o ∧ L' = L ∧ b'.hashed = b.hashed ∧ (∃ δ, Gains s s' δ) ∧ out.map (·.1) = f.tables.map (·.toTable) ∧
      (∀ x ∈ out, x.2.New x.1 s s') ∧ (out.map (·.2.z.key)).Nodup)
    fun out h μ => f.Right (Ω h) (L.mind.tables h) ∧ ∀ x ∈ out, x.2.Read μ (L.mind.tables h) := by
  simpa only [formed.sized.shown] using serves_claimOnRowsCoded (A := A) (Ω := Ω) (q := q) (o := o) formed held fixed formed.sized.roomy
    fun θ => (formed.sized.shown θ).symm ▸ formed.sized.codes θ

theorem serves_lastPrint {y : Copy.V} {w : Words} (plain : Uncoded [(y.whole, y.queried)]) (flat : y.whole.J2 = 1 ∧ w.width = Table.rows.V y.whole * 32)
    (settled : L.Settled (L.mind.get "table" y.whole.id)) (right : ∀ h (D : Decoding) μ, L.Allows h D μ → L.valid h →
      InWords y.whole w μ (L.mind.tables h) ∧ y.whole.slab.Bits c (L.mind.tables h) ∧ ∀ f : Fingerprint.V, f.Formed b.hashed → ∀ t ∈ f.tables,
        (t.toTable = y.whole ∧ t.queried = y.queried.map fun d => (d, q.picksOf d)) → t.Agrees (Ω h) (L.mind.tables h)) :
    ServesB A (lastFingerprint.V y w) b Ω q o s L fun _ b' Ω' o' _ _ => Ω' = Ω ∧ b'.hashed = b.hashed ∧ o'.ending = o.ending := fun i below ok => by
  let _ := A.judge
  delta lastFingerprint.V
  hp_use Serves.carries below ok serves_newSheet 0
  rintro sheet ⟨o₁, s₁⟩ _ ⟨one, -, rfl, -, -, _, e₁, -⟩
  hp_sure wp_drawPolynomials plain 0 0
  rintro f _ ⟨⟨u, v, rfl⟩, of, formed, -⟩
  have is : ∀ t ∈ f.tables, t.toTable = y.whole ∧ t.queried = y.queried.map fun d => (d, q.picksOf d) := fun t m =>
    Prod.ext_iff.1 (List.mem_singleton.1 (show _ ∈ List.map _ [_] from of ▸ List.mem_map_of_mem (f := fun t : Printed.V => (t.toTable, t.queried)) m))
  replace one := one.trans (carries_gains one.below one.sure ((Gains.refl (fineP one.below)).to_at u v) 0)
  refine hp_bind (hp_lay one.below one.sure (fun t m => (is t m).1 ▸ settled) fun f₂ o₂ s₂ L₂ e held _ e₂ two => ?_)
  hp_use Serves.carries two.below two.sure serves_commit 0
  rintro _ ⟨o₃, s₃⟩ L₃ ⟨three, -, done⟩
  hp_sure wp_printPoint (fineP three.below) 0 0 0 b
  rintro f₄ s₄ ⟨g, e', fixed, -⟩
  have all := ((one.trans two).trans three).trans (carries_gains three.below three.sure g 0)
  have formed₄ : f₄.Formed b.hashed := by rw [e', e]; exact { formed with sized := { formed.sized with } }
  have held₄ : f₄.Held L₃ := by have := held.after three.after; rw [e']; exact { this with room := { this.room with } }
  have tables : f₄.tables = f.tables := by rw [e', e]
  refine hp_bind (hp_of (wp_weighWords (b := { b with held := sheet :: b.held }) formed₄) ?_)
  rintro _ _ ⟨b', rfl, weighed⟩
  obtain ⟨four, owes⟩ := goes_weighed all.below all.sure weighed formed₄ held₄ fixed
  have laid := held₄.laid
  simp only [formed₄.sized.shown] at owes laid
  have each {P : Slab → Prop} (h : ∀ first, P (y.whole.slab first)) : ∀ t ∈ f₄.slabs, P t :=
    List.forall_mem_map.2 fun t m => by rw [Printed.V.slab, (is t (tables ▸ m)).1]; exact h _
  have now h D μ (u : L₃.Allows h D μ) (v : L₃.valid h) := tables_after all.after ▸ right h D μ (all.after.allows _ _ _ u).1 (all.after.le.good h ⟨u.path, v⟩).2
  have good h D μ u v : f₄.Right (Ω h) (L₃.mind.tables h) := ⟨each fun _ => (now h D μ u v).2.1, fun t m => (now h D μ u v).2.2 _ formed₄ t m (is t (tables ▸ m))⟩
  hp_use Serves.carries four.below four.sure (serves_wordClaims (θ := L₃.mind.tables) formed₄.sized held₄.room.reads (each fun _ => flat) fun h D μ u v =>
    ⟨(laid h D μ u).tested formed₄.bits (good h D μ u v).1, each fun _ => (now h D μ u v).1⟩) 0
  rintro _ ⟨o₅, s₅⟩ _ ⟨five, -, rfl, -, e₅⟩
  refine ⟨_, _, _, _, rfl, (all.toGoes.trans four).trans five.toGoes, ⟨rfl, by rw [weighed.same], ?_⟩, fun h D μ u v _ r k =>
    five.owes u v r ((all.owes u v r k).imp_right (owes h D μ u (good h D μ u v)))⟩
  dsimp only at e₁ e₅
  rw [e₅]; exact done.quiet.2.2.1.trans (by rw [e₂, e₁])
theorem serves_lastFingerprint {y : Copy.V} {z : Queries.V} {stage} {w : Words} (good : z.Ok) (of : y.Of z.toFolded.tables z.g stage)
    (bare : y.forms = []) (at' : q.queries[stage]! = z) (wide : w.width = Table.rows.V y.whole * 32) (settled : L.Settled (L.mind.get "table" y.whole.id))
    (right : ∀ h (D : Decoding) μ, L.Allows h D μ → L.valid h → let θ := L.mind.tables h; InWords y.whole w μ θ ∧ y.whole.slab.Bits c θ ∧
      Printing y z θ (Ω h) ∧ ∀ d ∈ y.queried, (Ω h).Low (Table.asHashed.V d.table.toTable)) :
    ServesB A (lastFingerprint.V y w) b Ω q o s L fun _ b' Ω' o' _ _ => Ω' = Ω ∧ b'.hashed = b.hashed ∧ o'.ending = o.ending :=
  serves_lastPrint (List.forall_mem_singleton.2 ⟨of.whole.2.2.2.1, fun d m => (of.coded d m).1.trans bare⟩) ⟨of.whole.1, wide⟩ settled fun h D μ u v =>
    (right h D μ u v).imp_right (.imp_right fun a f formed t m is => agrees_of_copy formed m is good of at' a.2 a.1)
end Readable.Direct
