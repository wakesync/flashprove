-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Claims on tiles, for the honest prover. -/
import Direct.TilesClaim
import Direct.HonestBits
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {T : Readable.Tree} {x : TermV}
theorem Exact.servesTile {β} {m : StateT Oracles.V V β} {taken : [Decoding] → _} {left : [Decoding] → _} {facts} (h : ∀ [Judge], Exact m o s @taken @left facts)
    (same : ∀ b o' s', facts b o' s' → o' = { o with tileClaims := o'.tileClaims } ∧ s'.pending = s.pending) :
    Serves A m o s L (fun _ => taken) (fun b _ => left b) fun b o' s' L' => L' = L ∧ o.Light s L o' s' L' ∧ facts b o' s' :=
  serves_of fun sure => Exact.hp h sure fun b o' s' u step => by
    obtain ⟨e, pending⟩ := same b o' s' u; obtain ⟨D, μ, f⟩ := sure.shape
    generalize o'.tileClaims = w at e; subst e
    have fixed k a := ((step μ f).1.keeps k a).1
    obtain ⟨a, b, d, e⟩ := sure_state sure (fun _ g => (stable g (step _ g).2.1.state.1 pending (count_le g fixed) fun _ _ _ => rfl).1) fixed
      fun _ a m => ⟨a, pending ▸ m.2⟩
    exact ⟨⟨{ a with fine := fun _ _ _ p => ⟨(step _ (sure.fine _ _ _ p).1).2.1, { (a.fine _ _ _ p).2 with }⟩ },
      { b with allows := fun _ _ _ p => ⟨p, (step _ (sure.fine _ _ _ p).1).1⟩ }, d, fun _ _ _ p _ r => ((step _ (sure.fine _ _ _ p).1).2.2 r).2⟩, rfl, e, u⟩
theorem serves_claim (h : T.Fine) (g : x.Good) (n : x.factors.head!.2.Nodup) (θ : Hid → Tabs F) (is : ∀ y (D : Decoding) μ, L.Allows y D μ →
    ∀ n part rows line, x.factors.head!.1.kind = .weight n part rows line → θ y n = T.tensor (stackRows o.stack[0]!)) :
    Serves A (Tree.claim.V T x) o s L (fun y _ => x.val (θ y) [] 0) 0 fun _ => o.Light s L := fun sure => by
  let _ := A.judge
  refine hp_mono (Exact.servesTile (fun [_] [_] => exact_claim h g n) (fun _ _ _ => And.left) sure) ?_
  rintro _ _ _ ⟨a, b, d, ⟨e, l, _, v⟩, k⟩
  exact ⟨a, b, d, l, fun y D μ u z r p => k y D μ u z r ((congrArg (o.Holds μ s <| r + ·) (v _ _ (is y D μ (e ▸ u)))).mp p)⟩
end Readable.Direct
