-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalIndexedRooms.lean: rooms under keys are the compile of one oracle proof with indexes, which is sound round by round. After KL/FinalIndexed. -/
import KL.FinalIndexed
import KL.IopIndexedRooms
import KL.FinalKeyedRooms
noncomputable section
namespace KL
open KL.Klv KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
theorem Cast.indexedRegular {p} [Big p] {I} {C : Cast p I} {round total : ℚ≥0} (base : C.S.Vouched round total) (certs : ∀ i, Guarded.Shares (C.room i) C.S) {string} (rare : chance (List.range C.S.index.counts.sum) (¬ C.Far ·) ≤ string)
    {S : I → Guarded p} (e : C.at = S) (each : ∀ i, (S i).Vouched round total) (F : ∀ i, (S i).Formed) {front frame claim right}
    (u : ∀ (m : Σ i, (S i).Mode) (w : C.S.model.Weights) (w' : (S m.1).model.Weights) x y, w.1 = w'.1 → (S m.1).relation w' m.2 x y → claim m w x y)
    (v : ∀ (m : Σ i, (S i).Mode) (w : C.S.model.Weights) (s : C.S.Bare) x y z, (S m.1).IsRight m.2 w.1 s.1 x y z → right m w s x y z) (mode : C.S.Mode) {n Q} (one : ∀ i, front i = n) (long : ∀ i m, n ≤ ((S i).describe m).length)
    (apart : Function.Injective fun m : Σ i, (S i).Mode => (S m.1).describe m.2) (small : 1 / 2 ^ 140 ≤ round) (calls : ∀ i, (S i).calls ≤ Q)
    (same : ∀ i j, frame i = frame j → ((S i).indexSizes, (S i).index.words) = ((S j).indexSizes, (S j).index.words) ∧ ∀ s m m', ((S i).at s).trueRows m = ((S j).at s).trueRows m') :
    ∃ sound : (C.S.indexedAll S front).RoundByRound claim right ⟨{ C.S.chances with string, online m := (S m.1.1).chances.online }, up (1 / 2 ^ 140)⟩,
      (sound.Good = C.Far ∧ (sound.Fixes = fun _ data word w => C.S.model.Fixes data.1 word w.1) ∧ sound.FixesSafeguard = C.S.Holds) ∧
      (C.S.layoutAll S front frame).Regular (Spun.bareKinds C.S) id sound (up round) (up (total + 1 / 2 ^ 140)) (Q + 4 + 2 ^ 47) 1 := by
  subst e; obtain rfl : front = fun _ => n := funext one
  have R (m : C.Mode) := Guarded.Vouched.indexedRegular n (each m.1) (F m.1) (string := ⊤) le_top (claim := fun m w => (C.at _).relation w m) (right := fun m w s => (C.at _).IsRight m w.1 s.1) (fun _ _ _ _ => ⟨id, fun _ _ => id⟩) (frame m.1) (Spun.bareKinds C.S) id m.2
    (fun a b e => by cases apart (a₁ := ⟨m.1, a⟩) (a₂ := ⟨m.1, b⟩) e; rfl) (long _) small
  have r := base.regular (Spun.bareKinds C.S) id mode
  refine ⟨⟨C.Far, fun _ data word w => C.S.model.Fixes data.1 word w.1, C.S.Holds, fun s m => Guarded.Apart (C.room m.1) s m.2, rare, ⟨base.samples.1, base.samples.2 _ rfl⟩, fun string _ => base.model string, fun string _ => base.ties string,
    fun _ m _ _ => ?_, fun m _ far _ o data data' copy copy' word entries _ _ holds true' near => ?_⟩, ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, Guarded.pieces_ok base.passes, fun m => (R m).slots m.2, fun m => (R m.1).words (m.1.2, m.2), r.model, r.safeguard _ rfl,
    fun m => (R m.1).online (m.1.2, m.2), ⟨(Pair.bounded_round base.count.1).1, up_mono small, fun m => (R m).samples.2.2 m.2⟩, fun m => ?_, fun i j e => ?_, ⟨Guarded.tagPlace n, fun _ => le_rfl, fun m rest => List.mem_singleton.2 (.symm ?_)⟩, fun m m' e => ?_, fun m => ?_⟩
  · exact (F m.1).near _
  · have k := Guarded.Vouched.keyedBatch n (each m.1.1) (F _) (far _) (m.1.2, m.2) o data data' copy copy' word entries holds.1 true' near
    refine Iop.Proof.enforces_mono (fun _ k w found a b slot lt prompt tail yes => ?_) _ k
    obtain ⟨g, i, j, n⟩ := k w found a ((certs _).holds base.passes b) slot lt prompt tail yes
    exact ⟨g, i, u m.1 w w _ _ rfl j, fun x y => v m.1 w g _ _ _ (n x y)⟩
  · have z : (C.at m.1.1).toPair.creditedOnce = C.S.toPair.creditedOnce := funext₃ fun g l s => by have := congrArg (List.map fun q => q.2 / 2 ^ q.1) ((certs m.1.1).tosses g l s).1; cases g <;> exact this
    have a l : C.S.model.schemeLayout.credit C.S.chances.model l = (C.at m.1.1).model.schemeLayout.credit (C.at m.1.1).chances.model l := funext fun o => (C.S.credits l o).1.trans (z ▸ ((C.at m.1.1).credits l o).1.symm)
    have b l : C.S.guardLayout.credit C.S.chances.safeguard l = (C.at m.1.1).guardLayout.credit (C.at m.1.1).chances.safeguard l := funext fun o => (C.S.credits l o).2.1.trans (z ▸ ((C.at m.1.1).credits l o).2.1.symm)
    exact le_of_eq_of_le (congrArg₂ (· + · + _ + _) (congrArg₂ (AnyFiles.most · + AnyFiles.most ·) (a false) (a true)) (congrArg₂ (AnyFiles.most · + AnyFiles.most ·) (b false) (b true))) ((R m.1).sum (m.1.2, m.2))
  · obtain ⟨a, b⟩ := List.append_inj (show _ ++ i.2.1 ++ _ = _ ++ j.2.1 ++ _ from e) (by simp [long, i.2.2, j.2.2]); obtain ⟨a, d⟩ := List.append_inj a (by simp [long])
    exact Prod.ext (apart ((List.take_append_drop n _).symm.trans ((congrArg₂ _ a b).trans (List.take_append_drop ..)))) (Subtype.ext d)
  · show HashCore.Game.digAt (firstInput "batch" (_ ++ m.2.1 ++ _ ++ rest)) _ = _
    rw [← List.take_append_drop 32 m.2.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    exact first_digAt _ _ _ _ (by rw [List.length_take_of_le (long ..)]; rfl) (List.length_take_of_le (by rw [m.2.2]; decide))
  · obtain ⟨a, b⟩ := same _ _ e; obtain ⟨a, a'⟩ := Prod.mk.inj a
    refine ⟨congrArg (fun q : ℕ × ℕ × ℕ => (⟨q.1, 16 * q.2.2⟩ : Iop.Size)) a, fun s => ?_⟩
    show ((C.at m.1).at s).Parted m.2 = ((C.at m'.1).at s).Parted m'.2
    funext _ _; unfold Guarded.Parted Guarded.trueWord; rw [b s m.2 m'.2]; erw [a, a']; rfl
  obtain ⟨a, l, c, x, y, z, w, le, k⟩ := (R m.1).calls (m.1.2, m.2)
  let T := (C.at m.1.1).tagged n; let P (O : Once C.S.model.Weights C.S.Bare) := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => T.strings.batch (m.1.2, m.2)) (O.layout fun _ => T.spun.batch (m.1.2, m.2)) ()
  have t : (P C.S.oneTime).toProtocol.Sized a ∧ (P C.S.oneTime).toProtocol.CheapLinks (P C.S.oneTime).links l ∧ Light (P C.S.oneTime).toProtocol a := by rw [← (C.S.swap_once _ (certs m.1.1) base.passes).1]; exact ⟨x, y, z⟩
  exact ⟨a, l, c, t.1, t.2.1, t.2.2, w, le.trans (by have := calls m.1.1; omega), k⟩
namespace Final.Rooms
variable {kinds : ℕ → Bool} (rooms : Rooms kinds)
variable {rooms} (formed : rooms.Formed)
include formed
theorem Proof.indexedRegular : let S := (rooms.setup 0).kernel; ∃ sound : rooms.indexed.RoundByRound (fun _ => rooms.ValidOutput) (fun places weights safeguard => (rooms.setup places.1).IsVerdict (Weights.at weights places.1) (Safeguard.at safeguard places.1))
      ⟨{ S.chances with string := setupError, online m := (rooms.setup m.1.1).kernel.chances.online }, up (1 / 2 ^ 140)⟩,
    (sound.Good = (Proof.cast rooms).Far ∧ (sound.Fixes = fun _ data word w => S.model.Fixes data.1 word w.1) ∧ sound.FixesSafeguard = S.Holds) ∧
    rooms.indexedLayout.Regular S.bareKinds id sound (up (1 / 2 ^ 128)) (up (perCheck + 1 / 2 ^ 140)) (2 ^ 48 + 4 + 2 ^ 47) 1 :=
  have c i := Final.Proof.checked (rooms.setup i).accepted
  Cast.indexedRegular (C := Proof.cast rooms) (c 0).1 (Proof.shares rooms) ((string_rare (Guarded.pieces_ok (Proof.passes rooms)) fun _ => Proof.far rooms).trans Listed.rare) (funext (Proof.room_eq rooms)) (c · |>.1) (formed · |>.1)
    (fun m w w' x y e k => Proof.valid (i := m.1) ((Subtype.ext e.symm : w' = Weights.at w m.1) ▸ (Final.Proof.relation_iff (rooms.setup m.1) w' m.2 x y).1 k))
    (fun m w s _ _ _ k => (Final.Proof.right_iff (rooms.setup m.1) (Weights.at w m.1) (Safeguard.at s m.1) ..).1 k) (Final.Proof.facts _).2.1.some (formed · |>.2.1)
    (fun i m => by rw [(Final.Proof.at_seats _ m).1, ← (formed i).2.1, List.length_append]; exact Nat.le_add_right ..) (Proof.apart rooms) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num) (c · |>.2.1) fun i j => (formed i).2.2 j
end Final.Rooms
end KL
