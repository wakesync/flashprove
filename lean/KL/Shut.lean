-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Shut.lean: what is read from files has shut doors, and what passes there trusts nothing. -/
import KL.AnyTexts
import KL.KlpRooms
import KL.BondMain
import KL.FinalServe
import KL.FinalEntry
namespace KL.Shut
open KL.Klv KL.Main
def _root_.KL.Klv.Papers.Shut (T : Papers) : Prop := T.model.part.door = .shut ∧ T.guard.part.door = .shut ∧ T.part.door = .shut
/-- No schedule has the move trust. -/
def _root_.KL.Klv.Papers.Scripted (T : Papers) : Prop := ∀ b, (T.pair.online b).all (!·.trusts) ∧ ∀ g l, ((T.pair.side g).tie l b).moves.all (!·.trusts)
def _root_.KL.Draft.Scripted (D : Draft) : Prop := ∀ mine P, Cue.act (.know mine (.trust P)) ∉ D.cues

/-! ## The four readers -/
theorem bind_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {y} (h : x >>= f = .ok y) : ∃ a, f a = .ok y := by cases x; cases h; exact ⟨_, h⟩
theorem half_shut {t c r l f b i w x y z} : (half t (Main.bare c r l f b i) w x y z).part.door = .shut := by cases w <;> rfl
/-- **Texts.** -/
theorem texts {src T g} (h : papers src = .ok (T, g)) : T.Shut := by
  unfold papers at h; dsimp only at h; split at h; swap; · cases h
  repeat' first | (obtain rfl := (Prod.mk.inj (Except.ok.inj h)).1; exact ⟨half_shut, half_shut, rfl⟩) | (replace h := bind_ok h; obtain ⟨_, h⟩ := h) | split at h | cases h
/-- **Kept and sealed files.** -/
theorem kept {a k} (h : readKept a = some k) : k.papers.Shut := by
  unfold readKept at h; split at h; swap; · cases h
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
/-- **Held files.** -/
theorem held {a t} (h : readThin a = some t) : t.papers.Shut := by
  unfold readThin at h; split at h; swap; · cases h
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
/-- **What rooms share.** -/
theorem ground {a G} (h : Klp.Rooms.read a = some G) : G.model.part.door = .shut ∧ G.guard.part.door = .shut := by
  simp only [Klp.Rooms.read, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, h, _, -, rfl⟩ := h
  unfold Klp.Rooms.head at h; split at h; swap; · cases h
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, -, rfl⟩ := h; exact ⟨rfl, rfl⟩
/-- **A twin's line**, as klo takes it. -/
theorem line (x : Bond.Twin) : x.shut.strap.told.1.part.door = .shut := rfl
/-- A program on pinned texts says no or runs behind shut doors. -/
theorem onPinned {β} (no : β) (go pin src) : pinned no go pin src = no ∨ ∃ T : Papers, T.Shut ∧ pinned no go pin src = go T (laidOf src) :=
  (pinned_eq no go pin src).imp_right fun ⟨_, T, a, b⟩ => ⟨T, texts a, b⟩
theorem onTwin {T B : Papers} (a : T.Shut) (b : B.Shut) (laid proofs guard) : ((Bond.rootOf B laid proofs).on T guard).Shut := by
  cases guard; exacts [⟨a.1, b.2⟩, ⟨b.1, a.2.1, b.2.2⟩]
theorem read {files : Final.PublicFiles} {pin src statement tokens} (r : files.Read pin src statement tokens) : files.schedules.Shut := texts r.read.1
/-- The intake of all programs. -/
theorem intake : Final.fromTexts.door = .shut ∧ ∀ src, ∀ x ∈ Final.fromTexts.parse src, x.1.Shut := ⟨rfl, fun _ _ h => texts (Final.parse_iff.1 h).1⟩

/-! ## The checks -/
theorem counted {cfg ms z more rules luck seen A} (h : Swift.counted cfg ms z more rules luck seen .shut = .ok A) : ms.all (!·.trusts) := by
  unfold Swift.counted at h; rw [if_neg (by simp)] at h; split at h; exacts [(nomatch h), not_not.1 ‹_›]
variable {T : Papers} (shut : T.Shut)
include shut
theorem schedules {round total R} (h : prepared T true round total = some R) : T.Scripted := fun b => by
  obtain ⟨-, -, once, batch⟩ := prepared_safe (M := ⟨⊤, ⊤, ⊤, ⊤⟩) h
  refine ⟨?_, fun g l => ?_⟩
  · have := batch b; unfold Pair.ahead at this
    cases e : T.pair.tried (T.pair.online b) T.pair.begin <;> rw [e] at this; · cases this
    rw [Pair.tried, show T.pair.batch.door = _ from shut.2.2] at e; exact counted e
  · have := once g l b
    rw [Programs.aheadTie, Swift.ahead, show (T.pair.side g).once.door = .shut by cases g; exacts [shut.1, shut.2.1]] at this
    revert this; cases e : Swift.counted _ _ _ _ _ _ _ _ <;> intro this; exacts [(nomatch this), counted e]
/-- **The checks ahead of all proofs**, of setups, judges and twins. -/
theorem ahead {round total proofs rest R} (h : before T round total proofs rest = some R) : T.Scripted := schedules shut (before_ok h).1
omit shut
theorem cues {J} : ∀ {cs n b b'}, Brain.run J cs n b = .ok b' → ∀ mine P, Cue.act (.know mine (.trust P)) ∉ cs
  | [], _, _, _, _, _, _ => nofun
  | _ :: _, _, _, _, h, mine, P => fun m => by
    simp only [Brain.run] at h; split at h; · cases h
    rename_i e
    rcases List.mem_cons.1 m with rfl | m
    exacts [(nomatch (Option.ite_none_right_eq_some.1 e).2), cues h mine P m]
theorem draft {D : Draft} {cfg first second certs owed slots size h test} (e : D.check cfg first second certs owed slots size h test) : D.Scripted := by
  simp only [Draft.check, decide_eq_true_eq, Option.any_eq_true] at e
  obtain ⟨-, b, r, -⟩ := e
  unfold Except.toOption at r; split at r <;> cases r
  exact cues ‹_›
theorem side {S H certs D more} (e : Plans.swift S H certs D more) (s d) (lt : d < S.batch.rules.length) : (D false s d).Scripted := draft ((everyPlan_ok (of_decide_eq_true e).2.1).2 s d lt)
include shut
/-- **The check of plans**, at each branch. -/
theorem plans {X proofs most} (h : honest T X proofs most) (s d) : (d < T.part.rules.length → (X.online s d).Scripted) ∧ ∀ g, d < (T.pair.side g).batch.rules.length → (X.once g s d).Scripted := by
  simp only [honest, Bool.and_eq_true] at h
  have e := ((Door.or_iff.1 h.1.1.1).resolve_left (by rw [show T.pair.batch.door = _ from shut.2.2]; simp)).2
  obtain ⟨a, -, e⟩ := (Bool.and_eq_true_iff.1 ((abreast_eq ..).symm.trans e)).imp of_decide_eq_true of_decide_eq_true
  exact ⟨fun lt => draft ((everyPlan_ok e).2 s d lt), fun g => side (a g) s d⟩
theorem links {X} (h : honestLinks T X) (g s d) : d < (T.pair.atLink.side g).batch.rules.length → (X.renewed.once g s d).Scripted := by
  simp only [honestLinks, Bool.and_eq_true] at h
  exact side (of_decide_eq_true ((Door.or_iff.1 h.1).resolve_left (by rw [show T.pair.batch.door = _ from shut.2.2]; simp)).2 g).1 s d
omit shut
/-- **A setup that is read from texts** has shut doors and no trust, and so have its provider's plans. -/
theorem setup (S : Final.Setup) {pin src statement tokens} (r : S.Read pin src statement tokens) : let T := S.schedules
    T.Shut ∧ T.Scripted ∧ ∀ (P : Final.Provider S) s d, (d < T.part.rules.length → (P.plans.online s d).Scripted) ∧ ∀ g, d < (T.pair.side g).batch.rules.length → (P.plans.once g s d).Scripted := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 S.accepted; rw [Final.Proof.ahead_eq] at h
  exact ⟨read r, ahead (read r) h, fun P => plans (read r) (Final.Proof.planned P)⟩
end KL.Shut
