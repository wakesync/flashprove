-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A run whose steps read no advice plays its tree without it. -/
import Direct.Later
import KL.PathsFormed
import KL.BinKit
noncomputable section
namespace Readable.Direct
open KL Function
variable [Setting] {last c : Script} {result : List ℕ} {ω ω' : World} {t : Tree} {A : Leaves F}
def Script.reads (c : Script) : List ℕ := readBySteps c.steps c.indexSteps c.checks c.fed c.covers c.delegated
def Script.Clean (c : Script) : Prop := Tame c.reads ∧ ∀ a ∈ c.marks, ¬a.advised
theorem Script.Clean.plain (h : Setting.parameters.advice = false) : c.Clean :=
  ⟨by simp [Tame, Parameters.lazy, h], fun a _ => by cases a <;> simp [Seen.advised, Advised, Parameters.lazy, h]⟩
theorem Tame.mono {l l'} (h : Tame l) (s : l' ⊆ l) : Tame l' := fun a i m => h a i (s m)
theorem Tame.not {l i} (h : Tame l) (m : i ∈ l) : ¬Advised i := fun a => by
  have := of_decide_eq_true (h a.1 i m); have := of_decide_eq_true a.2; omega
local macro "within" : tactic => `(tactic| (intro i; simp +contextual [Script.reads, readBySteps, Script.emit, Script.cover, Script.named,
  Script.noted, Script.run, Step.reads, or_imp, -List.mem_flatMap, -List.mem_filterMap, -List.mem_map, *]))
theorem Acted.clean (h : Acted last result c ω t) (clean : last.Clean) : c.Clean := by
  induction h
  case accept => exact clean
  case mark ih => exact ⟨ih.1, fun a m => ih.2 a (.tail _ m)⟩
  case index a _ _ _ _ _ ih => exact (ih 0 0).imp_left (·.mono (by clear * - a; within))
  case send ih | commit ih | query ih | pick ih => exact (ih 0).imp_left (·.mono (by clear * -; within))
  case handOver a _ _ _ _ _ _ ih => exact (ih 0).imp_left (·.mono (by clear * - a; within))
  case own ih | draw ih | define ih | ghost ih | check ih | feed ih => exact ih.imp_left (·.mono (by clear * -; within))
  case reveal ih | strings ih | listed ih | drawn ih => exact ih 0
  all_goals assumption
def Point.over (x : Point) (a : Leaves F) : Point := { x with τ i := if Advised i then a i else x.τ i }
/-- ω' is ω without the advice, whose values are A. -/
structure Under' (ω ω' : World) (A : Leaves F) : Prop where
  has : ∀ x a, ω'.has x → (∀ k < ω.advised, a (2 ^ 41 + 8 * k) = A (2 ^ 41 + 8 * k)) → ω.has (x.over a)
  seen : ∀ a, ω.seen a → ¬a.advised → ω'.seen a
namespace Under'
variable (u : Under' ω ω' A)
include u
theorem at' {x} (m : ω'.has x) : ω.has (x.over A) := u.has x A m fun _ _ => rfl
theorem and {new p} (h : ∀ (x : Point) a, p x.τ x.hid x.ρ x.raw → p (x.over a).τ x.hid x.ρ x.raw := by exact fun _ _ => id) : Under' (ω.and new p) (ω'.and new p) A :=
  ⟨fun x a m e => ⟨u.has x a m.1 e, h x a m.2⟩, fun a m n => m.imp_left (u.seen a · n)⟩
theorem shows {id v sealed} (h : Real id) : Under' (ω.shows id v sealed) (ω'.shows id v sealed) A :=
  u.and fun _ _ => by cases sealed; exacts [(if_neg h.not).trans, fun e => e]
theorem holds {i v} (h : ω.Holds i v) (n : ¬Advised i) : ω'.Holds i v := ⟨u.seen _ h.1 n, fun _ m => (if_neg n).symm.trans (h.2 (Point.over _ A) (u.at' m))⟩
theorem scopes {vs ts more} (h : ω.Scopes vs ts more) (n : Tame (ids ts)) : ω'.Scopes vs ts more :=
  ⟨fun i m => (h.1 i m).imp_left (u.seen _ · (n.not m)), fun k m => (h.2.1 k m).imp fun _ e => u.seen _ e nofun, h.2.2⟩
theorem body {vs ts v} (h : ∀ x, ω.has x → bodyVal x.τ x.ρ vs [] ts = v) (n : Tame (ids ts)) (x) (m : ω'.has x) : bodyVal x.τ x.ρ vs [] ts = v := by
  rw [← h _ (u.at' m)]; unfold bodyVal; congr 1; funext l
  exact sumT_congr (σ' := (x.over A).τ) _ (fun _ e => (if_neg (n.not e)).symm) (fun _ _ => rfl) fun _ _ _ _ => rfl
theorem records {a b} (h : Records ω a b) (n : ∀ o z, a = .answers o z ∨ a = .late z → ¬Advised z) : Records ω' a b := by
  cases a <;> cases b <;> first | exact h | exact ⟨h.1, u.holds h.2 (n _ _ (.inl rfl))⟩ | exact ⟨h.1, u.holds h.2 (n 0 _ (.inr rfl))⟩
end Under'
theorem Acted.under (h : Acted last result c ω t) (clean : last.Clean) (out : Tame result) :
    ∀ {ω' A}, Under' ω ω' A → Plays last result c ω' t := by
  have next (c : Script) b : Real (c.next b) := .inl (by unfold Script.next; split <;> omega)
  have computed (c : Script) : Real c.computed := .inr (by unfold Script.computed; omega)
  have checks {ts} {x : Point} {A} (n : Tame (ids ts)) : Claim.check x.τ x.ρ ⟨[], ts⟩ ↔ Claim.check (x.over A).τ x.ρ ⟨[], ts⟩ :=
    Bool.eq_iff_iff.1 (Claim.check_congr fun _ e => (if_neg (n.not e)).symm)
  induction h <;> intro ω' A u
  case accept h =>
    refine .accept (List.forall₂_iff_zip.2 ⟨h.length_eq, fun m => ((List.forall₂_iff_zip.1 h).2 m).imp (u.holds · (out.not (List.of_mem_zip m).1)) ?_⟩)
    exact fun g y e => ⟨u.seen _ (g y e).1 nofun, fun x m => (g y e).2 (Point.over _ A) (u.at' m)⟩
  case any ih => exact .any _ (ih u)
  case tag ih => exact ih ⟨u.1, u.2⟩
  case send a b h ih => exact .send a (u.records b (by rintro _ _ (rfl | rfl) <;> exact ((h 0).clean clean).1.not ((by within : [_] ⊆ _) (.head _)))) fun x => ih x (u.shows (next ..))
  case commit a _ ih => exact .commit a fun x => ih x u.and
  case query a b d e f g k h ih =>
    exact .query a (u.seen _ b nofun) (fun _ m => d (Point.over _ A) (u.at' m)) (u.seen _ e nofun)
      (u.holds f (((h 0).clean clean).1.not ((by within : [_] ⊆ _) (.head _)))) g k fun x => ih x (u.shows (next ..))
  case reveal a b _ ih => exact .reveal (u.seen _ a.1 nofun) (fun _ m => b (Point.over _ A) (u.at' m)) fun x => ih x (u.shows (.inl a.2))
  case pick a b d _ ih => exact .pick a b d fun x => ih x u.and
  case tie a _ ih => exact .tie a (ih u.and)
  case mark a h ih => exact .mark (u.seen _ a ((h.clean clean).2 _ (.head _))) (ih u)
  case vouch a _ ih =>
    have n i : ¬Advised i := by simp [Advised, Parameters.lazy, a.1]
    exact .vouch ⟨fun z m => (congrArg _ (funext fun i => (if_neg (n i)).symm)).trans (a.2.1 (z.over A) (u.at' m)), fun l m => u.seen _ (a.2.2 l m) (n _)⟩ (ih u)
  case note ih => exact .note (ih u)
  case foretell a _ ih => exact .foretell a (ih u)
  case advise ω v _ a _ ih =>
    have adv : Advised (2 ^ 41 + 8 * ω.advised) := ⟨a.1, decide_eq_true (by omega)⟩
    refine ih (A := update A (2 ^ 41 + 8 * ω.advised) v) ⟨fun x b m e => ⟨u.has x b m fun k l => (e k (Nat.lt_succ_of_lt l)).trans (update_of_ne (by omega) ..),
      (if_pos adv).trans ((e _ (Nat.lt_succ_self _)).trans (update_self ..))⟩, fun b m n => u.seen b (m.resolve_right fun m => n (List.mem_singleton.1 m ▸ adv)) n⟩
  case know a _ ih => exact .know (fun _ m => a (Point.over _ A) (u.at' m)) (ih u)
  case hint ih => exact .hint (ih u)
  case own ts passes _ a b h ih =>
    have n : Tame (ids ts) := (h.clean clean).1.mono (by within)
    refine .own ⟨u.scopes (a.1 n) n, a.2⟩ (fun x m => (checks n).trans ((b n (Point.over _ A) (u.at' m)).trans (iff_of_eq (congrArg passes (funext fun k => if_neg (Real.not (.inl ?_))))))) (ih u)
    simp only [ownNumber, mask]; split <;> omega
  case draw a _ ih => exact .draw a (ih u)
  case strings a b d e f _ ih => exact .strings a b d e f fun x => ih x u.and
  case made a b d e _ ih => exact .made (u.seen _ a nofun) b d (fun _ m => e (Point.over _ A) (u.at' m)) (ih (u.and fun _ _ => (if_neg (next ..).not).trans))
  case define ts _ _ a b h ih =>
    have n : Tame (ids ts) := (h.clean clean).1.mono (by within)
    exact .define (u.scopes (a n) n) (u.body (b n) n) (ih (u.shows (computed _)))
  case ghost g _ _ a b d h ih =>
    have n : Tame g.ids := (h.clean clean).1.mono (by within)
    exact .ghost (fun i m => u.seen _ (a n i m) (n.not m)) b (fun _ m => (g.congr fun _ e => (if_neg (n.not e)).symm).trans (d n (Point.over _ A) (u.at' m))) (ih (u.shows (computed _)))
  case check ts _ _ a b h ih =>
    have n : Tame (ids ts) := (h.clean clean).1.mono (by within)
    exact .check (u.scopes (a n) n) (fun x m => (checks n).trans (b n (Point.over _ A) (u.at' m))) (ih u)
  case feed a h ih => exact .feed ⟨u.seen _ a.1 ((h.clean clean).1.not ((by within : [_] ⊆ _) (.head _))), a.2⟩ (ih u)
  case list a _ ih => exact .list a (ih u)
  case listed a _ ih => exact .listed a.1 fun x => ih x (u.shows a.2)
  case drawn a _ ih => exact .drawn a fun x => ih x (u.shows (computed _))
  case index ts _ _ _ a b d e f h ih =>
    have n : Tame (ids ts) := ((h 0 0).clean clean).1.mono (by within)
    exact .index (ω₀ := { ω' with seen := Seen.first, first _ := id }) a ⟨⟨le_rfl, fun _ => id, ω'.first, fun _ _ => id⟩, fun _ => id, b.2.2⟩ d e
      ⟨u.scopes (f n).1 n, u.body (f n).2 n⟩ fun x y => ih x y ⟨fun x a m e => ⟨b.1.2.1 _ (u.has x a m.1 e),
        m.2.imp_right (if_neg (Real.not (.inl (by decide)))).trans⟩, fun a m n => m.imp_left (b.2.1 a · n)⟩
  case handOver X _ _ _ _ a b d e f g h ih =>
    have n : Tame (X.outputs :: X.inputs) := ((h 0).clean clean).1.mono (by clear * -; within)
    exact .handOver a b d e (List.forall₂_iff_zip.2 ⟨f.length_eq, fun m => u.holds ((List.forall₂_iff_zip.1 f).2 m)
      (n.not (.tail _ (e ▸ .tail _ (List.of_mem_zip m).1)))⟩) (u.holds g (n.not (.head _))) fun x => ih x (u.shows (next ..))
theorem Acted.plays (h : Acted last result c .bare t) (clean : last.Clean) (out : Tame result) : Plays last result c .bare t :=
  h.under clean out (A := 0) ⟨fun _ _ m _ => ⟨fun i e => (if_neg fun a => Setting.plain i e a.2).trans (m.1 i e), m.2⟩, fun _ m _ => m⟩
end Readable.Direct
