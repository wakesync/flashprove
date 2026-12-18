-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The plans of the text's key. -/
import Direct.HonestJob
import Direct.HonestLinkText
import Direct.Formed
import Prover.Readers
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Roll
local notation "F" => ZMod prime
local notation "Values" => List ℕ → ZMod prime
/-- **A one-time text has an honest twin**, for secrets of this kind. -/
def OnceProved (x : Text) (role : Role) (f : Frame) (secret : Values → Prop) : Prop := let p := x.parameters; (p.Plain ∧ p.owns = 0) ∧ ∃ m, x.run = m >>= Tie.finish ∧
  ∀ (P : Program) (X : Given) (Q : Play) notes, X.parameters ∈ [p, x.direct.parameters] → (1, f.n, f.cards * f.rows.sum) ∈ X.words ∧ [2, 3] ⊆ X.shown →
    (p.delegates → indexZ ∈ X.shown) → f.cards * f.rows.sum ≠ 0 → 0 < f.length → Q.kept = [f.kept KL.given f.randomness wts, f.copy.kept KL.copy f.randomness wts] →
    ProvesText P X Q [(givenAns, .answers KL.given givenZ)] (.start Q.keptAt)
      (fun _ w => secret (w wts) ∧ clip [f.length - 1, f.cards * f.rows.sum - 1] (w wts) = w wts) ⊤ role m notes
theorem link_proved (f secret) : OnceProved (linkText f) (.link f) f secret := ⟨⟨rfl, rfl⟩, _, rfl, fun _ _ _ _ p given _ pos _ kept =>
  proves_link pos (by simp only [List.mem_cons, List.not_mem_nil, or_false] at p; rcases p with p | p <;> rw [p] <;> exact ⟨rfl, rfl⟩) given (.head _) kept⟩
variable (x : Inputs) (K : Key) (N : Labels) (L : Setup) (J : Roll.Job) (M : Meaning) (mask : (List ℕ → List ℕ) → (ℕ → ℕ → F) → Leaves F → Values)
/-- **So has a batch's.** Masks read what the run notes ahead. -/
def BatchProved (y : Text) (choices : Choices) : Prop := y.parameters.share = 0 ∧ ∃ proof, y.run = checkedByReaders proof >>= finishBatch ∧
  (∀ [Setting], Setting.parameters ∈ [y.parameters, y.direct.parameters] → (K.listing.batchGiven N Setting.parameters Setting.future J.Fits).Frames → ∃ v, den .bare proof v) ∧
  ∀ z ∈ [y, y.direct], z.expand choices = .ok K.batch → let future := z.future choices; let K := K.listing; let W := K.promise N L J M (mask future)
    let R := K.batchRig N (listing K N) (K.asides N L J M) W; let wit := batchWitness R W.aim (K.papers N (listing K N) (K.asides N L J M)).pair
    (∀ τ h, wit τ h.leaves → ∃ a, R.whom W.held τ h a) ∧
    ProvesText K.batch (K.batchGiven N z.parameters future J.Fits) R.P [] (.start R.P.keptAt) wit (R.whom W.held) (.batch x) (checkedByReaders proof) K.batch.notes.toList
def Inputs.Proved : Prop := ∀ T, x.texts = .ok T → OnceProved T.modelProof (.commit x false) T.modelFrame M.Format ∧ OnceProved T.guardProof (.commit x true) T.guardFrame M.Shaped ∧
  BatchProved x K N L J M mask T.batch (x.choices "proof")
variable {x K N L J M mask} {passes : Program → Bool}
  (witnessed : ∀ P, passes P → ∀ c ∈ P.circuit, c.compiles (P.handed c) P.data (N.files c.file))
include witnessed
theorem Text.Gives.law {y : Text} {choices P} (h : y.Gives choices passes P) : ∃ z ∈ [y, y.direct], z.expand choices = .ok P ∧
    ∀ c ∈ P.circuit, z.parameters.direct ∨ c.compiles (P.handed c) P.data (N.files c.file) :=
  h.elim (fun h => ⟨_, .head _, h.1, fun c m => .inr (witnessed P h.2 c m)⟩) fun h => ⟨_, .tail _ (.head _), h, fun _ _ => .inl rfl⟩
theorem OnceProved.spoken {y role f secret choices H A g l} (h : OnceProved y role f secret) : let C := K.side g; let P := C.program l
    y.Gives choices passes P → C = f.committed C.commit C.link → C.Sized → P.kinds = [] → (y.parameters.delegates → P.index.isSome) → ∃ p future, p.owns = 0 ∧ ∃ z : P.Spoken (K.onceGiven N p future g l)
      (K.onceRig N H A g l).P [(givenAns, .answers KL.given givenZ)] (fun _ w => secret (w wts) ∧ clip ((K.slim N).pair.side g).shape (w wts) = w wts) ⊤, z.Of y choices role := by
  intro C P gives is sized kinds index
  obtain ⟨p, _⟩ := y; obtain ⟨a, m, rfl, h⟩ := h
  obtain ⟨z, u, e, law⟩ := gives.law witnessed
  have shape : ((K.slim N).pair.side g).shape = [C.columns + C.tails - C.tails - 1, C.rows + C.spare - 1] := by cases g <;> rfl
  have kept : (K.onceRig N H A g l).P.kept = let row id n := keptRows id n (C.rows + C.spare) (C.columns + C.tails) C.tails C.skipped wts
    [row KL.given C.symbols, row KL.copy C.copySymbols] := by cases g <;> cases l <;> rfl
  have pos := sized.2.2.2.1; have long := sized.2.2.1
  rw [is] at shape kept pos long; rw [shape, Nat.add_sub_cancel]
  have k := @h P (K.onceGiven N z.parameters (z.future choices) g l) _ P.notes.toList (List.mem_map_of_mem (f := (·.parameters)) u)
    ⟨by rw [Key.onceGiven, show K.side g = _ from is]; exact .head _, by simp [Key.onceGiven]⟩ (fun d => by
      obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (index d); simp [Key.onceGiven, show ((K.side g).program l).index = _ from e]) pos.ne' long
    (kept.trans (by simp only [Frame.kept, Frame.committed, Frame.copy, add_comm f.length]; rfl))
  refine ⟨z.parameters, z.future choices, ?_⟩
  rcases u with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
    exact ⟨a.2, ⟨_, m, fun (t : Tie) y => { y with result := (t.points.id, t.answers.id) }, choices, _, _, ⟨⟨_, e, .refl _⟩, fun _ _ => { Program.Within.refl _ with }, rfl⟩, Key.once_bound a.1.share, (absurd kinds ·), law, fun _ _ _ => ⟨0, trivial⟩, @k⟩, ⟨rfl, rfl⟩, by first | exact .head _ | exact .tail _ (.head _)⟩
omit witnessed
/-- The one-time texts, their choices and their provers. -/
def Texts.once (T : Texts) (x : Inputs) : (safeguard link : Bool) → Text × Choices × Role
  | false, false => (T.modelProof, x.choices "ranges", .commit x false) | false, true => (linkText T.modelFrame, x.choices "link", .link T.modelFrame)
  | true, false => (T.guardProof, x.choices "guard", .commit x true) | true, true => (linkText T.guardFrame, x.choices "guard-link", .link T.guardFrame)
variable (x K N L J M) in
/-- **The plans are the provers of Prover/Overview** on the texts of x: messages, promises and masks. Signs and picks are free. -/
def Key.Speaks (H : Hiding) (A : Asides) (X : Scrolls) : Prop := ∃ T mask future, (x.texts = .ok T ∧ x.Masks J mask) ∧
  let W := K.promise N L J M (mask future); ∃ z : K.Honest N H A W, z.future none = future ∧
  ∃ y : Provers (K.papers N H A).pair (K.onceListing H Key.offered false) (K.onceListing H Key.offered true) (K.batch.listing H.batch W.wit), (X = y.scrolls ∧ W.Has K N A y) ∧
    ((∀ g l, let q := T.once x g l; (z.once g l).Of q.1 q.2.1 q.2.2) ∧ z.batch.Of T.batch (x.choices "proof") (.batch x)) ∧
    ((∀ g, (z.once g false).By (y.once g) ∧ (z.once g true).By (y.renew g)) ∧ z.batch.By y.online) ∧
    ∀ i ∈ [2 ^ 24 + 15, 2 ^ 24 + 14], Key.Unnamed (K.papers N H A) X i
variable (x K N L J M) in
def Key.Voiced (P : Scrolls) : Prop := let H := Roll.listing K N; let A := K.asides N L J M
  K.Speaks x N L J M H A P ∧ ∀ X ∈ [P, Klp.Rooms.wide P], X.signed (K.papers N H A).pair
include witnessed
/-- **The plans of the text's key pass**, and their messages are those that the hints name. The premises on numbers are closed by evaluation. -/
theorem key_planned (plain : x.Seated) (twins : x.Twinned) (e : key x passes = .ok K) (proved : x.Proved K N L J M mask) (masks : x.Masks J mask)
    (numbers : K.small ∧ K.hides ∧ K.verdicts ≤ 2 ^ 127 ∧ ∀ g, (K.side g).Sized ∧ (K.side g).Rare) :
    let K := K.listing; let H := listing K N; let A := K.asides N L J M; let T := K.papers N H A; let U := (K.slim N).unfed
    K.Runs N H A → J.Placed U L → J.Lists K N → Blind (K.slim N) M → ∃ future, let W := K.promise N L J M (mask future); ∃ z : K.Honest N H A W,
      ∃ y : Provers T.pair (K.onceListing H Key.offered false) (K.onceListing H Key.offered true) (K.batch.listing H.batch W.wit),
      (W.Kept K N H A ∧ y.vows = fun g => (A.once g).rule) ∧ (∀ X ∈ [y.scrolls, Klp.Rooms.wide y.scrolls], Key.Served T X ∧
        (X.core T.pair).promised = [(J.vow U L).add (Roll.Job.mine U)] ∧ (X.core T.pair).promisedOnce = [] ∧ (X.core T.pair).guard.promisedOnce = []) ∧
      K.Voiced x N L J M y.scrolls := by
  intro K' H A T U runs placed lists blind
  obtain ⟨⟨t, coded, indexed, budget⟩, once, -⟩ := key_formed (H := H) plain twins e numbers.1 numbers.2.2.2 fun _ => rfl
  obtain ⟨Y, o⟩ := key_opened e; obtain ⟨a, b, advice, proof, is, acts, c⟩ := proved Y o.texts
  have index g : (K.side g).commit.index.isSome := Option.isSome_map.symm.trans (Option.isSome_map.symm.trans (Option.isSome_of_eq_some (once g).2.2))
  have spoken g l : ∃ p future, p.owns = 0 ∧ ∃ z : ((K'.side g).program l).Spoken (K'.onceGiven N p future g l) (K'.onceRig N H A g l).P [(givenAns, .answers KL.given givenZ)]
      (fun _ w => (if g then M.Shaped else M.Format) (w wts) ∧ clip ((K'.slim N).pair.side g).shape (w wts) = w wts) ⊤, let q := Y.once x g l; z.Of q.1 q.2.1 q.2.2 := by
    have s := (numbers.2.2.2 g).1; have k := once g; have i := index g
    cases g <;> cases l
    exacts [a.spoken witnessed o.weights.1 (congrArg (·.weights) o.is) s k.1 fun _ => i, (link_proved ..).spoken witnessed o.weights.2 (congrArg (·.weights) o.is) s k.2.1 nofun,
      b.spoken witnessed o.safeguard.1 (congrArg (·.safeguard) o.is) s k.1 fun _ => i, (link_proved ..).spoken witnessed o.safeguard.2 (congrArg (·.safeguard) o.is) s k.2.1 nofun]
  choose p future owns spoken named using spoken
  obtain ⟨z, u, ran, law⟩ := o.batch.law witnessed
  obtain ⟨some, c⟩ := c z u ran
  have among := u
  obtain ⟨q, rfl, advice, u⟩ : ∃ q, z = ⟨q, checkedByReaders proof >>= finishBatch⟩ ∧ q.share = 0 ∧ q ∈ [Y.batch.parameters, Y.batch.direct.parameters] := by
    have := List.mem_map_of_mem (f := (·.parameters)) u
    rcases u with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact ⟨_, congrArg (Text.mk _) is, advice, this⟩
  let ahead := Text.future ⟨q, checkedByReaders proof >>= finishBatch⟩ (x.choices "proof")
  let _ := blankSetting (X := K'.batchGiven N q ahead J.Fits) ⟨Key.batch_bound advice, .head _⟩
  obtain ⟨v, acts⟩ := acts u ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨own, s, Q, run, last, same⟩ := expand_ok ran
  obtain ⟨_, _, _, whole, -⟩ := c ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, -, means⟩ := means_last whole run
  have pins : K.batch.Pins := batch_pins (s := s) (choices := x.choices "proof") (fun n (m : _ ∈ (K'.batchGiven N q ahead J.Fits).shown) => by
    have : ownNumber n ∈ [0, 2, 3, 9, 10, indexZ] := by revert m; simp only [Key.batchGiven]; cases K'.batch.index <;> simp +contextual [or_imp]
    revert this; unfold ownNumber; split <;> simp [indexZ]; omega) acts (by simp only [bind, EStateM.bind, run, finishBatch, last, same]; rfl)
  let w : K'.Honest N H A (K'.promise N L J M (mask ahead)) := ⟨(·.elim q fun i => p i.1 i.2), (·.elim ahead fun i => future i.1 i.2), ⟨fun i => owns i.1 i.2, by
      show K.batch.own.map _ = (List.range' 1 q.owns).map _
      rw [same, List.map_map, show q.owns = s.owns from (congrArg (·.owns) means.parameters).symm, ← (readers_own run).1, List.map_map]; rfl⟩, fun g l => (spoken g l).voiced,
    Program.Spoken.voiced ⟨_, _, _, _, _, _, ⟨⟨_, ran, { Program.Within.refl _ with drawn := List.subset_append_right .. }⟩, fun _ _ => { Program.Within.refl _ with }, rfl⟩, Key.batch_bound advice,
      fun _ => congrArg (fun k : Key => listedKinds ++ k.kinds) o.is, law, some, @c⟩⟩
  obtain ⟨kept, free⟩ := Key.promise_kept (H := H) (maskOf := mask ahead) t placed lists blind
  obtain ⟨y, vows, k⟩ := Key.planned ⟨t, coded, fun g => by have := (numbers.2.2.2 g).1; cases g <;> exact this, runs.form, ⟨w.batch.recorded (.head _), fun g l => (w.once g l).recorded (.head _)⟩,
    numbers.2.1, .refl _, fun _ _ => List.nil_sublist _⟩ (prepared_safe (M := M) runs.prepared).1 kept w indexed ((congrArg (·.strings) o.is).trans_ne (show matrixStrings ≠ [] by decide +kernel)) (.head _) budget runs.doors ⟨pins, numbers.2.2.1⟩ free
  exact ⟨_, w, y, ⟨kept, vows.1⟩, k.1, ⟨Y, mask, _, ⟨o.texts, masks⟩, w, rfl, y, ⟨rfl, vows⟩, ⟨(named · · |>.voiced), Program.Spoken.Of.voiced ⟨⟨rfl, rfl⟩, among⟩⟩, k.2, Key.promise_unnamed t lists y vows⟩,
    Key.promise_signed t lists y (k.1 _ (.head _)).2.1⟩
end Readable
