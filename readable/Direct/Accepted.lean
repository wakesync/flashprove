-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a text owes, so that its papers pass the checks of KL. -/
import Direct.Papers
import KL.FinalOnceEntry
namespace Readable.Key
open KL KL.Klv KL.Bridge KL.Final FlashProve VerifiableInference HashCore.F128
variable (K : Key) (N : Labels) (H : Hiding) (A : Asides)
def files (layout : Bridge.Setup) (further : Option (Says.Further × String)) : Final.PublicFiles := ⟨⟨K.papers N H A, ⟨[], [], []⟩, layout, [], []⟩, further, K.shared⟩
def OnceScoped (g l : Bool) : Prop := let S := (K.thin N A).pair.side g; let t := (K.side g).tie l []
  Scoped (S.cfg false) (K.onceSteps H g l) (S.start false) ((K.side g).program l).checks (K.onceGoal N A g l).ids
    [.pinned copyRows copy t.z S.rows (S.codeAt true), .outside copy t.z S.rows (S.codeAt true)] [t.ans, t.z]
def BatchScoped : Prop := let S := (K.thin N A).pair; Scoped S.config (K.batch.moves H.batch) S.begin K.batch.checks (K.batchGoal N A).ids [] []
def OnceSound (g l : Bool) : Prop := let S := (K.thin N A).pair.side g; Argues (S.cfg false) (K.onceMoves N H A g l) (S.start false)
def BatchSound : Prop := let S := (K.thin N A).pair; Argues S.config (K.batchMoves N H A) S.begin
/-- Sizes of a commitment. -/
def _root_.Readable.Committed.Sized (C : Committed) : Prop := (C.code C.symbols).johnson ∧ (C.code C.copySymbols).johnson ∧ 0 < C.columns ∧ 0 < C.rows + C.spare ∧ C.skipped ≤ C.tails
/-- **The programs run, are sound, and their errors add up.** -/
structure Runs : Prop where
  doors : (∀ g, (A.once g).door = .opened) ∧ A.batch.door = .opened
  form : (∀ g l, K.OnceScoped N H A g l) ∧ K.BatchScoped N H A
  sound : (∀ g l, K.OnceSound N H A g l) ∧ K.BatchSound N H A
  apart : (∀ g, (((K.slim N).pair.side g).start false).ids.Nodup) ∧ (K.slim N).pair.begin.ids.Nodup
  nameless : (∀ g, (A.once g).rule.names = []) ∧ A.batch.rule.names = []
  sized : (∀ g, (K.side g).Sized) ∧ K.slots < 2 ^ 32
  indexed : (K.thin N A).pair.indexed
  counted : let R := K.ready N H; (K.slim N).pair.counted (fun g l => pick ((if g then R.guard else R.model) l)) (pick R.batch) (1 / 2 ^ 128) perCheck
variable {K N H A}
theorem Runs.prepared (r : K.Runs N H A) : prepared (K.papers N H A) true (1 / 2 ^ 128) perCheck = some (K.ready N H) := by
  let T := K.papers N H A; let U := { T with moves := ([], none) }; let R := K.ready N H
  have once g l : (U.pair.side g).aheadTie l false = .ok ((if g then R.guard else R.model) l).1 := by
    have := counted_open (rules := if l then none else some [(A.once g).rule]) (by cases g <;> exact ⟨rfl, rfl⟩) rfl (r.form.1 g l) (List.Subset.refl _) (by cases l <;> simp) (r.sound.1 g l)
    rw [← r.doors.1 g] at this
    cases g <;> cases l <;> exact congrArg (Except.map Prod.fst) this
  have batch : T.pair.ahead false = .ok R.batch.1 := by
    have := counted_open (rules := some [A.batch.rule]) ⟨rfl, rfl⟩ rfl r.form.2 (List.Subset.refl _) (by simp) r.sound.2
    rw [← r.doors.2] at this
    unfold Pair.ahead; erw [show T.pair.tried _ _ = _ from this]; rfl
  have tie g : ties (U.pair.side g) (bif g then U.guard else U.model) = some (if g then R.guard else R.model) := by
    have (a b : Ahead × Ahead) (f : Bool → Ahead × Ahead) (x : a = f false) (y : b = f true) : some (fun l : Bool => if l then b else a) = some f := congrArg _ (funext fun l => by cases l; exacts [x, y])
    have k : ties (U.pair.side g) (bif g then U.guard else U.model) = (both false ((U.pair.side g).aheadTie false)).bind fun a => (both false ((U.pair.side g).aheadTie true)).map fun b linking => if linking then b else a := by cases g <;> rfl
    simp only [k, both, once, Bool.false_eq_true, if_false]
    cases g <;> exact this _ _ _ rfl rfl
  have sane : U.pair.sane := decide_eq_true ⟨fun g => by
      obtain ⟨a, b, c, d, e⟩ := r.sized.1 g
      have x := r.apart.1 g; have y := r.nameless.1 g; have z := r.doors.1 g
      cases g <;> exact ⟨decide_eq_true ⟨Bool.forall_bool.2 ⟨a, b⟩, Nat.lt_add_of_pos_left c, d, rfl, ⟨Nat.two_pow_pos _, e⟩,
        Bool.forall_bool.2 ⟨⟨apart_of x, List.forall_mem_singleton.2 y⟩, apart_of (show [dom, KL.given, givenAns, givenZ, givenVal, wts, copy, KL.mask].Nodup by decide), List.forall_mem_singleton.2 rfl⟩⟩, alone_open z rfl⟩,
    r.sized.2, apart_of r.apart.2, List.forall_mem_singleton.2 r.nameless.2, r.indexed⟩
  have a := tie false; have b := tie true
  unfold Klv.prepared
  simp only [told_eq, Task.spawn, if_true, Papers.once]
  erw [a, b, show both _ _ = both false T.pair.ahead from rfl, both, if_neg Bool.false_ne_true, batch]
  refine if_pos ⟨sane, ?_⟩
  exact r.counted
variable (K N H A) (L : Bridge.Setup) (further : Option (Says.Further × String))
/-- **All that Accepted and Listed ask**, but for the function's part. -/
structure Passes : Prop extends K.Runs N H A where
  risk : (K.thin N A).pair.risk ≤ strung
  certified : ∀ G : Ground p128, G.gen = K.kinds.gen _ → Certified G A.certs
  far : let T := K.thin N A; ∀ M h, Listed.Good h → (T.guarded M).Far ((Compiler.drawString T.index.pieces).evaluate h)
  calls : (K.papers N H A).pair.calls ≤ 2 ^ 48
  tied : tied (K.papers N H A) L ∧ (readsOf (K.papers N H A)).length ≤ 32
  plain : (∀ R ∈ (A.once true).laws, .format ∉ R.gives.debts) ∧ (∀ q ∈ (K.slim N).lists, q.1 ∉ K.batch.drawn.map (·.1)) ∧ K.safeguard.spare = 0
  grants : grants (K.thin N A)
  shapes : Cards.shapeFaults (K.papers N H A) L ++ Cards.estates (K.papers N H A) L = [] ∧ K.terms.heats = 0
/-- The function's part: sizes, and behind the door its debts. -/
def Agrees : Prop := let U := (K.thin N A).unfed; match further with
  | none => (bif K.shared then sharedFaults else pairFaults) U L [] [] = []
  | some (X, text) => X.takes (K.papers N H A) L text ∧ X.faultsBy U L [] [] K.shared = []
variable {K N H A L further}
theorem Passes.ahead (r : K.Passes N H A L) (a : K.Agrees N H A L further) : (K.files N H A L further).ahead () = some (K.ready N H) := by
  have fit : Cards.Thin.fit (K.papers N H A) L := decide_eq_true ⟨r.calls, r.tied.1, decide_eq_true ⟨⟨r.plain.1, r.plain.2.1⟩, fun _ _ => List.nil_subset _, .inl r.plain.2.2⟩⟩
  have rest : Proof.rest (K.files N H A L further) () := by
    unfold Proof.rest files Agrees at *; revert a
    rcases further with _ | ⟨X, _⟩
    · cases K.shared <;> exact fun a => Bool.and_eq_true_iff.2 ⟨fit, Bool.and_eq_true_iff.2 ⟨List.isEmpty_iff.2 a, r.grants⟩⟩
    · exact fun a => Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨fit, a.1⟩, Bool.and_eq_true_iff.2 ⟨List.isEmpty_iff.2 a.2, r.grants⟩⟩
  have sure : certifiedBy ⟨[], [], []⟩ A.batch.door K.kinds A.certs := Door.or_iff.2 (.inl ⟨r.doors.2 ▸ Door.opened_lets.2 trivial, r.certified⟩)
  rw [Proof.ahead_eq]
  simp only [before, told_eq, Task.spawn, Option.filter_eq_some_iff]
  exact ⟨⟨⟨r.prepared, decide_eq_true ⟨r.risk, rfl⟩⟩, sure⟩, rest⟩
theorem Passes.listed (r : K.Passes N H A L) : (K.files N H A L further).Listed :=
  ⟨Door.or_iff.2 (.inl ⟨show A.batch.door.lets _ from r.doors.2 ▸ Door.opened_lets.2 trivial, r.far⟩), ⟨(List.length_map _).trans_le r.tied.2, .inl (r.doors.2 ▸ Door.opened_lets.2 trivial :)⟩, r.shapes⟩
def Passes.setup (r : K.Passes N H A L) (a : K.Agrees N H A L further) : Final.Setup := ⟨_, Option.isSome_iff_exists.2 ⟨_, r.ahead a⟩, r.listed⟩
/-- The form that keys ask. -/
theorem Passes.formed (r : K.Passes N H A L) (a : K.Agrees N H A L further) (fit : Once.Proof.BatchFits (K.slim N) (K.ready N H)) (once : (K.kept N H).formedOnce) :
    (K.files N H A L further).FormedOnce ∧ (K.files N H A L further).Unlisted := Once.Proof.formed (r.ahead a) fit once
end Readable.Key
