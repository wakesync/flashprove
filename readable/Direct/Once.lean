-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One-time programs are sound, if their texts are. -/
import Direct.OnceNear
import Direct.ScopedPapers
import Direct.Finished
import Direct.Link
import Direct.Frame
import Protocol.Verifier
noncomputable section
namespace Readable.Direct
open KL KL.Klv
/-- The code of an index. -/
abbrev indexRule : KL.Code := codeOf (2 ^ 31) (2 ^ 27) 0
section
variable [Setting]
theorem start_fine : State.start.Fine ∧ State.start.pending = [] := ⟨fun _ => ⟨Lin.zero, (absurd rfl ·)⟩, rfl⟩
def NearIndex : Prop := ∀ rows ≠ 0, Public.Near Setting.ground.pt (Setting.start indexErrors) (Setting.start indexZ) rows indexRule
/-- The committed matrix. -/
def _root_.Readable.Frame.matrix (f : Frame) (l : List ℕ) : F := (f.oracle 1 0).value ((f.randomness + l.headD 0) :: l.tail)
theorem wp_proveLink {f : Frame} {oracles} (p : 0 < cardCount ∧ Setting.parameters.folds ∈ [1, 2]) (parted : f.Parted 1) :
    wp (proveLink.V (f.stackV 1 1) oracles) .start fun t _ => Tied t (f.oracle 1 0) ∧ True := by
  unfold proveLink.V Frame.stackV
  refine wp_then (wp_newStack rfl fun _ _ => parted) ?_
  rintro _ _ ⟨rfl, fine, -, t, rfl⟩
  exact wp_run' (wp_mono (wp_link (fine_start (μ := 0) (stack := #[]) start_fine p (by simp)) fine rfl) fun _ _ k => ⟨k, trivial⟩)
end
/-- **A one-time text ties the copy and shows R** of the matrix in this frame. -/
def ProvesOnce (x : Text) (f : Frame) (R : Values → Prop) : Prop := (x.parameters.owns = 0 ∧ x.parameters.Plain) ∧ ∃ m, x.run = m >>= Tie.finish ∧
  ∀ [Setting] direct, Setting.parameters = { x.parameters with direct } → Starts f 1 → (x.parameters.delegates → indexZ ∈ Setting.shown) →
    ∃ v, den .bare m v ∧ (f.Parted 1 → (x.parameters.delegates → NearIndex) → wp v .start fun t _ => Tied t (f.oracle 1 0) ∧ R f.matrix)
theorem ProvesOnce.mono {x f R R'} (h : ProvesOnce x f R) (g : ∀ w, R w → R' w) : ProvesOnce x f R' := h.imp_right <| .imp fun _ => .imp_right fun k _ d a b c =>
  (k d a b c).imp fun _ => .imp_right fun k u v => wp_mono (k u v) fun _ _ => .imp_right (g _)
theorem link_proves {f : Frame} (cards : 0 < f.cards) : ProvesOnce (linkText f) f ⊤ := by
  refine ⟨⟨rfl, rfl⟩, proveLink (f.stack 1 1) f.oracles, rfl, fun _ e h _ => ⟨proveLink.V (f.stackV 1 1) (Frame.oracles.V f),
    den_app (den_app proveLink.den (den_stack h)) (den_app Frame.oracles.den (den_refl ..)), fun parted _ =>
      wp_proveLink (by rw [cardCount, e]; exact ⟨cards, .tail _ (.head _)⟩) parted⟩⟩
/-- The text expands to P, whose circuit passes its check or isn't used. P has the index of the text. -/
structure Expands (x : Text) (files : ℕ → ByteArray) (P : Program) : Prop where
  run : ∃ direct choices, Text.expand { x with parameters.direct := direct } choices = .ok P ∧
    ∀ c ∈ P.circuit, direct ∨ c.compiles (P.handed c) P.data (files c.file)
  index : P.kinds = [] ∧ (x.parameters.delegates → P.near.map (·.2) = some indexRule)
def Framed (C : Committed) (f : Frame) : Prop := C.rows + C.spare = f.cards * f.rows.sum ∧ C.columns = f.length ∧ C.tails = f.randomness ∧
  C.skipped = padStartOf f.randomness ∧ C.symbols = f.n ∧ 0 < f.length
variable {K : Key} {N : Labels} {A : Asides} {g l : Bool} {x : Text} {f : Frame} {R : Values → Prop}
theorem ProvesOnce.enforces (h : ProvesOnce x f R) (t : K.Tidy) : let C := K.side g; let P := C.program l; let T := (K.thin N A).pair.side g
    Expands x N.files P → Framed C f → ∃ p future, (p.owns = 0 ∧ p.Plain) ∧ ∀ [S : Setting] G, P.Begun (K.onceGiven N p future g l) (T.cfg false) (T.start false) G →
      P.Enforces [P.result.1, P.result.2, Readable.copyRows] fun out _ => C.Ties (S.start wts) out[0]! out[1]! out[2]! ∧ R (S.start wts) := by
  obtain ⟨p, _⟩ := x; obtain ⟨owns, m, rfl, h⟩ := h
  intro C P T ⟨⟨direct, choices, run, law⟩, kinds, index⟩ ⟨rows, columns, tails, skip, n, pos⟩
  refine ⟨{ p with direct }, Text.future ⟨{ p with direct }, m >>= Tie.finish⟩ choices, owns, fun G b => ?_⟩
  obtain ⟨e, future, shown, words, files, -⟩ := b.given
  have off {i} (u : i < 2 ^ 44) : i ∉ C.commit.shapes.map (·.1) := fun k => by
    obtain ⟨q, a, rfl⟩ := List.mem_map.1 (List.map_map ▸ k :); exact u.not_ge ((t.each g false).1.listed.2 q a).1
  have code : (f.oracle 1 0).code.decoded = C.code C.symbols := by
    simp [Frame.oracle, Code.decoded, Code.tested, Code.johnson, Committed.code, codeOf, add_comm, *]
  obtain ⟨⟨outside, secret⟩, -⟩ := Key.once_begun b (off (by decide))
  have same : Setting.start wts = f.matrix := secret.trans (funext fun i => by
    unfold C at *; simp only [Committed.word]; rw [← code, rows, tails]
    refine ite_eq_left_iff.2 fun no => Eq.symm (if_neg fun k => no ?_)
    obtain _ | ⟨c, i⟩ := i <;> obtain _ | ⟨a, k⟩ := k; · cases k
    exact .cons (by simp only [List.headD] at a; omega) k)
  obtain ⟨v, means, sound⟩ := h direct e ⟨by simp [words, Key.onceGiven, ← rows, ← n, C, KL.given], by simp [shown, Key.onceGiven, givenAns, givenZ]⟩ fun d => by
    obtain ⟨q, u, -⟩ := Option.map_eq_some_iff.1 (Option.map_map .. ▸ index d :); simp [shown, Key.onceGiven, show (C.program l).index = _ from u, C]
  rw [show { p with direct } = Setting.parameters from e.symm] at run
  refine Text.enforced (out := fun b => [b.points, b.answers, b.rows.getD 0]) run (fun _ _ => by constructor <;> first | rfl | exact List.Subset.refl _)
    (by constructor <;> first | rfl | exact List.Subset.refl _) means ?_ (fun y => by simp [e, Key.onceGiven, Parameters.lazy, show p.advice = false from congrArg Prod.fst owns.2] at y) (sound (by rw [Frame.Parted, code]; unfold C at *; simp only [Committed.word, rows] at outside; exact outside) (fun d => ?_) _ _ ?_)
    (t.each g l).1 (by unfold Committed.start; cases C.commit.index <;> (dsimp only [Option.toList, List.map]; decide)) (by rw [future, e]; rfl) (absurd kinds) b.rows (by rw [e, files]; exact law)
  · rintro a Q is ω b ⟨-, z, ans, d, -⟩
    obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 d.1
    rw [is]; exact .cons (.inl ⟨z.1.2.1.2.1, z.1.2.2⟩) (.cons (.inl ⟨ans.2.1.2.1, ans.2.2⟩) (.cons (.inr (by simpa [u] using d.2)) .nil))
  · obtain ⟨y, u, c⟩ := Option.map_eq_some_iff.1 (index d)
    cases l; swap; · erw [Program.near, (t.side g).link.2] at u; cases u
    refine fun _ => c ▸ Key.once_near b (off (by decide)) u ⟨c ▸ by decide +kernel, c ▸ rfl, ?_⟩
    obtain ⟨q, k, rfl⟩ := Option.map_eq_some_iff.1 u
    obtain ⟨-, -, ⟨_, _, _, last⟩, -⟩ := (t.each g false).1.index q k
    simp [indexSizes, last]
  · rintro b _ ⟨⟨y, u, tied⟩, r⟩
    refine if_pos ⟨fun i hi => ?_, same ▸ r⟩
    beta_reduce; rw [same, columns, tails, skip, add_comm f.length, Option.mem_def.1 u]; exact tied i (hi.trans_eq rows)
variable (K N A) in
/-- The field once of Key.Sound. -/
def OnceShown (M : Meaning) : Prop := ∀ g l, let C := K.side g; let P := C.program l; let T := (K.thin N A).pair.side g; ∃ x future, (x.owns = 0 ∧ x.Plain) ∧
  ∀ [S : Setting] G, P.Begun (K.onceGiven N x future g l) (T.cfg false) (T.start false) G → P.Enforces [P.result.1, P.result.2, Readable.copyRows]
    fun out _ => C.Ties (S.start wts) out[0]! out[1]! out[2]! ∧ (l = false → (if g then M.Shaped else M.Format) (S.start wts))
theorem once_sound {M : Meaning} {x : Bool → Text} {f : Bool → Frame} (t : K.Tidy) (framed : ∀ g, Framed (K.side g) (f g) ∧ 0 < (f g).cards)
    (runs : ∀ g, Expands (x g) N.files (K.side g).commit ∧ Expands (linkText (f g)) N.files (K.side g).link)
    (h : ∀ g, ProvesOnce (x g) (f g) (if g then M.Shaped else M.Format)) : OnceShown K N A M := fun g l => by
  cases l
  · exact ((h g).mono fun _ k _ => k).enforces (R := fun w => false = false → _) t (runs g).1 (framed g).1
  · exact ((link_proves (framed g).2).mono fun _ _ => nofun).enforces (R := fun w => true = false → (if g then M.Shaped else M.Format) w) t (runs g).2 (framed g).1
/-- One-time programs draw no matrices, and the index has its code. -/
def _root_.Readable.Key.Plain (K : Key) : Prop := ∀ g, let C := K.side g; C.commit.kinds = [] ∧ C.link.kinds = [] ∧ C.commit.near.map (·.2) = some indexRule
/-- **The one-time programs of a key are sound**, if the texts are. -/
theorem _root_.Readable.Inputs.once_sound {M : Meaning} {x : Inputs} (e : Readable.key x (Program.compiles N.files) = .ok K) (t : K.listing.Tidy)
    (plain : K.Plain) (sized : ∀ g, (K.side g).Sized) (h : ∀ T, x.texts = .ok T → T.modelFrame.rows.sum ≠ 0 ∧ T.guardFrame.rows.sum ≠ 0 →
      ProvesOnce T.modelProof T.modelFrame M.Format ∧ ProvesOnce T.guardProof T.guardFrame M.Shaped) : OnceShown K.listing N A M := by
  have bind {α β} {a : Except String α} {f : α → Except String β} {b} (e : a >>= f = .ok b) : ∃ y, a = .ok y ∧ f y = .ok b := by
    cases a; exacts [(nomatch e), ⟨_, rfl, e⟩]
  have run {y : Text} {c P} (e : y.expandChecked c (Program.compiles N.files) = .ok P) (i) : Expands y N.files P := ⟨(Text.expandChecked_ok e).elim
    (fun k => ⟨_, c, k.1, fun _ m => .inr ((Option.all_eq_true ..).1 k.2 _ m)⟩) fun k => ⟨true, c, k, fun _ _ => .inl rfl⟩, i⟩
  obtain ⟨T, u, e⟩ := bind e
  obtain ⟨_, -, e⟩ := bind e; obtain ⟨_, e₁, e⟩ := bind e; obtain ⟨_, e₂, e⟩ := bind e; obtain ⟨_, e₃, e⟩ := bind e; obtain ⟨_, e₄, ⟨⟩⟩ := bind e
  have a := (sized false).2.2; have b := (sized true).2.2
  have := h T u ⟨(Nat.pos_of_mul_pos_left a.2.1).ne', (Nat.pos_of_mul_pos_left b.2.1).ne'⟩
  refine Direct.once_sound (x := (bif · then T.guardProof else T.modelProof)) (f := (bif · then T.guardFrame else T.modelFrame)) t ?_ ?_ ?_ <;> rw [Bool.forall_bool]
  exacts [⟨⟨⟨rfl, rfl, rfl, rfl, rfl, a.1⟩, Nat.pos_of_mul_pos_right a.2.1⟩, ⟨rfl, rfl, rfl, rfl, rfl, b.1⟩, Nat.pos_of_mul_pos_right b.2.1⟩,
    ⟨⟨run e₁ ⟨(plain false).1, fun _ => (plain false).2.2⟩, run e₂ ⟨(plain false).2.1, nofun⟩⟩,
      run e₃ ⟨(plain true).1, fun _ => (plain true).2.2⟩, run e₄ ⟨(plain true).2.1, nofun⟩⟩, this]
end Readable.Direct
