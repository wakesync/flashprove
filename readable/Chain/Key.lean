-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A key of long requests in bf16 is valid and has plans; a set of such keys. -/
import Chain.BodyProved
import Chain.DoorKey
import Floats.Key
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Direct.Once Roll Model Chain
open Bfloat hiding seating body
section
variable [M : Far]
theorem Chain.sits : RunsTo seating fun Q => Q.names = [card] ∧ Q.rows = axis "part" Chain.parts :: position ∧
    Q.parts = Chain.parts :=
  .right fun _ => .right fun _ => .right fun _ => .pure ⟨rfl, rfl, rfl⟩
theorem Chain.makes_seats [Setting] : Makes seating.V fun Q =>
    Q.Like [card] (axis "part" Chain.parts :: position) 0 Chain.parts ∧ Q.apart = [] := by
  unfold seating.V; refine Makes.bind (Q := ⊤) ((makes_marking Names.bare).bind fun _ _ => .pure trivial) fun _ _ => ?_
  iterate 2 refine Makes.bind (Q := ⊤) (Makes.bind (Q := ⊤) ((makes_marking Names.bare).bind fun _ _ => .pure trivial) fun _ _
    => .pure trivial) fun _ _ => ?_
  exact .pure ⟨⟨rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩, rfl⟩
/-- The inputs are those of this function, and pass the tests on sizes. -/
def Inputs.Long (x : Inputs) (b e : ℕ) : Prop := (x.lineup = .far M.frame b e M.piece M.setting ∧
    M = x.chained M.frame M.piece M.setting) ∧
  fitting ∧ Lengthy ∧ M.unshown = [] ∧ (isTotal ∨ M.setting = { g := M.setting.g, offset := M.setting.offset })
variable {x : Inputs} {w} {K : Key} {N L d text b e} (u : x.Long b e)
include u
theorem Inputs.Long.texts : ∃ p : Parameters, (((p.cards = M.cards ∧ p.folds = 1) ∧ p.owns = M.terms.keys.length ∧ p.delegates)
    ∧ p.share = 0 ∧ p.forms = []) ∧
    x.texts = .ok ⟨stackFrame, guardFrame, Bfloat.modelProof x.modelFile, guardProof x.guardFile,
      ⟨p, batchRun seating (@body _) x.batchFile >>= finishBatch⟩, verdicts, Bfloat.laidOut kinds [] oracles⟩ ∧
        x.terms = M.terms := by
  obtain ⟨⟨l, is⟩, -⟩ := u; generalize M.frame = Z, M.piece = n, M.setting = P at l is; subst is; rw [Inputs.texts, l]
  exact ⟨_, by dsimp only [Chain.batchText]; split <;> exact ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
theorem Inputs.Long.ready : x.Seated ∧ x.Twinned ∧ ∀ T, x.texts = .ok T → T.layout.isSome := by
  obtain ⟨p, a, e, -⟩ := u.texts
  refine ⟨by rw [Inputs.Seated, u.1.1], fun T t => ?_, fun T t => ?_⟩ <;> cases e.symm.trans t; swap; · rfl
  exact ⟨twinned, guard_twinned, run_twinned a.1.2.2 ⟨_, _, Chain.seating.den, Chain.body.den⟩,
    by simpa [a] using ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
variable (k : x.Made (Program.compiles (Labels.files N)) K N L) (c : K.listing.FarConstant N L far d text)
include k c
theorem Inputs.Long.stated : let R := pairMeaning (K.listing.slim N).unfed L; L.toLayout = Bfloat.laidOut kinds [] oracles ∧
    R.Format = Bfloat.inFormat ∧ ∀ s, R.Shaped s ↔ RowsFit (rawAt s 0) (rawAt s 1) := by
  obtain ⟨_, -, e, -⟩ := u.texts; have laid := (Option.some.inj (k.layout.2 _ e)).symm; have terms := u.2.2.1.terms
  obtain ⟨⟨-, g⟩, -, v, wide⟩ := of_decide_eq_true u.2.1
  refine ⟨laid, funext fun w => propext ?_, fun s => ?_⟩
  · show Bridge.Whole L.toLayout _ w ↔ _; erw [laid, c.1.2.1.pair]; exact Bfloat.whole_iff ..
  obtain ⟨r, n, a⟩ := c.1.2.1.alone
  refine guards_iff g s (laid ▸ Bfloat.lying.only_guard) a
    ⟨eight u.2.1, rfl, wide, ((congrArg (·.vocabulary) terms).trans v).trans ?_,
    rfl, congrArg (·.toManner) terms, congrArg (·.vocabulary) terms⟩ (c.2.2.1 _ (a ▸ .head _)) (congrArg (·.prompted) terms).symm
  show _ = M.cards * volume (cutLines _ M.cards _).tail; rw [eight u.2.1]; decide +kernel
omit c in
theorem Inputs.Long.batched : ∃ p, K.Batched seating (@body _) x.batchFile (Program.compiles N.files) p (x.choices "proof")
    := by
  obtain ⟨p, par, e, t⟩ := u.texts; obtain ⟨_, o⟩ := key_opened k.key; cases e.symm.trans o.texts
  have (p') a b n : K.Batched seating (@body _) x.batchFile (Program.compiles N.files) p' (x.choices "proof") :=
    ⟨a, b, n, ⟨_, _, congrArg (·.weights) o.is⟩, ⟨_, _, congrArg (·.safeguard) o.is⟩, (congrArg (·.terms) o.is).trans t,
      congrArg (·.verdicts) o.is, congrArg (·.slots) o.is, congrArg (·.kinds) o.is⟩
  exact o.batch.elim (fun z => ⟨_, this _ (z.imp_right .inr) par.1 par.2⟩) fun z => ⟨_, this _ ⟨z, .inl rfl⟩ par.1 par.2⟩
theorem Inputs.Long.batch {R p} (par : p.cards = M.cards ∧ p.folds = 1) (none : p.share = 0 ∧ p.forms = []) :
    let J := K.listing.farJob N far; K.listing.Shows N L J R ∧
    BatchProved x K N L J R Chain.readerMask ⟨p, batchRun seating (@body _) x.batchFile >>= finishBatch⟩ (x.choices "proof") := by
  have _ := u.2.2.1; obtain ⟨_, y⟩ := u.batched k; obtain ⟨⟨-, g⟩, cut, -⟩ := of_decide_eq_true u.2.1
  have eight := eight u.2.1; have fit := And.intro (fit u.2.1) g; replace cut : 8 * 4 * 1024 ∣ M.rowLength := cut
  have read : weightsAt L = Bfloat.weightsIn ∧ guardAt L = guardIn := by
    have e : L.laid.getD 0 [] = entries ++ guardLaid := by rw [(u.stated k c).1, Bfloat.laidOut, List.getD_cons_zero]
    exact ⟨funext fun _ => by rw [weightsAt, e]; rfl, funext fun _ => by rw [guardAt, e, Bfloat.guard_both]⟩
  refine ⟨y.shown (recv := 0) k.formed eight (.inr cut) k.checked Chain.sits ⟨_, _, fun _ => ⟨Chain.seating.den, Chain.body.den⟩,
    fun _ _ cards paging _ distant => makes_seats.mono fun Q ⟨h, apart⟩ => ⟨h, fun hs u' v t t' z few a b => ?_⟩⟩,
      y.proved_by (recv := 0) k.formed
    ⟨(c.laid k.formed).2.1, nofun, fun _ _ _ => ⟨.refl [], .refl fun _ => #[]⟩, by simp [c.2.1.2.1]⟩ eight (.inr cut) par none
      Chain.sits
    ⟨_, _, ⟨fun _ => ⟨Chain.seating.den, Chain.body.den⟩, .chained ⟨_, _, u.1⟩⟩, fun _ _ cards paging _ =>
      makes_seats.mono fun Q ⟨h, apart⟩ =>
      ⟨h, _, aims ?_, fun A o L' fresh a b filled aim => ?_⟩⟩⟩
  · rw [read.1, read.2]; erw [List.append_nil]
    exact proves_body fit u.2.2.2.1 (eight.trans cards.symm) ⟨h.1, apart, h.2.2.1, h.2.1⟩ distant few (stock_serves eight cards a b)
  · rw [requests.V, h.1, h.2.2.1]; exact congrArg (_ * · / _) (mul_one _)
  rw [read.1, read.2] at filled; erw [List.append_nil] at filled
  exact completes_body fit u.2.2.2.1 (eight.trans cards.symm) ⟨h.1, apart, h.2.2.1, h.2.1⟩ fresh (stock_read eight cards a b)
    (fun h p =>
    (filled h p).imp_right (.imp fun _ => .imp_right (.imp_right fun x a y =>
      (x a y).imp_left (.imp_right (Ends.Model.hold_append · |>.1))))) aim
/-- **The key is valid, and plans serve it.** -/
theorem Inputs.Long.key (certs : Certificates) : let v := K.listing.farVariant N L far; v.Sealed ∧
    ∃ X, v.Plans X (!isTotal) ∧ v.key.Voiced x N L (v.key.farJob N far) (pairMeaning (v.key.slim N).unfed L) X := by
  obtain ⟨-, format, shaped⟩ := u.stated k c; obtain ⟨p, par, e, -⟩ := u.texts
  obtain ⟨⟨-, g⟩, -, v, -⟩ := of_decide_eq_true u.2.1
  replace v : 0 < M.terms.vocabulary := v ▸ Nat.two_pow_pos 18
  have lines : Dy.whole.ends.lines = _ := congrArg (·.vocabulary) u.2.2.1.terms
  obtain ⟨shown, batch⟩ := u.batch k c (R := pairMeaning (K.listing.slim N).unfed L) par.1.1 par.2
  have of : x.InFloats M.toBfloat := .inr ⟨_, ⟨_, _, u.1⟩, rfl⟩
  replace format w := iff_of_eq (congrFun format w)
  obtain ⟨valid, planned⟩ := c.key k.formed certs u.2.2.2.2 (k.sound (fun _ z rows => by
    cases e.symm.trans z; exact ⟨proves u.2.1 rfl lines format rows.1, (guard_proves g v rows.2).mono (shaped · |>.2)⟩) shown)
  refine ⟨valid, k.plans (mask := Chain.readerMask) (fun _ z => ?_) (.inr (.inr (.inr ⟨_, ⟨_, _, u.1⟩, rfl⟩))) valid.1
    (c.laid k.formed) planned⟩
  cases e.symm.trans z
  exact ⟨proved u.2.1 rfl lines format of, commit_proved ⟨eight u.2.1, eight u.2.1⟩ (shaped · |>.1)
    ⟨.cons guardRows.den .nil, _, ⟨guardFormat.den, .floatsGuard (.inl of)⟩, states_guard g v⟩, batch⟩
end
theorem Inputs.Long.akin {x y : Inputs} {M M' b e b' e'} (u : @x.Long M b e) (v : @y.Long M' b' e') (same : M.once' = M'.once')
    (files : x.modelFile = y.modelFile ∧ x.guardFile = y.guardFile) :
    x.texts.map (·.committing) = y.texts.map (·.committing) ∧ x.terms.toManner = y.terms.toManner := by
  obtain ⟨_, -, a, b⟩ := @texts M _ _ _ u; obtain ⟨_, -, c, d⟩ := v.texts; rw [a, b, c, d, files.1, files.2]
  exact ⟨congrArg Except.ok (congrFun₂ (Prod.mk.inj (parts_same u.2.2.1.1.1 v.2.2.1.1.1 same)).1 _ _),
    congrArg (·.terms.toManner) same⟩
/-- **All that a set of long requests owes**: closed tests. -/
structure OpenFamily.Long (F : OpenFamily) (M : Fin (F.last + 1) → Far) : Prop where
  inputs : ∀ i, let _ := M i; (∃ b e, (F.room i).inputs.Long b e) ∧ (M i).once' = (M 0).once' ∧ F.restricted i = !isTotal
  job : F.further = none ∧ ∀ i K N, let _ := M i; F.job i K N = (K.farJob N far, pairMeaning (K.slim N).unfed (F.room i).setup)
  asked : let _ := M 0; F.format = Bfloat.inFormat ∧ F.shape = inShape
  constants : ∀ i files passes K, let _ := M i; let r := F.room i; let N := r.labels files K.listing
    K.tested r.inputs F.most F.places (i = 0) → r.inputs.Made passes K N r.setup →
      K.listing.FarConstant N r.setup far (F.stated i) r.text
attribute [local irreducible] Room.setup OpenFamily.key in
theorem OpenFamily.Long.done {F : OpenFamily} [F.Expands] {M} (h : F.Long M) (certs : Certificates) (files) :
    F.Done files := by
  intro i; obtain ⟨⟨_, _, v⟩, -⟩ := h.inputs 0; obtain ⟨⟨_, _, u⟩, same, z⟩ := h.inputs i
  obtain ⟨-, e⟩ := Prod.mk.inj (parts_same u.2.2.1.1.1 v.2.2.1.1.1 same); obtain ⟨e, e'⟩ := Prod.mk.inj e
  let _ := M i; have k := F.made files i; have c := h.constants i files _ _ (F.tested files i) k
  obtain ⟨-, a, b⟩ := u.stated (N := F.labels files i) k c; obtain ⟨x, y⟩ := h.asked
  rw [show F.work files i = _ from h.job.2 .., x, y, z]; unfold Roster.variant; rw [h.job.1]
  exact ⟨⟨a.trans e, (funext fun w => propext ((b w).trans inShape_iff)).trans e'⟩, ⟨c.1.1, congrArg List.length c.1.2.1.pair⟩,
    c.2.2.2.2.2, u.key (N := F.labels files i) k c certs⟩
end Readable
