-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The key of a room, and rooms that are alike. -/
import Direct.Alike
import Direct.Same
import Direct.RoomLabels
import Emit.Room
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says Direct Roll
namespace Room
variable (r r' : Room)
/-- Both have the same model, one-time choices and labels. -/
structure Like : Prop where
  (model : r.inputs.model.map (·.once) = r'.inputs.model.map (·.once)) (choices : ∀ a ∈ ["ranges", "link", "guard", "guard-link"], r.inputs.choices a = r'.inputs.choices a)
  files : r.inputs.modelFile = r'.inputs.modelFile ∧ r.inputs.guardFile = r'.inputs.guardFile
  lineup : let U := r.inputs.lineup; let V := r'.inputs.lineup; U.bytes = V.bytes ∧ drawing r'.inputs.terms.toManner U = drawing r'.inputs.terms.toManner V ∧ U.lengthy = V.lengthy
  labels : (r.safeguard, r.laid) = (r'.safeguard, r'.laid)
  texts : let parts t := (Dsl.modelText t, Dsl.guardText t, (Dsl.readKey t).toOption.elim "" (Dsl.commitmentText ·.2.1)); parts r.text = parts r'.text
variable {r r'} {files K most places first}
theorem shown_seated (h : r.inputs.Seated) : r.shown K = K.listing := if_neg (by revert h; unfold Inputs.Seated; cases r.inputs.lineup <;> simp)
theorem shown_plain (fits : r.inputs.fits) : r.shown K = K.listing := shown_seated (Inputs.plain_of fits)
theorem keyed (fits : r.inputs.fits) (twins : r.inputs.Twinned) (e : Readable.key r.inputs (Program.compiles files) = .ok K) (t : K.tested r.inputs most places first) : let N := r.labels files K.listing
    (∀ H A, tied (K.listing.papers N H A) r.setup) → r.Apart →
    r.inputs.Keyed (Program.compiles files) K N r.setup := fun a b => by
  have plain := Inputs.plain_of fits; obtain ⟨n, -, lists, -, spans, q, heats, behind⟩ := of_decide_eq_true t
  obtain ⟨⟨x, y, z, u⟩, -, ⟨-, -, terms, told⟩, laid⟩ := key_formed (H := Roll.listing K.listing (r.labels files K.listing)) plain twins e n.1 n.2.2.2 fun _ => rfl
  obtain ⟨_, o⟩ := key_opened e; have len := laid.lists.length_eq.trans ((List.length_map _).symm.trans (congrArg _ lists))
  simp only [List.mem_cons, not_or] at spans
  refine ⟨e, ⟨x, y, z, u, ⟨List.prefix_append .., List.prefix_append .., congrArg (·.strings) o.is⟩, ⟨congrArg (·.safeguard.spare) o.is, congrArg (·.weights.spare) o.is, spans.1,
    fun c => (congrArg (·.spans) o.is).trans (if_neg fun p => by simp [c, p] at len), fun p => List.length_eq_zero_iff.1 (by simpa [behind (terms ▸ p)] using len)⟩,
    ⟨terms ▸ told _ q, terms ▸ heats⟩, a, indexes b⟩, fits, ⟨spans.2.1, spans.2.2.1⟩, fun P p => (Option.all_eq_true ..).1 p, rfl, fun T h => ?_⟩
  obtain ⟨M, m, -⟩ := (Option.any_eq_true ..).1 fits; obtain ⟨_, g⟩ := Inputs.texts_model m
  cases h.symm.trans g; rw [setup, h]; rfl
theorem Like.named (h : r.Like r') {K' : Key} (side : K.side = K'.side) (laid : r.setup.toLayout = r'.setup.toLayout) (q : r.inputs.terms.toManner = r'.inputs.terms.toManner) :
    (r.labels files K).named = (r'.labels files K').named := by
  have t := h.texts; have l := h.labels; simp only [Prod.mk.injEq] at t l
  have : r.laidAs = r'.laidAs := by
    unfold laidAs Setup.reading; rw [q, laid, show drawing _ r.setup.lineup = drawing _ r'.setup.lineup from h.lineup.2.1]
  unfold Labels.named Room.labels; dsimp only; rw [t.1, t.2.1, t.2.2, l.1, h.files.1, h.files.2, show K.weights = _ from congrFun side false, show K.safeguard = _ from congrFun side true, side, this]; rfl
theorem Like.alike (h : r.Like r') {K' S Y S' Y' X d d' N N' L L' passes} (k : r.inputs.Keyed passes K N L) (k' : r'.inputs.Keyed passes K' N' L')
    (c : K.listing.Constants N L S Y X d r.text) (c' : K'.listing.Constants N' L' S' Y' X d' r'.text) (files : N.files = N'.files)
    (named : K.listing.side = K'.listing.side → L.toLayout = L'.toLayout → r.inputs.terms.toManner = r'.inputs.terms.toManner → N.named = N'.named) :
    N.named = N'.named ∧ (K.listing.under N L S Y X r.text).files.toFiles.Alike (K'.listing.under N' L' S' Y' X r'.text).files.toFiles := by
  obtain ⟨M, m, -⟩ := (Option.any_eq_true ..).1 k.fits; obtain ⟨M', m', -⟩ := (Option.any_eq_true ..).1 k'.fits
  have once : M.once = M'.once := by have := h.model; rw [m, m'] at this; exact Option.some.inj this
  have a := Inputs.weights_eq m m' k.key k'.key (by rw [Model.alone, once]) (fun a u => h.choices a (List.mem_append_left ["guard", "guard-link"] u)) h.files.1
  have b := Inputs.safeguard_eq m m' k.key k'.key once (fun a u => h.choices a (List.mem_append_right ["ranges", "link"] u)) h.files.2
  have same := M.once_eq.2.trans (once ▸ M'.once_eq.2.symm); simp only [Prod.mk.injEq] at same
  obtain ⟨x, y, z⟩ := k.meant m c; obtain ⟨x', y', z'⟩ := k'.meant m' c'
  have laid := x.trans (same.2.2.1.trans x'.symm)
  have q : r.inputs.terms.toManner = r'.inputs.terms.toManner := Inputs.terms_model m ▸ Inputs.terms_model m' ▸ congrArg (·.terms.toManner) once
  have side : K.listing.side = K'.listing.side := funext fun g => by cases g; exacts [a, b]
  replace named := named side laid q; have n g := Named.mk.inj (congrFun₂ named g ⊤)
  have terms {x passes K} (e : Readable.key x passes = .ok K) : K.terms = x.terms := let ⟨_, o⟩ := key_opened e; congrArg (·.terms) o.is
  refine ⟨named, Key.alike ⟨a, b, k.formed.listed.2.2.trans k'.formed.listed.2.2.symm⟩ ⟨rfl, funext fun g => ?_⟩ (Prod.ext (funext (n · |>.1)) (Prod.ext (funext (n · |>.2.1)) (funext (n · |>.2.2.1)))) (fun _ => files ▸ rfl)
    ⟨k.formed.tidy.unfed.1, k'.formed.tidy.unfed.1⟩ k.formed.tidy.undrawn laid ⟨k.layout.1 ▸ k'.layout.1 ▸ h.lineup.1, (terms k.key ▸ terms k'.key ▸ q :)⟩ (k.layout.1 ▸ k'.layout.1 ▸ h.lineup.2.2)⟩
  have shape : ((K.listing.slim N).unfed.pair.side g).shape = ((K'.listing.slim N').unfed.pair.side g).shape := by
    let f (C : Committed) := [(C.code C.symbols).len - C.tails - 1, C.rows + C.spare - 1]; cases g; exacts [congrArg f a, congrArg f b]
  simp only [Key.under, Job.asides, side, shape, y.trans (same.2.2.2.1.trans y'.symm), z.trans (same.2.2.2.2.trans z'.symm), files]
end Room
end Readable
