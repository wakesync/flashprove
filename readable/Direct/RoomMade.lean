-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The key of a room, for any function. -/
import Direct.Made
import Direct.RoomKey
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says Direct Roll
/-- What the commitments read of the texts. -/
def Texts.committing (T : Texts) := (T.modelFrame, T.modelProof, T.guardFrame, T.guardProof, T.layout)
theorem Inputs.sides {x : Inputs} {passes K T} (t : x.texts = .ok T) (e : key x passes = .ok K) :
    let run (f : Frame) (t : Text) (a b : String) := do
      pure (f.committed (← t.expandChecked (x.choices a) passes) (← (linkText f).expandChecked (x.choices b) passes))
    run T.modelFrame T.modelProof "ranges" "link" = .ok K.weights ∧
      run T.guardFrame T.guardProof "guard" "guard-link" = .ok K.safeguard := by
  have ok {α β} {a : Except String α} {f : α → Except String β} {b} (e : a >>= f = .ok b) : ∃ y, a = .ok y ∧ f y = .ok b := by
    cases a; exacts [(nomatch e), ⟨_, rfl, e⟩]
  rw [key, t] at e; obtain ⟨_, ⟨⟩, e⟩ := ok e; obtain ⟨_, -, e⟩ := ok e
  obtain ⟨_, a, e⟩ := ok e; obtain ⟨_, b, e⟩ := ok e; obtain ⟨_, c, e⟩ := ok e; obtain ⟨_, d, ⟨⟩⟩ := ok e
  simp only [a, b, c, d]; exact ⟨rfl, rfl⟩
namespace Room
variable (r r' : Room)
/-- Both have the same one-time texts, choices and labels. -/
structure Akin : Prop extends r.Like r' where
  once : r.inputs.texts.map (·.committing) = r'.inputs.texts.map (·.committing) ∧ r.inputs.terms.toManner = r'.inputs.terms.toManner
/-- The texts have twins, seats and a layout. -/
def Ready : Prop := r.inputs.Seated ∧ r.inputs.Twinned ∧ ∀ T, r.inputs.texts = .ok T → T.layout.isSome
variable {r r'} {files K most places first}
theorem made (h : r.Ready) (e : Readable.key r.inputs (Program.compiles files) = .ok K) (t :
    K.tested r.inputs most places first) :
    let N := r.labels files K.listing; (∀ H A, tied (K.listing.papers N H A) r.setup) →
    r.Apart →
    r.inputs.Made (Program.compiles files) K N r.setup := fun a b => by
  obtain ⟨n, -, lists, -, spans, q, heats, behind⟩ := of_decide_eq_true t
  obtain ⟨⟨x, y, z, u⟩, -, ⟨-, -, terms, told⟩, laid⟩ :=
    key_formed (H := Roll.listing K.listing (r.labels files K.listing)) h.1 h.2.1 e n.1 n.2.2.2 fun _ => rfl
  obtain ⟨_, o⟩ := key_opened e; have len := laid.lists.length_eq.trans ((List.length_map _).symm.trans (congrArg _ lists))
  simp only [List.mem_cons, not_or] at spans
  refine ⟨e, ⟨x, y, z, u, ⟨List.prefix_append .., List.prefix_append .., congrArg (·.strings) o.is⟩,
    ⟨congrArg (·.safeguard.spare) o.is,
    congrArg (·.weights.spare) o.is, spans.1, fun c => (congrArg (·.spans) o.is).trans (if_neg fun p => by simp [c, p] at len),
    fun p => List.length_eq_zero_iff.1 (by simpa [behind (terms ▸ p)] using len)⟩, ⟨terms ▸ told _ q, terms ▸ heats⟩, a, indexes b⟩, h.1,
      h.2.1, n,
    fun P p => (Option.all_eq_true ..).1 p, rfl, fun T g => ?_⟩
  obtain ⟨_, l⟩ := Option.isSome_iff_exists.1 (h.2.2 T g); simp [setup, g, l, Except.toOption]
theorem Akin.alike (h : r.Akin r') {K' J J' F F' N N' L L' passes} {M M' : Meaning} (same : M.Format = M'.Format ∧
    M.Shaped = M'.Shaped)
    (k : r.inputs.Made passes K N L) (k' : r'.inputs.Made passes K' N' L') (files : N.files = N'.files)
    (named : K.listing.side = K'.listing.side → L.toLayout = L'.toLayout → N.named = N'.named) : N.named = N'.named ∧
    (K.listing.variant N L J M F).files.toFiles.Alike (K'.listing.variant N' L' J' M' F').files.toFiles := by
  obtain ⟨T, o⟩ := key_opened k.key; obtain ⟨T', o'⟩ := key_opened k'.key
  obtain ⟨once, q⟩ := h.once; rw [o.texts, o'.texts] at once; replace once := Except.ok.inj once
  obtain ⟨a, b⟩ := Inputs.sides o.texts k.key; obtain ⟨a', b'⟩ := Inputs.sides o'.texts k'.key; have c := h.choices
  simp only [Texts.committing, List.forall_mem_cons, Prod.mk.injEq] at once c a b; simp only [once, c] at a b
  replace a := Except.ok.inj (a.symm.trans a'); replace b := Except.ok.inj (b.symm.trans b')
  have laid := Option.some.inj ((k.layout.2 _ o.texts).symm.trans (once.2.2.2.2.trans (k'.layout.2 _ o'.texts)))
  have side : K.listing.side = K'.listing.side := funext fun g => by cases g; exacts [a, b]
  replace named := named side laid; have n g := Named.mk.inj (congrFun₂ named g ⊤)
  have terms : K.terms = _ := congrArg (·.terms) o.is; have terms' : K'.terms = _ := congrArg (·.terms) o'.is
  refine ⟨named, Key.alike ⟨a, b, k.formed.listed.2.2.trans k'.formed.listed.2.2.symm⟩ ⟨rfl, funext fun g => ?_⟩
    (Prod.ext (funext (n · |>.1)) (Prod.ext (funext (n · |>.2.1)) (funext (n · |>.2.2.1)))) (fun _ => files ▸ rfl)
    ⟨k.formed.tidy.unfed.1, k'.formed.tidy.unfed.1⟩ k.formed.tidy.undrawn laid ⟨k.layout.1 ▸ k'.layout.1 ▸ h.lineup.1,
      (congrArg (·.toManner) terms).trans (q.trans (congrArg (·.toManner) terms').symm)⟩
        (k.layout.1 ▸ k'.layout.1 ▸ h.lineup.2.2)⟩
  have shape : ((K.listing.slim N).unfed.pair.side g).shape = ((K'.listing.slim N').unfed.pair.side g).shape := by
    let f (C : Committed) := [(C.code C.symbols).len - C.tails - 1, C.rows + C.spare - 1]
    cases g; exacts [congrArg f a, congrArg f b]
  simp only [Job.asides, side, shape, same, files]
end Room
end Readable
