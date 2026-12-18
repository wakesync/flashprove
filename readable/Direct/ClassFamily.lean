-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A set of keys for a class of models. -/
import Direct.ClassKey
import Direct.ClassFormed
import Direct.ClassAlike
import Direct.RoomKey
import Direct.Roster
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says Direct Roll
/-- Tests on the inputs and the layout. -/
structure Room.Classed (r : Room) (C : Menu.Class) (lines : String) : Prop where
  (menu : r.inputs.menu = some (C, lines)) (kind : r.inputs.packed = (C.chunks == 0) ∧ r.inputs.lineup = .menu (C.depth lines) ⟨some C.cells⟩)
  sizes : (0 < C.host.layers ∧ C.host.layers ≤ 64 ∧ 1 < C.slots ∧ C.host.picks = 24 ∧ (C.host.grain = 256 ∨ C.host.grain = 384)) ∧ C.host.blocks = 64 ∧ C.terms.vocabulary = 2 ^ 18
  layout : let _ := C.outline Menu.allChannels; guardFits ∧ r.setup.only .guard = [guardLaid]
theorem Room.Classed.shown {r : Room} {C lines K} (c : r.Classed C lines) : r.shown K = K.listing.blinded := if_pos (by rw [c.kind.2])
theorem Room.Classed.keyed {r : Room} {C lines files K most places first} (c : r.Classed C lines) (e : Readable.key r.inputs (Program.compiles files) = .ok K)
    (t : K.tested r.inputs most places first) : let B := K.listing.blinded; let N := r.labels files B
    (∀ H A, tied (B.papers N H A) r.setup) → r.Apart →
    r.inputs.ClassKeyed C lines (Program.compiles files) K N r.setup := fun a b => by
  obtain ⟨n, -, lists, -, spans, q, heats, behind⟩ := of_decide_eq_true t
  obtain ⟨⟨x, y, z, u⟩, told, laid⟩ := class_formed (H := Roll.listing K.listing.blinded (r.labels files K.listing.blinded)) c.menu (Inputs.classed c.menu) e n.1 n.2.2.2 fun _ => rfl
  obtain ⟨_, o⟩ := key_opened e; have len := laid.lists.length_eq.trans ((List.length_map _).symm.trans (congrArg _ lists))
  have terms : K.listing.blinded.terms = r.inputs.terms := congrArg (·.terms) o.is
  rw [(Inputs.menu_terms c.menu).1] at told; simp only [List.mem_cons, not_or] at spans
  exact ⟨c.menu, e, ⟨x, y, z, u, ⟨List.prefix_append .., List.prefix_append .., congrArg (·.strings) o.is⟩, ⟨congrArg (·.safeguard.spare) o.is, congrArg (·.weights.spare) o.is, spans.1,
    fun c => (congrArg (·.spans) o.is).trans (if_neg fun p => by simp [c, p] at len), fun p => List.length_eq_zero_iff.1 (by simpa [behind (terms ▸ p)] using len)⟩,
    ⟨terms ▸ told _ q, terms ▸ heats⟩, a, Room.indexes b⟩, ⟨c.kind.1, c.kind.2, spans.2.1, spans.2.2.1⟩, c.sizes, fun P p => (Option.all_eq_true ..).1 p, rfl, c.layout⟩
theorem Room.Like.classes {r r' : Room} (h : r.Like r') {C C' lines K K' S Y N N' L passes} (k : r.inputs.ClassKeyed C lines passes K N L)
    (k' : r'.inputs.ClassKeyed C' lines passes K' N' L) (once : C.once = C'.once) (one : Single L S Y) (files : N.files = N'.files) :
    let v (K : Key) N := let B := K.listing.blinded; B.variant N L (B.job N L S Y) (pairMeaning (B.slim N).unfed L) none
    ((v K N).key.side = (v K' N').key.side → r.inputs.terms.toManner = r'.inputs.terms.toManner → N.named = N'.named) →
    N.named = N'.named ∧ (v K N).files.toFiles.Alike (v K' N').files.toFiles := by
  intro v named
  obtain ⟨a, b⟩ := Inputs.class_sides k.menu k'.menu k.key k'.key once h.choices h.files
  have q : r.inputs.terms.toManner = r'.inputs.terms.toManner := (Inputs.menu_terms k.menu).1 ▸ (Inputs.menu_terms k'.menu).1 ▸ congrArg (·.terms.toManner) once
  replace a : K.listing.blinded.weights = K'.listing.blinded.weights := congrArg (fun C : Committed => { C with commit := C.commit.blinded }) a
  have side : K.listing.blinded.side = K'.listing.blinded.side := funext fun g => by cases g; exacts [a, b]
  replace named := named side q; have n g := Named.mk.inj (congrFun₂ named g ⊤)
  have terms {x passes K} (e : Readable.key x passes = .ok K) : K.terms = x.terms := let ⟨_, o⟩ := key_opened e; congrArg (·.terms) o.is
  replace q : K.terms.toManner = K'.terms.toManner := terms k.key ▸ terms k'.key ▸ q
  refine ⟨named, Key.alike ⟨a, b, k.formed.listed.2.2.trans k'.formed.listed.2.2.symm⟩ ⟨rfl, funext fun g => ?_⟩ (Prod.ext (funext (n · |>.1)) (Prod.ext (funext (n · |>.2.1)) (funext (n · |>.2.2.1))))
    (fun _ => files ▸ rfl) ⟨k.formed.tidy.unfed.1, k'.formed.tidy.unfed.1⟩ k.formed.tidy.undrawn rfl ⟨rfl, q⟩ rfl⟩
  let U := (K.listing.blinded.slim N).unfed; let U' := (K'.listing.blinded.slim N').unfed
  have shape : (U.pair.side g).shape = (U'.pair.side g).shape := by
    let f (C : Committed) := [(C.code C.symbols).len - C.tails - 1, C.rows + C.spare - 1]; cases g; exacts [congrArg f a, congrArg f b]
  have y : (pairMeaning U L).Format = (pairMeaning U' L).Format := by rw [one.flat_is, one.flat_is]; exact Whole.congr rfl rfl fun w => by simp [Branched, one.branch]; rfl
  have z : (pairMeaning U L).Shaped = (pairMeaning U' L).Shaped := congrArg (fun q => Guards _ (guardingAt ((L.members _ q).map _) _) 3) q
  simp only [U, U'] at shape y z; simp only [v, Job.asides, side, shape, y, z, files]
/-- **All that a set owes**: closed tests. -/
structure ClassFamily extends Roster where
  (kind : Fin (last + 1) → Menu.Class) (lines : String) (ends : Ends.Model × Ends.Honesty) (whole : restricted = (fun _ => false) ∧ further = none)
  inputs : ∀ i, (room i).Classed (kind i) lines
  like : ∀ i, (room i).Like (room 0) ∧ (kind i).once = (kind 0).once ∧ (room i).setup = (room 0).setup
  constants : ∀ i files passes K, let r := room i; let B := K.listing.blinded; let N := r.labels files B
    key r.inputs passes = .ok K → K.tested r.inputs most places (i = 0) → (∀ H A, tied (B.papers N H A) r.setup) ∧
      (r.inputs.ClassKeyed (kind i) lines passes K N r.setup → r.inputs.Sited (kind i) lines K r.setup ∧
        B.ClassConstant N r.setup ends.1 ends.2 ⟨spec.toSpec, parameters.value, entry i, [], spec.contents⟩ r.text)
/-- What runs of the text show. -/
class ClassFamily.Expands (F : ClassFamily) : Prop where
  keys : ∀ i passes, ∃ K, key (F.room i).inputs passes = .ok K ∧ K.tested (F.room i).inputs F.most F.places (i = 0)
attribute [local irreducible] Room.labels Room.setup in
theorem ClassFamily.builds (F : ClassFamily) [x : F.Expands] (files) (certs : Certificates) : ∃ b : F.Built files, ∀ i, let v := b.variant files i
    b.meaning i = pairMeaning (v.key.slim v.labels).unfed v.layout ∧ Single v.layout F.ends.1 F.ends.2 := by
  choose K e t using (x.keys · (Program.compiles files))
  have c i := F.constants i files _ _ (e i) (t i)
  have k i := (F.inputs i).keyed (e i) (t i) (c i).1 (F.apart i).1
  replace c i := (c i).2 (k i)
  choose valid plans served voiced using fun i => Inputs.class_key (k i) (c i).2 (c i).1 certs (of_decide_eq_true (t i)).1
  have alike i := (F.like i).1.classes (k i) ((F.like i).2.2 ▸ k 0 :) (F.like i).2.1 (c i).2.1.2.1 (by unfold Room.labels; rfl)
    fun a => (F.like i).1.named a (congrArg _ (F.like i).2.2)
  have is i K J M : F.variant files i K J M = K.variant ((F.room i).labels files K) (F.room i).setup J M none := by rw [Roster.variant, F.whole.2]; rfl
  let N i := (F.room i).labels files (K i).listing.blinded
  refine ⟨⟨⟨fun i => (K i).listing.blinded, fun i => (K i).listing.blinded.job (N i) (F.room i).setup F.ends.1 F.ends.2,
    fun i => pairMeaning ((K i).listing.blinded.slim (N i)).unfed (F.room i).setup, plans⟩, certs, fun i => (congrArg _ (e i)).trans (congrArg _ (F.inputs i).shown),
    fun i => have t := (of_decide_eq_true (t i)).2.1; ⟨t.1, fun z => t.2.1 (decide_eq_true z), fun g => .trans (by cases g <;> rfl) (t.2.2 g)⟩,
    fun i => ⟨(k i).formed, (c i).2.1.1, congrArg _ ((c i).2.1.2.1.pair ..)⟩, fun i => ?_, fun i => ?_, fun i => ?_, fun i => (voiced i).1, fun i => (voiced i).2, fun i => ?_⟩, fun i => ⟨rfl, (c i).2.1.2.1⟩⟩ <;>
    simp only [Roster.Parts.variant, is, F.whole.1]
  exacts [(c i).2.2.2.2.2.2.2.2, valid i, served i, by rw [← (F.like i).2.2]; exact alike i]
/-- **The set's keys**, at any files. -/
def ClassFamily.built (F : ClassFamily) [F.Expands] (files) (certs : Certificates) : F.Built files := (F.builds files certs).choose
end Readable
