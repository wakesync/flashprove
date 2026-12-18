-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DeriveRun.lean: the programs' yeses are Derive's check. -/
import KL.DeriveSound
import KL.KeyedGOwnMet
noncomputable section
namespace KL.Derive
open KL.Klv KL.Main KL.Hash KL.Final KL.Klp.Rooms
open KL.Bridge hiding Setup Files
open Keyed.OneSetup (Spec Par)
open Quick.Run (L)
/-- The yeses to one input: klv keep with written= and par= and klv seal on each program, klr room with plans on each, and klr roster with par= on all. -/
structure Yeses where
  (spec : Spec) (par : Par) (last : ℕ)
  given : Fin (last + 1) → Keyed.Own.Given
  plans : Fin (last + 1) → Scrolls
  yes : ∀ i, (given i).Yes spec par.text ∧ (given i).plans = some (plans i)
  /-- Premise: the programs read the tokenizer in files=. -/
  tokens : ∀ i, let x := given i; ∀ inputs ∈ Dsl.tiedKey x.pin x.texts x.statement spec par.text, x.tokens = inputs.tokens
  roster : let lines := List.ofFn (given · |>.line); (Klp.Rooms.alike lines ∧ Klp.Rooms.fit lines) ∧ ∃ want ∈ wanted par.text, Klp.Rooms.covers lines want ∧ par.requests = want.1
  links : par.links ≤ min (given 0).line.links (2 ^ 15)
namespace Yeses
variable (y : Yeses)
def description : Description := ⟨y.last, fun i => let x := y.given i; ⟨x.texts, x.certificates, x.oneTimeNames, x.batchNames, y.plans i, x.first, x.statement, x.tokens⟩⟩
theorem each (i) : ∃ setup : Setup, (y.description.programs i).Passes y.spec y.par setup (y.given i).line := by
  obtain ⟨⟨tied, keeps, seals, lined⟩, planned⟩ := y.yes i; have tokens := y.tokens i
  obtain ⟨path, r, beside, R, ready, kept, -⟩ := Final.Proof.kept_ready keeps
  obtain ⟨-, k, a, k', s, -⟩ := Entry.sealingAll_some seals
  obtain rfl : keptOf path.schedules R = k := Option.some.inj (kept.symm.trans a)
  have pin : (y.given i).pin = pinOf (y.given i).texts := Quick.Run.L_inj r.pinned.symm
  rw [pin] at r tied lined; rw [planned] at lined; dsimp only at tokens; rw [pin] at tokens; obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 tied
  exact ⟨⟨path, Option.isSome_of_mem ready, Final.Proof.listed _ r.listed.1⟩, ⟨⟨r, beside⟩, ⟨x, e, tokens x e⟩, R, ready, Once.Proof.batch_fits s, all_formed s⟩, lined⟩
def setup (i : Fin (y.last + 1)) : Setup := (y.each i).choose
theorem passes (i) : (y.description.programs i).Passes y.spec y.par (y.setup i) (y.given i).line := (y.each i).choose_spec
end Yeses
namespace Program.Passes
variable {p q : Program} {spec spec' par par'} {a b : Setup} {x y} (u : p.Passes spec par a x) (v : q.Passes spec' par' b y)
include u in
theorem named : ∃ model guards commitment, (Says.headed a.schedules model commitment ∧ Says.Last a.schedules.model.frame model ∧ Says.Last a.schedules.guard.frame guards) ∧ (a.modelPart p.statement = some model ∧ a.part p.statement = some guards) ∧
    ∀ part, let B := block spec par part; model = Dsl.tagged B.model.text ∧ commitment = Dsl.tag ++ Dsl.commitmentText (.node "protocol" [("commitment", B.commitment)]) ∧ ∀ own ∈ B.constraints, guards = Dsl.tagged (String.join <$> own.mapM (·.text)) := by
  obtain ⟨i, tie, prepared⟩ := u.ties
  obtain ⟨fields, r, s, -⟩ := (Dsl.Inputs.prepared_iff i).1 prepared
  obtain ⟨m, hm, headed⟩ := (Option.any_eq_true _ _).1 tie.headed; obtain ⟨_, hm', last⟩ := (Option.any_eq_true _ _).1 tie.framed.2.1; cases hm.symm.trans hm'
  obtain ⟨g, hg, last'⟩ := (Option.any_eq_true _ _).1 tie.framed.2.2
  have key := Dsl.readKey_keyText (Dsl.ok_of tie.whole.1)
  have said := Final.Proof.spoken u.reads.1; have printed := (Entry.keyed said.2).1; rw [← said.1] at printed
  have e : Dsl.tagged i.spec.modelAlone.text = Dsl.tag ++ m := by rw [Dsl.tagged, hm]; rfl
  have e' : Dsl.tagged i.own.guardText = Dsl.tag ++ g := by rw [Dsl.tagged, hg]; rfl
  refine ⟨_, _, _, ⟨headed, of_decide_eq_true last, (of_decide_eq_true last').1⟩, ⟨congrArg some ?_, congrArg some ?_⟩, fun part => ?_⟩
  · exact (congrArg Dsl.modelText printed.symm).trans ((Dsl.modelText_key key).trans e)
  · exact (congrArg Dsl.guardText printed.symm).trans ((Dsl.guardText_key key).trans e')
  simp only [block, r, s, Except.toOption, Option.getD_some]
  exact ⟨e.symm, rfl, fun own m => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; exact e'.symm⟩
include u v in
/-- Behind klr keys, equal blocks have equal commit files, short of a collision. -/
theorem onePart {all : Set (List UInt8)} (no : Set.InjOn hexDigest all) (m : ∀ z ∈ Tie.digested p.texts a.schedules a.layout, z ∈ all) (m' : ∀ z ∈ Tie.digested q.texts b.schedules b.layout, z ∈ all)
    (n : let bytes (s : Setup) := L (write (second s.schedules s.layout (s.further.map (·.1)))); bytes a ∈ all ∧ bytes b ∈ all) {l} (keys : oneKey l) (listed : x ∈ l ∧ y ∈ l) {part} (same : block spec par part = block spec' par' part) :
    commitPart p.pinned a part = commitPart q.pinned b part := by
  obtain ⟨model, guards, made, ⟨h, f, g⟩, said, k⟩ := u.named; obtain ⟨_, guards', _, ⟨h', f', g'⟩, said', k'⟩ := v.named
  obtain ⟨rfl, rfl, c⟩ := k part; obtain ⟨rfl, rfl, c'⟩ := k' part; clear k k'; rw [← same] at h' f' said' c'
  have lu := Arch.Proof.line (a := a) ⟨_, _, _, _, u.reads.1, u.run⟩; have lv := Arch.Proof.line (a := b) ⟨_, _, _, _, v.reads.1, v.run⟩
  have su := (room_side _ _ _ _ _ _ _ _ _ u.reads.1.read u.lined rfl).1 true; have sv := (room_side _ _ _ _ _ _ _ _ _ v.reads.1.read v.lined rfl).1 true
  obtain ⟨gen, first, second⟩ := of_decide_eq_true keys _ listed.1 _ listed.2
  rw [lu.1.2, lv.1.2] at gen; replace h := (headed h).1; replace h' := (headed h').1; rw [← gen] at h'
  obtain ⟨K, inj, ku, kv⟩ := Arch.Proof.known u.reads.1 v.reads.1 no m m'
  have texts (side : Bool) (e : hashedFirst a.schedules side.toNat = hashedFirst b.schedules side.toNat) : (rolesOf side.toNat).map p.texts = (rolesOf side.toNat).map q.texts :=
    List.map_congr_left (Tie.First.only inj (ku (some (side, some false))).2.1 (kv (some (side, some false))).2.1 e).1
  cases part
  · obtain ⟨bound, form⟩ := first (by rw [Stack.title, Stack.title, lu.1.2, lv.1.2]; exact Says.title_eq f f' (h.1.trans h'.1.symm) (by rw [h.1]; exact List.append_ne_nil_of_left_ne_nil (by decide +kernel) _))
    rw [lu.1.1, lv.1.1] at bound
    have frame := lu.1.2.symm.trans ((congrArg (·.1.2.2.2) form).trans lv.1.2)
    have half := Arch.Proof.oneHalf u.reads.1 v.reads.1 no m m' false bound frame
    simp only [commitPart, CommitPart.mk.injEq, and_true]
    exact ⟨texts false bound, half.1, half.2, Arch.Proof.oneReading no m m' frame, said.1.trans said'.1.symm⟩
  obtain rfl : guards = guards' := (c _ rfl).trans (c' _ rfl).symm
  have fu : x.guard.form.1.2.2.2 = a.schedules.guard.frame := congrArg (·.form.1.2.2.2) su; have fv : y.guard.form.1.2.2.2 = b.schedules.guard.frame := congrArg (·.form.1.2.2.2) sv
  obtain ⟨has, e'⟩ := second (by rw [Stack.title, Stack.title, fu, fv]; exact Says.title_eq g g' (h.2.trans h'.2.symm) (by rw [h.2, List.append_assoc]; exact List.append_ne_nil_of_left_ne_nil (by decide +kernel) _))
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 has; replace e' := e'.symm.trans e
  have ground := Arch.Proof.oneGround ((lu.2.2.1.resolve_left (by simp [e])).symm.trans e) ((lv.2.2.1.resolve_left (by simp [e'])).symm.trans e') (Keyed.Own.Proof.apart no n.1 n.2)
  have guard := (Final.Proof.shaped_eq ground).1
  have half := Arch.Proof.oneHalf u.reads.1 v.reads.1 no m m' true (congrArg Half.bound guard) (congrArg Half.frame guard)
  simp only [commitPart, CommitPart.mk.injEq, Option.some.injEq]
  exact ⟨texts true (congrArg Half.bound guard), half.1, half.2, no (m _ (List.mem_append_right _ (.tail _ (.head _)))) (m' _ (List.mem_append_right _ (.tail _ (.head _)))) (tied_eq (Final.Proof.tie a) (Final.Proof.tie b) true (congrArg Half.frame guard)), said.2.trans said'.2.symm, ground⟩
end Program.Passes
/-- **A commit text names its block**: under any two generators one text means equal digests of the model block's text and of the commitment's parameters, and for constraints of their text too. -/
theorem commitText_names {G G' : Generator} {spec par pp spec' par' pp'} (a : G.derive spec par = .ok pp) (b : G'.derive spec' par' = .ok pp') (i j part)
    (same : (commitPart (pp.pinned i) (pp.room i) part).half.frame = (commitPart (pp'.pinned j) (pp'.room j) part).half.frame) :
    let named (B : Block) := [Dsl.tagged B.model.text, Dsl.tag ++ Dsl.commitmentText (.node "protocol" [("commitment", B.commitment)])] ++ B.constraints.toList.map fun own => Dsl.tagged (String.join <$> own.mapM (·.text))
    (named (block spec par part)).map (Says.digest ·.toUTF8.toList) = (named (block spec' par' part)).map (Says.digest ·.toUTF8.toList) := by
  obtain ⟨_, -, _, _, u, -, rfl⟩ := Generator.derive_iff.1 a; obtain ⟨_, -, _, _, v, -, rfl⟩ := Generator.derive_iff.1 b
  obtain ⟨_, guards, _, ⟨h, f, g⟩, -, k⟩ := Program.Passes.named (a := (u.each i).setup) (u.each i); obtain ⟨_, guards', _, ⟨h', f', g'⟩, -, k'⟩ := Program.Passes.named (a := (v.each j).setup) (v.each j)
  obtain ⟨rfl, rfl, c⟩ := k part; obtain ⟨rfl, rfl, c'⟩ := k' part; replace h := (headed h).1; replace h' := (headed h').1
  rw [Description.room_eq, Description.room_eq] at same
  have long (x) : (Says.digest x).length = 64 := by rw [Says.digest, ← Tie.hex_blake, FlashProve.Compiler.evaluate_hash', Tie.hex_length]
  have made {x y m n} (e : Says.made x m = Says.made y n) : Says.digest x.toUTF8.toList = Says.digest y.toUTF8.toList := by
    simp only [Says.made, List.append_assoc] at e; exact (List.append_inj (List.append_cancel_left e) ((long _).trans (long _).symm)).1
  cases part <;> simp only [commitPart] at same
  · rw [same] at f h; simpa [block] using And.intro (f.digest f') (made (List.append_cancel_left (h.1.symm.trans h'.1)))
  rw [same] at g h; have e := List.append_inj (h.2.symm.trans h'.2) (by simp only [List.length_append, long])
  have z := g.digest g'; rw [c _ rfl, c' _ rfl] at z
  simpa [block] using And.intro (List.append_cancel_left e.1) (And.intro (made e.2) z)
/-- **Behind the programs' yeses** to any number of inputs and klr keys on all their lines, short of a collision, some generator derives just these files. -/
theorem derived_ofPrograms {I : Type} (yes : I → Yeses) (own : Function.Injective fun i => ((yes i).spec, (yes i).par)) {lines} (keys : oneKey lines) (listed : ∀ i room, ((yes i).given room).line ∈ lines)
    (noCollision : Set.InjOn hexDigest {x | ∃ i room, x ∈ ((yes i).given room).hashed ((yes i).setup room)}) :
    ∃ G : Generator, ∀ i, let y := yes i; G.programs y.spec y.par = some y.description ∧ G.derive y.spec y.par = .ok ⟨y.description.planned (y.setup ·), y.spec, y.par⟩ := by
  classical
  have within i room : ∀ z ∈ Tie.digested ((yes i).given room).texts ((yes i).setup room).schedules ((yes i).setup room).layout, z ∈ {x | ∃ i room, x ∈ ((yes i).given room).hashed ((yes i).setup room)} :=
    fun z m => ⟨i, room, List.mem_append_left _ (List.mem_append_left _ m)⟩
  have one i r j s part (e : block (yes i).spec (yes i).par part = block (yes j).spec (yes j).par part) : (yes i).description.part ((yes i).setup ·) r part = (yes j).description.part ((yes j).setup ·) s part :=
    ((yes i).passes r).onePart ((yes j).passes s) noCollision (within i r) (within j s) ⟨⟨i, r, List.mem_append_right _ (.tail _ (.head _))⟩, j, s, List.mem_append_right _ (.tail _ (.head _))⟩ keys ⟨listed .., listed ..⟩ e
  let Has b (x : I × Part) := block (yes x.1).spec (yes x.1).par x.2 = b
  refine ⟨⟨fun b => if some : ∃ x, Has b x then (yes some.choose.1).description.part ((yes _).setup ·) 0 some.choose.2 else commitPart (nothing.pinned 0) ⟨nothing.files 0, none, false⟩ none,
    fun s p => if some : ∃ i, ((yes i).spec, (yes i).par) = (s, p) then (yes some.choose).description else none⟩, fun i => (and_iff_left_of_imp fun made => Generator.derive_iff.2 ⟨(yes i).description, made, _, ((yes i).given · |>.line), ?_, fun part => ?_, rfl⟩).2 ?_⟩; rotate_right
  · have e : ∃ j, ((yes j).spec, (yes j).par) = ((yes i).spec, (yes i).par) := ⟨i, rfl⟩
    exact (dif_pos e).trans (congrArg (fun j => some (yes j).description) (own e.choose_spec))
  · have k := (yes i).passes
    have same := (roster_eq (fun r => (k r).reads.1.read) (fun r => Final.Proof.settled (k r).reads.1) (fun r => (k r).lined) (yes i).roster.1.1 fun r =>
      Keyed.Own.Proof.apart noCollision ⟨i, r, List.mem_append_right _ (.head _)⟩ ⟨i, 0, List.mem_append_right _ (.head _)⟩).1.2.2
    exact ⟨k, (yes i).roster.1, fun r => ⟨same r, fun part _ => one i r i 0 part rfl⟩, fun r s => Tie.index_apart noCollision (within i r) (within i s), (yes i).roster.2, (yes i).links⟩
  have e : ∃ x, Has (block (yes i).spec (yes i).par part) x := ⟨(i, part), rfl⟩
  refine Eq.trans ?_ (dif_pos e).symm
  have k := e.choose_spec; generalize e.choose = x at k ⊢; obtain ⟨j, _⟩ := x; obtain rfl := block_part k
  exact one i 0 j 0 _ k.symm
end KL.Derive
