-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalMemberFamily.lean: each scheme that a union names has a member, if the key pins and cuts nothing. -/
import KL.FinalMember
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends
attribute [-instance] KL.Menu.Depth.plain
def schemeOf : Eval.LanguageModel → Dsl.Scheme | .transformer _ => .transformer | .hybrid _ => .hybrid | .general _ => .general | .bf16 _ => .bf16
def SchemesHaveMembers (spec : Dsl.Spec) : Prop := ∀ family ∈ spec.families, ∃ member, Eval.IsMember spec member ∧ schemeOf member = family.scheme
theorem Proof.schemes [Intake] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Dsl.Inputs} (tie : x.Ties setup.schedules setup.layout text) {P D}
    (isClass : setup.layout.lineup = .menu P D) (noSample : P.spec = "") (shapes : ShapesAreCommitted setup P D none) : SchemesHaveMembers x.read := fun family m => by
  obtain ⟨walk, framed⟩ := Dsl.Spec.framed_of (Dsl.ok_of (Option.isSome_iff_exists.1 tie.walked.1).choose_spec) isClass
  obtain ⟨⟨-, -, deep⟩, ⟨far, -⟩, -⟩ := Eval.framed_sizes framed; have parted := Eval.framed_parted framed
  obtain ⟨_, _, _, e, ok, -⟩ := Dsl.Spec.framed_ok framed; obtain ⟨-, ⟨pos, -⟩, each⟩ := Dsl.Spec.hosted_ok ok; obtain ⟨whole, near, -⟩ := each family m
  have named : x.read.names family.scheme := List.any_eq_true.2 ⟨family, m, decide_eq_true rfl⟩
  have got : (x.read.names .transformer → P.ints) ∧ (x.read.names .hybrid → P.super) ∧ (x.read.names .general → !x.read.far → P.broad) := by
    cases e; unfold Menu.Depth.ints Menu.Depth.super Menu.Depth.broad Dsl.Spec.graded; cases x.read.far <;> simp [Dsl.Spec.host]
  have keys : (P.ints → "mask/ints/family" ∈ Menu.switches (Menu.families D) 0) ∧ (P.super → "mask/super/family" ∈ Menu.switches (Menu.families D) 0) := by
    obtain rfl := (Lineup.menu.inj e).2; unfold Menu.families; split <;> refine ⟨fun y => List.mem_map.2 ?_, fun y => List.mem_map.2 ?_⟩
    exacts [⟨_, (@Reach.mem_families _ _ ⟨2⟩ _).2 (.inl ⟨y, rfl⟩), rfl⟩, ⟨_, (@Reach.mem_families _ _ ⟨2⟩ _).2 (.inr (.inl ⟨y, rfl⟩)), rfl⟩,
      ⟨_, Menu.mem_nearby.2 (.inl ⟨parted, .inl ⟨y, rfl⟩⟩), rfl⟩, ⟨_, Menu.mem_nearby.2 (.inl ⟨parted, .inr (.inl ⟨y, rfl⟩)⟩), rfl⟩]
  have some (name) (u : (name, true) ∈ [("ints", P.ints), ("super", P.super), ("wide", P.broad)]) : ∃ w, Eval.IsMember x.read (x.read.seated P w) ∧
      (P.ints → w 0 "mask/ints/family" [0] = if name = "ints" then 1 else 0) ∧ (P.super → w 0 "mask/super/family" [0] = if name = "super" then 1 else 0) := by
    obtain ⟨w, ⟨-, on⟩, -⟩ := shapes (Menu.Shape.least' name 1) (by
      rw [Menu.Shape.chosen, if_pos ⟨rfl, noSample⟩]; refine List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨u, rfl⟩, ?_⟩
      obtain ⟨n, z⟩ := Nat.exists_eq_succ_of_ne_zero (deep.trans_ne pos.ne'); rw [z]; exact .head _)
    obtain ⟨_, a, b⟩ := (theSpecsRelation setup read x tie w).1; cases (Dsl.Spec.opened_framed walk).symm.trans a
    have k (key) : (Menu.Shape.least' name 1).isOn 0 key = (Menu.Shape.tiny name 1).isOn 0 key := by unfold Menu.Shape.least'; split; exacts [by simp [Menu.Shape.reaching, Menu.Shape.isOn], rfl]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at u
    refine ⟨_, b, fun y => (on 0 (Nat.zero_le _) _ (keys.1 y)).trans ?_, fun y => (on 0 (Nat.zero_le _) _ (keys.2 y)).trans ?_⟩ <;> rw [k] <;> rcases u with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide +kernel
  revert whole near named; cases family.scheme <;> intro whole near named <;> try cases whole; done
  · obtain ⟨w, a, b, -⟩ := some "ints" (by simp [got.1 named]); exact ⟨_, a, by rw [Dsl.Spec.seated, if_pos ⟨got.1 named, b (got.1 named)⟩]; rfl⟩
  · obtain ⟨w, a, b, c⟩ := some "super" (by simp [got.2.1 named])
    exact ⟨_, a, by rw [Dsl.Spec.seated, if_neg fun y => by simpa [b y.1] using y.2, if_pos (.inr ⟨got.2.1 named, c (got.2.1 named)⟩)]; rfl⟩
  · obtain ⟨w, a, b, c⟩ := some "wide" (by simp [got.2.2 named (near rfl)])
    exact ⟨_, a, by rw [Dsl.Spec.seated, if_neg fun y => by simpa [b y.1] using y.2, if_neg fun y => y.elim (by simpa [far] using near rfl) fun y => by simpa [c y.1] using y.2]; rfl⟩
/-- **No scheme of a union is empty**, where the lines only bound sizes from above and all kinds are laid, in two layers or more, behind the plans' check. -/
theorem schemesHaveMembers [Intake] {setup : Setup} (provider : Provider setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text) {depth dial}
    (isClass : setup.layout.lineup = .menu depth dial) (noSample : depth.spec = "") : SchemesHaveMembers inputs.read :=
  Proof.schemes setup read tie isClass noSample (listedShapesAreCommitted provider isClass (unfixed_ofRead read 0) setup.listed.2.2.1)
theorem Rooms.schemesHaveMembers [Intake] {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) {pin texts text tokens} (read : (rooms.setup 0).Read pin texts (some text) tokens) (inputs : Dsl.Inputs)
    (tie : inputs.Ties (rooms.setup 0).schedules (rooms.setup 0).layout text) {depth dial} (isClass : (rooms.setup 0).layout.lineup = .menu depth dial) (noSample : depth.spec = "") : SchemesHaveMembers inputs.read :=
  Final.Proof.schemes _ read tie isClass noSample (Rooms.listedShapesAreCommitted staff 0 (Rooms.Proof.sizes staff.accepted).1 isClass (unfixed_ofRead read 0) (rooms.listed 0).2.2.1)
end KL.Final
