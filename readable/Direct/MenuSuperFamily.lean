-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The hybrid family, from its start and its layers. -/
import Direct.MenuSuperAttend
import Direct.MenuSuperExperts
import Direct.MenuSuperBlock
import Direct.MenuNear
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open scoped Classical
open KL.Super.Hybrid (d after mixing switch attended first number storedKeys)
open KL.Super (streamCode afterNarrow)
open Nemotron (laid tok)
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] {B : Batch} [S : Classy B] [Menu.Reach] {H : Known} {st keys : List String}
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes
/-- Names of layer i that begin alike. -/
def Owned (start : String) (keys : List String) (i : ℕ) (l : List Nm) : Prop :=
  l.Nodup ∧ ∀ n ∈ l, (n.kind = .cell ∧ n.layer % 128 = i ∧ n.key ∈ keys) ∧ start.toList <+: n.key.toList
omit [Setting] [Booked] [Depth] O M S in
theorem Owned.cells {start i j} {l : List String} (e : j % 128 = i) (s : l ⊆ keys) (h : l.Nodup ∧ ∀ k ∈ l, String.toList start <+: k.toList := by decide +kernel) :
    Owned start keys i (l.map (Nemotron.cell j)) := ⟨h.1.map fun _ _ e => congrArg (·.key) e, List.forall_mem_map.2 fun k m => ⟨⟨rfl, e, s m⟩, h.2 k m⟩⟩
omit [Setting] [Booked] [Depth] O M S in
theorem Owned.apart {a b i l k} (x : Owned a keys i l) (y : Owned b keys i k) (h : ¬(a.toList <+: b.toList ∨ b.toList <+: a.toList) := by decide +kernel) :
    ∀ n ∈ l, n ∉ k := fun n u w => h (List.prefix_or_prefix_of_prefix (x.2 n u).2 (y.2 n w).2)
theorem known_kinds {K L x} : known K L x ↔ (SuperCut.kinds K L).known (SuperCut.promised L) x := by
  simp only [known, Kinds.known, SuperCut.kinds, SuperCut.promised, Rules.all, List.forall_mem_map, List.forall_mem_flatMap]
theorem Ends.writes {K : ℕ → String → Masks} {L : ℕ → List Kind} {names i into act} (z : into.step = 0) (h : Ends B into (fun x => H x ∧ into.Core B i x) act (names i) (known (K i) (L i)) (tabsOf (K i) (L i))
    (after B i).step (SuperCut.now B i)) : Writes B (shownBy (fun i => SuperCut.kinds (K i) (L i)) (SuperCut.promised <| L ·) (SuperCut.now B) (fun _ => 0) names
      fun i p x => ∀ a, p = .inr a → Stepped B x a ((after B i).step.val x.W)) 1 i H into act := h.mono fun s _ ⟨a, t⟩ =>
  have u := t.mono (fun _ => id) .rfl (fun _ _ => known_kinds) (tabs' := (SuperCut.kinds (K i) (L i)).tabs) (by rw [tabsOf, Kinds.tabs, SuperCut.kinds, List.flatMap_map]; exact fun _ => id)
  ⟨a, u.1, fun x k => ⟨by rintro _ ⟨⟩; exact ((u.2 x k).1 _ (z ▸ .zero)).congr fun _ => zero_add _, (u.2 x k).2⟩⟩
omit [Setting] [Booked] [Depth] O M S in
theorem forms_val {t v W e} : (KL.Super.Hybrid.forms streamCode t v).val W e = (KL.Menu.formsOn v (streamCode.forms.map KL.Super.Hybrid.formOf) t).val W e := by
  simp [KL.Super.Hybrid.forms, KL.Menu.formsOn, streamCode, KL.Menu.pick, KL.Menu.Form.on, KL.Super.Hybrid.formOf, KL.Super.Code.form]
  rcases e v with _ | _ | _ | _ <;> simp [weigh]
variable (B) in
def firstPart : Kind := ⟨"family", [first.rest B], first.others B (.num (2 ^ 12) * .leaf embedded (tok B [d]))
  (number "start_epsilon/low" + .num (2 ^ 48) * number "start_epsilon/high"), {}⟩
variable (w : ∀ x, H x → PlainWording x)
include w
theorem starts {K : String → Masks} (e : K "family" = SuperCut.underBy 0 "family" st) (o : ∀ k ∈ ["rest", "sums", "root", "factor"], "start/" ++ k ∈ st ↔ k = "sums")
    {y : Atom.V} {into} (c : Coded into.table tokens) :
    Ends B into (fun x => (H x ∧ NamedOn x embedded (rowGroups B) (tokens ++ channels) y) ∧ into.Core B 0 x)
      (StateT.lift (wordsOf.V "model/super/start_epsilon" [] 69) >>= fun ε => Hybrid.newStream.V (kindOf "start" "family") afterNarrow (2 ^ 12 * (y : Tensor.V)) ε into)
      (cutNames first) (known K [firstPart B]) (tabsOf K [firstPart B]) (after B 0).step (SuperCut.now B 0) := by
  refine .made (makes_long (by decide)) fun ε ⟨_, v⟩ => Does.mono (newStream (H := fun x => (H x ∧ NamedOn x embedded (rowGroups B) (tokens ++ channels) y) ∧ into.Core B 0 x) (K := SuperCut.underBy 0 "family" st) (Z := zone "start" "family") (j := 256) (scope := "start/")
    (code := Nemotron.cell 0 "stream") (out := Nemotron.cell 0 "stream/x") (z := .num (2 ^ 12) * .leaf embedded (tok B [d])) (ε := number "start_epsilon/low" + .num (2 ^ 48) * number "start_epsilon/high")
    ⟨rfl, ⟨by decide, Nat.one_lt_two, (by decide : 0 < 5)⟩, Dict.valid (rowDict B), by rw [S.channels]; exact ⟨nofun, rfl⟩, by rw [S.channels]; computes, ⟨lacks, rfl⟩,
      by simpa [SuperCut.underBy, KL.Super.Hybrid.Site.name, KL.Super.Hybrid.site, and_left_comm] using o, (by decide : 6 ≠ 94), nofun⟩ c bare_tokens ⟨fun _ => id, nofun⟩ fun x k => ?_)
    fun s l ⟨a, t⟩ => ⟨a, ?_⟩
  · have p := w x k.1.1
    refine ⟨⟨(Fit'.tokens (fun e _ => p.owner (family := "super") (by simp) e) fun q m => by have := named m; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega).cons
      (p.gate_wide.masked rfl), ⟨k.2.code, _, .inl rfl, k.2.value⟩, p.number (key := "super/start_count") (by simp [modelNumbers])⟩,
      ((Zoned.ofNat.pow.mul (k.1.2.on spells_row (Zone.lights fun u m => .inl ?_))).congr fun _ _ _ _ => by simp).1,
      ((v x _ 0 _).2 _ (p.number (key := "super/start_epsilon/low") (by simp [modelNumbers])) (p.number (key := "super/start_epsilon/high") (by simp [modelNumbers]))).on⟩
    rw [bare_append, bare_tokens] at m; exact (List.mem_append.1 m).elim (fun m => List.mem_append_right _ (tok_axes.symm.subset m)) (List.mem_append_left _)
  · have u := t.mono (fun _ => id) .rfl (R' := known K [firstPart B]) (tabs' := tabsOf K [firstPart B]) (fun _ _ => by
      simp [known, firstPart, e, KL.Super.Hybrid.Part.rules, KL.Super.Hybrid.Site.rules, masked_all]; rfl) (by simp [tabsOf, firstPart, e]; rfl)
    exact ⟨u.1, fun x k => ⟨(u.2 x k).1, fun f => ((u.2 x k).2 f).imp_left fun g a => Tallies.congr (g a) fun _ => by simp [SuperCut.now]; rfl⟩⟩
variable (B H st keys) in
/-- What the first blocks and attention give in layer i + 1. -/
def Layered (mix : List (Menu.View × Bool) → Act) (attend : Act) (K : String → Masks) (L : List Kind) (i : ℕ) : Prop := let layer := s!"layer{i}"
  ∃ nm na tabs rest prom P Q A, L = [layerPart B i, ⟨"state_space", tabs, .all [laid ((mixing (i + 1) true).value B) 14 0 [], rest], prom⟩, P, Q, A, expertsPart B i] ∧
    (K "layer" = under i "layer" st ∧ K "experts" = under i "experts" st) ∧ (Owned "mamba/" keys (i + 1) nm ∧ Owned "attention/" keys (i + 1) na) ∧
    ((∀ x, H x → Fit' (K "state_space") (zone layer "state_space") x (rowDict B)) ∧ (K "state_space").Lacks [0, 1, 2, 3] ∧ (K "state_space").switch.free = []) ∧
    Mixes B mix H layer i nm K [⟨"state_space", tabs, rest, prom⟩, P, Q] ∧ Closes B "attention" (attended (i + 1)) attend H layer i na K A
def commonKeys : List String := ["rest", "sums", "root", "factor"].map ("start/" ++ ·) ++ ["stream", "x", "features"].map ("middle/" ++ ·) ++ expertKeys
/-- **The family.** -/
theorem family {mix attend} {K : ℕ → String → Masks} {L : ℕ → List Kind} (deep : layers = KL.Menu.layers) (book : AllBooked)
    (data : ∀ x, H x → Based KL.Super.Hybrid.ExpertRules.data x.W) (o : ∀ k ∈ commonKeys, k ∈ keys ∧ (k ∈ st ↔ k ∈ storedKeys))
    (start : K 0 "family" = SuperCut.underBy 0 "family" st ∧ L 0 = [firstPart B]) (h : ∀ i < layers, Layered B H st keys mix attend (K (i + 1)) (L (i + 1)) i) :
    Makes (Hybrid.family.V mix attend) fun F => Forms B F KL.Super.Hybrid.family H headByte ∧ ∃ names own, Keyed' names keys ∧
      Blocks B F (shownBy (fun i => SuperCut.kinds (K i) (L i)) (SuperCut.promised <| L ·) (SuperCut.now B) (fun _ => 0) names own) 1 H embedded := by
  choose! nm na h using h
  simp only [commonKeys, List.forall_mem_append] at o
  refine makes_view.bind ?_; rintro _ ⟨rfl, -⟩
  refine .pure ⟨⟨fun x k => Eqs.on (Z := zone "start" "family") fun e _ => (w x k).owner (family := "super") (by simp) e, fun t c => ?_, fun t c => ?_⟩,
    fun | 0 => cutNames first | i + 1 => ["stream", "x", "features"].map (Nemotron.cell (256 + (i + 1)) <| "middle/" ++ ·) ++ (nm i ++ (na i ++ expertKeys.map (Nemotron.cell (256 + (i + 1))))), _, ?_,
    fun y into c z => Ends.writes (z rfl) (start.2 ▸ starts w start.1 (fun k m => (o.1.1 _ (List.mem_map_of_mem m)).2.trans (by revert k; decide +kernel)) c), fun i lt old into _ c z => ?_⟩
  · refine (code_forms c.toFieldsOn).mono fun y _ q => ⟨⟨q.1, q.2.1⟩, fun i x _ s => ((q.2.2 x).2 _ _ _ _ s).imp (·.1.congr fun _ _ _ _ => ?_) (·.1.congr fun _ _ _ _ => forms_val)⟩
    simp [KL.Super.Hybrid.family, KL.Menu.Form.on, Cell.number, sub_eq_neg_add]
  · rw [show Grid.field.V t "code" = t.run 0 14 from c.field _]
    have : (Zone.of True (headByte :: channels)).Marks [headByte] := .sub (Z := wideZone [headByte]) (A := [headByte] ++ channels) (by simp)
    exact (Does.coded streamCode this.sized.1 ⟨c.width.ge, by decide⟩ (by decide)).mono fun y _ q => ⟨⟨q.1.1, List.ne_nil_of_mem ((q.1.2.1 _).2 (.inl (.head _)))⟩,
      fun x _ s => (q.2 _ x _ _ _ (s.mono (List.subset_cons_self ..)) (.head _) (Zone.lights fun _ m => .inl (List.mem_append_left _ m))).1.congr fun _ _ _ _ => forms_val⟩
  · rintro (_ | i) le
    · have a : Owned "" keys 0 _ := .cells (j := 256) rfl fun _ m => (o.1.1 _ m).1
      exact ⟨a.1, fun n m => (a.2 n m).1⟩
    obtain ⟨_, _, _, _, _, _, -, -, ⟨b, c⟩, -⟩ := h i le; have := KL.Menu.layers_le
    have a : Owned "middle/" keys (i + 1) _ := .cells (j := 256 + (i + 1)) (by omega) fun _ m => (o.1.2 _ m).1
    have e : Owned "experts/" keys (i + 1) _ := .cells (j := 256 + (i + 1)) (by omega) fun _ m => (o.2 _ m).1
    rw [List.map_map] at a
    refine ⟨a.1.append (b.1.append (c.1.append e.1 (c.apart e)) fun n x y => (List.mem_append.1 y).elim ((b.apart c :) n x) ((b.apart e :) n x)) fun n x y =>
      (List.mem_append.1 y).elim ((a.apart b :) n x) fun y => (List.mem_append.1 y).elim ((a.apart c :) n x) ((a.apart e :) n x), ?_⟩
    simp only [List.forall_mem_append]; exact ⟨(a.2 · · |>.1), (b.2 · · |>.1), (c.2 · · |>.1), (e.2 · · |>.1)⟩
  obtain ⟨_, _, _, _, _, _, e, k, -, space, mixes, attends⟩ := h i lt; have : LayerNo s!"layer{i}" i := ⟨rfl, deep ▸ lt⟩
  refine Ends.writes (z rfl) (e ▸ Does.mono (Does.block w (book.super i lt) ⟨k.1, (o.1.2 _ (by simp)).2.2 (by decide +kernel), (o.1.2 _ (by simp)).2.2 (by decide +kernel)⟩ space mixes attends
    (experts k.2 (o.2 · · |>.2) fun x a => ⟨w x a, data x a⟩) c) fun _ _ => .imp_right (·.mono (fun _ a => ⟨⟨a.1.1, a.1.2.1, a.1.2.2 _ rfl⟩, a.2⟩) .rfl (fun _ _ => .rfl) fun _ => id))
end Readable.Direct.Super
