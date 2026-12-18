-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Attention with heads that may be idle (KL.Bf16.Mix.headRules). -/
import Mixed.Blend
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Bfloat Readable.Model Readable.Bfloat Function
open Nemotron (tok each earlier Axis.tile Axis.keyspan Axis.key)
variable [M : Mixed] (i : ℕ) (z : Spec.Dy)
attribute [local instance] reached
local notation "Z" => M.frame
def headSites : List (Bool × Bf16.Site × Spec.Dy) :=
  (attentionSites i z).take 3 ++ [(false, scores Z batch i, Mix.scoreSum Z batch i), (true, mixes Z batch i, mixSum i)]
/-- The rules but for the norm and the last exact one, which names the heads' bits. -/
def headParts : List Spec.Both := let all := Mix.headRules Z batch i z
  (all.take 3).tail ++ Bf16.exactly (all.getD 3 {}).exact.zero.dropLast :: all.drop 4
variable [Setting] [Booked] [S : Short] [T : Spanned]
def Wakes (x : Both) : Prop := (∀ R ∈ headParts i z, R.Hold x.W) ∧ (x.honest → Firms (headSites i z) x.W)
variable {i z} {Y : Starts} {Q : Seating.V} {C : Tiles.V} {n : Normed.V} {name : String}
theorem Yields.turned' (P : Placing Y Q) (point : z.point = 133) {key turn sums v A B s y} (h :
    Sited (channelDict v A) (tokGroups ++ [A, coordinates]) B false s y)
    (e : s.entry = turnedEntry) (V : ∀ q ∈ [(Frame.d Z, channels), (Bf16.other, [Model.other])], Dict.Valid (q ::
      channelDict v A))
    (b : Booked.float s!"{name}/{s!"turn_{key}"}" ⟨.long, i, turn⟩ [angles.take 2, pairs, [Bfloat.trig], [Bfloat.half]])
    (c : Booked.float s!"{name}/{key}" ⟨.long, i, key⟩ [A, coordinates, channels]) :
    Yields (fun x => (Public Y x.W ∧ C.Is x ∧ n.Is i "norm1" "gain1" z x) ∧ Spread x s.table.table (tokGroups ++ [A,
      coordinates]) y.table)
      (Bfloat.turned.V Q name C key y n 1) (fun _ => True) (⟨.long, i, sums⟩ :: s.roles.map s.name)
      (fun x => x.Nil (plainSums batch i sums v - times Z i (first Z batch i z) key (channel v)) ∧
        Summed false s (turnedSum batch i turn sums v) x)
      fun a x => Titled x (s.name "value") (tokGroups ++ [A, coordinates]) 133 a ∧ x.Lodges y := by
  unfold Bfloat.turned.V; refine .reading b fun w _ ax => ?_
  extract_lets t go any
  have le : M.spans ≤ Frame.turns Z / 32 := by have := S.frame.2.2.2.2.2.2.2.2.2; have := T.longest; omega
  have : Names (angles.take 2) ["span", "pos"] := inferInstanceAs (Names [axis "span" _, Model.pos] _)
  have far x (k : C.Is x) : Unlisted t.axes := fun a m => (mem_mul.1 ((mem_summed Names.bare).1 m).1).elim
    (fun m => Unlisted.of (angles.take 2 ++ (pairs ++ [Bfloat.trig, Bfloat.half])) (by decide +kernel) a (ax ▸ m :))
    fun m => Unlisted.of _ (by decide +kernel) a (k.rotation.1 ▸ m :)
  suffices ∀ u : Tensor.V, (∀ x, C.Is x → Titled x _ _ 133 w → Unlisted u.axes ∧ Equals x ((batch.span, [span]) :: spinDict) u
      fun e => spin x.W i turn (e batch.span) e) → Yields _ (go () u) _ _ _ _ by
    split_ifs with ne
    · refine .made (makes_mapOf Names.bare (by simp)) fun y m => this _ fun x k u => ⟨fun a o => ?_,
        (Titled.spin u k (S.spans.trans_le le) (.inr rfl)).toSpans le m⟩
      refine (mem_mul.1 ((mem_summed Names.bare).1 o).1).elim (fun o => ?_) fun o => Unlisted.of _ (by decide +kernel) a (m.1 ▸
        o :)
      obtain ⟨c, r, rfl⟩ := (mem_rename (A := [axis "span" _]) Names.bare Names.bare).1 o
      exact (newName_cases ..).elim (fun q => q.symm ▸ far x k c r) fun q => Unlisted.of _ (by decide +kernel) _
        (List.of_mem_zip q).2
    · have q : Frame.turns Z / 32 = M.spans := congrArg Axis.size (not_not.1 ne)
      exact this _ fun x k u => ⟨far x k, Titled.spin (n := M.spans) (by rw [← q]; exact u) k S.spans (.inl rfl)⟩
  refine fun u k => .reading c fun a _ _ => .sums h.good.axes.2.1 fun p ax pr q => .title (a := p) h.valid
    (spells_tok (by amid) (spells_channel (.head _) (by simp) (by simp) .nil)) h.covers pr (ax ▸ fun _ => id) _
    (fun x o => (o.1.1.1.2.2.tensor.times o.2 (V _ (.head _))).of_has q) (fun _ _ _ _ => grid_of_point (le_of_eq ?_) ..) ?_
  · show z.point + _ + _ + _ + _ = _; rw [point]; rfl
  · exact Declares.mono (Yields.nearest' h (e ▸ rfl) _ (e ▸ le_rfl) fun x o => have u := k x o.1.1.1.1.2.1 o.1.1.2
      ⟨o.1.1.1.2, u.2.turned P o.1.1.1.1.1 u.1 o.2 (V _ (by simp))⟩) fun _ _ o => ⟨trivial, o.2⟩
theorem Yields.heads (P : Placing Y Q) (point : z.point = 133) {w} (read : Tensor.reads.V w ≠ [])
    (b : ∀ q ∈ attentionGroups, Booked.float s!"{name}/{q.1}" ⟨.long, i, q.1⟩ q.2) :
    Yields (fun x => ((Based (longData Z batch) x.W ∧ Public Y x.W ∧ Picked i x.W) ∧ Equals x [onHeads] w ((Mix.awake Z i).val x.W)) ∧
        C.Is x ∧ n.Is i "norm1" "gain1" z x)
      (Bfloat.attention.V Q name C n w) (fun _ => True) (attentionNames i) (Wakes i z) fun o x =>
      Equals x (channelDict (Frame.head Z) Bfloat.heads) o ((mixes Z batch i).value.val x.W) ∧ AllHomed name (tenantSites i).head! x := by
  simp only [attentionGroups, List.forall_mem_cons] at b; obtain ⟨bq, bk, bv, tq, tk, bs, -⟩ := b
  have sp {v A} : Spells (channelDict v A) (tok batch [] ++ channel v) (tokGroups ++ [A, coordinates]) :=
    spells_tok (by amid) (spells_channel (.head _) (by simp) (by simp) .nil)
  have V := Dict.valid (onHeads :: tokDict)
  have sw : Spells (onHeads :: tokDict) (queryWords Z batch i).ixs (tokGroups ++ [Bfloat.heads]) :=
    spells_tok (by amid) (.one (.head _) .nil)
  have st : Spells (onHeads :: tileDict) (tiled batch [Frame.head Z]) [[card], [slot], [tile], [Model.pos], Bfloat.heads,
    [Model.key]] := by
    repeat first | exact .nil | refine .one (by simp [onHeads]) ?_
  have ss : Spells [onHeads, (Frame.source Z, [source])] (each [Frame.head Z, Frame.source Z]) [Bfloat.heads, [source]] :=
    .one (.head _) (.one (by simp) .nil)
  unfold Bfloat.attention.V; rw [if_neg read]
  let c k : List Nm := [⟨.cell, i, k⟩]; let r (s : Bf16.Site) := s.roles.map s.name; let f := (queryWords Z batch i).field
  let L (l : List Bf16.Site) (x : Both) := ∀ s ∈ l, s.laid.Hold x.W
  let U k t u v s (x : Both) := x.Nil (plainSums batch i u v - times Z i (first Z batch i z) k (channel v)) ∧
    Summed false s (turnedSum batch i t u v) x
  refine .mono (names := c "q" ++ (c "kv" ++ (wordNames (queryWords Z batch i) ++ (c "scores" ++ (c "o" ++ ⟨.long, i,
    "sources/bit"⟩ ::
      (r (values Z batch i) ++ (⟨.long, i, "q_sums/distance"⟩ :: r (queries Z batch i) ++ (⟨.long, i, "k_sums/distance"⟩ ::
        r (keys Z batch i) ++
      (r (scores Z batch i) ++ (r (mixes Z batch i) ++ []))))))))))
    (R := fun x => L [queries Z batch i] x ∧ L [keys Z batch i, values Z batch i] x ∧ (queryWords Z batch i).rules.Hold x.W ∧
      L [scores Z batch i] x ∧
      L [mixes Z batch i] x ∧ x.Nil (Bf16.picks Z i - weights i "sources" (each [Frame.head Z, Frame.source Z])) ∧
      Summed false (values Z batch i) (times Z i (first Z batch i z) "v" (channel (Frame.source Z))) x ∧
      U "q" "turn_q" "q_sums/distance" (Frame.head Z) (queries Z batch i) x ∧ U "k" "turn_k" "k_sums/distance" (Frame.source Z)
        (keys Z batch i) x ∧
      (Summed false (scores Z batch i) (Mix.scoreSum Z batch i) x ∧ ∀ u ∈ some (1 - Mix.awake Z i * (1 - later batch : Spec.Dy)),
        x.Nil ((scores Z batch i).part "masked" - u)) ∧
      x.Nil (.sums [Axis.tile batch, Axis.key] (inRow batch * (scores Z batch i).part "highest") - Mix.awake Z i - f "others") ∧
      x.Nil (.sums (seenDict.map (·.1)) (shares Z batch i) * .two 193 + f "under" - Mix.awake Z i * .two 193) ∧
      x.Nil (f "factor" * (f "under" + f "over" + 1) + f "under" - Mix.awake Z i * .two 193) ∧ Summed true (mixes Z batch i) (mixSum i) x ∧
        True) ?_ ?_ ?_
  · refine .bind (.siteTable' [queries Z batch i] ⟨⟨.cell, i, "q"⟩, _⟩ (Dict.valid (channelDict (Frame.head Z) Bfloat.heads)) sp
      (covers_of (.of_eq (by simp; rfl))) Names.bare nofun (one_site i (by listed))) (fun _ _ => trivial) ?_
    rintro _ ⟨_ | ⟨q, ⟨⟩⟩, nq⟩
    refine .bind (.siteTable' [keys Z batch i, values Z batch i] ⟨⟨.cell, i, "kv"⟩, _⟩ (Dict.valid (channelDict (Frame.source Z)
      [source])) sp
      (covers_of (.of_eq (by simp; rfl))) Names.bare nofun
      (by simp [keys, values, Bf16.site, starts, Bf16.entries, show turnedEntry.width = 92 ∧ valueEntry.width = 88 by decide +kernel]))
        (fun _ _ => trivial) ?_
    rintro _ ⟨_ | ⟨k, _ | ⟨v, ⟨⟩⟩⟩, nk⟩
    refine .bind (.words (queryWords Z batch i) rfl (fun _ => List.mem_map_of_mem) (Dict.valid ((Bf16.word 24, [wordAxis 24]) ::
      _)) sw
      (covers_of (.of_eq (by simp; rfl))) Names.bare) (fun x h => h.1.1.1.1.1.mono fun q m => ?_) ?_
    · simp only [longData, List.mem_append, List.mem_cons] at m ⊢
      exact m.elim (by simp +contextual) fun m => .inl (.inl (.inr m))
    rintro ⟨t, _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩⟩⟩ - <;> try exact .fail
    refine .bind (.siteTable' [scores Z batch i] ⟨⟨.cell, i, "scores"⟩, _⟩ (Dict.valid _) st
      (covers_of (.of_eq (by simp))) Names.bare nofun (one_site i (by listed))) (fun _ _ => trivial) ?_
    rintro _ ⟨_ | ⟨s, ⟨⟩⟩, ns⟩
    refine .bind (.siteTable' [mixes Z batch i] ⟨⟨.cell, i, "o"⟩, _⟩ (Dict.valid (channelDict (Frame.head Z) Bfloat.heads)) sp
      (covers_of (.of_eq (by simp; rfl))) Names.bare nofun (one_site i (by listed))) (fun _ _ => trivial) ?_
    rintro _ ⟨_ | ⟨o, ⟨⟩⟩, no⟩
    refine .closeAfter <| .closeAfter <| .closeAfter <| .reading bs fun w pr ax => .title (a := w) (n := ⟨.long, i,
      "sources/bit"⟩) (k := 0)
      (Dict.valid _) ss ⟨ax ▸ pr.1, ax ▸ fun _ => id, ax ▸ fun _ m _ => m⟩ pr (fun _ => id) _ (fun _ h => h.2.equals ss)
      (fun _ h => h.1.1.1.1.1.1.1.1.2.2) <| .reading bv fun u _ _ =>
      .bind (.nearest' v rfl _ (le_of_eq ?_) fun x h => ⟨h.1.1.1.1.1.1.2 _ (by simp), h.1.1.1.1.1.1.1.1.2.2.tensor.times h.2
        (Dict.valid _)⟩)
        (fun _ => id) fun _ _ =>
      .bind (.turned' (sums := "q_sums/distance") P point q rfl ?_ tq bq)
        (fun x h => have h := h.1.1.1.1.1.1.1.1; ⟨⟨h.1.1.1.2.1, h.1.2⟩, h.2 _ (.head _)⟩) fun _ _ =>
      .bind (.turned' (sums := "k_sums/distance") P point k rfl ?_ tk bk)
        (fun x h => have h := h.1.1.1.1.1.1.1.1; ⟨⟨h.1.1.1.1.2.1, h.1.1.2⟩, h.2 _ (.head _)⟩) fun _ _ =>
      .bind (.equals' s (Mix.scoreSum Z batch i) le_rfl (some (1 - Mix.awake Z i * (1 - later batch : Spec.Dy))) (fun _ => rfl) ?_) (fun _ => id) fun _ _ =>
      .know (fun x => Equals x (seenDict ++ onHeads :: tokDict) _ ((shares Z batch i).val x.W)) ?_ <|
      .exact V _ ?_ <| .exact V _ (fun x h => ?_) <| .exact V _ (fun x h => ?_) <| .last <|
      .bind (.nearest' o rfl (mixSum i) le_rfl fun x h => ⟨h.1.1.1.1.1.1.1.1.2 _ (.head _),
        .sums seenDict (.congr (.mul (h.2.mono ?_)
        (.mono (h.1.1.1.1.1.1.2.heard (s := values Z batch i) h.1.1.1.1.2.1) ?_)) fun _ _ _ => (Spec.Dy.val_mul ..).symm)
          (Dict.valid _) (.refl _)⟩)
        (fun _ => id) fun _ _ => .pure trivial fun x h => ⟨h.2.1.equals sp, ?_⟩
    · show z.point + _ + _ + _ + _ = _; rw [point]; rfl
    iterate 2 exact List.forall_mem_cons.2 ⟨Dict.valid _, List.forall_mem_singleton.2 (Dict.valid _)⟩
    · rintro x ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, aw⟩, c, -⟩, -⟩, -⟩, -, g⟩, a⟩, -⟩, -⟩, p⟩, -⟩, -⟩, q, -⟩, k, -⟩
      obtain _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨g, -⟩⟩⟩⟩ := x.fields sw g
      have u := c.unseen.equals.mono (List.subset_cons_self onHeads _)
      refine ⟨a _ (.head _), .congr (.sub (.mul (.mul (.sum batch.span (.mul (c.row.equals.mono (by amid))
        (.sub (g.mono (by amid)) (.mul (aw.mono (by amid)) .two))) (Dict.valid _)) .ofNat) (.sub .ofNat u)) (.mul (.sums [(batch.span, [span]),
        (Axis.keyspan batch, [keySpan]), (Bf16.pair, pairs), (Bf16.side, [Bfloat.side])]
        (z := Spec.triangle batch * (queries Z batch i).value * atKeys Z batch i (keys Z batch i)) (.congr (.mul (.mul
          (c.spans.equals.mono (by amid))
        ((q.equals (sp (v := Frame.head Z))).mono (by amid))) ((p.heard (s := keys Z batch i) k).mono (by amid))) fun _ _ _ =>
          by simp; exact .inl (.inl rfl))
        (Dict.valid _) (.of_eq (by simp [Dict.axes, coordinates]))) .two)) fun _ _ _ => by simp [Mix.scoreSum],
        .some ((Equals.ofNat.sub ((aw.mono (by amid)).mul (.sub .ofNat u))).congr fun _ _ _ => by simp)⟩
    · rintro x ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, c, -⟩, -⟩, -⟩, -, g⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨a, -⟩, -⟩
      obtain _ | ⟨g, -⟩ := x.fields sw g
      exact .congr (.mul (.mul (.mul (c.spans.equals.mono (by amid)) (((a (by listed)).equals st).mono (by amid)))
        (g.mono (by amid))) .two) fun _ _ _ => by simp only [shares, Spec.Dy.val_mul, Spec.Dy.val_whole, Spec.Dy.val_two]; rfl
    · rintro x ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, aw⟩, c, -⟩, -⟩, -⟩, -, g⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨-, a⟩, -⟩, -⟩
      obtain _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨g, -⟩⟩⟩⟩⟩ := x.fields sw g
      exact .congr (.sub (.sub (.sums [(Axis.tile batch, [tile]), (Axis.key, [Model.key])] (z :=
        inRow batch * (scores Z batch i).part "highest")
        (.congr (.mul (c.row.equals.mono (by amid)) (((a (by listed)).equals st).mono (by amid))) fun _ _ _ => by
          rw [Spec.Dy.val_mul, Spec.Dy.val_whole]; rfl) (Dict.valid _) (.refl _)) (aw.mono (by amid))) g) fun _ _ _ => by simp [f]
    iterate 2
      have := Equals.sums seenDict h.2 (Dict.valid _) (A := [tile, keySpan, Model.key]) (.refl _)
      obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, -⟩⟩⟩ := x.fields sw h.1.1.1.1.1.1.1.1.1.1.2.2
      have := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.mono (E := onHeads :: tokDict) (by amid)
      equals_at η e m; simp [f]
    · amid
    swap; · amid
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, a⟩, b⟩, -⟩, c⟩, d⟩, -⟩, -⟩, -⟩, -, lv⟩, -, lq⟩, -, lk⟩, -, ls⟩, -⟩, -, lo⟩ := h
    simp only [AllHomed, tenantSites, List.head!_cons, List.forall_mem_cons]
    have e {y : Site.V} {key} (h : y.table.table.name = name ++ ("/" ++ key)) := h.trans String.append_assoc.symm
    exact ⟨s.homed (e (ns _ (.head _))) ls (c _ (.head _)), q.homed (e (nq _ (.head _))) lq (a _ (.head _)),
      k.homed (e (nk _ (.head _))) lk (b _ (.head _)), v.homed (e (nk _ (.tail _ (.head _)))) lv (b _ (.tail _ (.head _))),
      o.homed (e (no _ (.head _))) lo (d _ (.head _)), nofun⟩
  · simp only [c, r, attentionNames, attentionSites, wordNames, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, ← Multiset.coe_eq_coe,
      ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero, zero_add]
    ac_rfl
  · intro x _
    have e : x.Nil ((scores Z batch i).part "masked" - 1 + Mix.awake Z i * (1 - later batch : Spec.Dy)) ↔
        x.Nil ((scores Z batch i).part "masked" - (1 - Mix.awake Z i * (1 - later batch : Spec.Dy))) :=
      forall₂_congr fun _ _ => by simp only [Spec.Dy.val_add, Spec.Dy.val_sub]; rw [sub_add]
    simp only [L, U, f, Wakes, Firms, headParts, show ∀ l, (Bf16.exactly l).exact.zero = l from fun _ => rfl, List.getD_cons_succ, List.getD_cons_zero, List.dropLast, List.drop, headSites, Mix.headRules, Mix.headPlates, attentionRules, attentionPlates, attentionSites, single, double, List.tail, List.take,
      List.map, List.cons_append,
      List.nil_append, List.forall_mem_cons, both_all, rules_iff, exactly_iff, show ∀ l, Spec.Both.mk {} ⟨l, [], []⟩ =
        Bf16.exactly l from fun _ => rfl,
      Summed, mixSum, List.not_mem_nil, false_imp_iff, implies_true, and_true, Option.mem_def, Option.some.injEq, forall_eq',
        imp_and, e]
    constructor <;> (intro h; casesm* _ ∧ _; (with_reducible and_intros) <;> with_reducible assumption)
theorem Wakes.of {x : Both} (h : ∀ R ∈ headParts i z, R.Hold x.W) (m : ∀ R ∈ Mix.headMore Z batch i z, R.Hold x.W) : Wakes i z x := by
  refine ⟨h, fun _ => ?_⟩
  simp only [headParts, Mix.headRules, Mix.headMore, Mix.headPlates, attentionRules, attentionPlates, single, double, both_all, List.take, List.tail,
    List.drop, List.map, List.cons_append, List.nil_append, List.forall_mem_cons] at h m
  obtain ⟨-, o, -, ⟨q, -⟩, ⟨k, v, -⟩, ⟨s, -⟩, -⟩ := h; obtain ⟨q', ⟨k', v', -⟩, s', o', a, b, c, d, -⟩ := m
  simp only [Firms, headSites, attentionSites, List.take, List.cons_append, List.nil_append, List.forall_mem_cons]
  exact ⟨firmly c v' (by listed) ⟨le_rfl, le_rfl⟩ _ v, firmly a q' (by listed) ⟨le_rfl, (Nat.zero_add _).le⟩ _ q,
    firmly b k' (by listed) ⟨show 0 + turnedEntry.width ≤ 180 by decide, (Nat.zero_add _).le.trans (Nat.le_add_right ..)⟩ _ k, firmly d s' (by listed) ⟨le_rfl, (Nat.zero_add _).le⟩ _ s,
    (firmly_hashed (o'.of_all (.head _)) :) _ o, nofun⟩
end Readable.Direct.Dy
