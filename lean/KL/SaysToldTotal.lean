-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysToldTotal.lean: the third debt for card 14's texts. -/
import KL.ToldPlaced
import KL.BridgeSharedOnto
import KL.ClassParted
namespace KL.Says.Further
open KL.Klv KL.Bridge KL.Ends Spec _root_.KL.Even Function
variable (X : Further) (T : Papers) (L : Setup) (P : PairPlans) (once batch : List Bridge.Named)
abbrev closed (R : Spec.Rules) (D : Spec.Data) : Bool := R.reads (R.names.map (·.key)).eraseDups D
def rawBack (R : Spec.Rules) : List String := let H := rawHint T L once 0 (X.rawData T L) (X.raw T L); let owed := P.guard.owed T.pair.guard false 0
  need ((wts ∉ T.guard.part.book.base ∧ blanks owed = [] ∧ .format ∉ owed.debts) ∧ closed R (X.rawData T L ++ X.filed.2)) (fun _ => "form") ++ partBack guide T.pair.modulus ((widened L).safeguard 0) T.guard.part
    (publicOf T.guard.part (Bridge.listed T.guard.data)) H X.filed.1 (fun _ => wts) [] (fun _ => owed) (backs (guardGiven T once) T.pair.modulus H fun _ => R) [(X.rawData T L, R)]
/-- The honest sides, and what they promise. -/
noncomputable def honestOf (q : Model × Honesty) : Branch.Honest := T.terms.prompted.elim (q.1.worked.honest q.2.toHonest) fun n => Behind.honestly q.1 (Behind.ints q.1 n) ((Behind.slack q.1).worked.honest q.2.toHonest)
noncomputable def lateOf (W : Bf16.Whole) : Branch.Honest := T.terms.prompted.elim W.honest fun n => Behind.honestly W.ends (Behind.floats W n) (Behind.slackly W).honest
def promisedOf (S : Model) (K : ℕ → Behind.Setting) (R : Spec.Rules) : Spec.Rules := T.terms.prompted.elim R fun n => (Behind.honestly S (K n) ⟨fun _ => True, fun _ => True, R, fun _ _ _ => 0⟩).promised
def backAt (B : Spec.Batch) (F : Files) (Q : Prop) : List String := let m := T.pair.modulus; let free E := X.spare E X.place; let p := T.terms.prompted
  need ((L.lineup.served ∧ (p.isSome → (request (filler T.terms).1 (filler T.terms).2).Valid T.terms ∧ (pairAt T L B).length ≤ L.laid.length ∧ B.spans ≤ B.longest)) ∧ (∀ q ∈ honestyAt T L B, q.1.fits q.2.toHonest q.2.most) ∧ 2 ^ (X.bits fun _ => false).length ≤ T.verdicts ∧ L.lineup.roomy B) (fun _ => "the honest sizes") ++ T.part.door.spares (Q ∧ F.once.rules.length ≤ 1) (match L.lineup.whole B T.terms.toManner with
  | none => (match L.lineup.distant B T.terms.toManner with
    | some Y => let b := keptLate L B Y.late; let c := X.tellFar Y b; let more := Y.more
      let h := lateTotalHints m T.slots ⟨{ T.model.part with rules := [P.owed F.toPrograms false 0] }, Bridge.listed T.model.data, once⟩ ⟨{ T.part with rules := [P.owed F.toPrograms true 0] }, Bridge.listed T.data, batch⟩ T.terms.keys ((namings T L B).map (·, c, {}, more))
      need (X.apart (farCells Y) X.place b.toBranch (farSeat Y) ∧ b.longData.all (·.1.kind = .long) ∧ b.exact.reads (free (farCells Y)) ∧ more.reads (free (farCells Y))) (fun _ => "the policy's names") ++ lateTotalFaults guide F P T.terms [(c, {}, more)] h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 false
    | none => match L.lineup.blend B T.terms.toManner with
    | some Y => let b := keptLate L B Y.late; let c := X.tellLate Y.player b; let more := Y.more
      let h := lateTotalHints m T.slots ⟨{ T.model.part with rules := [P.owed F.toPrograms false 0] }, Bridge.listed T.model.data, once⟩ ⟨{ T.part with rules := [P.owed F.toPrograms true 0] }, Bridge.listed T.data, batch⟩ T.terms.keys ((namings T L B).map (·, c, {}, more))
      need (X.apart Y.ends X.place b.toBranch ∧ b.longData.all (·.1.kind = .long) ∧ b.exact.reads (free Y.ends) ∧ more.reads (free Y.ends)) (fun _ => "the policy's names") ++ lateTotalFaults guide F P T.terms [(c, {}, more)] h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 false
    | none => let laid (q : Model × Honesty) := Behind.laid p q.1 (Behind.ints q.1) (kept L B q.1.branch); let owed (q : Model × Honesty) := promisedOf T q.1 (Behind.ints q.1) (q.2.promised q.1.toBatch)
      let bs := (honestyAt T L B).zipIdx.map fun (q, d) => ((X.fixesAt d).under (X.tell q.1.player (laid q)), owed q); let h := told T L once batch B (bs.map (·.1))
      need (∀ q ∈ honestyAt T L B, X.apart q.1 X.place (laid q) ∧ (owed q).only (free q.1) ∧
          ∀ n ∈ p, Behind.leaves q.1 (Behind.ints q.1 n) ⟨Behind.twofold q.1 (kept L B q.1.branch), [], [], {}, [], []⟩ (q.2.promised q.1.toBatch) {} ∧ Behind.halved (Behind.slack q.1.worked) (q.2.promised q.1.toBatch)) (fun _ => "the policy's names") ++ totalFaults guide F P T.terms bs h.1 h.2
        (backs ⟨T.model.part, Bridge.listed T.model.data, once⟩ m h.1 (bs[·]?.elim {} (·.1.once))) (backs ⟨T.part, Bridge.listed T.data, batch⟩ m h.2 (bs[·]?.elim {} fun q => q.1.rules ++ q.2 ++ holder T.slots)) false)
  | some W => let d := keptLate L B W.late; let b : Late := { d with toBranch := Behind.laid p W.ends (Behind.floats W) d.toBranch }; let c := X.fixes.onto W { b with toBranch := X.tell W.player b.toBranch }
    let owed := promisedOf T W.ends (Behind.floats W) {}
    let h := lateTotalHints m T.slots ⟨{ T.model.part with rules := [P.owed F.toPrograms false 0] }, Bridge.listed T.model.data, once⟩ ⟨{ T.part with rules := [P.owed F.toPrograms true 0] }, Bridge.listed T.data, batch⟩ T.terms.keys
      ((namings T L B).map fun N => (Fix.Fixes.naming (Behind.named p W.ends N), c, owed, W.more))
    need ((X.apart W.ends X.place b.toBranch ∧ closed c.once c.onceData) ∧ b.longData.all (·.1.kind = .long) ∧ (b.exact.reads (free W.ends) ∧ W.more.reads (free W.ends)) ∧ owed.only (free W.ends) ∧ ∀ n ∈ p, Behind.leaves W.ends (Behind.floats W n) d {} W.more) (fun _ => "the policy's names") ++
      lateTotalFaults guide F P T.terms [(c, owed, W.more)] h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 false) ++ T.part.door.spares True (X.rawBack T L P once (X.raw T L)) ++ T.part.door.spares True (emptyFaults L.toLayout T.pair.toPrograms P.toPlans (pairAt T L B).length)
/-- What a text with further settings owes in the stead of the way back. -/
def FlatTotal : Prop := let S := T.guarded (X.meaning T L); ∀ _ : S.Secrets,
    ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ ∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) ∧
      ∀ mode x texts slot, ∃ h ∈ (honests T L)[L.branch x.1.1]?, W.verdict mode x texts slot = X.share X.place (h.verdict (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1) (texts.getD slot ([], [])))
def SharedTotal : Prop := let S := T.packed (X.meaning T L); ∀ _ : S.Secrets,
    ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ placed T mode (System.texts requests)) ∧
      ∀ mode x, ∃ said ∈ (wholes T L mode)[L.branch x.1.1]?, W.verdict mode x = fun t i => X.shownAt T i (said (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1) t i)
def backBy : Bool → List String
  | true => if T.spans = 0 then X.backAt T L P once batch (unshared T L) (flatFiles T L) (X.SharedTotal T L P) else X.backAt T L P once batch (packedBatch T) (packedFiles T L) (X.SharedTotal T L P)
  | false => X.backAt T L P once batch (unshared T L) (flatFiles T L) (X.FlatTotal T L P)
variable {X T L P once batch}
theorem raw_back {Gr R} (c : Filed.side T (widened L) (rawHint T L once 0 (X.rawData T L) (X.raw T L)) X.filed.1 (X.rawData T L) (X.raw T L) = []) (c' : X.rawBack T L P once R = [])
    (g : (∀ q ∈ X.filed.1, q.2.1 ∈ T.guard.part.book.base) ∧ Gives (T.guard.data.leaves T.guard.part) X.filed.1 X.filed.2) (s) (k : R.Passes (X.rawData T L ++ X.filed.2) (tensors .guard ((widened L).laid.getD 0 []) s)) :
    ∃ ω : Leaves (ZMod HashCore.F128.p128), ∀ σ, σ wts = s → (∀ j ∈ T.guard.part.book.base, j ≠ wts → σ j = T.guard.data.leaves T.guard.part j) → (∀ j ∉ wts :: T.guard.part.book.base, σ j = ω j) → (P.guard.owed T.pair.guard false 0).Holds Gr σ 0 0 := by
  simp only [rawBack, partBack, tag_nil, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons, List.flatten_nil, and_true] at c'
  obtain ⟨⟨keys, pub⟩, fine⟩ := part_fine (p := HashCore.F128.p128) (bs := [⟨fun _ => True, X.rawData T L, X.raw T L, [], [], {}, fun _ _ _ => True, fun _ _ _ _ _ => True⟩]) (f := fun b => (b.onceData, [], b.once)) c (pub_leaves _ _) prime_eq
    (show 1 < _ by decide) (by simp [Layout.safeguard])
  have fine := fine (d := 0) rfl
  obtain ⟨V, small, fill⟩ := k.fills c'.1.2
  obtain ⟨ω, fix, back⟩ := back_ok (Gr := { Gr with Format := fun _ => True }) fine c'.2 keys List.not_mem_nil List.not_mem_nil V (update (T.guard.data.leaves T.guard.part) wts s)
  refine ⟨ω, fun σ a b e => ?_⟩
  replace b j m := b j m fun x => c'.1.1.1 (x ▸ m)
  have := back σ (fun j _ => ?_) (pub σ b) (fill _ (fun n x => filled_eq prime_eq (fun n l _ => small n l) n x.1) (fine.basedOn filling_reads (g.2.congr fun q m => b _ (g.1 q m)).1) (a ▸ tensors_safeguard ..)) (by simp [stage, Layout.safeguard]) (by simp [c'.1.1.2.1]) trivial
  · exact ⟨this.1, fun d m => by have := this.2 d m; cases d <;> first | exact this | exact absurd m c'.1.1.2.2⟩
  by_cases x : j = wts
  · rw [x, fix _ (by simp), a, update_self]
  by_cases m : j ∈ T.guard.part.book.base
  exacts [by rw [fix _ (by simp [m]), update_of_ne x, b j m], e j (by simp [x, m])]
theorem promised_of (q : Model × Honesty) : (honestOf T q).promised = promisedOf T q.1 (Behind.ints q.1) (q.2.promised q.1.toBatch) := by unfold honestOf promisedOf; rcases T.terms.prompted with _ | _ <;> rfl
theorem promised_late (W : Bf16.Whole) : (lateOf T W).promised = promisedOf T W.ends (Behind.floats W) {} := by unfold lateOf promisedOf; rcases T.terms.prompted with _ | _ <;> rfl
theorem back_open {B F Q} (o : T.part.door.lets True) (c : X.backAt T L P once batch B F Q = []) : Q :=
  ((Door.spares_open o).1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).1).2).1
theorem rules_back {i n k p free h Gr Q Q'} {M : Modes HashCore.F128.p128} {E places} {said : ℕ → _} (shut : ¬T.part.door.lets True) (c : X.ruleFaults T L once batch ⟨i, n, k, p⟩ { files T L with free } Q = []) (c' : X.backAt T L P once batch ⟨i, n, k, p⟩ { files T L with free } Q' = [])
    (z : sized (full T) L ⟨i, n, k, p⟩) (all : T.slots = (if p then k else 1) * (i * n)) (near : L.lineup.spread = false → i = 8) (half : T.terms.prompted.isSome → T.slots / 2 = i * (n / 2)) (hb : ∀ m, Even.Pub (M.data m) (files T L).batchData ∧ Gives (M.data m) free (E m))
    (held : ∀ L r i, ∃ j ≤ i, ∀ key ∈ ["number", "reveal", "verdict"], M.own L r i key = r.own T.terms j key) (none : ∀ m, places m [])
    (ahead : ∀ s : List ℕ → ZMod HashCore.F128.p128, Guards (widened L) (X.showing T L) 3 s → ∀ d, ∀ P ∈ (pairAt T L ⟨i, n, k, p⟩)[d]?, Facts.Ahead P.ends (tensors .guard (L.laid.getD d []) s))
    (plain : ∀ d, ∀ q ∈ (honestyAt T L ⟨i, n, k, p⟩)[d]?, let b := Behind.laid T.terms.prompted q.1 (Behind.ints q.1) (kept L ⟨i, n, k, p⟩ q.1.branch)
      (∀ m, ∀ t ∈ b.tabs, t.One (b.data ++ E m) b.Format) ∧ Fulfils (b, honestOf T q) M E places (said d) T.terms T.slots (2 ^ (T.terms.bits + T.terms.prompted.isSome.toNat)))
    (late : ∀ W ∈ L.lineup.whole ⟨i, n, k, p⟩ T.terms.toManner, let d := keptLate L ⟨i, n, k, p⟩ W.late; let b : Late := { d with toBranch := Behind.laid T.terms.prompted W.ends (Behind.floats W) d.toBranch }
      (∀ m, b.Lawful (E m)) ∧ FulfilsLate b (lateOf T W) W.more M E places (said 0) T.terms T.slots (2 ^ (T.terms.bits + T.terms.prompted.isSome.toNat)))
    (far : ∀ Y ∈ L.lineup.distant ⟨i, n, k, p⟩ T.terms.toManner, let b := keptLate L ⟨i, n, k, p⟩ Y.late; (∀ m, (farSeat Y).Reads (farCells Y) (b.data ++ E m) T.slots) ∧
      ((∀ m, ∀ t ∈ b.tabs, t.One (b.data ++ E m) b.Format) ∧ (∀ w, b.Format w → ∀ s ∈ b.sets, s.Holds w) ∧ ∀ m, b.Lawful (E m)) ∧ FulfilsLate b Y.honest Y.more M E places (said 0) T.terms T.slots (2 ^ T.terms.bits))
    (mix : ∀ Y ∈ L.lineup.blend ⟨i, n, k, p⟩ T.terms.toManner, let b := keptLate L ⟨i, n, k, p⟩ Y.late
      ((∀ m, ∀ t ∈ b.tabs, t.One (b.data ++ E m) b.Format) ∧ (∀ w, b.Format w → ∀ s ∈ b.sets, s.Holds w) ∧ ∀ m, b.Lawful (E m)) ∧ FulfilsLate b Y.honest Y.more M E places (said 0) T.terms T.slots (2 ^ T.terms.bits)) :
    let bs := (pairAt T L ⟨i, n, k, p⟩).map (sensed T L ⟨i, n, k, p⟩); let N := X.upon T L (Bridge.meaning L.toLayout bs (Bridge.guards T L))
    let S : Guarded _ := { systemAt { files T L with free } h Gr (T.model.data.leaves T.model.part) (T.guard.data.leaves T.guard.part) M T.terms [] with Format := N.Format, Shaped := N.Shaped, claim _ := N.claim, IsRight _ := N.IsRight }
    ∀ _ : S.Secrets, ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ places mode (System.texts requests)) ∧
      ∀ mode x, L.branch x.1.1 < bs.length ∧ W.verdict mode x = fun t i => X.shownAt T i (said (L.branch x.1.1) mode (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1) t i) := by
  intro bs N; simp only [ruleFaults, longFaults, backAt, Door.spares_shut shut, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c c'
  obtain ⟨⟨⟨c, ⟨-, top⟩, -⟩, -⟩, -, filed, rows⟩ := c; obtain ⟨⟨⟨⟨⟨s, -⟩, -, few, -⟩, c'⟩, g⟩, u⟩ := c'
  have safe s (k : N.Shaped s) := raw_back (Gr := { Gr with Format := N.Shaped }) rows g (given filed) s k.2.2.2
  have mute m : (∀ q ∈ E m, q.1.kind = .data) ∧ ∀ r i l, M.own m r i "reveal" l = 0 := ⟨fun q k => ((hb m).2.1 q k).1, fun r i l => by obtain ⟨j, -, e⟩ := held m r i; rw [e _ (by simp)]; simp [Request.own]⟩
  have shown {D : Model} (e : D.prompted = T.terms.prompted) (r : D.prompted.isSome → D.toBatch = ⟨i, n, k, p⟩) (fl : D.flags = T.terms.bits) : wide D = T.terms.bits + T.terms.prompted.isSome.toNat ∧ (∀ x, X.place x < wide D) ∧ X.shareAt D X.place = X.shownAt T :=
    ⟨by rw [wide, fl, e], fun _ => Nat.lt_of_le_of_lt (min_le_right ..) (by rw [wide, fl, e, ← top]; omega), funext₂ fun _ _ => if_congr (e ▸ and_congr_right fun y => by rw [half (e ▸ y), r y]) rfl rfl⟩
  have same {f} h : N = _ := upon_eq (X := X) (f := f) z h
  rw [List.length_map]
  split at c <;> rename_i e <;> [split at c <;> rename_i j <;> simp only [j] at c' <;> [skip; split at c <;> rename_i j' <;> simp only [j'] at c']; skip] <;> simp only [e, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c c'
  · rename_i Y; obtain ⟨j', -⟩ := Lineup.late_distant j; have m : pairAt T L ⟨i, n, k, p⟩ = [Y.player] := (Lineup.late_members j').1; obtain ⟨⟨o, idle, pn⟩, c⟩ := c
    obtain ⟨-, -, t, -⟩ := distant_sized (full T) L z j; replace t : (farSeat Y).terms = T.terms := t; obtain ⟨far, late⟩ := far Y j
    rw [same (f := fun _ _ => plainly (X.tellFar Y (keptLate L _ Y.late))) (by rw [m]; unfold sensed; rw [pn]; exact fun d => List.forall_mem_singleton.2 (idly e j' idle d))]; rw [m] at u ⊢
    obtain ⟨w, eight, sh⟩ := shown (D := farCells Y) pn.symm nofun (congrArg (·.bits) t)
    have f := Telling.lateAt (H := Y.honest) (few := T.verdicts) (said := said 0) (places := places) eight mute ⟨far, few⟩ o c'.1.1 ⟨⟨rfl, c'.1.2.1⟩, c'.1.2.2⟩ (by rw [w, pn, t]; exact late.2)
    rw [t, sh] at f
    refine (totalLate (h := h) (bs := [(_, Y.honest, _)]) (said := fun d m w g t i => X.shownAt T i (said d m w g t i)) c.1 (late_bare _ ▸ c.2) c'.2 (pub_leaves _ _) hb (pub_leaves _ _) held none
      (List.forall_mem_singleton.2 late.1) (by rintro (_ | _) _ ⟨⟩; exact f) (whole_valid (bs := [(plainly _, _)]) u (List.forall_mem_singleton.2 fun _ => id)) ?_ fun _ => safe).2
    rintro s k (_ | _) _ ⟨⟩
    have := k.1.2 0 (by omega); unfold guarding pairAt Setup.members at this
    clear * - this j; revert j this; cases L.lineup <;> rintro ⟨⟩ this <;> exact (this _ rfl :)
  · rename_i Y; have m : pairAt T L ⟨i, n, k, p⟩ = [Y.player] := (Lineup.blend_is j').2.2.2.1; obtain ⟨⟨o, idle, pn⟩, c⟩ := c
    obtain rfl := near (Lineup.blend_is (three := false) j').2.2.2.2.1
    obtain ⟨⟨r, -, t, -⟩, -⟩ := blend_sized (full T) L z j'; replace t : Y.ends.toTerms = T.terms := t; have late := mix Y j'
    rw [same (f := fun _ _ => plainly (X.tellLate Y.player (keptLate L _ Y.late))) (by rw [m]; unfold sensed; rw [pn]; exact fun d => List.forall_mem_singleton.2 (idly_blend j' idle d))]; rw [m] at u ⊢
    obtain ⟨w, eight, sh⟩ := shown (D := Y.ends) (congrArg (·.prompted) t) (fun _ => r) (o.2.2.2.1.1.1.trans (congrArg (·.bits) t))
    have f := Telling.late (S := Y.ends) (H := Y.honest) (slots := T.slots) (few := T.verdicts) (said := said 0) (places := places) eight ⟨by rw [show Y.ends.toBatch = _ from r]; exact all, few⟩ mute o c'.1.1 ⟨⟨rfl, c'.1.2.1⟩, c'.1.2.2⟩ (by rw [w, pn, t]; exact late.2)
    rw [t, sh] at f
    refine (totalLate (h := h) (bs := [(_, Y.honest, _)]) (said := fun d m w g t i => X.shownAt T i (said d m w g t i)) c.1 (late_bare _ ▸ c.2) c'.2 (pub_leaves _ _) hb (pub_leaves _ _) held none
      (List.forall_mem_singleton.2 late.1) (by rintro (_ | _) _ ⟨⟩; exact f) (whole_valid (bs := [(plainly _, _)]) u (List.forall_mem_singleton.2 fun _ => id)) ?_ fun _ => safe).2
    rintro s k (_ | _) _ ⟨⟩
    have := k.1.2 0 (by omega); unfold guarding pairAt Setup.members at this
    clear * - this j'; revert j' this; cases L.lineup <;> rintro ⟨⟩ this <;> exact (this _ rfl :)
  · rw [same (f := fun d P => (X.fixesAt d).under (X.tell P (Behind.laid T.terms.prompted P.ends (Behind.ints P.ends) (kept L ⟨i, n, k, p⟩ P.branch)))) fun _ _ _ => by unfold sensed; rcases T.terms.prompted with _ | _ <;> exact unfixed e ▸ rfl]
    have y := honesty_fst T L ⟨i, n, k, p⟩; rw [c.1.1.1, Option.toList, List.map_nil, List.append_nil] at y
    let l := (honestyAt T L ⟨i, n, k, p⟩).zipIdx.map fun q => let H := honestOf T q.1; ((X.fixesAt q.2).under (X.tell q.1.1.player (Behind.laid T.terms.prompted q.1.1 (Behind.ints q.1.1) (kept L ⟨i, n, k, p⟩ q.1.1.branch))), { H with Valid w := H.Valid w ∧ (X.fixesAt q.2).Tight w })
    have x : (pairAt T L ⟨i, n, k, p⟩).mapIdx (fun d P => (X.fixesAt d).under (X.tell P (Behind.laid T.terms.prompted P.ends (Behind.ints P.ends) (kept L ⟨i, n, k, p⟩ P.branch)))) = l.map (·.1) := by rw [← y, List.mapIdx_eq_zipIdx_map, List.zipIdx_map, List.map_map, List.map_map]; rfl
    rw [x] at c ⊢; rw [show (pairAt T L ⟨i, n, k, p⟩).length = l.length by simp [← y, l]] at u ⊢
    have valid (q) (m : q ∈ honestyAt T L ⟨i, n, k, p⟩) w : (Behind.laid T.terms.prompted q.1 (Behind.ints q.1) (kept L ⟨i, n, k, p⟩ q.1.branch)).Format w → (honestOf T q).Valid w := by
      unfold honestOf; rcases T.terms.prompted with _ | _ <;> exact fun h => have f := (congrFun (kept_format L (b := q.1.branch)) w).mp h; ⟨(honesty_total T L s _ m).1.valid w f.1, f⟩
    have shaped s (h : N.Shaped s) : Bridge.Shaped L.toLayout ((honestyAt T L ⟨i, n, k, p⟩).map (honestOf T)) s := fun d _ m => by
      obtain ⟨q, v, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ m); have a := guards_shaped T L h.1 d _ (List.getElem?_map.trans (congrArg _ v))
      have b := ahead s h.2.1 d q.1.player (by rw [← y, List.getElem?_map, v]; rfl); obtain ⟨_, -, r⟩ := honesty_mem T L (List.mem_of_getElem? v)
      unfold honestOf; cases j : T.terms.prompted; exacts [a, ⟨a, b _ (r ▸ j)⟩]
    refine (totalWith (h := h) (said := fun d m w g t i => X.shownAt T i (said d m w g t i)) c.2 (by simp only [l, List.map_map, Function.comp_def, promised_of] at c' ⊢; exact c'.2) (pub_leaves _ _) hb (pub_leaves _ _) held none (List.forall_mem_map.2 fun q m a t b => ((plain _ _ (List.mem_zipIdx_iff_getElem?.1 m)).1 a t b).mono fun _ => And.left)
      (fun d _ m => ?_) (whole_valid u (List.forall_mem_map.2 fun q m w h => ⟨valid _ (List.fst_mem_of_mem_zipIdx m) w h.1, h.2⟩))
      (fun s k => by simpa only [Bridge.Shaped, l, List.getElem?_map, List.getElem?_zipIdx, Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using! shaped s k) fun _ => safe).2
    simp only [l, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.mem_def] at m; obtain ⟨q, v, rfl⟩ := Option.map_eq_some_iff.1 m; have o := List.mem_of_getElem? v
    have j : q.1.player ∈ pairAt T L _ := y ▸ List.mem_map_of_mem o; have t : q.1.toTerms = T.terms := (z.2.1 _ j).1
    obtain ⟨_, -, r⟩ := honesty_mem T L o
    refine Fix.Fixes.fulfils ?_
    obtain ⟨w, eight, sh⟩ := shown (D := q.1) (congrArg (·.prompted) t) (fun _ => r ▸ rfl) ((c.1.2 _ j).2.2.2.1.1.1.trans (congrArg (·.bits) t))
    have := Telling.fulfils (S := q.1) (H := honestOf T q) (slots := T.slots) (few := T.verdicts) (said := said d) (places := places) eight ⟨by rw [r]; exact all, few⟩ mute (c.1.2 _ j) (c'.1 q o).1 (promised_of q ▸ (c'.1 q o).2.1) (by rw [w, t]; exact (plain d q v).2)
    rw [sh] at this; exact t ▸ this
  rename_i W; obtain ⟨y, -, t, -⟩ := whole_sized (full T) L z e; obtain rfl := near (by revert e; cases L.lineup <;> rintro ⟨⟩ <;> rfl)
  have m : pairAt T L ⟨8, n, k, p⟩ = [W.player] := Lineup.whole_members e
  obtain ⟨w, eight, sh⟩ := shown (D := W.ends) (congrArg (·.prompted) t) (fun _ => y) (c.1.1.2.2.2.1.1.1.trans (congrArg (·.bits) t))
  have f := Telling.late (S := W.ends) (b := { keptLate L ⟨8, n, k, p⟩ W.late with toBranch := Behind.laid T.terms.prompted W.ends (Behind.floats W) (keptLate L ⟨8, n, k, p⟩ W.late).toBranch }) (H := lateOf T W) (said := said 0) (places := places) (slots := T.slots) (few := T.verdicts) eight ⟨by rw [show W.ends.toBatch = _ from y]; exact all, few⟩ mute c.1.1 c'.1.1.1 ⟨⟨promised_late W ▸ c'.1.2.2.2.1, c'.1.2.1⟩, c'.1.2.2.1⟩ (by rw [w, t]; exact (late W e).2); rw [sh, t] at f
  replace late := (late W e).1; rw [← promised_late] at c'
  have fm : let d := Behind.laid T.terms.prompted W.ends (Behind.floats W) (keptLate L ⟨8, n, k, p⟩ W.late).toBranch; let b := sensed T L ⟨8, n, k, p⟩ W.player
      (d.Format, d.tabs, d.claim, d.IsRight, d.onceData, d.once) = (b.Format, W.late.tabs, b.claim, b.IsRight, W.onceData, W.once) ∧ d.Format = W.Format ∧ (lateOf T W).Valid = W.Format := by unfold lateOf sensed kept; rcases T.terms.prompted with _ | _ <;> split <;> exact ⟨rfl, rfl, rfl⟩
  generalize Behind.laid T.terms.prompted W.ends _ _ = d at *; simp only [Prod.mk.injEq] at fm
  let b := X.fixes.onto W { keptLate L ⟨8, n, k, p⟩ W.late with toBranch := X.tell W.player d }
  rw [same (f := fun _ _ => plainly b) (by rw [m]; exact fun _ => List.forall_mem_singleton.2 (by simp only [fixed_iff e rfl, tell, Telling.on, ← fm.1]; rfl))]
  rw [m] at u ⊢
  have sets w (f : b.Format w) : ∀ q ∈ b.sets, q.Holds w := (fm.2.1 ▸ f.1 : W.Format w).1
  refine (totalLate (h := h) (bs := [(b, { lateOf T W with Valid := b.Format }, W.more)]) (said := fun d m w g t i => X.shownAt T i (said d m w g t i)) c.2.1 (late_bare _ ▸ c.2.2) c'.2 (pub_leaves _ _) hb (pub_leaves _ _) held none
    (List.forall_mem_singleton.2 ⟨fun _ t m => (Bf16.Whole.late_tabs t (fm.1.2.1 ▸ m) _).mono fun _ f => (fm.2.1 ▸ f.1 :), sets, fun m => ⟨sets, (late m).2⟩⟩)
    (by rintro (_ | _) _ ⟨⟩; exact ⟨fun w v => by have c := c'.1.1.2; simp only [b, Fix.Fixes.onto, tell, Telling.on, fm.1] at c ⊢; exact (v.2.2.fills c).mono (fun _ => And.left) fun _ => id, fun m w g t v => f.batch m w g t (fm.2.2 ▸ fm.2.1 ▸ v.1), f.verdict⟩)
    (whole_valid (bs := [(plainly b, _)]) u (List.forall_mem_singleton.2 fun _ => id)) ?_ fun _ => safe).2
  rintro s k (_ | _) _ ⟨⟩
  suffices a : W.honest.Shaped _ by have b := ahead s k.2.1 0 W.player (m ▸ rfl); unfold lateOf; cases j : T.terms.prompted; exacts [a, ⟨a, b _ ((congrArg (·.prompted) t).trans j)⟩]
  have := k.1.2 0 (by omega); unfold guarding pairAt Setup.members at this
  clear * - this e; revert e this; cases L.lineup <;> rintro ⟨⟩ this <;> exact (this _ rfl :)
theorem back_sizes {Q} (c' : X.backAt T L P once batch (unshared T L) (flatFiles T L) Q = []) : let B := unshared T L; L.lineup.served ∧ L.lineup.roomy B ∧ ∀ q ∈ honestyAt T L B, q.1.fits q.2.toHonest q.2.most :=
  have h := of_decide_eq_true (need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c').1).1).1); ⟨h.1.1, h.2.2.2, h.2.1⟩
theorem total (c : X.allFaults T L once batch = []) (c' : X.backBy T L P once batch false = []) : let S := T.guarded (X.meaning T L); ∀ _ : S.Secrets,
    ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ ∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) ∧
      ∀ mode x texts slot, ∃ h ∈ (honests T L)[L.branch x.1.1]?, W.verdict mode x texts slot = X.share X.place (h.verdict (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1) (texts.getD slot ([], []))) := by
  by_cases shut : T.part.door.lets True; · exact back_open shut c'
  simp only [allFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c
  obtain ⟨⟨f, pn⟩, c⟩ := c; obtain ⟨⟨n, z, -⟩, maps, -⟩ := flat_facts _ L f; replace maps := maps shut; have reads Y := flat_reads (Y := Y) f; replace f := @flat_fulfils _ L f _ rfl (back_sizes (T := T) c') (fun _ => T.describe) fun _ => T.data.leaves T.part
  have len : ((pair T L).map (sensed T L (unshared T L))).length = (honests T L).length := by simp [pair, ← honesty_fst, honests, honesty]
  rw [meaning, base_flat]
  refine fun x => (rules_back (h := (Klv.pairOf T L).prime) (Gr := (Klv.pairOf T L).toGround) (M := ⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own T.terms)⟩) (free := (flatFiles T L).free) (E := fun _ => (flatMaps T L).map Maps.Pick.datum)
    (places := fun _ texts => ∀ t ∈ texts, (request t.1 t.2).Valid T.terms) (said := fun d _ w g texts i => (honests T L)[d]?.elim 0 (·.verdict w g (texts.getD i ([], [])))) shut c c' z ((one_mul _).trans n).symm (by simp +contextual [Lineup.cards]) (by simp [pn])
    (fun _ => ⟨pub_leaves _ _, maps⟩) (fun _ _ _ => ⟨_, le_rfl, fun _ _ => rfl⟩) nofun (fun _ _ _ P m _ k => nomatch pn.symm.trans ((congrArg (·.prompted) (z.2.1 P (List.mem_of_getElem? m)).1).symm.trans k)) (by simp only [honestOf, pn]; exact f.1)
    (fun W e => by obtain ⟨a, b, d⟩ := Lineup.late_whole e; have := f.2 _ a; erw [b, d] at this; simp only [lateOf, pn]; exact this.imp_left (·.2.2)) (fun Y j => by obtain ⟨a, b, d, -⟩ := Lineup.late_distant j; have := f.2 _ a; erw [b, d] at this; exact ⟨fun _ => reads Y j, this⟩)
    (fun Y j => by obtain ⟨b, d, -⟩ := Lineup.late_blend j; have := f.2 _ (Lineup.blend_is (three := false) j).2.2.1; erw [b, d] at this; exact this) x).imp fun W a => ⟨a.1, fun m r => (a.2.1 m r).trans (and_congr_right' List.forall_mem_map), fun m x _ _ =>
      have k := List.getElem?_eq_getElem ((a.2.2 m x).1.trans_eq len); ⟨_, k, (congrFun₂ (a.2.2 m x).2 _ _).trans ((if_neg (by simp [pn])).trans (congrArg (X.share X.place <| Option.elim · 0 _) k))⟩⟩
theorem behind_half (z0 : T.spans = 0) (c : X.behindFaults T L once batch = []) : T.slots / 2 = L.lineup.cards * (T.slots / L.lineup.cards / 2) ∧ 0 < T.slots / 2 := by
  have use {S K b} x (y : S.toBatch = unshared T L) (k : Behind.ok S K b) : T.slots / 2 = L.lineup.cards * (T.slots / L.lineup.cards / 2) ∧ 0 < T.slots / 2 :=
    have e := ((behind_layout z0 c).2 x y k.2.2.1.1).1; ⟨e.trans (by rw [Behind.half, y]), e ▸ Nat.mul_pos k.1.1.1.1 (by have := k.1.1.1.2.2.1; have := k.2.2.1.1; omega)⟩
  simp only [behindFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, Option.any_eq_true, behindOk] at c
  obtain ⟨⟨flat, -, near, -, l, -, ks⟩, -⟩ := c; obtain ⟨⟨-, z, -⟩, -⟩ := flat_facts _ L flat
  split at ks <;> rename_i e <;> replace ks := of_decide_eq_true ks; swap; · obtain ⟨y, -, t, -⟩ := whole_sized (full T) L z e; exact use t y ks.1
  obtain ⟨P, m⟩ := List.exists_mem_of_length_pos (l := pair T L) Lineup.length_members.1
  refine use (z.2.1 P m).1 ?_ (ks P m).1
  revert m e near; unfold pair pairAt Setup.members Lineup.members Lineup.late; rintro a b; simp only [a, b]; rintro m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.append_nil _ ▸ m); rfl
set_option maxHeartbeats 800000 in
theorem behind_total (z0 : T.spans = 0) (c : X.behindFaults T L once batch = []) (c' : X.backAt T L P once batch (unshared T L) (flatFiles T L) (X.SharedTotal T L P) = []) : let S := T.packed (X.meaning T L); ∀ _ : S.Secrets,
    ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ placed T mode (System.texts requests)) ∧
      ∀ mode x, ∃ said ∈ (wholes T L mode)[L.branch x.1.1]?, W.verdict mode x = fun t i => X.shownAt T i (said (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1) t i) := by
  by_cases shut : T.part.door.lets True; · exact back_open shut c'
  obtain ⟨hb, own'⟩ := behind_layout z0 c; replace hb := hb shut; have half := behind_half z0 c; obtain ⟨s, room, fits⟩ := back_sizes c'
  simp only [behindFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, Option.any_eq_true] at c
  obtain ⟨⟨flat, -, near, -, l, pn, ks⟩, c⟩ := c; simp only [behindOk] at ks; obtain ⟨⟨n, z, ok⟩, maps, forced⟩ := flat_facts _ L flat; replace maps := maps shut
  have b := c'; simp only [backAt, Door.spares_shut shut, near, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at b; obtain ⟨⟨⟨⟨⟨-, a⟩, -⟩, b⟩, -⟩, -⟩ := b; obtain ⟨fill, few, whole⟩ := a (pn ▸ rfl)
  have data : ∀ q ∈ (flatMaps T L).map (·.datum), q.1.kind = .data := fun q m => (maps.1 q m).1
  have len m : ((pair T L).map (sensed T L (unshared T L))).length = (wholes T L m).length := by
    have : (pair (eased T) L).length = (pair T L).length := by unfold pair pairAt Setup.members; cases L.lineup <;> first | rfl | simp [Lineup.members, Lineup.late, Lineup.whole, Lineup.distant, Lineup.blend]
    simp [wholes, z0, pair, ← honesty_fst, honests, honesty] at this ⊢; omega
  rw [meaning, base_flat]
  refine fun x => (rules_back (h := (T.packed (pairMeaning T L)).prime) (Gr := (T.packed (pairMeaning T L)).toGround) (M := layouts T) (free := (flatFiles T L).free) (E := fun _ => (flatMaps T L).map Maps.Pick.datum) (places := placed T)
    (said := fun d m => (wholes T L m)[d]?.getD 0) shut c c' z ((one_mul _).trans n).symm (by simp +contextual [Lineup.cards]) (fun _ => half.1) hb (fun m r i => ⟨if T.slots / 2 ≤ i then 0 else i, by split <;> omega, by
      simp [funext_iff, Papers.under, z0, Request.ownIn, Request.ownAt, Request.own, Ends.seated]⟩) (fun _ => by simp [placed, z0]) (fun _ => prompt_fits few) (fun d ⟨_, H⟩ y => ?_) (fun W k => ?_) (fun _ => (nomatch near.1.symm.trans ·)) (fun _ => (nomatch near.2.symm.trans ·)) x).imp
    fun W => .imp_right (.imp_right fun h m x => let ⟨q, k⟩ : ∃ q, (wholes T L m)[L.branch x.1.1]? = some q := ⟨_, List.getElem?_eq_getElem ((h m x).1.trans_eq (len m))⟩; ⟨q, k, (h m x).2.trans (by erw [k]; rfl)⟩)
  · have m := List.mem_of_getElem? y; obtain ⟨D, j, rfl⟩ := honesty_mem T L m
    have none : L.lineup.whole (unshared T L) T.terms.toManner = none := by revert j; unfold Setup.models; cases L.lineup <;> simp [Lineup.whole, Lineup.models, Lineup.pick]
    simp only [none, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at ks b; obtain ⟨x, w, o⟩ := z.2.1 _ (model_mem _ L j); obtain ⟨k, cold, two⟩ := ks _ (model_mem T L j)
    obtain ⟨f, -, all⟩ := forced D j; have lim := flat_limited T L z.1 ok D j; have tot := flat_total (full T) L flat s room j m; have lv := (b.1 _ m).2.2 l pn; have one' := (pair_owes _ L flat (x := fun _ => []) (y := fun _ => 0) D j).one ()
    have said m : (wholes T L m)[d]?.getD 0 = Behind.answered (D.at (unshared T L) T.terms.toManner) (Behind.ints (D.at (unshared T L) T.terms.toManner) l) ((Behind.slack (D.at (unshared T L) T.terms.toManner)).worked.honest H.toHonest) (filler T.terms) := by
      have lt := (List.getElem?_eq_some_iff.1 y).1; obtain ⟨q, u, v⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ y)
      rw [wholes, if_pos z0, List.getElem?_map, List.getElem?_zip_eq_some (z := (_, _)).2 ⟨by rw [pair, ← honesty_fst, List.getElem?_append_left (by simpa using lt), List.getElem?_map, y]; rfl,
        by rw [honests, List.getElem?_append_left (by simpa [honesty, honestyAt] using lt), honesty, honestyAt, List.map_map, List.getElem?_map, u]; rfl⟩, pn, ← (Prod.mk.inj v).1, ← (Prod.mk.inj v).2]; rfl
    have r := (honesty_total T L s _ m).1.worked; have ag := Lineup.agrees (B := unshared T L) (q := T.terms.toManner) D j; have last := flat_last _ L flat j; have F := fits _ m
    simp only [said, honestOf, pn]; set S := D.at (unshared T L) T.terms.toManner
    replace k : Behind.ok S (Behind.ints S l) (Behind.twofold S (kept L (unshared T L) S.branch)) := k; replace all : ∀ W, Spec.Based ((kept L (unshared T L) S.branch).data ++ _) W → Spec.Based S.branch.data W := all
    have Y := Behind.hears_worked (S := S) ag o k.1.2.1 cold f lim last l k.2.1.1 two k.2.2.1.1 k.2.2.1.2.1; obtain ⟨e, u⟩ := own' (S := S) x rfl k.2.2.1.1
    have := Behind.fulfils (H := (Behind.slack S).worked.honest H.toHonest) (filler := filler T.terms) data () (M₀ := ⟨Unit, fun _ => [], fun _ => 0, fun _ => (·.own S.toTerms)⟩) (fun _ => rfl) u (x ▸ fill) (b := Behind.twofold S (kept L (unshared T L) S.branch)) (fun w g t i h => Behind.byHalf_first (S := (Behind.slack S).worked) w g t i h) all k lv.1 (by unfold kept; split <;> exact ⟨Y.still, Y.named, Y.own, Y.client, Y.answer⟩)
      (Behind.backs_worked ag k.2.1.1 (Nat.mul_le_mul_left 32 whole) H.toHonest (by unfold kept; split <;> rfl)) (Behind.twofold_worked_total ag k.2.1.1 o F f tot.1 ⟨r, tot.2⟩ lim two k.2.2.1.1 k.2.2.1.2.1 lv.2 (by unfold kept; split <;> rfl) all fun _ _ => rfl)
    rw [← e, wide, show S.flags = T.terms.bits from Nat.pow_right_injective le_rfl w, k.2.1.1, show S.cards * S.slots = T.slots from n, show S.toTerms = T.terms from x] at this
    exact ⟨fun _ t i W W' e o D D' => one' t i W W' e o (D.mono fun _ m => by simp only [Behind.laid, Option.elim, Behind.onto, Behind.ninth, Behind.twofold, List.mem_append] at m ⊢; tauto) (D'.mono fun _ m => by simp only [Behind.laid, Option.elim, Behind.onto, Behind.ninth, Behind.twofold, List.mem_append] at m ⊢; tauto),
      by rwa [show placed T = _ from funext₂ fun _ _ => if_pos z0]⟩
  replace k : L.lineup.whole (unshared T L) T.terms.toManner = some W := k; simp only [k, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at ks b
  obtain ⟨e, o, x, w⟩ := whole_sized (full T) L z k; obtain ⟨k', ap, long⟩ := ks; have lv := b.1.2.2.2.2 l pn
  have flat : W.B.packed = false := congrArg Batch.packed e
  have h := (Bf16.Whole.late_forced o flat).2.1; have all := whole_flat T L k
  have Y := Behind.hears_floats o k'.1.1 flat k'.1.2.1 l (still ap long) (fun _ => id) (L := l) k'.2.1.1; obtain ⟨e', u⟩ := own' x e k'.2.2.1.1
  have said m : (wholes T L m)[0]?.getD 0 = Behind.answered W.ends (Behind.floats W l) (Behind.slackly W).honest (filler T.terms) := by
    rw [wholes, if_pos z0, pn]; clear * - k; revert k; unfold pair pairAt Setup.members honests honesty honestyAt Setup.models; cases L.lineup <;> rintro ⟨⟩ <;> rfl
  simp only [said, lateOf, pn]
  have := Behind.late_back (filler := filler T.terms) data () (M₀ := ⟨Unit, fun _ => [], fun _ => 0, fun _ => (·.own W.ends.toTerms)⟩) (fun _ => rfl) u (x ▸ fill) (b := keptLate L (unshared T L) W.late) (fun _ _ _ _ _ => rfl) all k' lv ⟨Y.still, Y.named, Y.own, Y.client, Y.answer⟩
    (Behind.backs_floats (b := keptLate L (unshared T L) W.late) k'.2.1.1 (Nat.mul_le_mul_left 32 (e ▸ whole)) rfl) (Behind.slackly_total k'.2.1.1 o (Lineup.few (three := true) s k).1 flat rfl all fun _ _ => rfl)
  rw [← e', wide, show W.ends.flags = T.terms.bits from Nat.pow_right_injective le_rfl w, k'.2.1.1, show W.ends.cards * W.ends.slots = T.slots from (e ▸ n :), x] at this
  exact ⟨fun _ => ⟨fun _ => And.left, h _ fun V D => all V (D.mono fun _ m => by simp only [Behind.laid, Option.elim, Behind.onto, Behind.ninth, Behind.twofold, List.mem_append] at m ⊢; tauto), nofun⟩, by rwa [show placed T = _ from funext₂ fun _ _ => if_pos z0]⟩
theorem shared_total (c : X.sharedFaults T L once batch = []) (c' : X.backBy T L P once batch true = []) : let S := T.packed (X.meaning T L); ∀ _ : S.Secrets,
    ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ placed T mode (System.texts requests)) ∧
      ∀ mode x, ∃ said ∈ (wholes T L mode)[L.branch x.1.1]?, W.verdict mode x = fun t i => X.shownAt T i (said (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1) t i) := by
  unfold sharedFaults at c; split at c <;> rename_i nz; · exact behind_total nz c ((if_pos nz).symm.trans c')
  replace c' := (if_neg nz).symm.trans c'
  by_cases shut : T.part.door.lets True; · exact back_open shut c'
  simp only [List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.isEmpty_iff] at c
  obtain ⟨⟨sp, ok, n, -, z, ad⟩, hb, owes⟩ := packed_sizes (full T) L c.1.2; replace hb := hb shut
  have pn := c.1.1
  obtain ⟨⟨s, -⟩, fits, -⟩ := of_decide_eq_true (need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c').1).1).1)
  have fit := Lineup.suits_ok z.1 (.inr rfl)
  have len : ((packedPair T L).map (sensed T L (packedBatch T))).length = (saids T L).length := by have := z.near; simp only [packedPair, ← honesty_fst, saids, List.length_map, List.length_append]; revert this; cases L.lineup <;> first | exact fun _ => rfl | nofun
  rw [meaning, base_none pn, ← packed_meaning T L sp z.near, packedMeaning, packedPair, show List.map (leaner T L) (pairAt T L (packedBatch T)) = (pairAt T L (packedBatch T)).map (sensed T L (packedBatch T)) by unfold sensed leaner; rw [pn]; rfl, funext (placed_eq nz), funext (wholes_eq L nz)]
  refine fun x => (rules_back (h := (T.packed (packedMeaning T L)).prime) (Gr := (T.packed (packedMeaning T L)).toGround) (M := layouts T) (places := fun m => (packedBatch T).places (starts T m.1) T.terms)
    (said := fun d m => (saids T L)[d]?.elim 0 (· (starts T m.1))) shut c.2 c' z (n.symm.trans (mul_comm ..)) (fun _ => rfl) (by simp [pn]) hb (fun _ _ _ => ⟨_, le_rfl, by simp [funext_iff, Request.ownIn, Request.ownAt, Request.own, Ends.seated, nz]⟩) (fun _ _ => nofun)
    (fun _ _ _ P m _ k => nomatch pn.symm.trans ((congrArg (·.prompted) (z.2.1 P (List.mem_of_getElem? m)).1).symm.trans k)) (fun d ⟨_, H⟩ y => ?_) (fun W k => ?_) (fun _ => (absurd · (near_none z.near))) (fun Y k => ?_) x).imp
    fun W => .imp_right (.imp_right fun h m x => let ⟨q, k⟩ : ∃ q, (saids T L)[L.branch x.1.1]? = some q := ⟨_, List.getElem?_eq_getElem ((h m x).1.trans_eq len)⟩; ⟨_, List.getElem?_map.trans (congrArg _ k), (h m x).2.trans (by erw [k]; rfl)⟩)
  rotate_right
  · obtain ⟨⟨e, o, x, y⟩, f⟩ := blend_sized (full T) L z k; have is := Lineup.blend_is (three := false) k
    have h := (congr (congr (congrArg _ e) x) y).mp (Bf16.Mix.Whole.packsTotal o ((Lineup.late_blend k).2.2 s z.1 f) (e ▸ rfl))
    rw [saids, honesty_nil T L (B := packedBatch T) is.2.2.1]; erw [is.2.2.2.2.2.1, Option.mem_def.1 k]
    exact ⟨⟨fun _ t k => Bf16.Mix.Whole.tabs_one o t k, fun _ => And.left, fun _ => ⟨fun _ => And.left, fun t m => (Bf16.Mix.Whole.plates_wide o t m).on, nofun⟩⟩, h.once, fun m w g t a b _ p => (h.batch _ w g t (ad m) a b p).mono (fun _ => id) fun V j W B D x y own ask =>
      j W B (blend_all T L k _ _ D) x y own (.inr (n.symm ▸ (ask.imp_left (Exists.imp fun _ => Exists.imp fun _ => .imp_right (.imp_right (·.trans (congrFun (own_old T nz ..) _))))))), fun _ => h.verdict _⟩
  all_goals simp only [honestOf, lateOf, pn, Behind.laid, Option.elim]
  · have m := List.mem_of_getElem? y
    obtain ⟨S, j, rfl⟩ := honesty_mem T L m; obtain ⟨r, t⟩ := honesty_total T L s _ m; obtain ⟨x, w, o⟩ := z.2.1 _ (model_mem T L j)
    have h := (congr (congrArg _ x) w).mp ((Lineup.agrees S j).packsTotal o (fits _ m) (Lineup.packs ok fit S j) (t _ ok fit rfl) ⟨r.worked, Lineup.gauged ok fit S j⟩ (Lineup.limited _ (fun _ => ⟨ok, fit⟩) nofun S j))
    rw [saids, List.getElem?_append_left (by simpa [packedBatch] using (List.getElem?_eq_some_iff.1 y).1), List.getElem?_map, show (honestyAt T L (packedBatch T))[d]? = _ from y]
    refine ⟨(owes S j).one, ?_⟩
    exact ⟨h.once, fun m w g t a b _ p => (h.batch _ w g t (ad m) a b p).imp fun W k D x y own ask => k ((Lineup.covers (B := packedBatch T) (q := T.terms.toManner) z.1 S j).based D) x y own (.inr (n.symm ▸ (ask.imp_left (Exists.imp fun _ => Exists.imp fun _ => .imp_right (.imp_right (·.trans (congrFun (own_old T nz ..) _))))))), fun _ => h.verdict _⟩
  obtain ⟨e, o, x, y⟩ := whole_sized (full T) L z k
  have h := (congr (congr (congrArg _ e) x) y).mp (Bf16.Whole.packsTotal o (Lineup.few (three := true) s k).1 (e ▸ rfl))
  rw [saids, honesty_nil T L (B := packedBatch T) (Lineup.late_whole k).1, show L.lineup.whole (packedBatch T) _ = _ from k]
  exact ⟨fun _ => whole_lawful_kept T L k _, h.once, fun m w g t a b _ p => (h.batch _ w g t (ad m) a b p).mono (fun _ => id) fun V j W B D x y own ask => j W B (whole_all T L k _ _ D) x y own (.inr (n.symm ▸ (ask.imp_left (Exists.imp fun _ => Exists.imp fun _ => .imp_right (.imp_right (·.trans (congrFun (own_old T nz ..) _))))))), fun _ => h.verdict _⟩
theorem formed_shared (c : X.sharedFaults T L once batch = []) (c' : X.backBy T L P once batch true = []) : Formed T L := by
  unfold sharedFaults at c; split at c <;> rename_i nz; · exact flat_format (full T) L (behind_facts c).1 (back_sizes (T := T) ((if_pos nz).symm.trans c'))
  obtain ⟨⟨-, a, -, -, b, -⟩, -⟩ := packed_sizes (full T) L (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).2
  obtain ⟨⟨s, -⟩, fits, -⟩ := of_decide_eq_true (need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 ((if_neg nz).symm.trans c')).1).1).1)
  exact packed_format T L a (Lineup.suits_ok b.1 (.inr rfl)) b.near (fun q m => (b.2.1 q m).2.2) s fits
/-- Some layout has room for any one request that has a true claim. -/
theorem shared_room (c : X.sharedFaults T L once batch = []) : ∃ m, ∀ w prompt reply, (X.meaning T L).claim w prompt reply → placed T m [(prompt, reply)] := by
  unfold sharedFaults at c; split at c <;> rename_i nz; swap; · exact funext (placed_eq nz) ▸ (packed_room (full T) L (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).2).2
  obtain ⟨f, m, -⟩ := behind_facts c; obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts _ L f
  refine ⟨⟨_, m⟩, fun w p r ⟨_, m, k⟩ => (if_pos nz).mpr ⟨(behind_half nz c).2, List.forall_mem_singleton.2 ?_⟩⟩
  obtain ⟨S, g, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? m)
  rw [S.claims] at k; exact (z.2.1 S g).1 ▸ k.1.more (min_le_left ..)
end KL.Says.Further
