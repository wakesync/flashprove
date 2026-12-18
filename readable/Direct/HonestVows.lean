-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the promises give the prover. -/
import Direct.HonestJoin
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function Rig
variable (R : Rig) (P : Program)
/-- The witness w, and the arrays τ elsewhere. -/
def Rig.blend (τ w : Leaves F) : Leaves F := fun i => if i ∈ (R.held ++ R.wit).map (·.1) then w i else τ i
/-- The promise V says aim of secrets, witness, listed arrays and, if mine, a reader's arrays, inside the shapes K. -/
structure Vow (V : Props) (mine : Bool) (K : List (ℕ × List ℕ)) (aim : Leaves F → Prop) : Prop where
  form : V.names = [] ∧ V.debts = [] ∧ V.ids ⊆ K.map (·.1)
  gives : ∀ G σ ρ now, V.Holds G σ ρ now → aim σ
  reads : ∀ σ σ', AgreeOn K σ σ' → aim σ → aim σ'
  lies : ∀ q ∈ K, q ∈ R.held ∧ (q.1 = wts ∨ (q.1, .witness q.1) ∈ R.start.made) ∨ q ∈ R.wit ∨ q.1 ∈ P.data.map (·.1) ∨ mine ∧ q.1 ∈ R.cfg.own ∧ q.1 ≠ mask
structure Rig.Parted : Prop where
  apart : ((R.held ++ R.wit).map (·.1)).Nodup
  held : ∀ q ∈ R.held, q.1 ∈ R.start.z.ids ∧ q.1 ∉ R.P.start ++ R.cfg.own
  wit : ∀ q ∈ R.wit, q.1 ∉ R.start.z.ids
  data : P.data.map (·.1) ⊆ R.cfg.book.base ∧ mask ∉ R.cfg.book.base
theorem ids_reid {V : Props} (e : V.debts = []) {r i} (m : i ∈ (V.reid r).ids) : ∃ j ∈ V.ids, r j = i := by
  simp only [Props.reid, Props.ids, e, List.map_nil, List.flatMap_nil, List.append_nil, List.mem_flatMap, List.mem_map, KL.ids, KL.Claim.reid, KL.Term.reid] at m ⊢
  obtain ⟨_, ⟨c, a, rfl⟩, _, b, _, d, m⟩ := m
  obtain ⟨t, u, rfl⟩ := List.mem_map.1 b; obtain ⟨⟨x, _⟩, v, rfl⟩ := List.mem_map.1 d
  cases x <;> cases m <;> first | exact ⟨_, ⟨c, a, t, u, _, v, .head _⟩, rfl⟩ | contradiction
variable {R P} {V mine K aim} (ok : R.Ok) (p : R.Parted P) (v : Vow R P V mine K aim)
include ok p
omit ok in
theorem Rig.Parted.old {i} (m : i ∈ R.start.z.ids) : reidBy R.renamed i = i := by
  rw [reidBy, show R.renamed.lookup i = none from List.lookup_eq_none_iff.2 (List.forall_mem_map.2 fun q u => bne_iff_ne.2 fun e => p.wit q u (e ▸ m))]; rfl
omit ok in
theorem Rig.Parted.new {q} (m : q ∈ R.wit) : reidBy R.renamed q.1 = witnessId q.1 := by
  rw [reidBy, show R.renamed.lookup q.1 = some (witnessId q.1) from lookup_of_mem (q := (q.1, witnessId q.1)) (l := R.renamed) (by simpa [renamed, comp_def] using (List.map_append ▸ p.apart).of_append_right) (List.mem_map_of_mem m)]; rfl
include v
theorem Vow.names : R.Names V mine := by
  have base {i} (m : i ∈ wts :: R.cfg.book.base) := ok.tidy.base i (.tail _ m)
  have key i (m : i ∈ V.ids) : (i ∈ R.start.z.ids ∧ (¬mine → i ∉ R.cfg.own) ∧ if i ∈ wts :: R.cfg.book.base ++ R.cfg.own then i ≠ mask else (i, .witness i) ∈ R.start.made) ∨
      ∃ q ∈ R.wit, q.1 = i := by
    obtain ⟨q, u, rfl⟩ := List.mem_map.1 (v.form.2.2 m)
    rcases v.lies q u with ⟨a, b⟩ | a | a | ⟨a, b, c⟩
    · have := p.held q a
      refine .inl ⟨this.1, fun _ x => this.2 (List.mem_append_right _ x), ?_⟩
      split
      · rename_i x
        rcases List.mem_cons.1 x with x | x; · rw [x]; decide
        exact (this.2 (List.mem_append.2 ((List.mem_append.1 x).imp_left (ok.base ·)))).elim
      · exact b.resolve_left fun x => ‹_ ∉ _› (List.mem_cons.2 (.inl x))
    · exact .inr ⟨q, a, rfl⟩
    · have := base (.tail _ (p.data.1 a))
      exact .inl ⟨this.1, fun _ => this.2, (if_pos (.tail _ (List.mem_append_left _ (p.data.1 a)))).mpr fun x => p.data.2 (x ▸ p.data.1 a)⟩
    · exact .inl ⟨ok.tidy.own b, (absurd a ·), (if_pos (.tail _ (List.mem_append_right _ b))).mpr c⟩
  have made {q} (m : q ∈ R.wit) : (witnessId q.1, How.witness q.1) ∈ R.firsts := List.mem_append_right _ (List.mem_map_of_mem m)
  refine ⟨v.form.1, fun i m => ?_, fun i m => ?_⟩
  · rcases key i m with ⟨a, -, b⟩ | ⟨q, a, rfl⟩
    · rw [p.old a]; split_ifs at b ⊢; exacts [⟨rfl, b⟩, List.mem_append_left _ b]
    · rw [if_neg fun x => p.wit q a ((List.mem_append.1 x).elim (base · |>.1) (ok.tidy.own ·)), p.new a]; exact List.mem_append_right _ (made a)
  · obtain ⟨j, u, rfl⟩ := ids_reid v.form.2.1 m
    rcases key j u with ⟨a, b, -⟩ | ⟨q, a, rfl⟩
    · rw [p.old a]; exact ⟨List.mem_append_left _ (List.map_subset _ ok.fixed a), b⟩
    · rw [p.new a]
      exact ⟨List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) (List.mem_append_right _ (made a))), fun _ x =>
        (firsts_keys ok (made a)).1 (ok.small _ (List.mem_append_left _ (List.mem_append_left _ (ok.tidied.own x))))⟩
theorem Vow.holds {G σ ρ now τ} (h : (V.reid (reidBy R.renamed)).Holds G σ ρ now) (same : ∀ i, i ∈ P.data.map (·.1) ∨ mine ∧ i ∈ R.cfg.own → τ i = σ i) :
    aim (R.blend τ (R.leaves σ)) := by
  have w := p.old (ok.tidy.base _ (.tail _ (.head _))).1
  refine v.reads _ _ (fun q u l x => ?_) (v.gives _ _ _ _ ((V.holds_reid _ (by rw [w]) v.form.1).1 h))
  have n := List.nodup_append.1 (List.map_append ▸ p.apart)
  have off (a : q.1 ∈ R.start.z.ids) (b : q.1 ∈ R.P.start ++ R.cfg.own) (c : q.1 ∈ P.data.map (·.1) ∨ mine ∧ q.1 ∈ R.cfg.own) : (σ ∘ reidBy R.renamed) q.1 l = R.blend τ (R.leaves σ) q.1 l := by
    rw [comp, p.old a, blend, if_neg, same q.1 c]
    simp only [List.map_append, List.mem_append, List.mem_map]
    rintro (⟨y, s, e⟩ | ⟨y, s, e⟩); exacts [(p.held y s).2 (e ▸ b), p.wit y s (e ▸ a)]
  rcases v.lies q u with ⟨a, -⟩ | a | a | ⟨a, b, -⟩
  · rw [comp, p.old (p.held q a).1, blend, if_pos (List.mem_map_of_mem (List.mem_append_left _ a)), leaves, lookup_of_mem n.1 a]; exact (clip_in _ x).symm
  · rw [comp, p.new a, blend, if_pos (List.mem_map_of_mem (List.mem_append_right _ a)), leaves, lookup_of_mem n.2.1 a,
      List.lookup_eq_none_iff.2 fun y s => bne_iff_ne.2 (n.2.2 _ (List.mem_map_of_mem s) _ (List.mem_map_of_mem a)).symm]
    exact (clip_in _ x).symm
  · exact off (ok.tidy.base _ (.tail _ (.tail _ (p.data.1 a)))).1 (List.mem_append_left _ (ok.base (p.data.1 a))) (.inl a)
  · exact off (ok.tidy.own b) (List.mem_append_right _ b) (.inr ⟨a, b⟩)
omit ok p v
variable {X : Given} {L : Listing}
/-- The start of each run is a setting for the text. -/
def Rig.Opens (R : Rig) (P : Program) (X : Given) : Prop := ∀ G data σ ρ, R.Begun G data σ ρ →
  Published P X R.P (R.scene σ ρ).τ ∧ ∀ i ∈ P.data.map (·.1), R.P.clean (R.scene σ ρ).τ i = σ i
/-- **A one-time proof or a link.** -/
theorem once_promised {S : Programs} : let R := L.onceRig S V
    R.Ok → R.Parted P → Vow R P V false K aim → R.Opens P X → R.Promised (V.add {}) (fun τ h => Ready P X R.P (fun τ w => aim (R.blend τ w) ∧ clip S.shape (w wts) = w wts) τ h.leaves) ⊤ := fun ok p v opens =>
  ⟨⟨Props.sub_add.1, v.names ok p, p.old (ok.tidy.base _ (.tail _ (.head _))).1⟩, nofun, fun _ => List.filter_eq_nil_iff.2 fun c _ => by simp [Claim.shared, Programs.cfg],
    fun G data σ ρ b h _ => let ⟨x, y⟩ := opens G data σ ρ b; ⟨x, v.holds ok p h fun i m => y i (m.resolve_right nofun), clip_clip ..⟩, fun _ _ _ _ _ _ _ _ _ => trivial⟩
/-- A copy's rows have these answers, and the secret behind their tails. -/
def VowCopied (D : Programs) (ans z rows secret : Values) : Prop :=
  clip [1, D.rows - 1] ans = answersF D.code D.rows z rows ∧ clip D.shape secret = secret ∧ ∀ c ≤ D.code.len - D.tail - 1, ∀ r ≤ D.rows - 1, secret [c, r] = rows [D.tail + c, r]
theorem copied_of {D : Programs} (yes : D.tail < D.code.len ∧ D.code.skip ≤ D.tail) {σ τ : Leaves F} {ρ now ans z val secret}
    (a : (answered D.code.skip ans z val ⟨1, 2⟩ ⟨D.rows - 1, 1⟩ ⟨D.code.len - 1, 0⟩).Holds σ ρ now) (b : ∀ c ≤ D.code.len - D.tail - 1, ∀ r ≤ D.rows - 1, σ secret [c, r] = σ val [D.tail + c, r])
    (same : AgreeOn [(ans, [1, D.rows - 1]), (z, [1])] τ σ) : VowCopied D (τ ans) (τ z) (clip [D.code.len - 1, D.rows - 1] (σ val)) (clip D.shape (σ secret)) := by
  refine ⟨.trans (clip_congr fun l x => (same _ (.head _) l x).trans ?_) ((answersF_eq D.code D.rows (σ z) (σ val)).trans ((encoded_congr
    (fun i x => (same _ (.tail _ (.head _)) _ (In.single x)).symm) (fun c x r y => (clip_in _ (In.pair (Nat.le_sub_one_of_lt x) y)).symm) _).trans (answersF_eq ..).symm)),
    clip_clip .., fun c x r y => (clip_in _ (In.pair x y)).trans ((b c x r y).trans (clip_in _ (In.pair (by omega) y)).symm)⟩
  obtain ⟨i, hi, r, hr, rfl⟩ := x.two
  refine (RulesKit.holds_answered (by simp [Var.past]) (show _ ≤ D.code.len - 1 by omega) a i (Nat.lt_succ_of_le hi) r (Nat.lt_succ_of_le hr)).trans ?_
  rw [Nat.sub_add_cancel (by omega)]; rfl
variable (S : Pair) (R aim) (held : Leaves F → Prop)
/-- The witness of a batch, and whom it serves. -/
def batchWitness (τ w : Leaves F) : Prop := aim (R.blend τ w) ∧
  VowCopied S.toPrograms (τ givenAns) (τ givenZ) (w givenVal) (w wts) ∧ VowCopied S.guard (τ guardAns) (τ guardZ) (w guardVal) (w guardWts)
def Rig.whom (τ : Leaves F) (h : Hid) (a : Leaves F) : Prop := held (R.blend (R.P.mix τ a) h.leaves) ∧
  ∀ l, In l R.maskShape → a mask l = R.maskOf (fun s i => h.tape (false, s, i)) (Ken.cut ⟨R.maskKen, []⟩ (R.P.mix τ a)) l
variable {S R aim held}
/-- **A batch.** -/
theorem batch_promised {W K' maskKen maskOf} (yes : S.passes) : let R := L.batchRig S V W maskKen maskOf
    R.Ok → R.Parted P → Vow R P V false K aim → Vow R P W true K' held → R.Opens P X → (∀ q ∈ maskKen, q.1 ∈ P.data.map (·.1) ∨ q.1 ∈ R.cfg.own ∧ q.1 ≠ mask) →
    R.Promised (V.add W) (fun τ h => Ready P X R.P (batchWitness R aim S) τ h.leaves) (R.whom held <| R.P.clean ·) := by
  intro R ok p v w opens ken
  have c g := code_sizes ((of_decide_eq_true yes).1 g)
  refine ⟨⟨Props.sub_add.1, v.names ok p, p.old (ok.tidy.base _ (.tail _ (.head _))).1⟩, fun _ => ⟨Props.sub_add.2, w.names ok p, .head _,
    lookup_of_mem ok.tidied.apart (ok.fixed (show (mask, S.maskShape) ∈ _ by simp [R, batchRig, PairPlans.begin, Pair.begin, Programs.start])), fun q m => (ken q m).elim
      (fun a => ⟨fun x => p.data.2 (x ▸ p.data.1 a), List.mem_append_left _ (p.data.1 a)⟩) fun a => ⟨a.2, List.mem_append_right _ a.1⟩⟩, (absurd rfl ·),
    fun G data σ ρ b h _ => ?_, fun G data σ ρ b _ h m _ => ?_⟩ <;> obtain ⟨x, y⟩ := opens G data σ ρ b
  · have near {l} (a : l ⊆ S.begin.fixed) (b : l.map (·.1) ⊆ [guardAns, guardZ, dom, givenAns, givenZ]) : AgreeOn l (R.P.clean (R.scene σ ρ).τ) σ := fun q m l u =>
      have k := b (List.mem_map_of_mem m); have : q.1 ∈ S.begin.shown := (by simp [Pair.begin, Programs.start] : _ ⊆ S.begin.shown) k
      (congrFun (clean_at this fun e => absurd (e ▸ k) (by decide)) l).trans (scene_in ok (ok.shown (List.mem_append_left _ this)) (ok.fixed (a m)) u)
    exact ⟨x, v.holds ok p h fun i m => y i (m.resolve_right nofun),
      copied_of (D := S.toPrograms) ⟨(c false).1, (c false).2.2.2⟩ (b.all.1 _ (.tail _ (.tail _ (.head _)))) (past_iff.1 (b.all.1 _ (.head _))) (near (by simp [Pair.begin, Programs.start]) (by simp)),
      copied_of (D := S.guard) ⟨(c true).1, (c true).2.2.2⟩ (b.all.1 _ (List.mem_append_right _ (.tail _ (.tail _ (.head _))))) (past_iff.1 (b.all.1 _ (List.mem_append_right _ (.head _))))
        (near (by simp [Pair.begin]) (by simp))⟩
  · have same i (u : i ∈ P.data.map (·.1) ∨ i ∈ R.cfg.own) : R.P.mix (R.P.clean (R.scene σ ρ).τ) σ i = σ i := by
      unfold Play.mix; split; exacts [rfl, y i (u.resolve_right ‹_›)]
    refine ⟨w.holds ok p h fun i u => same i (u.imp_right (·.2)), fun l u => (m l u).trans ?_⟩
    rw [(Ken.Agree.cut (R := ⟨R.maskKen, []⟩) (ρ := ρ) (ρ' := ρ) ⟨fun q m l _ => congrFun (same _ ((ken q m).imp_right (·.1))) l, nofun⟩).1]; rfl
end Readable.Direct
