-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A key that passes the test of Protocol/Veils has all that plans ask of its form. -/
import Direct.VeilsSteps
namespace Readable
open KL List Program
open Direct hiding draws
theorem Program.Tidy.lies {B P cfg z h goal luck seen wit} (t : Program.Tidy B P) (b : Begins cfg B P z) (last : h.last.map (·.1) <+ [14])
    (form : Scoped cfg (P.moves h) z P.checks (Props.ids goal) luck seen) : let all := trusting (P.moves h) goal P.checks
    (P.listing h wit).Lies all ((KL.run cfg all z).getD z) ∧ ∃ y, KL.run cfg (P.moves h) z = some y ∧ ∀ m ∈ P.moves h, showsOf m ⊆ y.shown := by
  obtain ⟨plain, y, r, a, c, -⟩ := form
  replace r : _ = _ := r
  have shown := t.shows b last r
  refine ⟨⟨⟨_, _, rfl⟩, plain, ?_⟩, y, r, fun m u i v => shown (mem_flatMap.2 ⟨m, u, v⟩)⟩
  have one : step cfg y (.assert 0 goal true) = some { y with sides := [⟨goal.add {}, [goal.add {}]⟩] } := by
    simp only [step, State.onSide, (run_plain plain b.now.2 r).1.2]; exact if_pos (by simpa [Props.add] using c)
  have two : step cfg { y with sides := [⟨goal.add {}, [goal.add {}]⟩] } (.trust 0 ⟨P.checks, []⟩) = some _ := if_pos fun i m => by
    simp only [Props.ids, flatMap_nil, append_nil, mem_flatMap] at m; obtain ⟨c, m, n⟩ := m; exact (a c m).2.2.2 n
  unfold KL.run at r ⊢
  simp only [trusting, foldlM_append, r, foldlM_cons, Option.bind_eq_bind, Option.bind_some, one, two]; exact shown
theorem kept_ok {id n rows length tails skip source} (a : id < 2 ^ 34) (b : tails < length) (c : tails * rows ≤ 2 ^ 64) : let w := keptRows id n rows length tails skip source
    w.id < 2 ^ 34 ∧ w.ok ∧ w.tails * w.rows ≤ 2 ^ 64 ∧ ∀ h h' : Hid, h.leaves = h'.leaves → w.load h = w.load h' :=
  ⟨a, ⟨b.le, Nat.zero_lt_of_lt b, nofun⟩, c, fun _ _ e => by simp only [keptRows, e]⟩
namespace Key
variable (K : Key) (N : Labels) (H : Hiding) (A : Asides)
def onceListing (wit : Bool → Bool → List (ℕ × List ℕ)) (l g : Bool) : Listing := ((K.side g).program l).listing ((K.side g).hidden l (H.once g l)) (wit l g)
/-- The numbers of a witness's arrays. -/
def Low (wit : List (ℕ × List ℕ)) : Prop := (wit.map (·.1)).Nodup ∧ ∀ q ∈ wit, q.1 < 2 ^ 44
/-- What the text gives. -/
structure Covered : Prop where
  (tidy : K.Tidy) (coded : K.Coded) (sized : ∀ g, (K.side g).Sized)
  form : (∀ g l, K.OnceScoped N H A g l) ∧ K.BatchScoped N H A
  recorded : K.batch.Recorded ∧ ∀ g l, ((K.side g).program l).Recorded
  test : K.hides
  last : H.batch.last.map (·.1) <+ [14] ∧ ∀ g l, (H.once g l).last.map (·.1) <+ [14]
variable {K N H A} (c : K.Covered N H A)
include c
theorem Covered.once {wit} (g l) (low : Low (wit l g)) : let T := (K.papers N H A).pair; let S := (if l then T.atLink else T).side g; let L := K.onceListing H wit l g
    L.Lies (S.offline false).moves (S.last false (S.offline false).moves) ∧ L.Starts S ∧ ∀ vow, (L.onceRig S vow).P.Formed := by
  have t := (c.tidy.each g l).1; have d := forall_mem_map.2 (c.tidy.each g false).1.listed.2
  obtain ⟨b, apart⟩ := c.tidy.once_begins (N := N) (A := A) c.coded g l
  obtain ⟨lies, y, ran, shown⟩ := t.lies (h := (K.side g).hidden l (H.once g l)) (wit := wit l g) b (c.last.2 g l) (c.form.1 g l)
  have test : (K.side g).hides := by have := of_decide_eq_true c.test; cases g; exacts [this.1, this.2.1]
  obtain ⟨sizes, test⟩ := of_decide_eq_true test
  obtain ⟨x, k⟩ := Program.hidden (h := (K.side g).hidden l (H.once g l)) (wit := wit l g) t b (c.last.2 g l) ran apart (c.recorded.2 g l) (test _ (by cases l <;> simp [Committed.program]))
  have ids i (m : i ∈ (((K.thin N A).pair.side g).start false).ids) : (i < 2 ^ 44 ∨ i % 8 = 0) ∧ i ∉ [8, 9, 10] := by
    rw [(once_ids c.coded g).1, ← append_assoc] at m
    refine (mem_append.1 m).elim (by clear m; revert i; cases (K.side g).commit.index; exacts [by decide, by dsimp only [Option.elim]; decide]) fun m => ?_
    have := d i m; simp only [IsListed, mem_cons, not_mem_nil, or_false] at this ⊢; omega
  have short : (K.side g).tails < (K.side g).columns + (K.side g).tails := Nat.lt_add_of_pos_left (c.sized g).2.2.1
  have kept : 1 ∈ (((K.thin N A).pair.side g).start false).ids ∧ 6 ∈ (((K.thin N A).pair.side g).start false).ids := by simp [(once_ids c.coded g).1]
  have rows := (c.sized g).2.2.2.1
  intro T S L
  have s : L.Starts S := by
    cases g <;> cases l <;> exact ⟨⟨x, _, k⟩, ⟨sizes.1, sizes.2.1, sizes.2.2, rows⟩, fun i u m => (ids i m).2 u,
      ⟨low.1, forall_mem_append.2 ⟨fun i m => (ids i m).1, forall_mem_map.2 fun q m => .inl (low.2 q m)⟩⟩, lies.1⟩
  refine ⟨by cases g <;> cases l <;> exact lies, s, fun vow => ⟨?_, s.sized, .head _, (by decide : [1, 6].Nodup), ?_⟩⟩
  · cases g <;> cases l <;> exact Play.scoped_of_run ran apart (fun i m => (b.clean.1 i m).1) rfl (forall_mem_cons.2 ⟨kept.1, forall_mem_singleton.2 kept.2⟩) shown
  · cases g <;> cases l <;> exact forall_mem_cons.2 ⟨kept_ok (by decide) short sizes.2.2, forall_mem_singleton.2 (kept_ok (by decide) short sizes.2.2)⟩
theorem Covered.batch {wit} (low : Low wit) : let S := (K.papers N H A).pair; let L := K.batch.listing H.batch wit
    L.Lies (S.online false) (S.final false) ∧ L.batch S ∧ ∀ vow mine maskKen maskOf, (L.batchRig S vow mine maskKen maskOf).P.Formed := by
  have t := c.tidy.batch.1
  obtain ⟨b, apart⟩ := c.tidy.batch_begins (N := N) (A := A)
  obtain ⟨lies, y, ran, shown⟩ := t.lies (wit := wit) b c.last.1 c.form.2
  obtain ⟨x, k⟩ := Program.hidden (wit := wit) t b c.last.1 ran apart c.recorded.1 (of_decide_eq_true c.test).2.2
  have ids i (m : i ∈ (K.thin N A).pair.begin.ids) : i < 2 ^ 44 ∨ i % 8 = 0 := by
    rw [batch_ids.2.1, ← append_assoc, mem_append, mem_append] at m
    rcases m with (m | m) | m
    · revert i; cases K.batch.index; exacts [by decide, by dsimp only [Option.elim]; decide]
    · have := t.base.2 i m; unfold IsListed Numbered at this; omega
    · have := c.tidy.owns i m; omega
  have pos g : 0 < (K.side g).columns + (K.side g).tails := Nat.add_pos_left (c.sized g).2.2.1 _
  intro S L
  refine ⟨lies, k.batch (S := S) ⟨low.1, forall_mem_append.2 ⟨ids, forall_mem_map.2 fun q m => .inl (low.2 q m)⟩⟩, fun _ _ _ _ =>
    ⟨Play.scoped_of_run ran apart (fun i m => (b.clean.1 i m).1) rfl ?_ shown, k.batch_sized (S := S), .tail _ (.tail _ (.head _)), (by decide : [1, 8].Nodup),
      forall_mem_cons.2 ⟨kept_ok (id := 1) (by decide) (pos false) (by simp), forall_mem_singleton.2 (kept_ok (id := 8) (by decide) (pos true) (by simp))⟩⟩⟩
  rw [batch_ids.2.1]; exact forall_mem_cons.2 ⟨show 1 ∈ _ by simp, forall_mem_singleton.2 (.head _)⟩
theorem Covered.solved : (∀ id, (id, .solved) ∈ K.batch.covers.toList → id ∈ K.batch.revealed) ∧
    ∀ g l id, (id, .solved) ∈ ((K.side g).program l).covers.toList → id ∈ ((K.side g).program l).revealed :=
  ⟨fun _ m => (of_decide_eq_true (c.batch (wit := []) ⟨.nil, nofun⟩).2.1).2.1.1.2 _ m rfl, fun g l _ m =>
    (of_decide_eq_true ((c.once (wit := fun _ _ => []) g l ⟨.nil, nofun⟩).2.1.once (Nat.zero_le _) (Nat.zero_le _))).2.2.1.1.2 _ (.tail _ m) rfl⟩
/-- **What Provers.accepted and the budgets ask.** -/
theorem veiled {wit wit'} (low : (∀ l g, Low (wit l g)) ∧ Low wit') : let S := (K.papers N H A).pair
    let first := K.onceListing H wit false; let link := K.onceListing H wit true; let batch := K.batch.listing H.batch wit'
    (batch.Lies (S.online false) (S.final false) ∧ ∀ g, (first g).Lies ((S.side g).offline false).moves ((S.side g).last false ((S.side g).offline false).moves) ∧
      (link g).Lies ((S.side g).link false).moves ((S.atLink.side g).last false ((S.side g).link false).moves)) ∧ ∀ x : Provers S first link batch,
    (batch.batch S ∧ ∀ g, let served := Klv.Scrolls.opens S * x.scrolls.serves S
      (first g).once (S.side g) (x.scrolls.spare S) served ∧ (link g).once (S.atLink.side g) 0 served) ∧
    ∀ t ∈ [x.scrolls.model, x.scrolls.guard, x.scrolls.link, x.scrolls.guardLink], ∀ f ∈ [KL.given, copy], t.1.view.points [] f ≤ 16 :=
  have a g l := c.once g l (low.1 l g); have b := c.batch low.2
  ⟨⟨b.1, fun g => ⟨(a g false).1, by have := (a g true).1; cases g <;> exact this⟩⟩,
    fun x => (x.tested (fun g => (a g false).2.1) fun g => (a g true).2.1).imp_left (⟨b.2.1, ·⟩)⟩
end Key
end Readable
