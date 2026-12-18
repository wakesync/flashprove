-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Jobs of functions with long numbers. -/
import Direct.BatchDoorKinds
noncomputable section
open scoped Classical
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bridge KL.Klv KL.Says KL.Says.Further
/-- **What the honest filling meets beside the rules.** -/
def Beyond (b : Spec.Late) (more : Both) (W : Spec.World) : Prop := ∃ L, Beside b.longData W L ∧ b.exact.Hold L ∧ more.Hold L
/-- The rules read no own array. -/
def Aloof (R : Both) : Prop := ∀ L L' : Spec.World, (∀ n, n.kind ≠ .own → L' n = L n) → R.Hold L → R.Hold L'
structure Longs (b : Spec.Late) (more : Both) : Prop where
  (kind : ∀ q ∈ b.longData, q.1.kind = .long) (same : ∀ q ∈ b.longData, ∀ q' ∈ b.longData, q.1 = q'.1 → q.2.2 = q'.2.2)
  (exact : Aloof b.exact) (more : Aloof more)
variable {b : Spec.Late} {more : Both} {W W' : Spec.World}
theorem Longs.beside (k : Longs b more) (e : ∀ n, n.kind ≠ .own → W' n = W n) {L} (h : Beside b.longData W L) :
    ∃ L', Beside b.longData W' L' ∧ ∀ n, n.kind ≠ .own → L' n = L n :=
  ⟨fun n => if n.kind = .own then W' n else L n, ⟨fun n m => by split; exacts [rfl, (h.same n m).trans (e n ‹_›).symm],
    fun q m l i => (congrFun (if_neg (by simp [k.kind q m])) l).trans (h.data q m l i)⟩, fun _ a => if_neg a⟩
theorem Longs.met (k : Longs b more) (e : ∀ n, n.kind ≠ .own → W' n = W n) : b.exact.Met b.longData W →
    b.exact.Met b.longData W' :=
  fun ⟨_, h, x⟩ => (k.beside e h).imp fun _ => .imp_right fun u => k.exact _ _ u x
theorem Longs.beyond (k : Longs b more) (e : ∀ n, n.kind ≠ .own → W' n = W n) : Beyond b more W → Beyond b more W' :=
  fun ⟨_, h, x⟩ => (k.beside e h).imp fun _ => .imp_right fun u => x.imp (k.exact _ _ u) (k.more _ _ u)
theorem Longs.fulfils (k : Longs b more) {p H} {M : Modes p} {E places said Y s v} (h :
    FulfilsLate b H more M E places said Y s v) :
    FulfilsIf (b.exact.Met b.longData) (Beyond b more) (b.toBranch, H) M E places said Y s v := by
  have all m w g t x y z u := (h.batch m w g t x y z u).elim fun V ⟨few, fill⟩ => show Fills (·.kind = Kind.cell) fun W => _ →
    _ → _ → ∀ own, _ → _ →
      (b.rules.Hold W ∧ H.promised.Hold W) ∧ Beyond b more W from ⟨fun n => if n.kind = Kind.long then 0 else V n,
    fun n l => by dsimp only; split; exacts [by simp [Spec.prime], few n l ‹_›], fun W c D x y own ask O =>
      let L : Spec.World := fun n => if n.kind = Kind.long then if a : ∃ q ∈ b.longData,
        q.1 = n then a.choose.2.2 else V n else W n
      have B : Beside b.longData W L := ⟨fun _ a => if_neg a, fun q m l _ => have a : ∃ x ∈ b.longData, x.1 = q.1 := ⟨q, m, rfl⟩
        congrFun ((if_pos (k.kind q m)).trans ((dif_pos a).trans (k.same _ a.choose_spec.1 q m a.choose_spec.2))) l⟩
      have := fill L (fun n a => a.elim (fun a => (if_neg (by simp [a])).trans ((c n a).trans (if_neg (by simp [a]))))
        fun a => (if_pos a.1).trans (dif_neg (mt List.mem_map.2 a.2))) W B D x y own ask O
      ⟨⟨this.1, this.2.1⟩, L, B, this.2.2⟩⟩
  exact ⟨⟨h.once, fun m w g t x y z u => (all m w g t x y z u).imp fun _ a D x y own ask O => (a D x y own ask O).1, h.verdict⟩,
    all,
    fun _ => .imp fun _ => .imp_right And.left, fun _ _ _ => k.beyond fun _ n => (owning_other n).trans (owning_other n).symm⟩
/-- The job has the long numbers of b. -/
def Job.Has (J : Job) (b : Spec.Late) (more : Both) : Prop := J.met = b.exact.Met b.longData ∧ J.kept = Beyond b more
variable {T : Papers} {L : Setup} {X : Further} {J : Job} {N : Meaning} {D : Ends.Model}
theorem packed_mode (c : packedSizes T L = []) (m m') (i : Inside (T.lists.map (·.1, [T.slots - 1, T.spans - 1]))
    ((layouts T).data m) ((layouts T).data m')) :
    (packedBatch T).layout (starts T m.1) = (packedBatch T).layout (starts T m'.1) := by
  obtain ⟨q, a, b⟩ := first_list c
  refine congrArg (packedBatch T).layout (funext₃ fun x y j => decide_eq_decide.2 (imp_congr_right fun lt => ?_))
  have := i _ (List.mem_map_of_mem a) _ (.cons (Nat.le_sub_one_of_lt lt) (.cons (b m _ lt).1 .nil))
  replace this := ((b m _ lt).2 _ (b m _ lt).1).symm.trans (this.trans ((b m' _ lt).2 _ (b m _ lt).1))
  rw [of_not_not fun e => one_ne_zero ((if_pos rfl).symm.trans (this.trans (if_neg e)))]
/-- Tests on the settings, for the way back. -/
def Spared (X : Further) (D : Ends.Model) (b : Spec.Late) (more : Both) : Prop := b.exact.reads (X.spare D X.place) ∧
    more.reads (X.spare D X.place)
theorem Tells.late (t : Tells T X J D) (f : J.Fills { T with verdicts := 2 ^ wide D } L N) (has : J.Has b more) (k : Longs b more)
    (h : FulfilsLate { b with toBranch := J.b } J.H more J.M J.E J.places J.said T.terms T.slots (2 ^ wide D)) (s : Spare T X J D)
    (u : Spared X D b more) (half : D.prompted.isSome → T.slots / 2 = D.cards * (D.slots / 2)) : (J.told T X D).Fills T L N := by
  have := Telling.late t.place ⟨t.slots, s.2⟩ t.mute (b := { b with toBranch := J.b }) t.ok s.1.1
    ⟨⟨s.1.2, List.all_eq_true.2 fun q m => decide_eq_true (k.kind q m)⟩, u⟩ (t.terms ▸ h)
  rw [show X.shareAt D X.place = X.shownAt T from funext₂ fun _ _ => if_congr (t.terms ▸ and_congr_right fun y => by
    rw [half y]) rfl rfl, t.terms] at this
  exact { f with fulfils := show FulfilsIf J.met J.kept .. from has.1 ▸ has.2 ▸ Longs.fulfils (by
    exact ⟨k.1, k.2, k.3, k.4⟩) this }
end Readable.Roll
