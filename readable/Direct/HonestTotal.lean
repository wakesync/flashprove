-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- At wrong data or a wrong witness the prover sends fresh randomness and commits rows of 0. -/
import Direct.HonestFormed
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
local notation "F" => ZMod prime
local notation "Values" => List ℕ → ZMod prime

namespace Rows
variable {w : Rows} {h : Hid}
theorem word_shaped (G) : clip [w.n - 1, w.rows - 1] (w.word h G) = w.word h G ∧ (w.narrow → ∀ l, (w.word h G l).val < 2 ^ 64) := by
  unfold word; split
  exacts [⟨clip_clip _ _, fun _ => clip_short _⟩, ⟨clip_clip _ _, (absurd · ‹_›)⟩]
theorem answers_shaped {f} (n : w.narrow = decide (width f ≠ 16)) (z) : clip (answerShape f w.rows w.toVeil) (w.answers h z) = w.answers h z ∧
    (width f ≠ 16 → ∀ l, (w.answers h z l).val < 2 ^ 64) := by
  unfold answers answerShape; by_cases e : width f = 16
  · rw [if_pos e, if_neg (by simp [n, e])]; exact ⟨clip_clip _ _, (absurd e ·)⟩
  · rw [if_neg e, if_pos (c := w.narrow = true) (by simp [n, e])]; exact ⟨clip_clip _ _, fun _ => clip_short _⟩
theorem encoded_zero {count len rows} {x v : Values} {l} (e : ∀ c, v [c, l.getD 1 0] = 0) : encoded count len rows x v l = 0 := by
  unfold encoded clip; split; swap; · rfl
  obtain ⟨i, -, j, -, rfl⟩ := In.two ‹_›
  exact Finset.sum_eq_zero fun c _ => mul_eq_zero_of_left (e c) _
theorem value_zero (e : w.load = 0) {r} (n : ¬w.covers r) (c) : w.value h [c, r] = 0 := by
  unfold value clip; split; swap; · rfl
  exact (if_neg fun k => n k.2).trans (by rw [e]; rfl)
end Rows

namespace Play
variable (P : Play)
/-- The rows of 0 under a committed number. -/
def IsBlank (f : ℕ) (w : Rows) : Prop :=
  .commit f w.n w.rows ∈ P.moves ∧ (f, .oracle w.toVeil) ∈ P.covers ∧ w.id = f ∧ w.narrow = decide (width f ≠ 16) ∧ w.load = 0
def blank (f : ℕ) : Option Rows := if k : ∃ w, P.IsBlank f w then some k.choose else none
def shapeOf (id : ℕ) : List ℕ := Classical.epsilon (.send id · ∈ P.moves)
def cellOf (id : ℕ) (l : List ℕ) : Cell := maskCell (width id ≠ 16) id (flat (P.shapeOf id) l)
def noise (id : ℕ) (h : Hid) : Values := clip (P.shapeOf id) fun l => h.tape (P.cellOf id l)
def longAt (id : ℕ) (l : List ℕ) : Cell := maskCell true id (flat [(P.shapeOf id).headD 0, 5] l)
def spare (id : ℕ) (q : Values) (h : Hid) : Values := let long (l : List ℕ) := h.long (P.longAt id [l.headD 0, ·])
  if width id ≠ 16 then storeG (P.shapeOf id) (.ofNat <| long ·) else clip (P.shapeOf id) fun l => (long l % oddPart (q [0]) : ℕ)
def idle (say : ℕ → Scene → Hid → Values) (id : ℕ) (x : Scene) (h : Hid) : Values := match P.covers.lookup id with
  | some .masked => P.noise id h
  | some .bare => say id x h
  | some (.answers f z) => (P.blank f).elim 0 (·.answers h (x.τ z))
  | some (.oracle _) => (P.blank id).elim 0 (·.word h x.ground)
  | some (.late q) => P.spare id (x.τ q) h
  | _ => 0
def idleLedger (x : Scene) : Ledger where
  path h := (∀ id, (id, .masked) ∈ P.covers → P.noise id h = x.τ id) ∧ ∀ id q, (id, .late q) ∈ P.covers → P.spare id (x.τ q) h = x.τ id
  valid _ := False
  words f := (P.kept.find? (·.id = f)).or (P.blank f)
  masked id := if (id, .masked) ∈ P.covers then some ((P.shapeOf id).map (· + 1), P.cellOf id) else
    if k : ∃ i q, (i, .late q) ∈ P.covers ∧ id = 2 ^ 34 + i then some ([(P.shapeOf k.choose).headD 0 + 1, 6], P.longAt k.choose) else none
  own.sent id := if k : ∃ q, (id, .late q) ∈ P.covers then some (lateMod (width id ≠ 16) (x.τ k.choose), (P.shapeOf id).headD 0 + 1, P.longAt id) else none
/-- All that only checks decide is 0. -/
structure Blank (x : Scene) : Prop where
  solved : ∀ id, (id, .solved) ∈ P.covers → x.τ id = 0
  answers : ∀ id f z, (id, .answers f z) ∈ P.covers → ∀ l, ¬P.veils f (l.getD 1 0) → x.τ id l = 0
  columns : ∀ id f M s i r, .query id f M s i r ∈ P.moves → ∀ l, ¬P.veils f (l.getD 1 0) → x.τ id l = 0

variable {P} {say : ℕ → Scene → Hid → Values} {x y z : Scene} {h : Hid} {id f : ℕ}
theorem Alike.refl (x) : P.Alike x x := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
theorem Alike.symm (a : P.Alike x y) : P.Alike y x :=
  ⟨a.1.symm, fun i m => (a.2 i m).symm, fun i m => (a.3 i m).symm, fun _ _ _ m l v => (a.4 _ _ _ m l v).symm, fun _ _ _ _ _ _ m l v => (a.5 _ _ _ _ _ _ m l v).symm,
    fun _ _ m => (a.6 _ _ m).imp .symm .symm⟩
theorem Alike.trans (a : P.Alike x y) (b : P.Alike y z) : P.Alike x z :=
  ⟨a.1.trans b.1, fun i m => (a.2 i m).trans (b.2 i m), fun i m => (a.3 i m).trans (b.3 i m),
    fun _ _ _ m l v => (a.4 _ _ _ m l v).trans (b.4 _ _ _ m l v), fun _ _ _ _ _ _ m l v => (a.5 _ _ _ _ _ _ m l v).trans (b.5 _ _ _ _ _ _ m l v),
    fun _ _ m => (a.6 _ _ m).imp (·.trans (b.6 _ _ m).1) (·.trans (b.6 _ _ m).2)⟩
theorem Follows.congr {say'} (a : P.Follows say x h) (e : ∀ i, say i x h = say' i x h) : P.Follows say' x h :=
  ⟨fun i s m n => (a.1 i s m n).trans (e i), a.2, fun _ f _ _ _ _ m => by rw [a.3 _ _ _ _ _ _ m, word, word, e f]⟩
theorem blank_is {w} (e : P.blank f = some w) : P.IsBlank f w := by
  unfold blank at e; split at e <;> cases e; exact Exists.choose_spec ‹_›
theorem tops_succ (s : List ℕ) : Readable.tops (s.map (· + 1)) = s := by simp [Readable.tops, comp_def]
theorem clip_zero (s : List ℕ) : clip s (0 : Values) = 0 := funext fun _ => by unfold clip; split <;> rfl

namespace Formed
variable (k : P.Formed)
include k
theorem look {c} (m : (id, c) ∈ P.covers) : P.covers.lookup id = some c := lookup_of_mem k.apart m
theorem same {c c'} (m : (id, c) ∈ P.covers) (m' : (id, c') ∈ P.covers) : c = c' := Option.some.inj ((k.look m).symm.trans (k.look m'))
theorem shape {s} (m : .send id s ∈ P.moves) : P.shapeOf id = s :=
  (Move.send.inj (k.once _ (Classical.epsilon_spec (p := (.send id · ∈ P.moves)) ⟨s, m⟩) _ m id (.head _) (.head _))).2
theorem lately {q} (c : (id, .late q) ∈ P.covers) : (P.idleLedger x).late id = some (lateMod (width id ≠ 16) (x.τ q), (P.shapeOf id).headD 0 + 1, P.longAt id) ∧
    ∃ n < 2 ^ 21, .send id (P.shapeOf id) ∈ P.moves ∧ P.shapeOf id = n :: if width id ≠ 16 then [1] else [] := by
  obtain ⟨-, ⟨n, lt, m⟩, -⟩ := k.covers _ c
  have d : ∃ q, (id, .late q) ∈ P.covers := ⟨q, c⟩
  exact ⟨(dif_pos d).trans (by rw [Covered.late.inj (k.same d.choose_spec c)]), n, lt, k.shape m ▸ m, k.shape m⟩
theorem blank_of {n rows v} (m : .commit f n rows ∈ P.moves) (c : (f, .oracle v) ∈ P.covers) :
    ∃ w, P.blank f = some w ∧ w.toVeil = v ∧ w.n = n ∧ w.rows = rows := by
  have e : ∃ w, P.IsBlank f w := ⟨⟨v, f, n, rows, _, 0⟩, m, c, rfl, rfl, rfl⟩
  have := Move.commit.inj (k.once _ e.choose_spec.1 _ m f (.head _) (.head _))
  exact ⟨_, dif_pos e, Covered.oracle.inj (k.same e.choose_spec.2.1 c), this.2⟩
theorem unkept {n rows} (m : .commit f n rows ∈ P.moves) : P.kept.find? (·.id = f) = none :=
  List.find?_eq_none.2 fun w a e => k.fresh w a n rows (of_decide_eq_true e ▸ m)
theorem found {w} (m : w ∈ P.kept) : P.kept.find? (·.id = w.id) = some w := by
  obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨w, m, decide_eq_true rfl⟩ : (P.kept.find? (·.id = w.id)).isSome)
  rw [e, List.inj_on_of_nodup_map k.kept.1 (List.mem_of_find?_eq_some e) m (by simpa using List.find?_some e)]
theorem said (a : P.Follows say x h) {s c} (m : .send id s ∈ P.moves) (e : (id, c) ∈ P.covers) (n : ∀ w ∈ P.kept, ∀ z, c ≠ .answers w.id z) :
    x.τ id = say id x h := a.sent id s m fun w u z v => n w u z (k.same e v)
theorem answered (a : P.Follows (P.idle say) x h) {w u} (e : P.blank f = some w) (c : (id, .answers f u) ∈ P.covers) : x.τ id = w.answers h (x.τ u) := by
  have out : ∀ v ∈ P.kept, v.id ≠ f := fun v m n => k.fresh v m _ _ (n ▸ (blank_is e).1)
  obtain ⟨s, m⟩ := (k.covers _ c).2.resolve_left fun n => let ⟨v, m, n⟩ := List.mem_map.1 n; out v m n
  rw [k.said a m c fun v m _ n => out v m (Covered.answers.inj n).1.symm, idle, k.look c]; dsimp only; rw [e]; rfl
/-- An oracle with a row that isn't covered. -/
theorem bared {r} (n : ¬P.veils f r) : ∃ w, P.blank f = some w ∧ ¬w.covers r ∧ ¬w.narrow := by
  simp only [veils, not_forall] at n
  obtain ⟨v, c, n⟩ := n
  obtain ⟨_, _, m, -, -, -, u⟩ := (k.covers _ c).2
  obtain ⟨w, e, rfl, -⟩ := k.blank_of m c
  exact ⟨w, e, n, fun a => n (.inr ((u (of_decide_eq_true ((blank_is e).2.2.2.1 ▸ a))).trans_le r.zero_le))⟩
theorem blanked (a : P.Follows (P.idle say) x h) : P.Blank x := by
  refine ⟨fun id c => ?_, fun id f u c l n => ?_, fun id f M s i r m l n => ?_⟩
  · obtain ⟨s, m⟩ := (k.covers _ c).2
    rw [k.said a m c nofun, idle, k.look c]
  all_goals obtain ⟨w, e, n, wide⟩ := k.bared n; have zero := Rows.value_zero (h := h) (blank_is e).2.2.2.2 n
  · rw [k.answered a e c, Rows.answers, if_neg wide]
    exact Rows.encoded_zero fun c => by unfold beyond; split; exacts [zero c, rfl]
  · rw [a.opened _ _ _ _ _ _ m, word, k.unkept (blank_is e).1, Option.elim, idle, k.look (blank_is e).2.1]
    dsimp only; rw [e, Option.elim, Rows.word, if_neg wide]
    unfold clip; split; swap; · rfl
    obtain ⟨_, -, j, -, rfl⟩ := In.two ‹_›
    exact Rows.encoded_zero zero
theorem words {w} (e : w ∈ (P.idleLedger x).words f) : (w.id = f ∧ f < 2 ^ 34 ∧ w.ok ∧ w.tails * w.rows ≤ 2 ^ 64) ∧
    ∀ h h' : Hid, h.leaves = h'.leaves → w.load h = w.load h' := by
  rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
  · obtain rfl : w.id = f := by simpa using List.find?_some e
    obtain ⟨a, b, c, d⟩ := k.kept.2 w (List.mem_of_find?_eq_some e); exact ⟨⟨rfl, a, b, c⟩, d⟩
  obtain ⟨m, c, i, -, zero⟩ := blank_is e
  obtain ⟨lt, _, _, m', a, b, d, -⟩ := k.covers _ c
  cases k.once _ m' _ m f (.head _) (.head _)
  exact ⟨⟨i, lt, ⟨a, b, fun _ _ _ => by simp [zero]⟩, d⟩, fun _ _ _ => by rw [zero]; rfl⟩
theorem tidy : (P.idleLedger x).Tidy ∧ (P.idleLedger x).Closed := by
  have masked {id q} (e : q ∈ (P.idleLedger x).masked id) : ∃ i s c, (i, c) ∈ P.covers ∧ Readable.tops q.1 = s ∧ volume s ≤ 2 ^ 64 ∧
      q.2 = (maskCell (width id ≠ 16) i <| flat s ·) ∧ (c = .masked ∧ id = i ∧ s = P.shapeOf i ∨ (∃ z, c = .late z) ∧ id = 2 ^ 34 + i ∧ s = [(P.shapeOf i).headD 0, 5]) := by
    replace e : ite _ _ _ = _ := e
    split_ifs at e with c d <;> cases e
    · obtain ⟨-, s, m, vol, -⟩ := k.covers _ c; exact ⟨_, _, _, c, tops_succ _, k.shape m ▸ vol, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    obtain ⟨z, c, e⟩ := d.choose_spec; obtain ⟨-, n, lt, -, u⟩ := k.lately (x := x) c
    exact ⟨_, _, _, c, rfl, by rw [u]; simp [Readable.tops, volume]; omega, by rw [width, if_neg (by omega)]; rfl, .inr ⟨⟨_, rfl⟩, e, rfl⟩⟩
  refine ⟨⟨fun id q e l a => ?_, fun id id' q e q' e' l l' a a' u => ?_, fun _ _ e => (k.words e).1, fun id y e => ?_⟩, fun h h' near s rest => funext fun c => ?_⟩
  · obtain ⟨i, s, c, m, t, vol, u, -⟩ := masked e
    rw [t] at a; rw [u]
    exact ⟨⟨show 2 * i + 2 < _ by have := (k.covers _ m).1; dsimp only at this; omega, (flat_lt a).trans_le vol⟩, .inl ⟨_, _, rfl⟩⟩
  · obtain ⟨i, s, c, m, t, -, v, w⟩ := masked e; obtain ⟨i', s', c', m', t', -, v', w'⟩ := masked e'
    rw [t] at a; rw [t'] at a'; rw [v, v'] at u
    simp only [maskCell, Prod.mk.injEq] at u
    obtain rfl : i = i' := by omega
    cases k.same m m'
    rcases w with ⟨g, rfl, rfl⟩ | ⟨⟨_, g⟩, rfl, rfl⟩ <;> rcases w' with ⟨g', rfl, rfl⟩ | ⟨⟨_, g'⟩, rfl, rfl⟩ <;> cases g.symm.trans g' <;>
      exact ⟨rfl, KL.flat_inj a a' u.2.2⟩
  · obtain ⟨c, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 e
    have d : ∃ i q, (i, .late q) ∈ P.covers ∧ 2 ^ 34 + id = 2 ^ 34 + i := ⟨_, _, c.choose_spec, rfl⟩
    refine (if_neg fun u => by have := (k.covers _ u).1; dsimp only at this; omega).trans ((dif_pos d).trans ?_)
    rw [← Nat.add_left_cancel d.choose_spec.choose_spec.2]
  replace s := s fun key w => near.idle key w trivial fun ⟨_, _, e, _, _, _, _, u⟩ => by
    obtain ⟨_, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 e; exact Ledger.long_ne _ _ _ _ _ u.symm
  by_cases o : (P.idleLedger x).owns c; swap; · exact rest c o
  obtain ⟨id, q, e, l, a, rfl⟩ | ⟨f, w, e, a, lt, r, lt', v, rfl⟩ := o
  · obtain ⟨i, _, _, c, t, -, u, ⟨rfl, rfl, rfl⟩ | ⟨⟨z, rfl⟩, rfl, rfl⟩⟩ := masked e <;> rw [t] at a <;> rw [u]
    · have := congrFun ((s.left.1 id c).trans (s.right.1 id c).symm) l
      rwa [noise, noise, clip_in _ a, clip_in _ a] at this
    obtain ⟨j, hj, w, hw, rfl⟩ := a.two; obtain ⟨late, n, -, -, sh⟩ := k.lately (x := x) c
    have := (s.left.2 i z c).trans (s.right.2 i z c).symm
    rw [width, if_neg (by omega)]
    refine near.long late (Nat.lt_succ_of_le hj) ((ZMod.natCast_eq_natCast_iff' ..).2 ?_) (fun _ => rfl) w (by omega)
    replace hj : In [j] [n] := In.single (by rwa [sh] at hj)
    by_cases b : width i ≠ 16 <;> simp only [spare, sh, ne_eq, b, if_true, if_false, not_false_iff] at this
    · rw [decide_eq_true b, lateMod, cond_true]; simpa only [Gf.toNat_ofNat, List.headD_cons] using congrArg Gf.toNat ((RulesKit.pair_store hj _).symm.trans ((congrArg (pairOf · [j]) this).trans (RulesKit.pair_store hj _)))
    · rw [decide_eq_false b, lateMod, cond_false]; simpa only [clip_in _ hj, val_residue (Nat.mod_lt _ (odd_small _).1), List.headD_cons] using congrArg (ZMod.val <| · [j]) this
  · exact s.randomness f w e r lt' v (fun _ _ _ _ _ => congrFun ((k.words e).2 _ _ s.leaves) _) a lt
/-- A move that takes a message is a send, or a commit that nothing is sent under. -/
theorem takes {m s} (a : m ∈ P.moves) (e : m.takes = some (id, some s)) : m = .send id s ∨
    ∃ n rows, m = .commit id n rows ∧ s = [n - 1, rows - 1] ∧ P.idle say id = fun x h => (P.blank id).elim 0 (·.word h x.ground) := by
  cases m <;> try cases e
  · exact .inl rfl
  · refine .inr ⟨_, _, rfl, rfl, funext₂ fun x h => ?_⟩
    have none s (m : .send id s ∈ P.moves) : False := nomatch k.once _ a _ m id (.head _) (.head _)
    have out (n : ∀ v, P.covers.lookup id ≠ some (.oracle v)) : P.blank id = .none := dif_neg fun ⟨w, u⟩ => n _ (k.look u.2.1)
    unfold idle; split <;> rename_i c
    · exact ((k.covers _ (mem_of_lookup c)).2.elim fun s m => none s m.1).elim
    · exact ((k.covers _ (mem_of_lookup c)).2.elim none).elim
    · obtain ⟨w, m, rfl⟩ := List.mem_map.1 ((k.covers _ (mem_of_lookup c)).2.resolve_right (·.elim none))
      rw [out (by simp [c]), show P.blank w.id = .none from dif_neg fun ⟨u, v⟩ => k.fresh w m _ _ v.1]; rfl
    · rfl
    · obtain ⟨-, _, -, m, -⟩ := k.lately (x := x) (mem_of_lookup c); cases none _ m
    · rw [out ‹_›]; rfl
  · simp [Move.takes] at e
theorem unique (causal : ∀ a id s b, P.moves = a ++ .send id s :: b → P.Past a x y → say id x = say id y) (fx : P.Fits x) (fy : P.Fits y)
    (bx : P.Bare say x) (by' : P.Bare say y) (zx : P.Blank x) (zy : P.Blank y) (like : P.Alike x y) : x.τ = y.τ := by
  have key (a : List Move) : ∀ b, P.moves = a ++ b → ∀ i ∈ P.start ++ a.flatMap showsOf, x.τ i = y.τ i := by
    induction a using List.reverseRecOn with
    | nil => exact fun _ _ i m => like.start i (by simpa using m)
    | append_singleton a m ih =>
      intro b e i u
      rw [List.append_assoc, List.singleton_append] at e
      replace ih := ih _ e
      have mem : m ∈ P.moves := e ▸ List.mem_append_right _ (.head _)
      rw [List.flatMap_append, ← List.append_assoc, List.flatMap_singleton] at u
      refine (List.mem_append.1 u).elim (ih i) fun u => ?_
      unfold showsOf at u; split at u
      · obtain ⟨q, m, rfl⟩ := List.mem_map.1 u
        rw [(fx.draws _ _ _ _ _ _ e).2 q m, (fy.draws _ _ _ _ _ _ e).2 q m, like.raw]
      all_goals try obtain rfl := List.mem_singleton.1 u
      · obtain ⟨c, m, -⟩ := k.sends _ _ _ _ e
        cases c
        · exact like.masked _ m
        · have h : Hid := ⟨0, 0, fun _ _ => by simp⟩
          rw [bx _ m h, by' _ m h, causal _ _ _ _ e ⟨ih, fun _ _ => by rw [like.raw]⟩]
        · rw [zx.solved _ m, zy.solved _ m]
        · exact funext fun l => (em _).elim (like.answers _ _ _ m l) fun n => (zx.answers _ _ _ m l n).trans (zy.answers _ _ _ m l n).symm
        · obtain ⟨_, _, m', -⟩ := (k.covers _ m).2; cases k.once _ mem _ m' i (.head _) (.head _)
        · exact (like.late _ _ m).1
      · exact funext fun l => (em _).elim (like.columns _ _ _ _ _ _ mem l) fun n =>
          (zx.columns _ _ _ _ _ _ mem l n).trans (zy.columns _ _ _ _ _ _ mem l n).symm
      · rw [fx.defined _ _ _ mem, fy.defined _ _ _ mem, show x.ρ = y.ρ by unfold Scene.ρ; rw [like.raw]]
        exact clip_congr fun _ _ => sumT_congr _ (fun j n => ih j (k.defined _ _ _ _ _ e n)) (fun _ _ => rfl) fun _ _ _ _ => rfl
      · rw [fx.ghosts _ _ mem, fy.ghosts _ _ mem]; exact Ghost.congr _ fun j n => ih j (k.ghosts _ _ _ _ e n)
      · cases u
  exact funext fun i => (em _).elim (key _ [] (List.append_nil _).symm i) fun n => (fx.hidden i n).trans (fy.hidden i n).symm
end Formed
end Play

/-- **The prover at any data and witness.** -/
def Partial.total {P : Play} {right valid serves} (S : Partial P right valid serves) (k : P.Formed) : Strategy P valid serves where
  say id x h := if right x.τ h.leaves then S.say id x h else P.idle S.say id x h
  ledger x l := if right x.τ l then S.ledger x l else P.idleLedger x
  rule x := P.Bare S.say x ∧ (P.Passes x →
    (∃ z h, P.Fits z ∧ P.Follows S.say z h ∧ right z.τ h.leaves ∧ P.Passes z ∧ P.Alike z x) ∨ P.Blank x)
  causal a m b id s e t x y fx fy past := funext fun h => by
    have start i (u : i ∈ P.start) := past.1 i (List.mem_append_left _ u)
    have said := S.causal a m b id s e t x y fx fy past
    have ground : x.ground = y.ground := congrArg groundOf (start _ k.domain)
    rw [S.reads _ _ start, said]; congr 1
    obtain rfl | ⟨_, _, -, -, u⟩ := k.takes (say := S.say) (e ▸ List.mem_append_right _ (.head _)) t
    · obtain ⟨c, m, u⟩ := k.sends _ _ _ _ e
      unfold Play.idle; rw [k.look m, said, ground]
      cases c <;> dsimp only
      · rw [past.1 _ (u _ _ rfl).1]
      rw [past.1 _ (List.mem_append.2 ((List.mem_cons.1 ((k.covers _ m).2.2 _ _ _ e)).imp_left (· ▸ k.domain)))]
    · rw [u]; dsimp only; rw [ground]
  shaped m a id s t x h := by
    split; · exact S.shaped m a id s t x h
    have zero : clip s (0 : Values) = 0 ∧ (width id ≠ 16 → ∀ l, ((0 : Values) l).val < 2 ^ 64) := ⟨Play.clip_zero _, fun _ _ => by simp⟩
    obtain rfl | ⟨_, _, rfl, rfl, u⟩ := k.takes (say := S.say) a t
    · obtain ⟨l, l', e⟩ := List.append_of_mem a
      obtain ⟨c, m, u⟩ := k.sends _ _ _ _ e
      unfold Play.idle; rw [k.look m]
      cases c <;> dsimp only
      · refine ⟨k.shape a ▸ clip_clip _ _, fun n l => ?_⟩
        unfold Play.noise clip; split; swap; · simp
        unfold Play.cellOf maskCell; rw [decide_eq_true n]; exact h.short _ _
      · exact S.shaped _ a id s t x h
      · exact zero
      · rename_i f z
        cases v : P.blank f; · exact zero
        obtain ⟨m', c, -, n, -⟩ := Play.blank_is v
        obtain ⟨w, rfl⟩ := (u _ _ rfl).2 _ _ _ c m'
        exact w ▸ Rows.answers_shaped n _
      · obtain ⟨_, _, m', -⟩ := (k.covers _ m).2; cases k.once _ a _ m' id (.head _) (.head _)
      · unfold Play.spare; split; exacts [⟨k.shape a ▸ clip_clip _ _, fun _ => storeG_short _ _⟩, ⟨k.shape a ▸ clip_clip _ _, (absurd · ‹_›)⟩]
    · rw [u]; dsimp only
      cases v : P.blank id; · exact zero
      obtain ⟨m', -, -, n, -⟩ := Play.blank_is v
      cases k.once _ a _ m' id (.head _) (.head _)
      exact (Rows.word_shaped _).imp_right fun u w => u (n.trans (decide_eq_true w))
  ruled x h f a := by
    refine ⟨fun id c h' => ?_, fun p => (em (right x.τ h.leaves)).imp (fun r => ⟨x, h, f, a.congr fun _ => if_pos r, r, p, .refl x⟩)
      fun r => k.blanked (a.congr fun _ => if_neg r)⟩
    obtain ⟨s, m⟩ := (k.covers _ c).2
    rw [k.said a m c nofun, Play.idle, k.look c, ite_self, S.bare id c x h h']
  closed x h f a := by
    split <;> rename_i r; · exact S.closed x h f (a.congr fun _ => if_pos r) r
    refine ⟨k.tidy.1, k.tidy.2, fun id c => ?_, fun id q c => ?_⟩
    on_goal 1 => obtain ⟨s, m, -⟩ := (k.covers _ c).2
    on_goal 2 => obtain ⟨-, _, -, m, -⟩ := k.lately (x := x) c
    all_goals rw [k.said a m c nofun, if_neg r, Play.idle, k.look c]
  kept x h f a w m := by
    split <;> rename_i r; · exact S.kept x h f (a.congr fun _ => if_pos r) r w m
    exact congrArg (Option.or · _) (k.found m)
  masked x h f a id s m c := by
    split <;> rename_i r; · exact S.masked x h f (a.congr fun _ => if_pos r) r id s m c
    obtain ⟨s', m', -, n⟩ := (k.covers _ c).2
    cases k.once _ m _ m' id (.head _) (.head _)
    exact ⟨_, if_pos c, by rw [Play.tops_succ, k.shape m], fun w => by rw [k.shape m, n w]; rfl⟩
  oracle x h f a id n rows v m c := by
    by_cases r : right x.τ h.leaves
    · simp only [if_pos r]; exact S.oracle x h f (a.congr fun _ => if_pos r) r id n rows v m c
    obtain ⟨w, e, u⟩ := k.blank_of m c
    simp only [if_neg r]
    refine ⟨w, (congrArg (Option.or · (P.blank id)) (k.unkept m)).trans e, ⟨u.1, u.2.1, u.2.2, (Play.blank_is e).2.2.2.1⟩, ?_, fun _ _ => k.answered (a.congr fun _ => if_neg r) e⟩
    rw [Play.idle, k.look c]; dsimp only; rw [e]; rfl
  one x y h h' fx fy a b like e := by
    have same := S.reads _ _ like.start
    by_cases r : right x.τ h.leaves
    · have r' : right y.τ h'.leaves := same ▸ e ▸ r
      rw [if_pos r, if_pos r']; exact S.one x y h h' fx fy (a.congr fun _ => if_pos r) (b.congr fun _ => if_pos r') r r' like e
    rw [if_neg r, if_neg (same ▸ e ▸ r), Play.idleLedger, Play.idleLedger]
    congr 1
    · exact funext fun _ => propext (and_congr (forall₂_congr fun id c => by rw [like.masked id c])
        (forall₃_congr fun id q c => by rw [(like.late id q c).1, (like.late id q c).2]))
    · congr 1; exact funext fun id => dite_congr rfl (fun c => by rw [(like.late id _ c.choose_spec).2]) fun _ => rfl
  unique x y fx fy a b px py like := by
    have both z h f u r p (v : P.Alike z x) := (S.unique z h x f u r p fx (.inl <| a.1 · · ·) px v).symm.trans (S.unique z h y f u r p fy (.inl <| b.1 · · ·) py (v.trans like))
    obtain ⟨z, h, f, u, r, p, v⟩ | zx := a.2 px; · exact both z h f u r p v
    obtain ⟨z, h, f, u, r, p, v⟩ | zy := b.2 py; · exact both z h f u r p (v.trans like.symm)
    exact k.unique (fun a id s b e => S.causal a _ b id s e rfl x y fx fy) fx fy a.1 b.1 zx zy like
  complete x h f a v := S.complete x h f (a.congr fun _ => if_pos (S.gives _ _ v)) v
  late x h f a id s q m c := by
    split <;> rename_i r; · exact S.late x h f (a.congr fun _ => if_pos r) r id s q m c
    obtain ⟨e, n, -, -, sh⟩ := k.lately (x := x) c
    have pos := (odd_small (x.τ q [0])).1
    refine ⟨_, _, e, Nat.succ_pos _, ?_⟩
    rw [k.said a m c nofun, if_neg r, Play.idle, k.look c, ← k.shape m]
    split <;> rename_i b; · rw [if_pos b] at sh; exact ⟨by rw [sh]; rfl, _, if_pos b⟩
    rw [if_neg b] at sh; refine ⟨by rw [sh]; rfl, fun _ i lt => ?_⟩
    simp only [Play.spare, if_neg b, clip_in _ (show In [i] (P.shapeOf id) by rw [sh] at lt ⊢; exact In.single (Nat.le_of_lt_succ lt)), val_residue (Nat.mod_lt _ pos)]
    exact ⟨Nat.mod_lt _ pos, (Nat.div_add_mod ..).trans_lt (Nat.mod_lt _ (by positivity))⟩
end Readable.Direct
