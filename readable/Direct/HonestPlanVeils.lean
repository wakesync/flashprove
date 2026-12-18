-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The plan hides. -/
import Direct.HonestPlanCovers
noncomputable section
open scoped Classical
namespace Readable.Direct.Rig
open KL Function
local notation "F" => ZMod prime
open Finset
variable {R : Rig} {k slots : ℕ} {revealed : List ℕ} {G : Ground prime} {valid serves} {T : Strategy R.P valid serves} {h : KL.Mind} {c ω I tosses pub}
  {σ₀ σ : Tape prime slots (2 ^ 64) → Leaves F}
theorem number_at (t : Tape prime slots (2 ^ 64)) {s shape l} (a : s < slots) (b : In l shape) (d : flat shape l < 2 ^ 64) : tapeLeaf t s shape l = (t ⟨s, a⟩ ⟨_, d⟩).1 :=
  (clip_in _ b).trans (dif_pos ⟨a, d⟩)
theorem word_congr {w : Rows} {x} {G' : Ground prime} (e : domLeaf G = domLeaf G') : w.word x G = w.word x G' := by simp only [Rows.word, e]
theorem find_kept : ∀ {l : List Rows}, (l.map (·.id)).Nodup → ∀ w ∈ l, l.find? (·.id = w.id) = some w
  | a :: l, n, w, m => by
    rcases List.mem_cons.1 m with rfl | m; · simp
    have := List.nodup_cons.1 n
    rw [List.find?_cons_of_neg (by simpa using fun e : a.id = w.id => this.1 (List.mem_map.2 ⟨w, m, e.symm⟩)), find_kept this.2 w m]
variable (ok : R.Ok) (kp : R.Lent k) (cov : Covering R.P.moves R.P.covers R.sizes revealed) (W : R.Walked T.say h) (priv : Priv ω h σ₀ σ I)
section
include ok kp W priv
/-- The prover's state is the witness and the tape. -/
theorem hid_eq (first : R.second = false) (room : 2 ^ 44 ≤ slots) (t) : R.hid (σ t) = hidOf (R.leaves (σ 0)) t := by
  have made q (m : q ∈ R.start.made ++ R.firsts) := (priv.made q (W.made.1 m)).2
  have own {s} (lt : s < 2 ^ 44) : s ∈ List.range cellSlots := by unfold cellSlots; exact List.mem_range.2 lt
  have one i (lt : i < 2 ^ 64) : In [i] [2 ^ 64 - 1] ∧ flat [2 ^ 64 - 1] [i] = i := ⟨In.single (by omega), by simp [flat, volume]⟩
  unfold hid hidOf; congr 1
  · funext i; unfold leaves
    cases e : R.held.lookup i; swap; · exact congrArg (clip _) ((priv.dep _ (W.dep (ok.dep.2 _ (mem_of_lookup e)))).2 t 0 nofun)
    cases e : R.wit.lookup i; · rfl
    obtain ⟨_, _, -, -, v⟩ := made _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (mem_of_lookup e))))
    exact congrArg (clip _) ((v t).trans (v 0).symm)
  funext ⟨b, s, i⟩
  have plain : numbers (σ t) s i = if x : Cell.ok (false, s, i) ∧ s < slots then (t ⟨s, x.2⟩ ⟨i, x.1.2⟩).1 else 0 := by
    unfold numbers; split <;> rename_i x; swap; · rw [dif_neg fun y => x y.1]
    obtain ⟨_, _, -, -, v⟩ := made _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (own x.1)))))
    rw [dif_pos ⟨x, x.1.trans_le room⟩]
    exact (congrFun (v t) _).trans ((number_at t (x.1.trans_le room) (one i x.2).1 ((one i x.2).2.trans_lt x.2)).trans (by simp only [(one i x.2).2]))
  cases b
  · change R.number _ s i = _
    unfold number
    cases e : (R.tails.lookup s).filter fun q => i < q.2.1 * q.2.2; · exact plain
    rename_i q
    obtain ⟨e, lt⟩ := (Option.filter_eq_some_iff.1 e).imp_right of_decide_eq_true
    obtain ⟨m, low⟩ := kp.tails _ (mem_of_lookup e)
    obtain ⟨_, _, -, fit, v⟩ := made _ (List.mem_append_left _ m)
    have pos : 0 < q.2.2 := Nat.pos_of_ne_zero fun x => by simp [x] at lt
    have inside : In [i / q.2.2, i % q.2.2] [q.2.1 - 1, q.2.2 - 1] := In.pair (Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))) (Nat.le_sub_one_of_lt (Nat.mod_lt _ pos))
    have place : flat [q.2.1 - 1, q.2.2 - 1] [i / q.2.2, i % q.2.2] = i := by simp [flat, volume, Nat.sub_add_cancel pos, Nat.div_add_mod']
    have small := (flat_lt inside).trans_le (of_decide_eq_true fit).2
    rw [dif_pos ⟨⟨low, place ▸ small⟩, low.trans_le room⟩]
    exact (congrFun (v t) _).trans ((number_at t (low.trans_le room) inside small).trans (by simp only [place]; rfl))
  · rw [if_neg (by simp)]
    by_cases x : Cell.ok (true, s, i); swap; · rw [if_neg x, dif_neg fun y => x y.1, first]; rfl
    have words q m := made q (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ m)))
    obtain ⟨_, _, -, -, v⟩ := words _ (List.mem_append_left _ (List.mem_map_of_mem (own x.1)))
    obtain ⟨_, _, -, -, u⟩ := words _ (List.mem_append_right _ (List.mem_map_of_mem (own x.1)))
    have e : σ t (if i < 6 then longId s else tapeId true s) [i] = read t (true, ⟨s, x.1.trans_le room⟩, ⟨i, x.2⟩) := by
      split
      · exact (congrFun (u t) _).trans ((words_at t (x.1.trans_le room) (by simp [volume]) le_rfl (In.single (by omega))).trans (by simp [flat, volume, read]))
      exact (congrFun (v t) _).trans ((words_at t (x.1.trans_le room) (by simp [volume]) le_rfl (one i x.2).1).trans (by simp only [(one i x.2).2]; rfl))
    rw [dif_pos ⟨x, x.1.trans_le room⟩, if_pos x, e, Nat.mod_eq_of_lt, ZMod.natCast_zmod_val]
    exact (val_word _).trans_lt (HashCore.Bf.v_lt _)
end
def itemKey : Item → ℕ | .value i | .entry i _ | .rows i .. | .residue i .. | .pair i _ => i | _ => 0
theorem apart_of {a b} (ne : itemKey a ≠ itemKey b) : itemsApart a b := by
  unfold itemsApart; split; exacts [fun e => absurd e ne, ⟨fun e => ne (congrArg _ e), fun _ u v => ne (by cases a <;> cases u <;> cases b <;> cases v <;> rfl)⟩]
theorem key_news {covers m x} (e : x ∈ itemsOf covers m) : itemKey x ∈ m.news := by
  cases m <;> simp only [itemsOf, List.mem_flatMap, List.not_mem_nil] at e
  case send =>
    split_ifs at e; rotate_right; · revert e; cases List.lookup _ (lateIn _); exacts [nofun, fun e => (List.mem_map.1 e).elim fun _ u => u.2 ▸ by unfold lateItem; split <;> exact .head _]
    exacts [List.mem_singleton.1 e ▸ .head _, (List.mem_map.1 e).elim fun _ u => u.2 ▸ .head _]
  obtain ⟨v, -, e⟩ := e
  split_ifs at e <;> simp only [List.mem_map, List.mem_singleton] at e; exacts [e ▸ .head _, e ▸ .head _, e.elim fun _ u => u.2 ▸ .head _]
include ok kp cov
theorem items_apart {rule} : (R.view rule c).items.Pairwise itemsApart := by
  refine List.pairwise_append.2 ⟨List.pairwise_map.2 (((List.pairwise_map.1 kp.apart).filter _).imp apart_of), List.pairwise_flatMap.2 ⟨fun m a => ?_,
    (news ok).1.imp fun u x a y b => apart_of fun e => u _ (key_news a) (e ▸ key_news b)⟩, fun x a y b => apart_of fun e => ?_⟩
  · cases m <;> try exact .nil
    case send =>
      simp only [itemsOf]; split_ifs; exacts [by simp, List.pairwise_map.2 (List.nodup_range.imp fun u => ⟨fun e => u (Item.entry.inj e).2, nofun⟩), by
        cases List.lookup _ (lateIn _); exacts [.nil, List.pairwise_map.2 (List.nodup_range.imp fun u => by
          unfold lateItem; split <;> exact ⟨fun e => u (by cases e; rfl), fun _ x y => u (by cases x; cases y; rfl)⟩)]]
    obtain ⟨v, e, -, g, -⟩ := cov.2.2.2.2.2 _ (mem_commits.2 a)
    simp only [itemsOf, Option.mem_def.1 e, Option.toList_some, List.flatMap_singleton]
    split; · simp
    rw [if_pos (not_not.1 ‹_›)] at g
    exact List.pairwise_map.2 (.filter _ (by simp [itemsApart, lowRow, not_not.1 ‹_›, g.2.1]))
  · obtain ⟨w, u, rfl⟩ := List.mem_map.1 a; obtain ⟨m, v, b⟩ := List.mem_flatMap.1 b
    exact ((news ok).2 m v).1 _ (key_news b) (e ▸ mem_ids_of (kp.each w (List.mem_filter.1 u).1).1)
include W priv
/-- **Seeds for all runs.** -/
theorem seeded (first : R.second = false) (room : 2 ^ 44 + (R.view T.rule c).items.length ≤ slots) (domain : ∀ t, σ t dom = domLeaf G)
    (run : ∀ t, Pub R.cfg G tosses R.start.z h.z R.start.left (σ t)) (timed : Timed G tosses h R.start.left σ)
    (known : ∀ t, ∀ i ∈ R.start.z.shown ++ drawn R.start.left, R.batch ∨ i ≠ givenAns → σ t i = pub i)
    (kept : ∀ t, ∀ w ∈ R.P.kept, σ t w.id = w.word (R.hid (σ t)) G ∧ ∀ id z, (id, .answers w.id z) ∈ R.P.covers → σ t id = w.answers (R.hid (σ t)) (σ t z)) :
    (∃ L, Family G h.z pub (R.view T.rule c) R.start.left k (R.leaves (σ 0)) σ L) ∧
    ∀ t id how, .made id how ∈ (R.view T.rule c).solve → σ t id = how.val 0 0 (σ t) (tossed G tosses R.start.left).coins := by
  have hz := W.z; have sub := (left_eq ok).1; have dr := (left_eq ok).2.1
  have hid := hid_eq ok kp W priv first ((Nat.le_add_right ..).trans room)
  have o t := opens ok (domain t) (fun i m => ((run t).draws i m).2) (hz ▸ (run t).clipped) (fun _ _ _ m => hz ▸ ((run t).did _ m).2.2.2) fun _ _ m => hz ▸ ((run t).did _ m _ _ rfl).2.2
  generalize hρ : (tossed G tosses R.start.left).coins = ρ at o
  have fixed := (run_fixing ok.ran).1
  have one {i a b} := fixed_unique (i := i) (a := a) (b := b) (hz ▸ (run 0).apart : R.fin.ids.Nodup)
  have whole t q (a : q ∈ R.start.z.fixed) b d := scene_whole (ρ := ρ) ok (ok.shown (List.mem_append_left _ b)) (fixed a) ((o t).2 q a b d)
  have fresh {m} (a : m ∈ R.P.moves) := ((news ok).2 m a).1
  have tossed t i (m : i ∈ drawn R.P.moves) : σ t i = pub i := known t i (List.mem_append_right _ (dr ▸ m)) (.inr (by
    rintro rfl; obtain ⟨m, x, y⟩ := List.mem_flatMap.1 m; exact fresh x _ (drawn_news m (by simpa [drawn] using y)) (start_ids ok kp.old.2.1)))
  have zs := ok.points.2.2.1 (.tail _ (.head _))
  have told t id f z (m : (id, .answers f z) ∈ R.P.covers) : (R.scene (σ t) ρ).τ id = σ t id ∧ (R.scene (σ t) ρ).τ z = σ t z ∧ σ t z = pub z := by
    obtain ⟨-, u, x, e, v⟩ := cov.2.2.1 _ (mem_answers.2 m)
    refine ⟨?_, (List.mem_cons.1 u).elim (fun u => (show z = givenZ from u) ▸ ⟨whole t _ ok.points.2.1 zs ok.points.2.2.2, known t _ (List.mem_append_left _ (ok.play.1 ▸ zs)) (.inr (by decide))⟩)
      fun u => ⟨(o t).1.shows ok _ (drawn_shows u), tossed t _ u⟩⟩
    rcases v with v | ⟨s, v, -⟩; swap; · exact (o t).1.shows ok _ (List.mem_flatMap.2 ⟨_, mem_sends.1 (mem_of_lookup v), .head _⟩)
    cases v
    obtain ⟨w, hw, -, u'⟩ := (mem_veiled.1 (mem_of_lookup e)).resolve_right fun y => fresh y _ (.head _) (kp.old.1 (.head _))
    exact whole t _ ((kp.each w hw).2.2.2.2.2.2.2.2.2 (Prod.mk.inj u').1.symm) kp.old.2.1 kp.old.2.2
  have shut t : R.Shut T.say G (σ t) ρ := by
    refine ⟨fun a m b id shape e takes plain q hq => ?_, fun _ _ _ _ _ _ m => ((run t).did _ (sub m)).2.2.2.2, fun f m => ?_, fun w hw id z m => ?_⟩
    · have made := W.made.2 a m b e hq
      have bare (x : q.2.bare) : σ t q.1 = q.2.val 0 0 (σ t) ρ := let ⟨_, _, _, v⟩ := timed q made x; hρ ▸ v t
      simp only [owns, takes, plain, Option.elim] at hq
      split at hq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      · exact bare (hq ▸ rfl)
      rcases hq with rfl | rfl; · exact bare rfl
      obtain ⟨-, _, _, -, -, v⟩ := priv.made _ made; exact v t
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (kp.oracles m)
      exact ⟨w, find_kept kp.apart w hw, fun _ _ l _ => congrFun (kept t w hw).1 l⟩
    · rw [(told t _ _ _ m).1, (told t _ _ _ m).2.1, (kept t w hw).2 _ _ m]
      obtain ⟨-, -, -, -, thin, two, -⟩ := kp.each w hw
      simp only [Rows.answers, thin, two]; exact clip_encoded 2 ..
  have fits t := (o t).1.fits ok; have follows t := hid t ▸ (o t).1.follows ok T (shut t)
  have said t {m id s} (a : m ∈ R.P.moves) (b : m.takes = some (id, some s)) d := hid t ▸ (o t).1.said ok T (shut t) a b d
  simp only [hid] at kept
  refine ⟨⟨fun t => T.ledger (R.scene (σ t) ρ) (R.leaves (σ 0)), room, items_apart ok kp cov, fun t => (T.closed _ _ (fits t) (follows t)).1,
    fun t => (T.closed _ _ (fits t) (follows t)).2.1, fun t => (T.closed _ _ (fits t) (follows t)).2.2, fun t x hx => ?_, fun t t' seed a b => ?_, fun f m _ _ _ hx t t' w hw w' hw' => ?_⟩,
    fun t id how m => by cases List.mem_singleton.1 m; exact (ruling_iff ok ((o t).2 _ ok.points.2.1 zs ok.points.2.2.2)).2 (T.ruled _ _ (fits t) (follows t))⟩
  · have shows (w : Rows) f (fx : (f, [w.n - 1, w.rows - 1]) ∈ R.fin.fixed) (n : 0 < w.n) (r : 0 < w.rows) (word : σ t f = w.word (hidOf (R.leaves (σ 0)) t) G)
        (ans : ∀ id z, (id, .answers f z) ∈ R.P.covers → σ t id = w.answers (hidOf (R.leaves (σ 0)) t) (σ t z))
        (skip : w.skip = (if f ∈ [KL.given, KL.copy] then k else (R.view T.rule c).skip f) ∧ w.points = (R.view T.rule c).extra f + if w.narrow then 1 else 2) :
        w.Shows G h.z pub (R.view T.rule c) R.start.left k f (hidOf (R.leaves (σ 0)) t) (σ t) :=
      ⟨⟨word, fun a b e => by cases one fx (hz ▸ e); omega⟩, fun ⟨id, _, z⟩ m e => by
        cases e; exact ⟨(told t _ _ _ (mem_answers.1 m)).2.2 ▸ ans _ _ (mem_answers.1 m), skip⟩, fun id M s i r m => by
        obtain ⟨-, -, u, v, e⟩ := (run t).did _ m
        have := one fx (hz ▸ v); simp only [List.cons.injEq] at this
        exact ⟨by omega, by omega, tossed t M (dr ▸ u) ▸ e⟩⟩
    have more f : (R.view T.rule c).extra f = (((veilsIn R.P.covers).lookup f).map (·.points - if width f = 16 then 2 else 1)).getD 0 :=
      congrArg (·.getD 0) (lookup_map (fun f (v : Veil) => v.points - if width f = 16 then 2 else 1) f _)
    rcases mem_items.1 hx with ⟨w, hw, pos, rfl⟩ | ⟨m, hm, hx⟩
    · obtain ⟨fx, n, r, wide, thin, two, all, -, g, -⟩ := kp.each w hw
      split at g; · omega
      have none : (veilsIn R.P.covers).lookup w.id = none := Option.eq_none_iff_forall_ne_some.2 fun v e => by
        obtain ⟨⟨_, n, r⟩, y, ⟨⟩⟩ := List.mem_map.1 (cov.2.2.2.2.1 _ (mem_of_lookup e))
        exact fresh (mem_commits.1 y) _ (.head _) (mem_ids_of fx)
      exact ⟨w, T.kept _ _ (fits t) (follows t) w hw, shows w _ (fixed fx) n r (kept t w hw).1 (kept t w hw).2 ⟨by rw [if_pos g.2.1, g.2.2], by simp [more, none, thin, two]⟩,
        r, by simp [lowRow], fun _ _ => .inr (all.trans_le (Nat.zero_le _)), fun _ => rfl, (if_pos wide).mpr ⟨thin, rfl, pos⟩⟩
    have fx := ((news ok).2 m hm).2
    cases m <;> try cases hx
    case send id s =>
      have hx' := hx
      simp only [itemsOf] at hx
      split at hx
      · obtain ⟨_, cover, i, le, rfl⟩ := of_late ‹_› hx'
        obtain ⟨m, cells, e, pos, lands⟩ := T.late _ _ (fits t) (follows t) id s _ hm cover
        rw [(o t).1.shows ok id (List.mem_flatMap.2 ⟨_, hm, .head _⟩)] at lands
        unfold lateItem; split <;> rename_i w; swap
        · obtain ⟨rfl, _, is⟩ := (if_pos w).mp lands
          exact ⟨m, cells, _, by rwa [decide_eq_true w, lateMod, cond_true] at e, Nat.lt_of_le_sub_one pos le, is⟩
        rw [if_neg (not_not.2 w)] at lands; obtain ⟨rfl, lands⟩ := lands
        rw [(o t).1.shows ok _ (drawn_shows ((ok.late.2 _ (mem_late.2 cover)).2 w).2.1)] at e lands
        rw [decide_eq_false (not_not.2 w)] at e
        have lt := Nat.lt_of_le_sub_one pos le
        exact ⟨rfl, m, cells, e, lt, (o t).1.sent _ _ hm, lands (by simp [Hid.second, hidOf, Cell.ok]) i lt⟩
      have masked := not_not.1 ‹_›
      obtain ⟨q, hq, e, thin⟩ := T.masked _ _ (fits t) (follows t) id s hm (mem_masked.1 masked)
      obtain ⟨s', u, vol, two⟩ := cov.2.1 id masked
      cases one (fx (.head _)) (((news ok).2 _ (mem_sends.1 (mem_of_lookup u))).2 (.head _))
      have cut := (o t).1.sent _ _ hm
      split at hx <;> rename_i w
      · cases List.mem_singleton.1 hx
        exact ⟨w, q, hq, e ▸ lookup_of_mem (run t).apart (hz ▸ fx (.head _) :), e ▸ vol, e ▸ cut⟩
      obtain ⟨n, lt, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a, b, e'⟩ := List.append_of_mem hm
      have plain : R.special.lookup id = none := Option.eq_none_iff_forall_ne_some.2 fun how x => w ((ok.special _ _ _ _ e').2 how x).1
      exact ⟨w, _, q.2, thin w ▸ hq, List.mem_range.1 lt, (two w ▸ cut :), said t hm rfl plain ▸ (T.shaped _ hm _ _ rfl _ _).2 w⟩
    case commit f n rows =>
      obtain ⟨v, e, ⟨pos, -⟩, g, -⟩ := cov.2.2.2.2.2 _ (mem_commits.2 hm)
      replace e : _ = _ := e
      obtain ⟨w, hw, ⟨rfl, rfl, rfl, thin⟩, word, ans⟩ := T.oracle _ _ (fits t) (follows t) f n rows v hm (mem_veils.1 (mem_of_lookup e))
      have size : 0 < w.n ∧ 0 < w.rows := by_contra fun x => by rw [fixing, if_neg x] at fx; cases one (fx (.head _)) (fx (.tail _ (.head _)))
      rw [fixing, if_pos size] at fx
      have new : f ∉ [KL.given, KL.copy] := fun x => fresh hm _ (.head _) (kp.old.1 x)
      have skip : (R.view T.rule c).skip f = w.skip := (if_neg new).trans ((congrArg (·.getD 0) (lookup_map (fun _ (v : Veil) => v.skip) f _)).trans (by rw [e]; rfl))
      have shown := shows w f (fx (.head _)) size.1 size.2 ((said t hm rfl (ok.unspecial _ _ _ hm).1).trans (word.trans (word_congr ((o t).1.ground ok))))
        (fun id z m => by rw [← (told t _ _ _ m).1, ← (told t _ _ _ m).2.1]; exact ans _ _ m) ⟨by rw [if_neg new, skip], by
          rw [more, e, thin]; dsimp only at g; split at g <;> simp [*]⟩
      simp only [itemsOf, e, Option.toList_some, List.flatMap_singleton] at hx
      dsimp only at g pos
      split at hx <;> rename_i wide
      · cases List.mem_singleton.1 hx; rw [if_neg wide] at g
        exact ⟨w, hw, shown, size.2, by simp [lowRow, wide], fun _ _ => .inr (g.1.trans_le (Nat.zero_le _)), fun _ => rfl, (if_neg wide).mpr
          ⟨thin.trans (decide_eq_true wide), rfl, by
            by_cases e : w.rows = 16; · simp [e, pos]
            simp only [if_neg e]; exact (if_neg nofun).mpr ⟨⟨trivial, e⟩, by omega, g.2.2.2.2.1, skip.trans (g.2.1 e), g.2.2.2.2.2⟩⟩⟩
      rw [if_pos (not_not.1 wide)] at g
      obtain ⟨q, u, rfl⟩ := List.mem_map.1 hx
      obtain ⟨u, some⟩ := (List.mem_filter.1 u).imp_right of_decide_eq_true
      refine ⟨w, hw, shown, some, ?_, fun r lt => ?_, fun x => absurd x new, (if_pos (not_not.1 wide)).mpr ⟨thin.trans (decide_eq_false wide), rfl, pos⟩⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at u <;> rcases u with rfl | rfl <;> simp only [Veil.covers, lowRow, if_pos (not_not.1 wide)] at * <;> omega
  · refine T.one _ _ _ _ (fits t) (fits t') (follows t) (follows t') (alike ok kp cov (o t).1 (o t').1 (List.forall_mem_cons.2 ⟨(o t).2, List.forall_mem_singleton.2 (o t').2⟩)
      (fun i m x => have m := ok.play.1 ▸ dr ▸ m; (known t i m x).trans (known t' i m x).symm) (fun id m => let ⟨j, e⟩ := List.getElem?_of_mem m; (a j _ e).trans (b j _ e).symm)
      ((left_eq ok).2.2.1 ▸ parts_agree a b fun _ _ _ _ m => ?_) fun batch id f M s i r m x => ?_).1 rfl
    · rcases mem_items.1 m with ⟨_, _, _, e⟩ | ⟨m, -, e⟩; · cases e
      cases m <;> try cases e
      case send => have u := ok.late.residue e; exact (tossed t _ u).trans (tossed t' _ u).symm
      simp [itemsOf] at e; split_ifs at e <;> simp at e
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 x
      obtain ⟨-, -, -, -, -, -, -, load, g, -⟩ := kp.each w hw
      have M t := tossed t M (dr ▸ ((run t).did _ (sub m)).2.2.1)
      rw [(shut t).opened _ _ _ _ _ _ m, (shut t').opened _ _ _ _ _ _ m, M, M, (kept t w hw).1, (kept t' w hw).1]
      simp only [Rows.word, (kp.each w hw).2.2.2.2.1, Bool.false_eq_true, Rows.value, (if_pos batch).mp g, Nat.not_lt_zero, false_and, if_false, load (hidOf _ t) (hidOf _ t') rfl]
  · rcases mem_items.1 hx with ⟨u, hu, -, e⟩ | ⟨y, hy, e⟩; swap; · exact (fresh hy _ (key_news e) (kp.old.1 m)).elim
    cases e
    cases Option.mem_unique hw (T.kept _ _ (fits t) (follows t) u hu); cases Option.mem_unique hw' (T.kept _ _ (fits t') (follows t') _ hu)
    exact ⟨rfl, (kp.each _ hu).2.2.2.2.2.2.2.1 _ _ rfl⟩
end Readable.Direct.Rig
