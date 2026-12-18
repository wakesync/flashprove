-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Rules.lean. -/
import KL.ExactSets
import KL.DiagonalsRule
import KL.ShortRules
import KL.ThirdRules
import KL.HalfRule
import KL.RoomRules
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {G : Ground p} {σ σ' : Leaves (ZMod p)} {ρ ρ' : Coins (ZMod p)} {now : ℕ}
theorem Debt.congr (d : Debt) (h : ∀ i ∈ d.ids, σ i = σ' i) : d.Holds G σ ↔ d.Holds G σ' := by
  cases d
  case «over» o => exact o.congr h
  case late q o => exact o.late_congr h
  case third o => exact o.third_congr h
  case ranged r => exact forall₂_congr fun e _ => r.congr h e
  case follows => exact forall₃_congr fun _ _ _ => imp_congr_left (forall₂_congr fun q a => by rw [h _ (List.mem_map_of_mem a)])
  case single _ outer => rw [Holds, Holds, listed_congr (outer := outer) h]
  all_goals simp only [Debt.ids, Word.ids, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map] at h
  case counted => simp only [Debt.Holds, h.1, h.2.1, bag_congr h.2.2]
  case countedRows => simp only [Debt.Holds, h.1, h.2.1, rowBag_congr h.2.2]
  case balance => simp only [Debt.Holds, bag_congr h.1, bag_congr h.2]
  all_goals simp only [Debt.Holds, Close.Holds, h]
theorem Props.congr (P : Props) (h : ∀ i ∈ P.ids, σ i = σ' i) : P.Holds G σ ρ now ↔ P.Holds G σ' ρ now :=
  and_congr (forall₂_congr fun c hc => c.holds_congr fun i hi => h i (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, hi⟩)))
    (forall₂_congr fun d hd => d.congr fun i hi => h i (List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd, hi⟩)))
theorem Props.holds_nameless {P : Props} (h : P.names = []) : P.Holds G σ ρ now ↔ P.Holds G σ 0 0 := by
  refine and_congr_left' (forall₂_congr fun c hc => ?_)
  have := (List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1 c hc)).2
  rw [Claim.holds_closed (by simp [this]), Claim.holds_closed (by simp [this])]
  exact forall₂_congr fun e _ => by rw [cube_sumT_congr (ρ' := 0) _ _ (fun _ _ => rfl) (by simp [this]) fun _ _ _ _ => rfl]
theorem Props.holds_reid (P : Props) (r : ℕ → ℕ) (h : σ (r wts) = σ wts) (hn : P.names = []) : (P.reid r).Holds G σ ρ now ↔ P.Holds G (σ ∘ r) ρ now := by
  simp only [Holds, reid, List.forall_mem_map, Claim.holds_reid]
  refine and_congr_right' (forall₂_congr fun d hd => ?_)
  cases d
  case ranged x => exact forall₂_congr fun e _ => x.met_reid r e
  case follows => exact forall₃_congr fun _ _ _ => imp_congr_left List.forall_mem_map
  case late q o => exact o.late_reid q r (List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 hn).2 _ hd)).2
  case third log o => exact o.third_reid log r (List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 hn).2 _ hd)).2
  case «over» o => exact o.holds_reid r (List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 hn).2 _ hd)).2
  all_goals first | rfl | simp only [Debt.reid, Debt.Holds, comp_apply, h, bag_reid, rowBag_reid, listed_reid]
theorem Props.Holds.sub {P Q : Props} (h : Q.Holds G σ ρ now) (hs : P.sub Q) : P.Holds G σ ρ now :=
  ⟨fun c hc => h.1 c (hs.1 hc), fun d hd => h.2 d (hs.2 hd)⟩
theorem Props.holds_add {P Q : Props} : (P.add Q).Holds G σ ρ now ↔ P.Holds G σ ρ now ∧ Q.Holds G σ ρ now := by
  simp only [Holds, add, List.forall_mem_append, and_and_and_comm]
theorem Props.Holds.without {P Q : Props} (h : (P.without Q).Holds G σ ρ now) (hq : Q.Holds G σ ρ now) : P.Holds G σ ρ now := by
  refine ⟨fun c hc => by_contra fun no => no (h.1 c (List.mem_filter.2 ⟨hc, decide_eq_true ⟨fun x => no (hq.1 c x), fun x => no ?_⟩⟩)),
    fun d hd => by_contra fun no => no (h.2 d (List.mem_filter.2 ⟨hd, decide_eq_true fun x => no (hq.2 d x)⟩))⟩
  obtain ⟨ks, ts⟩ := c
  obtain rfl : ts = [] := x
  exact holds_nil ks
theorem Table.rule_sub {t : Table} {rule} (h : rule ∈ t.rules) : rule ⊆ t.terms := fun _ hu => List.mem_append_left _ (List.mem_flatten.2 ⟨_, h, hu⟩)
theorem Table.whole_sub {t : Table} {w} (h : w ∈ t.wholes) : w.1 ⊆ t.terms := fun _ hu => List.mem_append_right _ (List.mem_flatMap.2 ⟨_, h, hu⟩)
theorem Table.ref_congr (t : Table) (h : ∀ i ∈ ids t.terms, i ∉ t.T :: t.inner → σ i = σ' i) : t.ref σ = t.ref σ' := by
  have key {σ σ' : Leaves (ZMod p)} (h : ∀ i ∈ ids t.terms, i ∉ t.T :: t.inner → σ i = σ' i) {x i} : t.meets σ x i → t.meets σ' x i := fun ⟨τ, a, b, c⟩ => by
    have key (e) {ts} (hs : ts ⊆ t.terms) : sumT (fun j => if j ∈ t.T :: t.inner then τ j else σ' j) e ts 0 = sumT τ e ts 0 :=
      sumT_congr _ (fun i hi => by
        obtain ⟨u, hu, hi⟩ := mem_ids.1 hi
        split
        · rfl
        · rw [b i ‹_›, h i (mem_ids.2 ⟨u, hs hu, hi⟩) ‹_›]) (fun _ _ => rfl) fun _ _ _ _ => rfl
    exact ⟨_, (if_pos (by simp)).trans a, fun j hj => if_neg hj, fun e he hp =>
      ⟨fun r hr => (key e (rule_sub hr)).trans ((c e he hp).1 r hr), fun w hw => key e (whole_sub hw) ▸ (c e he hp).2 w hw⟩⟩
  have : t.meets σ = t.meets σ' := funext₂ fun x i => propext ⟨key h, key fun i a b => (h i a b).symm⟩
  rw [ref, ref, this]
theorem Props.world_congr (P : Props) {inner} (h : ∀ i ∈ P.ids.filter (· ∉ inner), σ i = σ' i) : P.world G σ inner = P.world G σ' inner :=
  congrArg Classical.epsilon (funext fun τ => propext (and_congr_left' (forall₃_congr fun i a b => by rw [h i (List.mem_filter.2 ⟨a, decide_eq_true b⟩)])))
theorem Fact.congr (f : Fact) (h : ∀ i ∈ f.ids, σ i = σ' i) (hk : ∀ k ∈ f.names, ρ k = ρ' k) : f.Says G σ ρ ↔ f.Says G σ' ρ' := by
  cases f
  case luck l => exact l.congr h
  case tossed => exact exists_congr fun _ => forall₂_congr fun q a => by rw [h _ (List.mem_map_of_mem a)]
  case implies => exact forall₃_congr fun _ _ _ => imp_congr_left (forall₂_congr fun i a => by rw [h i a])
  case corners H => exact H.drawn_congr h hk
  case sampled H _ _ _ => exact H.round_congr h hk
  case is id g => rw [Says, Says, h id (.head _), g.congr fun i a => h i (.tail _ a)]
  case forced id P _ _ _ => rw [Says, Says, h id (.head _), P.world_congr fun i a => h i (.tail _ a)]
  all_goals simp only [Fact.ids, Fact.names, Word.ids, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap] at h hk
  case isRef t => rw [Says, Says, h.1, t.ref_congr fun i hi b => h.2 i (List.mem_filter.2 ⟨hi, decide_eq_true b⟩)]
  case isNear X n => rw [Says, Says, Near.val, Near.val, h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  case groups c parts g =>
    simp only [Says, Close.Holds, h.1, h.2.1]
    exact imp_congr_left (forall₃_congr fun j q hq => by rw [h.2.2 q (List.mem_of_getElem? hq)])
  case spots all => exact imp_congr (forall₂_congr fun q hq => by simp only [h q hq]) (forall₂_congr fun q hq => by simp only [Close.Holds, h q hq])
  case sets => exact forall₂_congr fun l _ => imp_congr (forall₂_congr fun s a => by rw [(h s a).2.2.1]) (setsF_congr fun s a => by simp only [h s a, bag_congr (h s a).2.2.2, and_self])
  case rowSets => exact forall₂_congr fun l _ => imp_congr (forall₂_congr fun s a => by rw [(h s a).2.1]) (rowsF_congr fun s a => by simp only [h s a, hk s a, rowBag_congr (h s a).2.2, and_self])
  case laps done todo => rw [Says, Says, h.1, List.map_congr_left (l := todo) (f := Prod.map id σ) (g := Prod.map id σ') fun q a => Prod.ext rfl (h.2.1 q a),
      List.map_congr_left (l := done) (g := (·.on σ' ρ')) fun d a => by simp only [Lain.on, h.2.2 d a, hk d a]]
  case isCount => simp only [Says, h.1, h.2.1, countsF_congr h.2.2]
  all_goals simp only [Says, Debt.Holds, h, hk]

namespace RulesKit
variable {book : Book} {data : Leaves (ZMod p)} {facts : List Fact}
theorem law_sound (one : book.OneSetting G data) (based : book.Based G σ data) {L ps} : Sound G σ ρ now ((Rule.law L ps).apply book facts) :=
  sound_when fun ⟨h1, h2, h3⟩ => by
    have h4 : L.needs.names = [] ∧ L.gives.names = [] := by simpa only [Props.names, Props.add, List.flatMap_append, List.append_eq_nil_iff, and_and_and_comm] using h2
    have h5 := congrArg σ (h3 wts (by simp))
    rw [Props.holds_reid _ _ h5 h4.1, Props.holds_reid _ _ h5 h4.2, Props.holds_nameless h4.1, Props.holds_nameless h4.2]
    exact (one _ fun i hi => by rw [comp_apply, h3 i (by simp [hi]), based.2 i hi]).2 L h1
theorem lookup_of {l : List (ℕ × ℕ)} (n : (l.map (·.1)).Nodup) {a b} (m : (a, b) ∈ l) : l.lookup a = some b := by
  induction l with
  | nil => cases m
  | cons q l ih =>
    rw [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.1 m with rfl | m; · simp
    rw [List.lookup_cons, show (a == q.1) = false from beq_false_of_ne fun e => n.1 (e ▸ List.mem_map_of_mem (f := (·.1)) m)]; exact ih n.2 m
theorem forcedIs_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) (one : book.OneSetting G data) (based : book.Based G σ data) {id P out vs ps os twin L} : Sound G σ ρ now ((Rule.forcedIs id P out vs ps os twin L).apply book facts) :=
  sound_when fun ⟨h1, h2, ⟨h3, hP, nm⟩, base, ⟨n1, n2, w, i1, o1⟩, old, free, sub⟩ met => by
    have h4 : L.needs.names = [] ∧ L.gives.names = [] := by simpa only [Props.names, Props.add, List.flatMap_append, List.append_eq_nil_iff, and_and_and_comm] using h3
    have pw := congrArg σ (base wts (.head _)).2.1
    rw [Props.holds_reid _ _ pw hP, Props.holds_nameless hP] at met
    have t := Classical.epsilon_spec (p := fun τ => (∀ i ∈ P.ids, i ∉ twin.map (·.1) → τ i = σ i) ∧ P.Holds G τ 0 0) ⟨_, fun i a b => congrArg σ ((old i (.tail _ a)).2 b), met⟩
    have said : σ id = clip (tops vs) (P.world G σ (twin.map (·.1)) out) := hf _ h1
    change (∀ i ∈ P.ids, i ∉ twin.map (·.1) → P.world G σ (twin.map (·.1)) i = σ i) ∧ P.Holds G (P.world G σ (twin.map (·.1))) 0 0 at t
    generalize P.world G σ (twin.map (·.1)) = τ at t said
    let σ' : Leaves (ZMod p) := fun j => ((twin.map Prod.swap).lookup j).elim (σ (reidBy ps j)) τ
    have off (j) (h : j ∉ twin.map (·.2)) : σ' j = σ (reidBy ps j) := by
      simp only [σ']; rw [List.lookup_eq_none_iff.2 (List.forall_mem_map.2 fun q m => bne_iff_ne.2 fun e => h (List.mem_map.2 ⟨q, m, e.symm⟩))]; rfl
    have at' (k) (h : k ∈ twin.map (·.1)) : σ' (reidBy twin k) = τ k := by
      obtain ⟨q, m, rfl⟩ := List.mem_map.1 h
      simp only [σ', reidBy, lookup_of n1 m, Option.getD_some]; rw [lookup_of (by simpa [Function.comp_def] using n2) (List.mem_map_of_mem (f := Prod.swap) m)]; rfl
    have stay (k) (h : k ∉ twin.map (·.1)) : reidBy twin k = k := by rw [reidBy, List.lookup_eq_none_iff.2 fun q m => bne_iff_ne.2 fun e => h (List.mem_map.2 ⟨q, m, e.symm⟩)]; rfl
    have ow := congrArg σ' (base wts (.head _)).1
    have all : ((P.add (P.reid (reidBy twin))).add ⟨[same id (reidBy twin out) vs], []⟩).Holds G σ' 0 0 := Props.holds_add.2 ⟨Props.holds_add.2 ⟨(P.congr fun i a => off i (old i (.tail _ a)).1).2 met,
      (Props.holds_reid _ _ (congrArg σ' (stay _ w)) hP).2 ((P.congr fun i a => by
        by_cases c : i ∈ twin.map (·.1); exacts [at' i c, by rw [comp_apply, stay i c, off i (old i (.tail _ a)).1, (old i (.tail _ a)).2 c, t.1 i a c]]).2 t.2)⟩,
      List.forall_mem_singleton.2 (holds_same.2 fun e he => by rw [at' _ o1, off _ (old _ (.head _)).1, (old _ (.head _)).2 i1, said, clip_inside (In.env he _)]), nofun⟩
    have got := (one (σ' ∘ reidBy os) fun i hi => by rw [comp_apply, (base i (.tail _ hi)).1, off i (base i (.tail _ hi)).2.2, (base i (.tail _ hi)).2.1, based.2 i hi]).2 L h2 ((Props.holds_reid _ _ ow h4.1).1 (all.sub sub))
    rw [Props.holds_reid _ _ pw nm, Props.holds_nameless nm]
    exact (Props.congr _ fun i a => (off i (free i a)).symm).2 ((Props.holds_reid _ _ ow h4.2).2 got)
theorem turn_sound {a b js u v} : Sound G σ ρ now ((Rule.turn a b js u v).apply book facts) :=
  sound_when fun h2 => by
    props
    intro h i hi
    have h := all_app h2 (P := fun i l => σ a (i ++ l) = σ b (i ++ l.reverse)) (fun e he => by simpa using holds_leaf h he) i hi
    simp only [bag_prod, List.map_singleton, List.prod_singleton]
    rw [show prodBox [v.top, u.top] _ = _ from prodBox_congr h]
    simpa [prodBox_cons, prodBox_nil, tops] using prod_comm
theorem horner_sound {all T R R₀ j k as} : Sound G σ ρ now ((Rule.horner all T R R₀ j k as).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    simp only [Props.Holds, List.forall_mem_append, List.forall_mem_flatMap, Joined.claims, List.tail_cons, List.take]
    props
    intro sets top step last even l hl
    have pow s (m : s ∈ all) := all_app (h2 s m) (P := fun i x => σ s.1.N (i ++ x) = σ s.2 (i ++ x) ^ 2 ^ x.headD 0) (fun e he => by
      obtain ⟨⟨P, N, b⟩, Q⟩ := sets s m
      have P : σ s.1.P [e j, e k, e s.1.v] = σ s.1.D [e j, e s.1.v] ^ 2 ^ e k := by
        refine (holds_leaf P he).trans ?_
        simp [sumT, Term.val, sumOver, Head.val, comp_def, show ∀ n (f : ℕ → ZMod p), ((List.range n).map f).sum = ∑ i ∈ range n, f i from fun _ _ => rfl, he.lt k]
      rw [← List.map_append, holds_leaf N he, holds_leaf Q he]
      rcases holds_bits.1 b e he with b | b <;> simp at b <;> simp [b, P]) l hl
    replace step := all_app h1 (P := fun i x => σ R (i ++ x) = σ R (i ++ [x.headD 0 + 1]) ^ 2 * σ T (i ++ x)) (fun e he => by simpa [sq, mul_assoc, add_comm, comp_def] using holds_leaf step he) l hl
    obtain ⟨e, he, rfl, -⟩ := In.exists_env (List.nodup_append.1 h1).1 hl ok_zero
    have up n (le : n ≤ k.top + 1) : σ R₀ ((j :: as).map e) = σ R ((j :: as).map e ++ [n]) ^ 2 ^ n * ∏ i ∈ range n, σ T ((j :: as).map e ++ [i]) ^ 2 ^ i := by
      induction n with
      | zero => simpa [comp_def] using holds_leaf last he
      | succ n ih => rw [ih (by omega), step [n] (In.single (by omega)), prod_range_succ, List.headD_cons]; ring
    have top : σ R ((j :: as).map e ++ [k.top + 1]) = 1 := by simpa [comp_def] using holds_equal.1 top e he ρ (.refl _ _)
    simp only [bag_prod, List.map_map, comp_def, List.map_singleton, List.prod_singleton, prodBox_nil, List.append_nil] at even ⊢
    rw [up _ le_rfl, top, one_pow, one_mul, List.map_congr_left fun (s : Joined × ℕ) m => show prodBox [k.top, s.1.v.top] _ = _ from prodBox_congr (pow s m),
      ← prod_congr rfl fun i hi => congrArg (· ^ 2 ^ i) (even _ (by rw [tops, List.map_append]; exact List.rel_append hl (In.single (Nat.le_of_lt_succ (mem_range.1 hi)))))]
    clear * -; induction all <;> simp_all [tops, prodBox_cons, prodBox_nil, mul_pow, prod_mul_distrib, prod_pow]
theorem pickPower_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {M y a x d q} : Sound G σ ρ now ((Rule.pickPower M y a x d q).apply book facts) :=
  sound_when fun ⟨h1, h2, h3⟩ => by
    props
    refine fun hc => holds_equal.2 fun e he r hr => ?_
    obtain ⟨i, hi, h⟩ := hf _ h1 _ (he.lt d)
    have := (holds_picked List.not_mem_nil).1 hc e he r hr
    simp [val_bound, leaf, Head.val, h2, h, hi, x.val_update h3] at this ⊢; rw [this]
theorem granted_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) (one : book.OneSetting G data) (based : book.Based G σ data) {src gs L ps} : Sound G σ ρ now ((Rule.granted src gs L ps).apply book facts) :=
  sound_when fun ⟨h1, h2, h3⟩ => by
    replace h1 : (Fact.implies src gs L).Says G σ ρ := h1.elim (hf _) fun k τ r n a b c =>
      ⟨((one σ based.2).2 _ k.2 ⟨nofun, nofun⟩).2 _ (.head _) τ r n (List.forall_mem_map.2 a) b c.1, k.1 ▸ nofun⟩
    split; · exact h1 σ ρ now (fun _ _ => rfl) fun g a => hf _ (h2 g a)
    obtain ⟨rfl, h2, h3⟩ := h3 ‹_›
    have h4 : L.needs.names = [] ∧ L.gives.names = [] := by simpa only [Props.names, Props.add, List.flatMap_append, List.append_eq_nil_iff, and_and_and_comm] using h2
    have h5 := congrArg σ (h3 wts (by simp))
    rw [Props.holds_reid _ _ h5 h4.1, Props.holds_reid _ _ h5 h4.2]
    exact h1 _ ρ now (fun i hi => by rw [comp_apply, h3 i (by simp [hi])]) nofun
theorem refBits_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {t q} : Sound G σ ρ now ((Rule.refBits t q).apply book facts) :=
  sound_when fun ⟨h1, h2, h3, h4⟩ _ => by
    props
    refine holds_bits.2 fun e he => ?_
    rw [show σ t.T = _ from hf _ h1, Table.ref, ← h4, ← tops_cons, clip_inside (In.env he _)]
    split_ifs with h
    · obtain ⟨τ, a, -, c⟩ := h.choose_spec
      rw [← a]
      rw [List.nodup_append] at h3
      obtain ⟨k, hk, e1⟩ := flat_onto (shape := tops t.ps) (i := e q) (by have := volume_pos (tops t.ps); have := he q; unfold Table.top at h4; omega)
      obtain ⟨e', he', rfl, same⟩ := In.exists_env h3.1 hk he
      rw [← val_radix] at e1
      have : t.rows.map e' = t.rows.map e := List.map_congr_left fun v hv => same v fun x => h3.2.2 v x v hv rfl
      simpa [add_neg_eq_zero, mul_left_eq_self₀, or_comm, e1, this] using (c e' he' e1).1 _ h2
    · exact .inl rfl
theorem sum_one {n i : ℕ} (hi : i < n) {m : ℕ → ZMod p} (hm : ∀ j < n, m j = if j = i then 1 else 0) (f : ℕ → ZMod p) : ∑ j ∈ range n, m j * f j = f i := by
  rw [sum_congr rfl fun j a => by rw [hm j (mem_range.1 a)]]; simp [hi]
theorem oneEach_hot {M d q q'} (ok : q'.top = q.top ∧ [d, q, q'].Nodup) (h : (oneEach M d q q').Holds G σ ρ now) {e} (he : Ok e) :
    ∃ i < q.top + 1, ∀ j < q.top + 1, σ M [e d, j] = if j = i then 1 else 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at ok
  obtain ⟨top, ⟨a, b⟩, c, -⟩ := ok
  have total := h.1 _ (.tail _ (.head _)) e he ρ (.refl _ _)
  have two i (hi : i < q.top + 1) j (hj : j < q.top + 1) : σ M [e d, i] * σ M [e d, j] = if i = j then σ M [e d, i] else 0 := by
    have := h.1 _ (.head _) _ ((he.update (v := q) (Nat.le_of_lt_succ hi)).update (v := q') (top ▸ Nat.le_of_lt_succ hj)) ρ (.refl _ _)
    split <;> rename_i g <;> simpa [a, b, c, g, add_neg_eq_zero] using this
  obtain ⟨i, hi, ne⟩ := exists_ne_zero_of_sum_ne_zero (s := range (q.top + 1)) (f := fun j => σ M [e d, j]) fun x => by simp [val_bound, a, x] at total
  refine ⟨i, mem_range.1 hi, fun j hj => mul_left_cancel₀ ne ?_⟩
  rw [two i (mem_range.1 hi) j hj]; simp [eq_comm]
theorem setting_core (hf : ∀ f ∈ facts, f.Says G σ ρ) (one : book.OneSetting G data) (based : book.Based G σ data) {t : Table} {m : Head} {C d q} {hs : List (ℕ × List Var)} {more}
    (h1 : .isRef t ∈ facts) (h2 : t ∈ book.tables) (h3 : names t.terms = []) (h6 : (d :: q :: t.rows).Nodup) (apart : (d :: t.ps).Nodup) (top : q.top = t.top) (h7 : hs.length = t.wholes.length)
    (h8 : t.rests.names = []) (h9 : ∀ u ∈ t.terms, (∀ v ∈ t.ps, v ∉ u.bound) ∧ d ∉ u.bound ∧ d ∉ u.vars ∧ ∀ f ∈ u.fs, ∀ i ∈ t.T :: t.inner, f.1 ≠ .power i)
    (pick : ∀ e, Ok e → ∃ i < q.top + 1, ∀ (r : Coins (ZMod p)), ∀ j < q.top + 1, m.val σ r [e d, j] = if j = i then 1 else 0) :
    (t.rests.add ⟨(t.rules.map fun rule => ⟨[], t.copied (m, [var d, radix t.ps]) ((t.T, C) :: more) d rule⟩) ++
      hs.zipWith (fun h w => equal (leaf h.1 h.2) (t.copied (m, [var d, radix t.ps]) ((t.T, C) :: more) d w.1)) t.wholes,
      hs.zipWith (fun h w => .within h.1 (tops h.2) w.2.1 w.2.2) t.wholes⟩).Holds G σ ρ now → Props.Holds G σ ρ now ⟨[picked C (m, [var d, var q]) t.T d q t.rows], []⟩ := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at h6
    rw [Props.holds_add, Props.holds_nameless h8]
    intro ⟨rests, hc, hw⟩
    props
    refine (holds_picked h6.2.1).2 fun e he r _ => ?_
    obtain ⟨i, hi, hot⟩ := pick e he
    have meets : t.meets σ (fun l => σ C (e d :: l.tail)) i := by
      refine ⟨fun j => if j ∈ t.T :: t.inner then fun l => σ (reidBy ((t.T, C) :: more) j) (e d :: l.tail) else σ j, by simp [reidBy], fun j hj => if_neg hj, fun e' he' hp => ?_⟩
      have val {rule} (hs : rule ⊆ t.terms) := copied_val (σ := σ) (ρ := ρ) (hd := m) (C := (t.T, C) :: more) (n := e d) (rule := rule) he' (he d) apart
        (List.flatMap_eq_nil_iff.2 fun u hu => List.flatMap_eq_nil_iff.1 h3 u (hs hu)) (fun j a => hp ▸ hot ρ j (by have := volume_pos (tops t.ps); unfold Table.top at top; omega)) fun u hu => h9 u (hs hu)
      have ok := he'.update (he d)
      refine ⟨fun rule hr => (val (Table.rule_sub hr)).symm.trans (hc _ (List.mem_append_left _ (List.mem_map_of_mem hr)) _ ok ρ (.refl _ _)), fun w hw' => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw'
      have mem {α : Type} (f : _ → _ → α) : f hs[j] t.wholes[j] ∈ hs.zipWith f t.wholes :=
        List.mem_iff_getElem.2 ⟨j, by simp [h7, hj], List.getElem_zipWith ..⟩
      rw [← val (Table.whole_sub hw'), ← holds_leaf (hc _ (List.mem_append_right _ (mem _))) ok]
      exact hw _ (mem _) _ (In.env ok _)
    have ex : ∃ x, t.meets σ x i := ⟨_, meets⟩
    have hl := In.env he t.rows
    rw [sum_one hi (fun j a => by simpa [h6.1.1] using hot r j a) fun j => σ t.T (j :: t.rows.map e), show σ t.T = _ from hf _ h1, Table.ref, ← top, clip_inside (.cons (Nat.le_of_lt_succ hi) hl)]
    exact ((one σ based.2).1 t h2 rests _ _ i (top ▸ Nat.le_of_lt_succ hi) meets ex.choose_spec _ hl).trans (by simp only [List.headD_cons, dif_pos ex])
theorem setting_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) (one : book.OneSetting G data) (based : book.Based G σ data) {t M C d q hs more} :
    Sound G σ ρ now ((Rule.setting t M C d q hs more).apply book facts) :=
  sound_when fun ⟨h1, h2, h3, h4, h5, ⟨h6, apart, top⟩, h7, h8, h9⟩ => setting_core hf one based h1 h2 h3 h6 apart top h7 h8 h9 fun e he => by
    cases M with
    | none => exact ⟨e d, Nat.lt_succ_of_le ((he d).trans (h4 rfl)), fun r j _ => by simp [eq_comm]⟩
    | some id => exact (hf _ (h5 id rfl) _ (he.lt d)).imp fun i hi => ⟨hi.1, fun r j _ => by simp [hi.2]⟩
theorem settingAt_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) (one : book.OneSetting G data) (based : book.Based G σ data) {t M C d q q' hs more} :
    Sound G σ ρ now ((Rule.settingAt t M C d q q' hs more).apply book facts) :=
  sound_when fun ⟨h1, h2, h3, h4, ⟨h6, apart, top⟩, h7, h8, h9⟩ h => have h := Props.holds_add.1 h
    setting_core hf one based h1 h2 h3 h6 apart top h7 h8 h9 (fun _ he => (oneEach_hot h4 h.1 he).imp fun _ a => ⟨a.1, fun _ => a.2⟩) h.2
theorem withinAt_sound {C M a d q q' rows lo hi} : Sound G σ ρ now ((Rule.withinAt C M a d q q' rows lo hi).apply book facts) :=
  sound_when fun ⟨h1, h2⟩ => by
    rw [Props.holds_add, and_imp]
    intro hot
    props
    refine fun hc ha => all_env (h2.sublist (by simp)) fun e he => ?_
    simp only [List.nodup_cons, List.mem_cons, not_or] at h2
    obtain ⟨i, hi, h⟩ := oneEach_hot h1 hot he
    rw [List.map_cons, (holds_picked h2.2.1).1 hc e he ρ (.refl _ _), sum_one hi (fun j b => by simp [h2.1.1, h j b]) fun j => σ a (j :: rows.map e)]
    exact ha _ (.cons (Nat.le_of_lt_succ hi) (In.env he rows))
end RulesKit
open RulesKit in
/-- Every rule gives true claims and debts from true ones. -/
theorem Rule.sound {book : Book} {data} {facts : List Fact} {r : Rule} {needs gives : Props} (h : r.apply book facts = some (needs, gives))
    (one : book.OneSetting G data) (based : book.Based G σ data) (hf : ∀ f ∈ facts, f.Says G σ ρ ∧ ∀ k ∈ f.names, k.1 < now)
    (hn : needs.Holds G σ ρ now) : gives.Holds G σ ρ now := by
  have hf := fun f h => (hf f h).1
  refine (?_ : Sound G σ ρ now (r.apply book facts)) _ _ h hn
  cases r
  case nothing => exact sound_some id
  case nearIs => exact nearIs_sound hf
  case nearExact => exact nearExact_sound hf
  case witness => exact witness_sound
  case closeImage => exact closeImage_sound
  case unique => exact unique_sound hf
  case byGroups => exact byGroups_sound hf
  case bySpots => exact bySpots_sound hf
  case setting => exact setting_sound hf one based
  case refBits => exact refBits_sound hf
  case memberBy => exact memberBy_sound based.1
  case unmix => exact unmix_sound hf
  case unlap => exact unlap_sound hf based.1
  case zeroMember => exact zeroMember_sound
  case valueMember => exact valueMember_sound hf
  case valueExact => exact valueExact_sound hf based.1
  case goodJoin => exact goodJoin_sound
  case formatBy => exact formatBy_sound hf
  case bitWithin => exact bitWithin_sound
  case withinBy => exact withinBy_sound
  case withinPick => exact withinPick_sound hf
  case bySubsets => exact bySubsets_sound hf
  case byDiagonals => exact byDiagonals_sound hf
  case tallyBits => exact tallyBits_sound
  case tallyWithin => exact tallyWithin_sound
  case zeroBySum => exact zeroBySum_sound
  case law => exact law_sound one based
  case forcedIs => exact forcedIs_sound hf one based
  case hot => exact hot_sound hf
  case binaryBits => exact binaryBits_sound hf
  case spell => exact spell_sound hf
  case fits => exact fits_sound hf
  case withinFlat => exact withinFlat_sound
  case runs => exact runs_sound hf
  case bySets => exact bySets_sound hf
  case countedAmong => exact countedAmong_sound
  case count => exact count_sound hf
  case amongFlat => exact amongFlat_sound
  case amongWithin => exact amongWithin_sound
  case level => exact level_sound
  case pair => exact pair_sound
  case cut => exact cut_sound
  case regroup => exact regroup_sound
  case root => exact root_sound
  case withinBits => exact withinBits_sound
  case bitsAt => exact bitsAt_sound hf
  case byRows => exact byRows_sound hf
  case rowsCounted => exact rowsCounted_sound
  case countRows => exact countRows_sound hf
  case rowsFlat => exact rowsFlat_sound
  case settingAt => exact settingAt_sound hf one based
  case withinAt => exact withinAt_sound
  case farBy => exact farBy_sound hf
  case farRows => exact farRows_sound
  case fitsSigns => exact fitsSigns_sound hf
  case uniqueBy => exact uniqueBy_sound
  case halved => exact halved_sound hf
  case spellAll => exact spellAll_sound hf
  case bySieve => exact bySieve_sound hf
  case byPowers => exact byPowers_sound hf
  case byLots => exact byLots_sound hf
  case closeAlong => exact closeAlong_sound
  case bitsBySum => exact bitsBySum_sound
  case lotIs => exact lotIs_sound hf
  case horner => exact horner_sound
  case turn => exact turn_sound
  case pickPower => exact pickPower_sound hf
  case granted => exact granted_sound hf one based
  case cross r => exact r.sound hf
  case exact q r => exact r.sound hf q
  case third log r => exact r.sound hf log
  case byMarked => exact byMarked_sound hf
  case markedBack => exact markedBack_sound hf
  case countWithin => exact countWithin_sound hf
  case labelled => exact labelled_sound
  case withinBoth => exact withinBoth_sound
  case amongRun => exact amongRun_sound
  case fewOnes => exact fewOnes_sound
end KL
