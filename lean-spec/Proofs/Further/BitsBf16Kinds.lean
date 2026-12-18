-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalMember

/-! In a frame of bf16 the committed model keeps the kinds of the member's sublayers. -/

set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false

namespace KL.Eval.Bf16
section
open Finset Dsl Dsl.Model
open KL.Bf16.Mix (Sizes)
open Says (Words)
def kindWord : Sublayer → String | .attention _ => "attention" | .mamba2 _ => "mamba2" | .latentMoE _ => "latent" | .mlp _ | .moe _ => "gated"
variable {ρ : String → Value} {model : Model} {F : Floats} {E : Ends} {i most : ℕ} (fit : Model.Fitting model F)
include fit
theorem backKinds (pool : most = F.latent) (x : Option Sublayer) (h : ∀ y ∈ x, (i < F.Z.layers ∧ y.InBounds E most) ∧ ∃ f, [f] ∈ F.halves true i ∧ Admits ρ f y.written) :
    ∃ s, Back F E i (x = none) s ∧ x.elim (∀ D, (s.block 1).sublayer.Idle D) fun y => (∀ T D X t d, y.apply T D X t d = (s.block 1).sublayer.apply T D X t d) ∧ kindWord y = kindWord (s.block 1).sublayer := by
  obtain ⟨⟨-, -, some⟩, -, -, -, ⟨one, le, -⟩, -⟩ := limited fit; have tidy := fit.tidy.2; change 0 < (sizesOf F).chosen at one; change (sizesOf F).chosen ≤ (sizesOf F).pool at le
  let seat (b G L) : Seat := ⟨E.norm, E.norm, true, b, blankA, blankM (sizesOf F), G, L, 0⟩
  let L := blankL (sizesOf F) (min (max (F.Z.pinAt i 2) 1) (sizesOf F).chosen); let G := blankG (F.Z.pinAt i 0 = 1)
  have l : (L.InBounds E.d_model (sizesOf F).pool ∧ L.experts ≤ (sizesOf F).pool ∧ L.hidden ≤ (sizesOf F).picked ∧ L.shared_hidden ≤ (sizesOf F).shared ∧ L.latent = (sizesOf F).latent) ∧ L.top_k ≤ (sizesOf F).chosen :=
    ⟨⟨blankL_ok (by omega), (min_le_right ..).trans le, Nat.zero_le _, Nat.zero_le _, rfl⟩, min_le_right ..⟩
  have p (hi : i < F.Z.layers) (m : F.mix.isSome) : F.Z.pinAt i 2 ≤ L.top_k ∧ (0 < F.Z.pinAt i 3 → L.top_k ≤ F.Z.pinAt i 3) := by
    obtain ⟨S, e⟩ := Option.isSome_iff_exists.1 m; obtain ⟨-, -, -, a, b⟩ := tidy i hi; have := a S e; simp only [L, blankL, sizesOf, e, Option.getD_some]; omega
  have g : (G.InBounds E.d_model ∧ G.experts ≤ F.Z.experts) ∧ (if F.Z.hidden i = 0 then G.hidden ≤ F.Z.neurons ∧ G.shared.hidden ≤ F.Z.neurons else G.hidden = 0 ∧ G.shared.hidden ≤ F.Z.hidden i) ∧
      (F.Z.routers → G.normalize → G.router = 0) ∧ (i < F.Z.layers → F.Z.pinAt i 0 < 2 → F.Z.hidden i = 0 ∧ G.normalize.toNat = F.Z.pinAt i 0) :=
    ⟨⟨blankG_ok, some⟩, by simp [G, blankG], fun _ _ => rfl, fun hi a => ⟨(tidy i hi).1 a, by simp only [G, blankG]; generalize F.Z.pinAt i 0 = k at *; interval_cases k <;> rfl⟩⟩
  rcases x with _ | y
  · refine ⟨seat (!F.has i 3) G L, ⟨g, l, by split <;> exact ⟨rfl, rfl⟩, by cases F.has i 3 <;> simp [seat], p⟩, fun D Y t d m => ?_⟩
    cases F.has i 3; exacts [MoE.idle one_pos (fun _ _ => ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩) d m, LatentMoE.idle (fun _ _ => rfl) nofun]
  obtain ⟨⟨hi, bounds⟩, f, m, a⟩ := h y rfl; have pin := (tidy i hi).1
  have dense {n r} (hs : F.has i 2) (a : Admits ρ (Floats.gated true n) y.written) (k : if F.Z.hidden i = 0 then n = 2 * r ∧ r = F.Z.neurons ∧ F.Z.pinAt i 0 ≠ 0 else n = r ∧ r = F.Z.hidden i) :
      ∃ s, Back F E i (Option.some y = none) s ∧ (∀ T D X t d, y.apply T D X t d = (s.block 1).sublayer.apply T D X t d) ∧ kindWord y = kindWord (s.block 1).sublayer := by
    obtain ⟨M, rfl, u⟩ := is_gated a
    refine ⟨seat true (M.halves r) L, ⟨⟨⟨halves_ok bounds, some⟩, ?_, fun _ _ => rfl, fun _ z => ⟨pin z, ?_⟩⟩, l, ⟨rfl, rfl⟩, .inl hs, p⟩, fun _ _ _ _ _ => (M.halves_apply ..).symm, rfl⟩
    · simp only [seat, MLP.halves]; split_ifs at k ⊢ <;> omega
    · rw [if_pos (pin z)] at k; show 1 = _; omega
  have single {c} (hs : F.has i 2) (a : Admits ρ (F.single true c) y.written) (z : F.Z.hidden i = 0) (k : (F.Z.routers → ¬c) ∧ F.Z.pinAt i 0 ≠ (!c).toNat) :
      ∃ s, Back F E i (Option.some y = none) s ∧ (∀ T D X t d, y.apply T D X t d = (s.block 1).sublayer.apply T D X t d) ∧ kindWord y = kindWord (s.block 1).sublayer := by
    obtain ⟨M, rfl, u, rfl, v⟩ := is_single a
    exact ⟨seat true M L, ⟨⟨⟨bounds, u⟩, (if_pos z).mpr v, fun r n => absurd n (k.1 r), fun _ b => ⟨z, by have := k.2; revert this; dsimp only [seat]; cases M.normalize <;> simp <;> omega⟩⟩, l, ⟨rfl, rfl⟩, .inl hs, p⟩, fun _ _ _ _ _ => rfl, rfl⟩
  unfold Floats.halves at m; simp only [List.mem_append] at m; obtain (m | m) | m := m; rotate_left
  · split_ifs at m with hs; swap; · cases m
    obtain ⟨S, e, z⟩ := List.mem_map.1 m; cases z; obtain ⟨M, rfl, u, v, w⟩ := is_many a; replace e := Option.mem_toList.1 e
    exact ⟨seat false G M, ⟨g, by rw [sizesOf, e]; exact ⟨⟨(show most = S.pool by rw [pool, Floats.latent, if_pos ⟨i, hi, hs⟩, e]; rfl) ▸ bounds, u⟩, v⟩, ⟨rfl, rfl⟩, hs, fun _ _ => w⟩, fun _ _ _ _ _ => rfl, rfl⟩
  · split_ifs at m <;> simp at m
  by_cases hs : F.has i 2; swap; · rw [if_pos hs] at m; cases m
  rw [if_neg (· hs)] at m; by_cases z : F.Z.hidden i = 0; swap
  · rw [if_pos z] at m; cases List.mem_singleton.1 m; exact dense hs a ((if_neg z).mpr ⟨rfl, rfl⟩)
  rw [if_neg (· z)] at m; obtain m | m := List.mem_append.1 m <;> split_ifs at m with u v <;> simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at m
  exacts [dense hs (m ▸ a) ((if_pos z).mpr ⟨rfl, rfl, u⟩), m.elim (fun m => single (c := true) hs (m ▸ a) z ⟨(absurd · v), u⟩) fun m => dense hs (m ▸ a) ((if_pos z).mpr ⟨rfl, rfl, u⟩), single (c := false) hs (m ▸ a) z ⟨nofun, u⟩]
theorem placedKinds {l : List (List Block)} (inst : Network.Instantiates (S := scheme) ⟨E, l⟩ model) (pool : most = F.latent) (bounds : InBounds ⟨E, l⟩ F.Z.width most) : ∃ K s, Placed F E l K s ∧ ∀ i k, ∀ x ∈ (l.getD i [])[k]?, kindWord x.sublayer = kindWord ((s i).block k).sublayer := by
  obtain ⟨deep, σ, forms, ends, own⟩ := fit.laid inst; obtain ⟨⟨wide, some, -⟩, -, ⟨keys, small⟩, -⟩ := limited fit; obtain ⟨⟨thin, grouped, few, -⟩, -⟩ := fit.tidy
  generalize (Value.under σ <| model.laying ·) = ρ at *; obtain ⟨whole, bounds⟩ := bounds; dsimp only at whole bounds deep forms
  simp only [scheme, schemeWith, List.forall_mem_cons] at ends own
  simp only [Floats.fields, List.mem_cons, Prod.mk.injEq, String.reduceEq, false_and, true_and, or_false, false_or, List.not_mem_nil, forall_eq, IsEmpty.forall_iff, implies_true, and_true] at ends own
  obtain ⟨vocab, context, used, width, soft, last⟩ := ends
  replace vocab : E.vocab = F.vocab := by simpa [Floats.nat, admits_atom] using vocab
  replace context : E.context = F.context := by simpa [Floats.nat, admits_atom] using context
  have shape (i) (x : List Block) (m : x ∈ l[i]?) : i < F.Z.layers ∧ ∃ a ∈ F.mixers true F.Z.sources i, ∃ r ∈ F.halves true i, ItemsAdmit ρ (a :: r) (x.map (·.sublayer.written)) := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 m; obtain ⟨⟨f, m, y⟩, -⟩ := forms i hi; obtain ⟨a, p, m⟩ := List.mem_flatMap.1 m; obtain ⟨r, q, rfl⟩ := List.mem_map.1 m
    rw [Admits] at y; obtain ⟨_, ⟨⟩, y⟩ := y; exact ⟨hi.trans_le deep, a, p, r, q, y⟩
  obtain ⟨K, key, room⟩ : ∃ K ∈ F.keys, F.Z.groups → ∀ x ∈ l, ∀ b ∈ x.head?, ∀ H k, Heads b.sublayer.written H k → k ≤ K ∧ H / k * K ≤ F.Z.heads := by
    by_cases g : F.Z.groups; swap; · exact (List.exists_mem_of_ne_nil _ keys).imp fun _ m => ⟨m, (absurd · g)⟩
    refine (fit.keyed inst g fun x m (b : Block) u H k y => ?_).imp fun _ y => ⟨y.1, fun _ => y.2⟩
    obtain ⟨i, e⟩ := List.getElem?_of_mem m; obtain ⟨-, a, p, r, -, z⟩ := shape i x e; have n := ((bounds x m).2 b (List.mem_of_mem_head? u)).2
    rcases x with _ | ⟨_, x⟩ <;> cases u; rw [ItemsAdmit] at z; obtain ⟨_, _, ⟨⟩, z, -⟩ := z; change Heads b.sublayer.written H k at y
    obtain p | p := List.mem_append.1 p <;> split_ifs at p <;> try cases p
    swap; · obtain ⟨S, -, rfl⟩ := List.mem_map.1 p; obtain ⟨M, e, -⟩ := is_mamba z; rw [e] at y; cases y.1
    obtain ⟨_, _, _, _, rfl⟩ : ∃ p t s k, a = F.attention true F.Z.sources p t s k := by
      unfold Floats.attentions at p; dsimp only at p; split_ifs at p <;> simp only [List.mem_singleton, List.mem_map] at p <;> first | exact ⟨_, _, _, _, p⟩ | (obtain ⟨_, -, rfl⟩ := p; exact ⟨_, _, _, _, rfl⟩)
    obtain ⟨A, e, ⟨-, -, map⟩, -⟩ := is_attention z; rw [e] at y n; have := n.2.1; rw [map.1 g] at this
    obtain ⟨-, ⟨⟩, ⟨⟩⟩ := y; exact this.2
  have end' := norm_is (N := E.norm) (M := E.norm) (by simpa using last)
  have fits {N : RMSNorm} (b : N.InBounds E.d_model F.Z.width) (h) : N.Fits F.Z E := ⟨b, by have := norm_is (N := N) (M := E.norm) (List.forall_mem_cons.2 ⟨h, List.forall_mem_singleton.2 last⟩); split_ifs at this ⊢; exacts [this.1, this]⟩
  have each (i) : ∃ s : Seat, (Front F E K i s ∧ Back F E i ((l.getD i []).length ≤ 1) s ∧ s.first.Fits F.Z E ∧ s.second.Fits F.Z E) ∧ (l.getD i []).length ≤ 2 ∧ (∀ k, ∀ x ∈ (l.getD i [])[k]?, kindWord x.sublayer = kindWord (s.block k).sublayer) ∧ ∀ D, ∀ k < 2, (l.getD i [])[k]?.elim
      ((s.block k).sublayer.Idle D ∧ (k = 0 → (s.block k).norm = E.norm)) fun x => x.norm = (s.block k).norm ∧ ∀ T X t d, x.sublayer.apply T D X t d = (s.block k).sublayer.apply T D X t d := by
    have z := fits whole.2.1 last; have weak {P Q s} (k : P → Q) (h : Back F E i P s) : Back F E i Q s := ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2.1; split_ifs at this ⊢; exacts [this.imp_right (.imp_right k), this], h.2.2.2.2⟩
    obtain ⟨t, b, v⟩ := back (ρ := ρ) (E := E) (i := i) fit pool none fun _ h => absurd h (Option.not_mem_none _)
    rw [List.getD_eq_getElem?_getD]; rcases e : l[i]? with _ | x
    · obtain ⟨s, a, u⟩ := front (ρ := ρ) (K := K) (i := i) (most := most) fit context none fun _ h => absurd h (Option.not_mem_none _)
      exact ⟨{ s with first := E.norm, second := E.norm, gated := t.gated, G := t.G, L := t.L }, ⟨a, weak (fun _ => zero_le_one) b, z, z⟩, zero_le_two, fun _ _ m => absurd m (Option.not_mem_none _), fun D k _ => by interval_cases k; exacts [⟨u D, fun _ => rfl⟩, ⟨v D, (absurd · one_ne_zero)⟩]⟩
    obtain ⟨hi, f, p, r, q, y⟩ := shape i x e; have m := List.mem_of_getElem? e; obtain ⟨form, ok⟩ := bounds x m; have n (b) (k : b ∈ x) := fits (ok b k).1 (own x m b k)
    rcases x with _ | ⟨c, x⟩; · simp at form
    rw [ItemsAdmit] at y; obtain ⟨_, _, ⟨⟩, y, w⟩ := y
    obtain ⟨s, a, u⟩ := front fit context (.some c.sublayer) (by rintro _ ⟨⟩; exact ⟨⟨hi, (ok c (.head _)).2⟩, ⟨f, p, y⟩, fun A e g => room g _ m c rfl _ _ (e ▸ ⟨rfl, rfl, rfl⟩)⟩)
    replace u : c.sublayer = _ := u
    rcases x with _ | ⟨d, _ | _⟩; rotate_right; · simp at form
    · exact ⟨{ s with first := c.norm, second := E.norm, gated := t.gated, G := t.G, L := t.L }, ⟨a, weak (fun _ => le_rfl) b, n c (.head _), z⟩, one_le_two, fun | 0, _, m => Option.some.inj m ▸ congrArg kindWord u | _ + 1, _, m => absurd m (Option.not_mem_none _), fun D k _ => by interval_cases k; exacts [⟨rfl, fun _ _ _ _ => by rw [u]; rfl⟩, ⟨v D, (absurd · one_ne_zero)⟩]⟩
    rcases r with _ | ⟨g, _ | _⟩ <;> simp [ItemsAdmit] at w
    obtain ⟨t, b, v, v'⟩ := backKinds fit pool (.some d.sublayer) (by rintro _ ⟨⟩; exact ⟨⟨hi, (ok d (.tail _ (.head _))).2⟩, g, q, w⟩)
    exact ⟨{ s with first := c.norm, second := d.norm, gated := t.gated, G := t.G, L := t.L }, ⟨a, weak (absurd · (Option.some_ne_none _)) b, n c (.head _), n d (.tail _ (.head _))⟩, le_rfl, fun | 0, _, m => Option.some.inj m ▸ congrArg kindWord u | 1, _, m => Option.some.inj m ▸ v' | _ + 2, _, m => absurd m (Option.not_mem_none _), fun D k _ => by interval_cases k; exacts [⟨rfl, fun _ _ _ _ => by rw [u]; rfl⟩, ⟨rfl, fun T => v T D⟩]⟩
  choose s ok two kinds seated using each
  refine ⟨K, s, ⟨⟨⟨whole, fits whole.2.1 last⟩, ⟨wide, some⟩, fun g => ⟨(small K key).1, le_min (few (g.elim id grouped) K key) (small K key).2⟩, ⟨⟨?_, fun e => ⟨thin (.inl e), ((if_pos (thin (.inl e))).mp end').2 e⟩⟩, fun e => ?_, fun e => ?_⟩,
    fun i => let ⟨a, b, n⟩ := ok i; ⟨n, a.1, a.2.1, a.2.2.1, ⟨b.1.1, b.1.2.1, b.1.2.2.1, fun p q _ => (b.1.2.2.2 p q).2⟩, a.2.2.2.1, b.2.1, a.2.2.2.2.1, b.2.2.1⟩⟩, fun _ _ i => seated i _, ⟨⟨vocab, context⟩, ?_⟩, ⟨deep, fun m => by simpa using (bounds _ m).1, two⟩, fun i hi => ?_⟩, kinds⟩
  · unfold Floats.width at width; split at width; exacts [(le_max_left ..).trans (admits_size width).1, (by_contra fun y => ‹¬_› (thin (.inr y)) : _ = 0) ▸ Nat.zero_le _]
  · rw [if_neg e, vocab] at used; split_ifs at used <;> simp [Floats.nat, admits_atom] at used <;> omega
  · rwa [Floats.keys, if_neg (· (grouped e)), if_neg e] at key
  · revert soft; cases F.long <;> cases E.softmax <;> simp [admits_atom]
  · obtain ⟨⟨-, -, -, -, -, a⟩, ⟨-, -, -, b, c⟩, -⟩ := ok i
    refine ⟨(a hi).1, (a hi).2, b, fun n => ?_, c hi⟩; have := (a hi).2
    exact ⟨by_contra fun y => (lacks n).1 (if_neg y ▸ this :), by_contra fun y => (lacks n).2 ((if_neg y).mp b)⟩
end
open KL.Bf16.Mix (Sizes)
open KL.Ends KL.Bridge KL.Klv Says
open Spec (Tensors prime)
open KL.Bf16 (numbers)
def blockAt (N : Network scheme) (i k : ℕ) : Option Block := N.layers[i]?.bind (·[k]?)
def SameKinds (N N' : Network scheme) : Prop := ∀ i k : ℕ, ∀ b ∈ blockAt N i k, ∃ b' ∈ blockAt N' i k, kindWord b'.sublayer = kindWord b.sublayer
variable {G : Dsl.Floats} {X : KL.Bf16.Whole} {model : Dsl.Model} {E : Ends} {l K s} (p : Placed G E l K s) (kinds : ∀ i k, ∀ x ∈ (l.getD i [])[k]?, kindWord x.sublayer = kindWord ((s i).block k).sublayer) (z : X.Z = G.Z)
include p kinds z
theorem mixers_of {N' : Network scheme} (h : ∀ i < X.Z.layers, ∀ k < 2, k < (l.getD i []).length → ∃ b' ∈ blockAt N' i k, kindWord b'.sublayer = kindWord ((s i).block k).sublayer) : SameKinds ⟨E, l⟩ N' := fun i k b m => by
  obtain ⟨x, e, m⟩ := Option.bind_eq_some_iff.1 m; replace e : l[i]? = some x := e
  have y : (l.getD i [])[k]? = some b := by rw [List.getD_eq_getElem?_getD, e]; exact m
  have lt := (List.getElem?_eq_some_iff.1 y).1
  obtain ⟨b', u, q⟩ := h i (z ▸ (List.getElem?_eq_some_iff.1 e).1.trans_le p.deep.1) k (lt.trans_le (p.deep.2.2 i)) lt
  exact ⟨b', u, q.trans (kinds i k b y).symm⟩
omit p kinds z in
theorem strict_kinds {w far i n c a N} : kindWord (Sublayer.read n c a N (Strict.parts X w far i 0)) = "attention" ∧ kindWord (Sublayer.read n c a N (Strict.parts X w far i 1)) = "gated" := by
  refine ⟨rfl, ?_⟩; simp only [Strict.parts, one_ne_zero, if_false, Strict.halves, Floats.halves]; split_ifs <;> rfl
theorem plain_kinds {w far} (x : G.mix = none) : SameKinds ⟨E, l⟩ (read X far w) := mixers_of p kinds z fun i hi k lt _ => by
  have u := (p.layers i (z ▸ hi)).2.2.2.1 (x ▸ rfl)
  interval_cases k <;> simp [blockAt, read, network, Strict.program, Says.Floats.twoBlocks, Floats.shape, hi, Floats.block, List.range_succ, Function.comp_def, Seat.block, u]; exacts [strict_kinds.1, strict_kinds.2]
theorem mixed_kinds {S : Sizes} {w w'} (x : G.mix = some S) (same : ∀ q ∈ (S.laid X.Z).present X ++ (S.laid X.Z).sets, ∀ l, List.Forall₂ (· ≤ ·) l ((q.ixs ++ [Spec.Ix.num 3]).map Spec.Ix.top) → w' q.layer q.key l = w q.layer q.key l)
    (ok : S.ok X.Z X.B) (h : X.Shows (lay G.Z E K s) (s · |>.row) (X.sets ++ (S.core X.Z).sets) w) : SameKinds ⟨E, l⟩ (readMixed X S (S.filled X.Z w')) := mixers_of p kinds z fun i hi k lt long => by
  have hs (i k) : G.has i k = (X.Z.kind i).testBit k := by rw [Dsl.Floats.has, x, z]; rfl
  obtain ⟨-, one, two, -⟩ := p.layers i (z ▸ hi); simp only [hs] at one two
  rw [← z] at h; have name := Sizes.named (fun _ => ok) w' hi; have t := Fits.tenant (Z := X.Z) (E := E) (K := K) (s := s) i
  interval_cases k
  · have u : Blend.usual (S.filled X.Z w') i 0 ↔ (s i).attends := by
      by_cases c : ((S.tight X.Z).kind i).both 0; exacts [by rw [Blend.usual, both_same same h hi two_pos c, add_zero, t.1]; simp [bit], alone name.1 one c]
    cases e : (s i).attends <;> rw [e] at u <;>
      simp [blockAt, readMixed, network, Blend.program, Floats.shape, hi, Floats.block, Blend.parts, u, Function.comp_def, Seat.block, e] <;> first | rfl | exact strict_kinds.2
  have d : X.Z.hasGated i ∨ X.Z.hasMany i := by split_ifs at two; exacts [two.elim .inl fun y => absurd y.2 (by omega), .inr two]
  have gated : (if (s i).gated then X.Z.hasGated i else X.Z.hasMany i) = true := by split_ifs at two ⊢; exacts [two.elim id fun y => d.resolve_right y.1, two]
  have u : Blend.usual (S.filled X.Z w') i 1 ↔ (s i).gated := by
    by_cases c : ((S.tight X.Z).kind i).both 1; exacts [by rw [Blend.usual, both_same same h hi one_lt_two c, t.2]; simp [bit], alone (by have := name.2; rwa [if_pos d] at this) gated c]
  cases e : (s i).gated <;> rw [e] at u <;>
    simp [blockAt, readMixed, network, Blend.program, Floats.shape, hi, Floats.block, Blend.parts, u, d, Function.comp_def, Seat.block, e] <;> first | rfl | exact strict_kinds.2
omit p kinds z
theorem lays_kinds {spec : Dsl.Spec} {T : Papers} {L : Setup} {V three base Y} (one : spec.families = [model]) (walked : model.floats = .ok V) (key : L.lineup.bare.core = V.core) (blank : pairBlank T L = [])
    (fits : Says.fits L.lineup three (unshared T L) T.terms.toManner base Y) {P} (m : P ∈ pair T L) {N₀} (member : IsMember spec (.bf16 N₀)) : ∃ w, ((∀ i k l, 2 * |w i k l| < prime) ∧ P.branch.Format w) ∧
      ∀ w', P.branch.Format w' → (Shapes.of P.branch.once (setsOf T L)).Same w' w → ∃ N ∈ V.openedFloats w', (N.run spec.depth).Equivalent (eval spec (.bf16 N₀)) ∧ SameKinds N₀ N := by
  obtain ⟨G, fit, rfl⟩ := Dsl.Model.floats_ok walked; have whole := (facts fit).2.2.1.2.1
  obtain ⟨E, l⟩ := N₀
  obtain ⟨inst, bounds⟩ : Network.Instantiates (S := scheme) ⟨E, l⟩ model ∧ InBounds ⟨E, l⟩ G.Z.width G.latent := by
    obtain ⟨_, u, a, -, b⟩ := member; cases List.mem_singleton.1 (one ▸ u)
    exact ⟨a, by rw [← fit.sized.2.2.1, ← fit.sized.2.2.2]; exact b⟩
  obtain ⟨K, s, p, kinds⟩ := placedKinds fit inst rfl bounds
  have voc {b e} (h : b * e = G.vocab / 256) : 8 * b * e * 32 = G.vocab := by rw [mul_assoc 8, h]; omega
  have bound (b : G.Z.bound) := (lone ((plain_rows fit).2 b)).1
  have plain {X} (j : X ∈ framing T L) (z : X.Z = G.Z) (v : X.ends.vocabulary = G.vocab) (formed : Words.formed X.Z) (x : G.mix = none) : ∃ w, ((∀ i k l, 2 * |w i k l| < prime) ∧ P.branch.Format w) ∧
      ∀ w', P.branch.Format w' → (Shapes.of P.branch.once (setsOf T L)).Same w' w → ((read X G.long w').run spec.depth).Equivalent (eval spec (.bf16 ⟨E, l⟩)) ∧ SameKinds ⟨E, l⟩ (read X G.long w') := by
    obtain ⟨r, e, h⟩ := Bridge.framed blank (z ▸ bound) j; obtain ⟨w, a, b⟩ := (h P m).2 (p.fits.lawful z)
    exact ⟨w, a, fun w' F u => ⟨p.runs fit z v ((h P m).1 ▸ F) r formed (b w' u) (e ▸ .refl _) x, plain_kinds p kinds z x⟩⟩
  have mixed {X S a b u C} (U : L.lineup = .hybrid G.Z S a b u) (j : ⟨X, C⟩ ∈ L.lineup.blend (unshared T L) T.terms.toManner) (z : X.Z = G.Z) (v : X.ends.vocabulary = G.vocab) (formed : Words.formed X.Z) (x : G.mix = some S) (whole : S.ok G.Z X.B → ∀ w, (S.laid G.Z).Format X w → (S.core G.Z).Format X (S.filled G.Z w)) : ∃ w, ((∀ i k l, 2 * |w i k l| < prime) ∧ P.branch.Format w) ∧
      ∀ w', P.branch.Format w' → (Shapes.of P.branch.once (setsOf T L)).Same w' w → ((readMixed X S (S.filled G.Z w')).run spec.depth).Equivalent (eval spec (.bf16 ⟨E, l⟩)) ∧ SameKinds ⟨E, l⟩ (readMixed X S (S.filled G.Z w')) := by
    obtain ⟨⟨r, -, ok⟩, e, h⟩ := Bridge.blended blank (z ▸ bound) U j; have f := p.fits; rw [sizesOf, x, Option.getD_some] at f
    obtain ⟨w, a, b⟩ := (h P m).2 (f.lawful z) (f.mixed (mixed_facts fit x).2.1 fun i hi => (p.layers i hi).2.2.2.2 (x ▸ rfl))
    rw [← z] at e whole ⊢; exact ⟨w, a, fun w' F u => ⟨p.mixed fit z v (fun q y => u _ (List.mem_append_right _ (List.mem_map_of_mem (e ▸ y)))) (whole (z ▸ ok) _ (z ▸ (h P m).1 ▸ F)) r formed x (z ▸ ok) (by rwa [z]),
      mixed_kinds p kinds z x (fun q y => u _ (List.mem_append_right _ (List.mem_map_of_mem (e ▸ y)))) (z ▸ ok) (by rwa [z])⟩⟩
  unfold Dsl.Floats.lineup at key ⊢; have cards (y : L.lineup.spread = false) : (unshared T L).cards = 8 := if_neg (by simp [y])
  rcases y : G.long with _ | _ <;> rcases x : G.mix with _ | S <;> simp only [y, x, Option.elim, if_true, if_false, Bool.false_eq_true] at key ⊢ <;> rcases U : L.lineup <;> rw [U] at key fits <;>
    simp only [Lineup.bare, Lineup.stripped, Lineup.core, Lineup.computing, reduceCtorEq, Lineup.exact.injEq, Lineup.far.injEq, Lineup.hybrid.injEq] at key
  · obtain ⟨rfl, v, -⟩ := key; obtain ⟨-, -, -, -, ⟨-, formed⟩, -⟩ := of_decide_eq_true fits; replace v := voc v; rw [← cards (U ▸ rfl)] at v
    obtain ⟨w, a, b⟩ := plain (X := ⟨G.Z, unshared T L, _, _, _, T.terms.toManner, false⟩) (by rw [framing, U]; rfl) rfl (by exact v) formed x
    exact ⟨w, a, fun w' F u => ⟨_, (opened (K := ⟨0, 0, 0, 0, 0, 0, 0⟩) (P := { g := 0 }) (by rfl) (by exact v.trans (voc (mul_one _)).symm)).1, y ▸ b w' F u⟩⟩
  · obtain ⟨rfl, rfl, v, -⟩ := key; obtain ⟨-, -, -, -, ⟨-, formed⟩, -⟩ := of_decide_eq_true fits; replace v := voc v; rw [← cards (U ▸ rfl)] at v
    obtain ⟨w, a, b⟩ := mixed (X := ⟨G.Z, unshared T L, _, _, _, T.terms.toManner, true⟩) U (by rw [U]; rfl) rfl (by exact v) formed x fun ok _ => Sizes.whole fun _ => ok
    exact ⟨w, a, fun w' F u => ⟨_, (opened (P := { g := 0 }) (by rfl) (by exact v.trans (voc (mul_one _)).symm)).2.1, b w' F u⟩⟩
  swap; · have := (mixed_facts fit x).1.2.2.2; rw [y] at this; cases this
  obtain ⟨rfl, v, -⟩ := key; obtain ⟨-, -, -, -, ⟨-, -, formed⟩, -⟩ := of_decide_eq_true fits
  obtain ⟨w, a, b⟩ := plain (X := Far.Whole.near ⟨G.Z, _, _, _, _, 8, (unshared T L).slots, (unshared T L).spans, T.terms.toManner, (unshared T L).packed⟩) (by rw [framing, U]; rfl) rfl (by exact voc v) formed x
  exact ⟨w, a, fun w' F u => ⟨_, (opened (K := ⟨0, 0, 0, 0, 0, 0, 0⟩) (by rfl) (by exact (voc v).trans (voc (mul_one _)).symm)).2.2, y ▸ b w' F u⟩⟩
end KL.Eval.Bf16

namespace Proofs.Further.Bf16
open KL KL.Final KL.Klv KL.Bridge KL.Ends KL.Spec
theorem unframed {spec : Dsl.Spec} {P D} (framed : spec.framed = .ok (.menu P D)) {N} (member : Eval.IsMember spec (.bf16 N)) : False := by
  obtain ⟨rfl, _, -, ⟨plain, -⟩, -⟩ := Dsl.Spec.framed_neat framed
  obtain ⟨family, m, is, -⟩ := member; obtain ⟨-, -, fit, -⟩ := Menu.plainly_ok plain m
  exact absurd (is.1.1 ▸ (of_decide_eq_true fit).1.1) nofun
theorem keeps [KL.Final.Intake] (setup : Final.Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {x : Dsl.Inputs} (tie : x.Ties setup.schedules setup.layout text)
    (made : Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = []) {N} (member : Eval.IsMember x.read (.bf16 N)) :
    ∃ w : setup.Weights, ∃ N', .bf16 N' ∈ x.read.opened w.tensors ∧ (Eval.eval x.read (.bf16 N')).Equivalent (Eval.eval x.read (.bf16 N)) ∧ Eval.Bf16.SameKinds N N' := by
  obtain ⟨V, a, e, -⟩ := Dsl.Spec.derives_ok (Dsl.ok_of (Option.isSome_iff_exists.1 tie.walked.1).choose_spec)
  obtain ⟨model, one, -, ⟨-, S, -, rfl⟩ | ⟨-, k⟩⟩ | k := Dsl.Spec.walk_ok a
  · obtain ⟨w, M, m, -, y⟩ := Proof.members setup read tie made _ member
    rw [Dsl.Spec.opened_ten one a] at m; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; cases y.sizes.2.2
  swap
  · obtain ⟨_, _, _, rfl, -⟩ := Dsl.Spec.framed_ok k; exact (unframed k member).elim
  have road : setup.layout.lineup matches .exact .. | .far .. | .hybrid .. := by
    have := Dsl.lineup_floats k; rw [← e] at this; revert this; cases setup.layout.lineup <;> simp [Lineup.bare, Lineup.stripped, Lineup.core, Lineup.computing]
  obtain ⟨z, -⟩ := pair_blank _ _ made.2 0 Lineup.length_members.1
  obtain ⟨P, first⟩ : ∃ P, P ∈ (pair setup.schedules setup.layout)[0]? := ⟨_, List.getElem?_eq_getElem Lineup.length_members.1⟩
  have format (w : setup.Weights) (e : setup.layout.branch w.1 = 0) : P.branch.Format w.tensors := by
    obtain ⟨b, mb, f⟩ := (Proof.inFormat w).1.1
    rw [e, List.getElem?_map, show (pair setup.schedules setup.layout)[0]? = _ from first] at mb; cases mb; exact f
  have room : Cards.memberFaults setup.schedules setup.layout = [] := List.isEmpty_iff.1 tie.holds
  rw [Cards.memberFaults, if_neg (by revert road; cases setup.layout.lineup <;> simp)] at room
  have s := (Proof.suitsSome read).resolve_right (by revert road; unfold Says.Menu.suits; cases setup.layout.lineup <;> simp)
  obtain ⟨w, ⟨small, f⟩, runs⟩ := Eval.Bf16.lays_kinds one k e made.2 (of_decide_eq_true s).2.2 (List.mem_of_getElem? first) member
  obtain ⟨y, e', -, agree⟩ := pair_onto _ _ made.1 room z first small f
  have within : withinAxes (setup.layout.laid.getD 0 []) P.branch.once (setsOf setup.schedules setup.layout) := by
    have := List.flatten_eq_nil_iff.1 room _ (List.mem_mapIdx.2 ⟨0, Lineup.length_members.1, rfl⟩)
    exact (List.getElem?_eq_some_iff.1 first).2 ▸ (of_decide_eq_true (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 this).1)).1.1
  obtain ⟨N', n, q⟩ := runs (Proof.loose setup y.1 (unfixed_ofRead read _)).tensors (format _ e') (Shapes.same (Shapes.of_lie within) agree)
  refine ⟨Proof.loose setup y.1 (unfixed_ofRead read _), N', ?_, q⟩; unfold Dsl.Spec.opened; rw [a]
  revert n; cases V <;> intro n <;> first | cases n; done | exact congrArg (Option.map _) n
end Proofs.Further.Bf16
