-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Placed.lean: a member of a text in bf16 has room in the text's frame. -/
import KL.MemberBf16Forms
namespace KL.Eval.Bf16
open Finset Dsl Dsl.Model
open KL.Bf16.Mix (Sizes)
open Says (Words)
variable {ρ : String → Value} {model : Model} {F : Floats} {E : Ends} {K i most : ℕ}
theorem lacks (h : F.mix.isNone) : ¬F.has i 0 ∧ ¬F.has i 3 := by
  unfold Floats.has; rw [if_neg (by simpa using h)]; decide
/-- What a seat's first and second half keep. -/
def Front (F : Floats) (E : Ends) (K i : ℕ) (s : Seat) : Prop := let Z := F.Z; let S := sizesOf F
  (InBf16₃ s.A.heads 128 E.d_model s.A.q ∧ InBf16₃ s.A.kv_heads 128 E.d_model s.A.k ∧ InBf16₃ s.A.kv_heads 128 E.d_model s.A.v ∧ InBf16₃ E.d_model s.A.heads 128 s.A.o) ∧
  (if Z.groups then s.A.kv_map = none ∧ s.A.kv_heads ∣ s.A.heads ∧ s.A.kv_heads ≤ K ∧ s.A.ratio * K ≤ Z.heads else s.A.heads ≤ Z.heads ∧ s.A.kv_heads ≤ Z.sources ∧ ∀ h < s.A.heads, s.A.group h < s.A.kv_heads) ∧
  ((Z.fixes ≠ [] → s.row < Z.rows.length) ∧ (i < Z.layers → Z.pinAt i 1 ≠ 0 → (Z.pinAt i 1).testBit s.row ∧ s.row < Z.rows.length)) ∧ (s.M.InBounds E.d_model ∧ s.M.heads = S.heads ∧ s.M.groups = S.groups) ∧
  (if s.attends then s.M.z = 0 ∧ ∀ C ∈ [s.M.x, s.M.B, s.M.C], C = ⟨0, 0, 0⟩ else s.A.heads = 0 ∧ s.A.kv_heads = 0) ∧ (i < Z.layers → s.Worded Z F.context i ∧ if s.attends then F.has i 1 else F.has i 0)
def Back (F : Floats) (E : Ends) (i : ℕ) (alone : Prop) (s : Seat) : Prop := let Z := F.Z; let S := sizesOf F
  ((s.G.InBounds E.d_model ∧ s.G.experts ≤ Z.experts) ∧ (if Z.hidden i = 0 then s.G.hidden ≤ Z.neurons ∧ s.G.shared.hidden ≤ Z.neurons else s.G.hidden = 0 ∧ s.G.shared.hidden ≤ Z.hidden i) ∧
    (Z.routers → s.G.normalize → s.G.router = 0) ∧ (i < Z.layers → Z.pinAt i 0 < 2 → Z.hidden i = 0 ∧ s.G.normalize.toNat = Z.pinAt i 0)) ∧
  ((s.L.InBounds E.d_model S.pool ∧ s.L.experts ≤ S.pool ∧ s.L.hidden ≤ S.picked ∧ s.L.shared_hidden ≤ S.shared ∧ s.L.latent = S.latent) ∧ s.L.top_k ≤ S.chosen) ∧
  (if s.gated then s.L.hidden = 0 ∧ s.L.shared_hidden = 0 else s.G.hidden = 0 ∧ s.G.shared.hidden = 0) ∧
  (if s.gated then F.has i 2 ∨ ¬F.has i 3 ∧ alone else F.has i 3) ∧ (i < Z.layers → F.mix.isSome → Z.pinAt i 2 ≤ s.L.top_k ∧ (0 < Z.pinAt i 3 → s.L.top_k ≤ Z.pinAt i 3))
variable (fit : Model.Fitting model F)
include fit
theorem limited : (F.Z.width < 2 ^ 14 ∧ 0 < F.Z.sources ∧ 0 < F.Z.experts) ∧ ((∀ r ∈ F.Z.rows, Floats.worded r) ∧ (F.Z.bound → F.Z.lone) ∧ (F.Z.far ≠ [] → F.Z.bound)) ∧ (F.keys ≠ [] ∧ ∀ k ∈ F.keys, 0 < k ∧ k ≤ F.Z.sources) ∧
    (sizesOf F).scan.ok ∧ (sizesOf F).experts.ok := by
  have := fit.limits; simp only [Floats.limits, List.forall_mem_cons, decide_eq_true_eq, List.all_eq_true] at this; casesm* _ ∧ _
  refine ⟨⟨‹_›, ‹_›, ‹_›⟩, ⟨‹_›, ‹_›, ‹_›⟩, ⟨‹_›, ‹_›⟩, ?_⟩
  unfold sizesOf; generalize F.mix = m at *; cases m; · decide
  exact ⟨‹_›, of_decide_eq_true ‹_›⟩
theorem front (c : E.context = F.context) (x : Option Sublayer) (h : ∀ y ∈ x, (i < F.Z.layers ∧ y.InBounds E most) ∧ (∃ f ∈ F.mixers true F.Z.sources i, Admits ρ f y.written) ∧
    ∀ A, y = .attention A → F.Z.groups → A.kv_heads ≤ K ∧ A.ratio * K ≤ F.Z.heads) : ∃ s, Front F E K i s ∧ x.elim (∀ D, (s.block 0).sublayer.Idle D) (· = (s.block 0).sublayer) := by
  obtain ⟨-, ⟨worded, lone, far⟩, -, ok, -⟩ := limited fit; obtain ⟨⟨-, -, -, some⟩, tidy⟩ := fit.tidy
  obtain ⟨r, row⟩ : ∃ r, (F.Z.fixes ≠ [] → r < F.Z.rows.length) ∧ (i < F.Z.layers → F.Z.pinAt i 1 ≠ 0 → (F.Z.pinAt i 1).testBit r ∧ r < F.Z.rows.length) := by
    by_cases a : i < F.Z.layers ∧ F.Z.pinAt i 1 ≠ 0; swap; · exact ⟨0, fun y => List.length_pos_iff.2 (some y), fun p q => absurd ⟨p, q⟩ a⟩
    obtain ⟨-, j, p, q⟩ := (tidy i a.1).2.1 a.2; exact ⟨j, fun _ => p, fun _ _ => ⟨q, p⟩⟩
  let seat (b A M r) : Seat := ⟨E.norm, E.norm, b, true, A, M, blankG false, blankL (sizesOf F) 0, r⟩
  have none (b M) (m : M.InBounds E.d_model ∧ M.heads = (sizesOf F).heads ∧ M.groups = (sizesOf F).groups) (v : b = true → M = blankM (sizesOf F)) (k : i < F.Z.layers → (if b then F.has i 1 else F.has i 0) = true) : Front F E K i (seat b blankA M r) :=
    ⟨⟨zero₃, zero₃, zero₃, zero₃⟩, by simp [seat, blankA, Attention.ratio], row, m, by cases b; exacts [⟨rfl, rfl⟩, by simp [seat, v rfl, blankM]], fun hi => ⟨nofun, k hi⟩⟩
  rcases x with _ | y
  · refine ⟨_, none (F.has i 1) _ ⟨blankM_ok ok, rfl, rfl⟩ (fun _ => rfl) fun hi => ?_, fun D Y t d m => ?_⟩
    · split; exacts [‹_›, (tidy i hi).2.2.1.resolve_right ‹_›]
    cases F.has i 1; exacts [Mamba2.idle fun _ _ _ _ => rfl, Attention.idle (fun _ _ _ _ _ _ => rfl) d m]
  obtain ⟨⟨hi, bounds⟩, ⟨f, m, a⟩, keys⟩ := h y rfl
  obtain m | m := List.mem_append.1 m <;> split_ifs at m with has <;> try cases m
  swap
  · obtain ⟨S, e, rfl⟩ := List.mem_map.1 m; obtain ⟨M, rfl, u⟩ := is_mamba a
    exact ⟨_, none false M ⟨bounds, by rwa [sizesOf, Option.mem_toList.1 e]⟩ nofun fun _ => has, rfl⟩
  have one {p t s k} (r) (a : Admits ρ (F.attention true F.Z.sources p t s k) y.written) (row : (F.Z.fixes ≠ [] → r < F.Z.rows.length) ∧ (i < F.Z.layers → F.Z.pinAt i 1 ≠ 0 → (F.Z.pinAt i 1).testBit r ∧ r < F.Z.rows.length))
      (w : ∀ A : Attention, A.InBounds E.d_model F.context → Admits ρ p (A.written.field "pos") → Admits ρ t (A.written.field "temperature") → Admits ρ k (A.written.field "mask") → (seat true A (blankM (sizesOf F)) r).Worded F.Z F.context i) :
      ∃ s, Front F E K i s ∧ y = (s.block 0).sublayer := by
    obtain ⟨A, rfl, ⟨p, q, g⟩, u, v, z⟩ := is_attention a; have map := bounds.2.1
    refine ⟨seat true A _ r, ⟨bounds.1, ?_, row, ⟨blankM_ok ok, rfl, rfl⟩, by simp [seat, blankM], fun _ => ⟨w A (c ▸ bounds) u v z, has⟩⟩, rfl⟩
    dsimp only [seat]; split_ifs with b
    · rw [g.1 b] at map; exact ⟨g.1 b, map.2, keys A rfl b⟩
    · refine ⟨p, q, ?_⟩; unfold Attention.group; revert map; cases e : A.kv_map; exacts [absurd (g.2 e) b, (·.2)]
  have fixed (b : F.Z.bound) : F.Z.fixes ≠ [] := fun e => by simpa [KL.Bf16.Frame.rows, Says.Fix.rowsOf, e] using (of_decide_eq_true (lone b)).1
  unfold Floats.attentions at m; dsimp only at m; split_ifs at m with u v
  · obtain rfl := List.mem_singleton.1 m; have b := far (List.ne_nil_of_mem u)
    refine one r a row fun A _ p t k _ => ?_; rw [wordsAt, if_pos ⟨b, u⟩, if_neg (fixed b), b]
    exact ⟨mask_is (b := false) (n := 0) k, still (b := true) (by unfold KL.Bf16.Frame.late; split <;> rfl) p t⟩
  · obtain rfl := List.mem_singleton.1 m; have b : ¬F.Z.bound := (fixed · v)
    refine one r a row fun A y p t k _ => ?_; rw [wordsAt, if_neg (b ·.1), if_pos v]; obtain ⟨q, z, e⟩ := unworded p
    exact ⟨(mask_is (b := false) (n := 0) k).trans (by simp [KL.Bf16.Frame.rows, Says.Fix.rowsOf, v, Words.loose, b, chunkOf]), q, z, e, fun T m => (y.2.2 q z e T m).2⟩
  all_goals
    rename_i b; obtain ⟨⟨x, j⟩, m', rfl⟩ := List.mem_map.1 m; clear m; obtain ⟨m, z⟩ := List.mem_filter.1 m'; replace m := List.mk_mem_zipIdx_iff_getElem?.1 m
    have lt := (List.getElem?_eq_some_iff.1 m).1; have mem := List.mem_of_getElem? m
    refine one j a ⟨fun _ => lt, fun _ n => ⟨(of_decide_eq_true z).resolve_left n, lt⟩⟩ fun A _ p t k _ => ?_; rw [wordsAt, if_neg (u ·.2), if_neg v]; dsimp only [seat]; rw [m]
  · exact ⟨(mask_is (b := true) k).trans (by simp [Words.loose, b, chunkOf]), fun c => turning ((of_decide_eq_true (lone b)).2 x mem) (worded x mem) p c _⟩
  refine ⟨(mask_is (b := false) (n := 0) k).trans (by simp [Words.loose, b, chunkOf]), fun c w => ?_⟩
  by_cases n : x.position = .none; swap; · exact turning n (worded x mem) p c _ w
  obtain ⟨_, -, e⟩ := List.mem_map.1 mem; have := (e ▸ Says.Fix.Row.read_known _ :).1
  rw [Floats.position, n] at p; rw [n] at this; rw [Option.elim_some, n, Bool.eq_false_iff.2 b]; exact still (b := false) this p t c w
theorem back (pool : most = F.latent) (x : Option Sublayer) (h : ∀ y ∈ x, (i < F.Z.layers ∧ y.InBounds E most) ∧ ∃ f, [f] ∈ F.halves true i ∧ Admits ρ f y.written) :
    ∃ s, Back F E i (x = none) s ∧ x.elim (∀ D, (s.block 1).sublayer.Idle D) fun y => ∀ T D X t d, y.apply T D X t d = (s.block 1).sublayer.apply T D X t d := by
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
  have dense {n r} (has : F.has i 2) (a : Admits ρ (Floats.gated true n) y.written) (k : if F.Z.hidden i = 0 then n = 2 * r ∧ r = F.Z.neurons ∧ F.Z.pinAt i 0 ≠ 0 else n = r ∧ r = F.Z.hidden i) :
      ∃ s, Back F E i (Option.some y = none) s ∧ ∀ T D X t d, y.apply T D X t d = (s.block 1).sublayer.apply T D X t d := by
    obtain ⟨M, rfl, u⟩ := is_gated a
    refine ⟨seat true (M.halves r) L, ⟨⟨⟨halves_ok bounds, some⟩, ?_, fun _ _ => rfl, fun _ z => ⟨pin z, ?_⟩⟩, l, ⟨rfl, rfl⟩, .inl has, p⟩, fun _ _ _ _ _ => (M.halves_apply ..).symm⟩
    · simp only [seat, MLP.halves]; split_ifs at k ⊢ <;> omega
    · rw [if_pos (pin z)] at k; show 1 = _; omega
  have single {c} (has : F.has i 2) (a : Admits ρ (F.single true c) y.written) (z : F.Z.hidden i = 0) (k : (F.Z.routers → ¬c) ∧ F.Z.pinAt i 0 ≠ (!c).toNat) :
      ∃ s, Back F E i (Option.some y = none) s ∧ ∀ T D X t d, y.apply T D X t d = (s.block 1).sublayer.apply T D X t d := by
    obtain ⟨M, rfl, u, rfl, v⟩ := is_single a
    exact ⟨seat true M L, ⟨⟨⟨bounds, u⟩, (if_pos z).mpr v, fun r n => absurd n (k.1 r), fun _ b => ⟨z, by have := k.2; revert this; dsimp only [seat]; cases M.normalize <;> simp <;> omega⟩⟩, l, ⟨rfl, rfl⟩, .inl has, p⟩, fun _ _ _ _ _ => rfl⟩
  unfold Floats.halves at m; simp only [List.mem_append] at m; obtain (m | m) | m := m; rotate_left
  · split_ifs at m with has; swap; · cases m
    obtain ⟨S, e, z⟩ := List.mem_map.1 m; cases z; obtain ⟨M, rfl, u, v, w⟩ := is_many a; replace e := Option.mem_toList.1 e
    exact ⟨seat false G M, ⟨g, by rw [sizesOf, e]; exact ⟨⟨(show most = S.pool by rw [pool, Floats.latent, if_pos ⟨i, hi, has⟩, e]; rfl) ▸ bounds, u⟩, v⟩, ⟨rfl, rfl⟩, has, fun _ _ => w⟩, fun _ _ _ _ _ => rfl⟩
  · split_ifs at m <;> simp at m
  by_cases has : F.has i 2; swap; · rw [if_pos has] at m; cases m
  rw [if_neg (· has)] at m; by_cases z : F.Z.hidden i = 0; swap
  · rw [if_pos z] at m; cases List.mem_singleton.1 m; exact dense has a ((if_neg z).mpr ⟨rfl, rfl⟩)
  rw [if_neg (· z)] at m; obtain m | m := List.mem_append.1 m <;> split_ifs at m with u v <;> simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at m
  exacts [dense has (m ▸ a) ((if_pos z).mpr ⟨rfl, rfl, u⟩), m.elim (fun m => single (c := true) has (m ▸ a) z ⟨(absurd · v), u⟩) fun m => dense has (m ▸ a) ((if_pos z).mpr ⟨rfl, rfl, u⟩), single (c := false) has (m ▸ a) z ⟨nofun, u⟩]
/-- **Each member has its place.** most is the bound of the latent experts. -/
theorem placed {l : List (List Block)} (inst : Network.Instantiates (S := scheme) ⟨E, l⟩ model) (pool : most = F.latent) (bounds : InBounds ⟨E, l⟩ F.Z.width most) : ∃ K s, Placed F E l K s := by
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
  have each (i) : ∃ s : Seat, (Front F E K i s ∧ Back F E i ((l.getD i []).length ≤ 1) s ∧ s.first.Fits F.Z E ∧ s.second.Fits F.Z E) ∧ (l.getD i []).length ≤ 2 ∧ ∀ D, ∀ k < 2, (l.getD i [])[k]?.elim
      ((s.block k).sublayer.Idle D ∧ (k = 0 → (s.block k).norm = E.norm)) fun x => x.norm = (s.block k).norm ∧ ∀ T X t d, x.sublayer.apply T D X t d = (s.block k).sublayer.apply T D X t d := by
    have z := fits whole.2.1 last; have weak {P Q s} (k : P → Q) (h : Back F E i P s) : Back F E i Q s := ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2.1; split_ifs at this ⊢; exacts [this.imp_right (.imp_right k), this], h.2.2.2.2⟩
    obtain ⟨t, b, v⟩ := back (ρ := ρ) (E := E) (i := i) fit pool none fun _ h => absurd h (Option.not_mem_none _)
    rw [List.getD_eq_getElem?_getD]; rcases e : l[i]? with _ | x
    · obtain ⟨s, a, u⟩ := front (ρ := ρ) (K := K) (i := i) (most := most) fit context none fun _ h => absurd h (Option.not_mem_none _)
      exact ⟨{ s with first := E.norm, second := E.norm, gated := t.gated, G := t.G, L := t.L }, ⟨a, weak (fun _ => zero_le_one) b, z, z⟩, zero_le_two, fun D k _ => by interval_cases k; exacts [⟨u D, fun _ => rfl⟩, ⟨v D, (absurd · one_ne_zero)⟩]⟩
    obtain ⟨hi, f, p, r, q, y⟩ := shape i x e; have m := List.mem_of_getElem? e; obtain ⟨form, ok⟩ := bounds x m; have n (b) (k : b ∈ x) := fits (ok b k).1 (own x m b k)
    rcases x with _ | ⟨c, x⟩; · simp at form
    rw [ItemsAdmit] at y; obtain ⟨_, _, ⟨⟩, y, w⟩ := y
    obtain ⟨s, a, u⟩ := front fit context (.some c.sublayer) (by rintro _ ⟨⟩; exact ⟨⟨hi, (ok c (.head _)).2⟩, ⟨f, p, y⟩, fun A e g => room g _ m c rfl _ _ (e ▸ ⟨rfl, rfl, rfl⟩)⟩)
    replace u : c.sublayer = _ := u
    rcases x with _ | ⟨d, _ | _⟩; rotate_right; · simp at form
    · exact ⟨{ s with first := c.norm, second := E.norm, gated := t.gated, G := t.G, L := t.L }, ⟨a, weak (fun _ => le_rfl) b, n c (.head _), z⟩, one_le_two, fun D k _ => by interval_cases k; exacts [⟨rfl, fun _ _ _ _ => by rw [u]; rfl⟩, ⟨v D, (absurd · one_ne_zero)⟩]⟩
    rcases r with _ | ⟨g, _ | _⟩ <;> simp [ItemsAdmit] at w
    obtain ⟨t, b, v⟩ := back fit pool (.some d.sublayer) (by rintro _ ⟨⟩; exact ⟨⟨hi, (ok d (.tail _ (.head _))).2⟩, g, q, w⟩)
    exact ⟨{ s with first := c.norm, second := d.norm, gated := t.gated, G := t.G, L := t.L }, ⟨a, weak (absurd · (Option.some_ne_none _)) b, n c (.head _), n d (.tail _ (.head _))⟩, le_rfl, fun D k _ => by interval_cases k; exacts [⟨rfl, fun _ _ _ _ => by rw [u]; rfl⟩, ⟨rfl, fun T => v T D⟩]⟩
  choose s ok two seated using each
  refine ⟨K, s, ⟨⟨whole, fits whole.2.1 last⟩, ⟨wide, some⟩, fun g => ⟨(small K key).1, le_min (few (g.elim id grouped) K key) (small K key).2⟩, ⟨⟨?_, fun e => ⟨thin (.inl e), ((if_pos (thin (.inl e))).mp end').2 e⟩⟩, fun e => ?_, fun e => ?_⟩,
    fun i => let ⟨a, b, n⟩ := ok i; ⟨n, a.1, a.2.1, a.2.2.1, ⟨b.1.1, b.1.2.1, b.1.2.2.1, fun p q _ => (b.1.2.2.2 p q).2⟩, a.2.2.2.1, b.2.1, a.2.2.2.2.1, b.2.2.1⟩⟩, fun _ _ i => seated i _, ⟨⟨vocab, context⟩, ?_⟩, ⟨deep, fun m => by simpa using (bounds _ m).1, two⟩, fun i hi => ?_⟩
  · unfold Floats.width at width; split at width; exacts [(le_max_left ..).trans (admits_size width).1, (by_contra fun y => ‹¬_› (thin (.inr y)) : _ = 0) ▸ Nat.zero_le _]
  · rw [if_neg e, vocab] at used; split_ifs at used <;> simp [Floats.nat, admits_atom] at used <;> omega
  · rwa [Floats.keys, if_neg (· (grouped e)), if_neg e] at key
  · revert soft; cases F.long <;> cases E.softmax <;> simp [admits_atom]
  · obtain ⟨⟨-, -, -, -, -, a⟩, ⟨-, -, -, b, c⟩, -⟩ := ok i
    refine ⟨(a hi).1, (a hi).2, b, fun n => ?_, c hi⟩; have := (a hi).2
    exact ⟨by_contra fun y => (lacks n).1 (if_neg y ▸ this :), by_contra fun y => (lacks n).2 ((if_neg y).mp b)⟩
end KL.Eval.Bf16
