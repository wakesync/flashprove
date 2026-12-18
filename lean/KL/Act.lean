-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Act.lean: the verifier's rounds on words. It holds only what is read later, hashes coins when they are asked, and computes leaves in tasks. -/
import KL.Hash
import KL.GhostRun
import KL.Ops
import KL.WordRow
namespace KL.Act
open KL.Run KL.File KL.Hash KL.Word HashCore.F128 FlashProve FlashProve.Compiler
open Quick.Run (L L_toByteArray rd8)

/-! ## Ahead: what is read later -/

/-- Leaves, and labels by round. -/
structure Need where
  ids : Std.HashSet ℕ := {}
  labels : Std.HashMap ℕ (List ℕ) := {}
def Need.has (n : Need) (k : Name) : Bool := k.2 ∈ n.labels.getD k.1 []
def Need.add (n : Need) (is : List ℕ) (ks : List Name) : Need :=
  ⟨is.foldr (fun i s => s.insert i) n.ids, ks.foldr (fun k m => m.alter k.1 fun l => some ((l.getD []).insert k.2)) n.labels⟩
/-- Terms with what they read. -/
structure Body where
  terms : List Term
  ids : List ℕ
  names : List Name
@[specialize] def onceFrom {α : Type} [BEq α] [Hashable α] : List α → Std.HashSet α → List α
  | [], _ => []
  | a :: l, s => if s.contains a then onceFrom l s else a :: onceFrom l (s.insert a)
@[inline] def distinct {α : Type} [BEq α] [Hashable α] (l : List α) : List α := if l.length < 12 then l.eraseDups else onceFrom l {}
@[simp] theorem mem_once {α : Type} [BEq α] [Hashable α] [LawfulBEq α] {a : α} {l} : a ∈ distinct l ↔ a ∈ l := by
  have (l) (s) : a ∈ onceFrom l s ↔ a ∈ l ∧ a ∉ s := by induction l generalizing s <;> simp only [onceFrom] <;> grind
  unfold distinct; split <;> simp [this]
def body (ts : List Term) : Body := ⟨ts, distinct (ids ts), distinct (names ts)⟩
def Need.all (n : Need) (bs : List Body) : Need := bs.foldr (fun b n => n.add b.ids b.names) n
def bodies (claims : List Claim) : List Body := claims.map (body ·.terms)
inductive Acts
  | reject
  | check (claims : List Body)
  | draw (now : ℕ) (counts labels : List ℕ) (made : List (ℕ × ℕ × Made)) (rest : Acts)
  | send (id : ℕ) (shape : List ℕ) (keep : Bool) (rest : Acts)
  | commit (id n rows : ℕ) (rest : Acts)
  | query (id f M s i r : ℕ) (rest : Acts)
  | define (id : ℕ) (params : List Var) (b : Body) (rest : Acts)
  | ghost (id : ℕ) (g : Ghost) (b : Body) (rest : Acts)
  | routine (id : ℕ) (R : Routine) (rest : Acts)
  | drop (is : List ℕ) (ks : List Name) (rest : Acts)
  | row (id : ℕ) (j : Var) (pieces : List Word.Piece) (rest : Acts)
def trim (keep : Need) : KL.Ops → Acts × Need
  | .reject => (.reject, {})
  | .check claims => let bs := bodies claims; (.check bs, keep.all bs)
  | .draw now counts made rest =>
      let (a, ⟨is, ls⟩) := (trim keep rest)
      let made' := made.filter (is.contains ·.1); let labels := ls.getD now []
      (.draw now counts labels made' a, ⟨made'.foldr (fun q s => s.erase q.1) is, ls.erase now⟩)
  | .send id shape rest => let (a, ⟨is, ls⟩) := trim keep rest; let k := is.contains id; (.send id shape k a, ⟨is.erase id, ls⟩)
  | .commit id n rows rest => let (a, n') := trim keep rest; (.commit id n rows a, n')
  | .query id f M s i r rest =>
      let (a, ⟨is, ls⟩) := (trim keep rest)
      let dead := [id, M].filter (!is.contains ·); (.query id f M s i r (.drop dead [] a), ⟨(is.erase id).insert M, ls⟩)
  | .define id params terms rest =>
      let (a, n) := (trim keep rest)
      if n.ids.contains id then let b := body terms; let is := b.ids.filter (!n.ids.contains ·); let ks := b.names.filter (!n.has ·)
        ((asRow params terms).elim (.define id params b (.drop is ks a)) fun q => .row id q.1 q.2 a, Need.add ⟨n.ids.erase id, n.labels⟩ b.ids b.names) else (a, n)
  | .ghost id g rest =>
      let (a, n) := (trim keep rest)
      if n.ids.contains id then let is := distinct g.ids
        (.ghost id g ⟨[], is, []⟩ (.drop (is.filter (!n.ids.contains ·)) [] a), Need.add ⟨n.ids.erase id, n.labels⟩ is []) else (a, n)
  | .routine id R rest => let (a, n) := trim keep rest; if n.ids.contains id then (.routine id R a, Need.add ⟨n.ids.erase id, n.labels⟩ R.ids []) else (a, n)

/-! ## For each proof -/

/-- The last two only keep the rounds from running far ahead of the tasks. -/
structure Held where
  leaves : Std.HashMap ℕ (Task (Rep W)) := {}
  coins : Std.HashMap Name (Task (Array W × W)) := {}
  ring : Array (Task Bool) := .replicate 32768 (.pure false)
  tick : ℕ := 0
def nothing : Task (Rep W) := .pure (.fn fun _ => 0)
def Held.task (h : Held) (i : ℕ) : Task (Rep W) := h.leaves.getD i nothing
def noCoin : Task (Array W × W) := .pure (#[], 0)
def Held.coin (h : Held) (k : Name) : Array W × W := (h.coins.getD k noCoin).get
def soon {α : Type} (now : Bool) (f : Unit → α) : Task α := if now then .pure (f ()) else .spawn f
def Held.set (h : Held) (i : ℕ) (t : Task (Rep W)) : Held := { h with leaves := h.leaves.insert i t }
/-- A large draw or leaf waits for all but the newest tasks. -/
@[noinline] def paced {α : Type} (ring : @& Array (Task Bool)) (tick strings : ℕ) (f : ℕ → α) : α :=
  f (if strings < 2 ^ 22 then tick else (32768 - max 1024 (2 ^ 36 / strings)).fold (fun i _ t => if (ring.getD ((tick + i) % 32768) (.pure false)).get then t + 32768 else t) tick)
/-- A sum over many lines waits for all but eight tasks, since it lays several long tables. -/
@[noinline] def calm (ring : @& Array (Task Bool)) (tick : ℕ) : ℕ := (32768 - 8).fold (fun i _ t => if (ring.getD ((tick + i) % 32768) (.pure false)).get then t + 32768 else t) tick
def Held.start (h : Held) (i : ℕ) (t : Task (Rep W)) (shape : List ℕ) (long : Bool := false) : Held := match h with
  | ⟨leaves, coins, ring, tick⟩ => let tick := if long then calm ring tick else paced ring tick (if shape.any (2 ^ 19 ≤ ·) then 2 ^ 36 else 0) id; let at' := tick % 32768; let old := (ring.getD at' (.pure false)).get
    ⟨leaves.insert i t, coins, ring.setIfInBounds at' (t.map (sync := true) (· matches .tab ..)), tick + if old then 32769 else 1⟩
def after {α β : Type} (f : Unit → β) : List (Task α) → Task β
  | [] => .spawn f
  | t :: ts => t.bind (sync := true) fun _ => after f ts
def mapOf {α β : Type} [BEq α] [Hashable α] (l : List (α × β)) (m : Std.HashMap α β) : Std.HashMap α β := l.foldr (fun q m => m.insert q.1 q.2) m
def Held.eval {β : Type} (h : Held) (b : Body) (k : Run.View W → List Term → β) : Task β :=
  let leaves := b.ids.map fun i => (i, h.task i); let coins := b.names.map fun k => (k, h.coins.getD k noCoin)
  after (fun _ => let l := mapOf leaves {}; let c := mapOf coins {}; k ⟨fun i => (l.getD i nothing).get, fun k => (c.getD k noCoin).get⟩ b.terms) (leaves.map (·.2))
@[inline] def say {β : Type} (log : Bool) (s : Unit → String) (x : Unit → β) : β := if log then dbgTrace (s ()) x else x ()
def first (a : Array W) : String := toString ((a.extract 0 4).map (·.val)) ++ if a.size > 4 then s!" of {a.size}" else ""
def Held.check (log : Bool) (h : Held) (bs : List Body) : Bool :=
  (bs.mapIdx fun i b => h.eval b fun s ts => let yes := holdsW s ts; say log (fun _ => s!"check {i} on leaves {b.ids.take 30}: {if yes then "holds" else "FAILS"}") fun _ => yes).countP (!·.get) = 0
/-- All tasks end before the answer. -/
@[noinline] def Held.ended (h : Held) (yes : Bool) : Bool := h.ring.foldl (fun n t => if t.get then n + 2 else n) yes.toNat % 2 = 1
theorem Held.ended_eq (h : Held) (yes) : h.ended yes = yes := by
  have (l : List (Task Bool)) (n : ℕ) : l.foldl (fun n t => if t.get then n + 2 else n) n % 2 = n % 2 := by induction l generalizing n; rfl; rename_i ih; rw [List.foldl_cons, ih]; split; exacts [Nat.add_mod_right .., rfl]
  rw [ended, ← Array.foldl_toList, this]; cases yes <;> rfl

def seen (r : Rep W) (l : List ℕ) : ZMod p128 := toZ (r.val l)
/-- The same in this thread. -/
def Held.checkHere (log : Bool) (h : Held) (bs : List Body) : Bool := bs.all fun b => let yes := holdsW ⟨fun i => (h.task i).get, h.coin⟩ b.terms
  say log (fun _ => s!"own check on leaves {b.ids.take 30}: {if yes then "holds" else "FAILS"}") fun _ => yes
def Held.view (h : Held) : Run.View W := ⟨fun i => (h.task i).get, h.coin⟩
/-- For many values of leaf i: the terms that don't read it are added up once. -/
def Held.rest (h : Held) (i : ℕ) (b : Body) : List Term × Option W :=
  if (b.terms.flatMap Term.free).isEmpty then let parts := b.terms.partition (i ∈ ids [·]); (parts.1, some ((defineW h.view [] parts.2).val [])) else (b.terms, none)
def Held.tries (h : Held) (i : ℕ) (r : Rep W) : List Term × Option W → Bool
  | (ts, some a) => (defineW (h.set i (.pure r)).view [] ts).val [] + a = 0
  | (ts, none) => holdsW (h.set i (.pure r)).view ts
def strip (i : ℕ) (t : Term) : Option Term := match t.fs.partition (i ∈ ·.1.ids) with | ([(.leaf _, _)], fs) => some { t with fs } | _ => none
/-- Terms that each read leaf i once are a multiple of its value. -/
def Held.slope (h : Held) (i : ℕ) (q : List Term × Option W) : Option (W × W) := q.2.bind fun a => (q.1.mapM (strip i)).map fun ts => ((defineW h.view [] ts).val [], a)
def Held.just (h : Held) (bs : List Body) : Held := { leaves := mapOf ((bs.flatMap (·.ids)).map fun i => (i, h.task i)) {}, coins := mapOf ((bs.flatMap (·.names)).map fun k => (k, h.coins.getD k noCoin)) {} }
abbrev Z := ZMod p128
def Held.σ (h : Held) : Leaves Z := fun i => seen (h.task i).get
def Held.ρ (h : Held) : Coins Z := fun k j => Word.toZ ((h.coin k).1.getD j (h.coin k).2)
def place (M : Rep W) (n s : ℕ) : ℕ := match M with
  | .pick t n' places => let i := places.getD s 0; if s ≤ t ∧ i ≤ n' ∧ i < n then i else 0
  | _ => placeOf (seen M) n s
/-- The strings of one label. -/
def label (c : Drawn) (counts : List ℕ) (l : ℕ) : Drawn := let off := (counts.take l).sum; let count := counts.getD l 0
  let plain : Drawn := { num i := if i < count then c.num (off + i) else 0 }
  { num := plain.num, bytes lo n := if lo + n ≤ count then c.bytes (off + lo) n else plain.bytes lo n
    ok lo n := by
      split
      · rw [c.ok, List.range'_eq_map_range, List.range'_eq_map_range, List.flatMap_map, List.flatMap_map]
        exact List.flatMap_congr fun i hi => by simp only [plain]; rw [if_pos (by have := List.mem_range.1 hi; omega), Nat.add_assoc]
      · exact plain.ok lo n
    rems lo n d := if lo + n ≤ count then c.rems (off + lo) n d else plain.rems lo n d
    rems_ok lo n d := by
      split; swap; rfl
      rw [c.rems_ok]; exact Array.map_congr_left fun i hi => by simp only [plain]; rw [if_pos (by have := Array.mem_range.1 hi; omega), Nat.add_assoc]
    coins lo n := if lo + n ≤ count then c.coins (off + lo) n else plain.coins lo n
    coins_ok lo n := by
      split; swap; rfl
      rw [c.coins_ok]; exact Array.map_congr_left fun i hi => by simp only [plain]; rw [if_pos (by have := Array.mem_range.1 hi; omega), Nat.add_assoc] }
@[noinline] def two : W := coinW 0
@[inline] def element (a : ByteArray) (j : ℕ) : W := low (rd8 a (16 * j)) (rd8 a (16 * j + 8)) 0
def readW (n : ℕ) (a : ByteArray) : Array W := pushAll (element a) n 0 #[]
@[inline] def entry (plain : Bool) (a : ByteArray) (j : ℕ) : W := if plain then element a j else low (rd8 a (8 * j)) 0 0
def readBy (id n : ℕ) (a : ByteArray) : Array W := pushAll (entry (id < 4294967296) a) n 0 #[]
theorem low_id (id : ℕ) : id >>> 32 = 0 ↔ id < 4294967296 := by rw [Nat.shiftRight_eq_div_pow]; omega
def readFast (id n : ℕ) (a : @& ByteArray) : Array W := if id >>> 32 = 0 then pushAll (entry true a) n 0 (.mkEmpty n) else pushAll (entry false a) n 0 (.mkEmpty n)
@[csimp] theorem readBy_fast : @readBy = @readFast := by funext id n a; by_cases h : id < 4294967296 <;> simp [readBy, readFast, low_id, h]
def widthFast (id : ℕ) : ℕ := if id >>> 32 = 0 then 16 else 8
@[csimp] theorem width_fast : @width = @widthFast := funext fun id => if_congr (low_id id).symm rfl rfl
def columnsW (plain : Bool) (all places : List ℕ) (r : ℕ) (found : List ByteArray) : Array W := let m := tab (places.zip found)
  let cols := (all.map fun q => m[q]?.getD .empty).toArray; pushAll (fun j => entry plain (cols.getD (j / (r + 1)) .empty) (j % (r + 1))) (cols.size * (r + 1)) 0 #[]
def columnsFast (plain : Bool) (all places : List ℕ) (r : ℕ) (found : List ByteArray) : Array W := let m := tab (places.zip found)
  all.foldl (fun acc q => let c := m[q]?.getD .empty; if plain then pushAll (entry true c) (r + 1) 0 acc else pushAll (entry false c) (r + 1) 0 acc) (.mkEmpty (all.length * (r + 1)))
@[csimp] theorem columnsW_eq : @columnsW = @columnsFast := by
  funext plain all places r found
  have (c) (acc) : (if plain then pushAll (entry true c) (r + 1) 0 acc else pushAll (entry false c) (r + 1) 0 acc) = pushAll (entry plain c) (r + 1) 0 acc := by cases plain <;> rfl
  simp only [columnsW, columnsFast, this, ← Array.toList_inj, pushAll_eq, Array.mkEmpty_eq]
  induction all using List.reverseRecOn with
  | nil => simp
  | append_singleton l q ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, pushAll_eq, ← ih, List.size_toArray, List.length_map, List.length_append, List.length_singleton, add_mul, one_mul, List.range_add (n := _ * _), List.map_append, List.nil_append, List.map_map, zero_add]
    refine congrArg₂ _ (List.map_congr_left fun i hi => ?_) (List.map_congr_left fun i hi => ?_) <;> have hi := List.mem_range.1 hi
    · simp [List.getElem?_append_left, Nat.div_lt_of_lt_mul (mul_comm l.length _ ▸ hi)]
    · simp [Nat.mul_add_mod_of_lt hi, mul_comm l.length, Nat.mul_add_div, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
/-- The leaves of one draw, from the strings by label. -/
abbrev Maker := (ℕ → Drawn) → List (ℕ × ℕ × Made) → List (ℕ × Task (Rep W))
def Held.draw (h : Held) (mk : Maker) (now : ℕ) (counts labels : List ℕ) (made : List (ℕ × ℕ × Made)) (c : Drawn) : Held := match h with
  | ⟨leaves, coins, ring, tick⟩ => paced ring tick (counts.sum + if made.any (·.2.2.shape.any (2 ^ 19 ≤ ·)) then 2 ^ 36 else 0) fun tick => ⟨mapOf (mk (label c counts) made) leaves,
      labels.foldr (fun l m => m.insert (now, l) (soon (counts.getD l 0 ≤ 512) fun _ => ((label c counts l).coins 0 (counts.getD l 0), two))) coins, ring, tick⟩
def starts : List ℕ → ℕ → Array (ℕ × ℕ) → Array (ℕ × ℕ)
  | [], _, a => a
  | n :: l, o, a => starts l (o + n) (a.push (o, n))
theorem starts_eq : ∀ l o a, (starts l o a).toList = a.toList ++ (List.range l.length).map fun i => (o + (l.take i).sum, l.getD i 0)
  | [], _, _ => by simp [starts]
  | n :: l, o, a => by simp [starts, starts_eq l, List.range_succ_eq_map, add_assoc]
def Held.drawFast (h : Held) (mk : Maker) (now : ℕ) (counts labels : List ℕ) (made : List (ℕ × ℕ × Made)) (c : Drawn) : Held := match h with
  | ⟨leaves, coins, ring, tick⟩ => paced ring tick (counts.sum + if made.any (·.2.2.shape.any (2 ^ 19 ≤ ·)) then 2 ^ 36 else 0) fun tick => let a := starts counts 0 #[]; ⟨mapOf (mk (label c counts) made) leaves,
      labels.foldr (fun l m => let q := a.getD l (0, 0); m.insert (now, l) (soon (q.2 ≤ 512) fun _ => (c.coins q.1 q.2, two))) coins, ring, tick⟩
@[csimp] theorem Held.draw_fast : @Held.draw = @Held.drawFast := by
  funext h mk now counts labels made c
  simp only [draw, drawFast, label, zero_add, le_refl, if_true, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, starts_eq]
  congr! 6 with tick l m
  by_cases g : l < counts.length <;> simp [g, Drawn.coins_ok, show Array.range 0 = #[] from rfl]
def Held.drop (h : Held) (is : List ℕ) (ks : List Name) : Held := match h with
  | ⟨leaves, coins, ring, tick⟩ => ⟨is.foldr (fun i m => m.erase i) leaves, ks.foldr (fun k m => m.erase k) coins, ring, tick⟩

/-- One object. -/
@[noinline] def together (a b : List ℕ) : List ℕ × List ℕ := (a, b)
variable {α : Type} (log : Bool) (mk : Maker) (works : Array ℕ) (tree : ℕ → LeafRule × Bool) (out : Held → α)
def rounds : Acts → Held → ℕ → ℕ → Q ℕ α
  | .reject, _, _, _ => .reject
  | .check bs, h, _, _ => if h.ended (h.check log bs) then .accept (out h) else .reject
  | .draw now counts labels made rest, h, i, j =>
      let toss := .draw counts.sum fun c =>
        say log (fun _ => s!"draw {now} {counts}: {counts.mapIdx fun l _ => (coinW ((label c counts l).num 0)).val}") fun _ => rounds rest (h.draw mk now counts labels made c) i (j + 1)
      if works.getD j 0 = 0 then toss else say log (fun _ => s!"work {works.getD j 0}") fun _ => .work (works.getD j 0) toss
  | .send id shape keep rest, h, i, j => .message (width id * volume shape) fun bytes => say log (fun _ => s!"send {id} {first (readBy id (volume shape) bytes)}") fun _ =>
      rounds rest (if keep then h.set id (.pure (.tab shape (readBy id (volume shape) bytes))) else h) i j
  | .commit id n rows rest, h, i, j => say log (fun _ => s!"commit {id}") fun _ => .oracle id ⟨n, width id * rows, (tree i).1, (tree i).2⟩ (rounds rest h (i + 1) j)
  | .query id f M t n r rest, h, i, j => let all := (List.range (t + 1)).map (place (h.task M).get (n + 1)); let places := (lasts all).2
      say log (fun _ => s!"query {id} of {f} at {all.take 4}") fun _ => let q := together all places; .query [f] places fun found => let a := columnsW (f < 4294967296) q.1 q.2 r (found.headD [])
        say log (fun _ => s!"opened {first a}") fun _ => rounds rest (h.set id (.pure (.tab [t, r] a))) i j
  | .define id params b rest, h, i, j => let t := h.eval b (defineW · params)
      say log (fun _ => s!"define {id} {match t.get with | .tab _ a => first a | _ => ""}") fun _ => rounds rest (h.start id t (tops params) (b.terms.any (·.bound.any (2 ^ 19 ≤ ·.top)))) i j
  | .ghost id g b rest, h, i, j => let t := h.eval b fun s _ => ghostW s g
      say log (fun _ => s!"ghost {id} {match t.get with | .tab _ a => first a | r => if g.shape = [1] ∨ g.shape = [2] then first #[r.val [0], r.val [1], r.val [2]] else ""}") fun _ => rounds rest (h.start id t g.shape) i j
  | .routine id R rest, h, i, j => rounds rest (h.start id (h.eval ⟨[], R.ids, []⟩ fun s _ => Late.routineW s R) []) i j
  | .drop is ks rest, h, i, j => rounds rest (h.drop is ks) i j
  | .row id v xs rest, h, i, j => let r := rowW h.view v xs; rounds rest (h.set id (.pure r)) i j
end KL.Act
