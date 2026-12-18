-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Quote
import Consts.Str
import Protocol.Hiding.Batch
/- The file of a class's words, and what its commitment reads. -/
namespace Consts
open Lean Readable
/-- A string by its letters, which the kernel reads at once. -/
noncomputable def ascii (l : List ℕ) : String := ofBytes (List.rec [] (fun c _ ih => .ofNat (c.mod 128) :: ih) l) (.ofList (l.map fun c => .ofNat (c % 128))) (by
  rw [bytes_ofList]; induction l; rfl; rename_i ih; rw [List.map_cons, List.flatMap_cons, ih, (low _ (Nat.mod_lt _ (by decide))).1]; rfl)
namespace Ascii
scoped instance (priority := high) : ToExpr String := ⟨fun s => mkApp (mkConst ``ascii) (toExpr (s.toList.map (·.toNat))), mkConst ``String⟩
end Ascii
def wordLines (folder : System.FilePath) : IO (List (String × List (List ℕ))) := do
  let lines := (← IO.FS.lines (folder / "choices" / "words")).toList.map fun l => let x := l.splitOn; (x.head!, x.tail.map (·.toNat!))
  pure ((lines.splitBy (·.1 == ·.1)).map fun l => (l.head!.1, l.map (·.2)))
def onceOf (P : KL.Menu.Depth) (file : Choices) : Menu.Class :=
  { host := match P.grade with | .made z _ | .far z _ => z | _ => ⟨0, false, false, false, 0, 0, 0, 0, [], []⟩, cells := KL.Ints.exp16 17 true
    terms := ⟨manner, 262144, 0, 0⟩, cards := 8, slots := 2, spans := @KL.Spec.Reach.spans P.reach, chunks := P.far.toNat, file }
open Ascii in
def wordsData (n : Lean.Name) (folder : System.FilePath) : CoreM Unit := do chunked n "wordLine" (← wordLines folder)
end Consts
