-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Expands
import Sets.Bf1616K128K.Expands
import Sets.Bf1616K128KTotals.Expands
import Sets.Bf164KClassifier.Expands
import Sets.Bf168K.Expands
import Sets.Bf168KAlone.Expands
import Sets.Bf168KPacked.Expands
import Sets.Bf16Alone.Expands
import Sets.Bf16Classifier.Expands
import Sets.Bf16Packed.Expands
import Sets.Fastest.Expands
import Sets.Fastest256K.Expands
import Sets.Fastest8K.Expands
import Sets.Fastest8KClassifier.Expands
import Sets.Fastest8KPacked.Expands
import Sets.FastestClassifier.Expands
import Sets.FastestPacked.Expands
import Sets.FastestQuiet.Expands
import Sets.Hidden.Expands
import Sets.Hidden128K.Expands
import Sets.Hidden8K.Expands
import Sets.HiddenBf16.Expands
import Sets.HiddenBf168K.Expands
import Proofs.Family.BuiltTwins
import Proofs.Stated.Published

/-! The runs of the text. Only what rests on them imports this file. -/
set_option maxRecDepth 100000
namespace Statements.Published
open Readable Sets
theorem root (k) (x : (Fastest.clan k).Expands) : (Fastest.clan k).HasRoot Fastest.rooted :=
  .shared (S := Fastest.family.toRoster) ⟨Fastest.named, Fastest.twinExpands⟩ (Fastest.first k).1.1 (Fastest.first k).1.2.1 (Fastest.chosen k)
theorem blended (k) (x : (HiddenBf16.clan k).Expands) : (HiddenBf16.clan k).HasRoot HiddenBf16.rooted HiddenBf16.proofs :=
  .along (S := (HiddenBf16.clan false).toRoster) ⟨HiddenBf16.named, HiddenBf16.twinExpands⟩ (HiddenBf16.first k).1.2.1 (HiddenBf16.kin ..).2 fun p => (x.keys 0 p).imp fun _ => And.left
instance expands : ∀ n : Published, n.Expands
  | fastest => have x : (Fastest.clan 0).Expands := ⟨fun i => (Fastest.at_eq i).1 ▸ Fastest.expands i⟩; ⟨x, root _ x⟩
  | fastestPacked => have x : (Fastest.clan 1).Expands := ⟨fun i => (FastestPacked.at_eq i).1 ▸ FastestPacked.expands i⟩; ⟨x, root _ x⟩
  | fastestQuiet => have x : (Fastest.clan 2).Expands := ⟨fun i => (FastestQuiet.at_eq i).1 ▸ FastestQuiet.expands i⟩; ⟨x, root _ x⟩
  | fastestClassifier => have x : (Fastest.clan 3).Expands := ⟨fun i => (FastestClassifier.at_eq i).1 ▸ FastestClassifier.expands i⟩; ⟨x, root _ x⟩
  | fastest8K => have x : (Fastest.clan 4).Expands := ⟨fun i => (Fastest8K.at_eq i).1 ▸ Fastest8K.expands i⟩; ⟨x, root _ x⟩
  | fastest8KPacked => have x : (Fastest.clan 5).Expands := ⟨fun i => (Fastest8KPacked.at_eq i).1 ▸ Fastest8KPacked.expands i⟩; ⟨x, root _ x⟩
  | fastest8KClassifier => have x : (Fastest.clan 6).Expands := ⟨fun i => (Fastest8KClassifier.at_eq i).1 ▸ Fastest8KClassifier.expands i⟩; ⟨x, root _ x⟩
  | fastest256K => have x : (Fastest.clan 7).Expands := ⟨fun i => by have := Fastest256K.expands i.rev; fin_cases i <;> exact this⟩; ⟨x, root _ x⟩
  | bf16 => have x : Bf16.family.Expands := ⟨fun i => (Bf16.at_eq i).1 ▸ Bf16.expands i⟩; ⟨x, Bf16.sails.hasRoot x ⟨Bf16.named, Bf16.twinExpands⟩⟩
  | bf16Packed => have x : Bf16Packed.family.Expands := ⟨fun i => (Bf16Packed.at_eq i).1 ▸ Bf16Packed.expands i⟩; ⟨x, Bf16Packed.sails.hasRoot x ⟨Bf16.named, Bf16.twinExpands⟩⟩
  | bf16Classifier => have x : Bf16Classifier.family.Expands := ⟨fun i => (Bf16Classifier.at_eq i).1 ▸ Bf16Classifier.expands i⟩; ⟨x, Bf16Classifier.sails.hasRoot x ⟨Bf16.named, Bf16.twinExpands⟩⟩
  | bf168K => have x : Bf168K.family.Expands := ⟨fun i => (Bf168K.at_eq i).1 ▸ Bf168K.expands i⟩; ⟨x, Bf168K.sails.hasRoot x ⟨Bf16.named, Bf16.twinExpands⟩⟩
  | bf168KPacked => have x : Bf168KPacked.family.Expands := ⟨fun i => (Bf168KPacked.at_eq i).1 ▸ Bf168KPacked.expands i⟩; ⟨x, Bf168KPacked.sails.hasRoot x ⟨Bf16.named, Bf16.twinExpands⟩⟩
  | bf164KClassifier => have x : Bf164KClassifier.family.Expands := ⟨fun i => (Bf164KClassifier.at_eq i).1 ▸ Bf164KClassifier.expands i⟩; ⟨x, Bf164KClassifier.sails.hasRoot x ⟨Bf16.named, Bf16.twinExpands⟩⟩
  | bf1616K128KTotals => have x : Bf1616K128KTotals.family.Expands := ⟨fun i => (Bf1616K128KTotals.at_eq i).1 ▸ Bf1616K128KTotals.expands i⟩; ⟨x, Bf1616K128KTotals.sails.hasRoot x ⟨Bf16.named, Bf16.twinExpands⟩⟩
  | bf1616K128K => have x : Bf1616K128K.family.Expands := ⟨fun i => (Bf1616K128K.at_eq i).1 ▸ Bf1616K128K.expands i⟩; ⟨x, Bf1616K128K.sails.hasRoot x ⟨Bf16.named, Bf16.twinExpands⟩⟩
  | bf16Alone => have x : Bf16Alone.family.Expands := ⟨fun i => (Bf16Alone.at_eq i).1 ▸ Bf16Alone.expands i⟩; ⟨x, Bf16Alone.sails.hasRoot x ⟨Bf16Alone.named, Bf16Alone.twinExpands⟩⟩
  | bf168KAlone => have x : Bf168KAlone.family.Expands := ⟨fun i => (Bf168KAlone.at_eq i).1 ▸ Bf168KAlone.expands i⟩; ⟨x, Bf168KAlone.sails.hasRoot x ⟨Bf16Alone.named, Bf16Alone.twinExpands⟩⟩
  | hiddenBf16 => have x : (HiddenBf16.clan false).Expands := ⟨fun i => (HiddenBf16.at_eq i).1 ▸ HiddenBf16.expands i⟩; ⟨x, blended _ x⟩
  | hiddenBf168K => have x : (HiddenBf16.clan true).Expands := ⟨fun i => (HiddenBf168K.at_eq i).1 ▸ HiddenBf168K.expands i⟩; ⟨x, blended _ x⟩
  | hidden => ⟨⟨fun i => (Hidden.at_eq i).1 ▸ Hidden.expands i⟩, Hidden.hasName, Hidden.twinExpands⟩
  | hidden8K => ⟨⟨fun i => (Hidden8K.at_eq i).1 ▸ Hidden8K.expands i⟩, Hidden8K.hasName, Hidden8K.twinExpands⟩
  | hidden128K => ⟨⟨fun i => (Hidden128K.at_eq i).1 ▸ Hidden128K.expands i⟩, Hidden128K.hasName, Hidden128K.twinExpands⟩
end Statements.Published
theorem Bridged.publishedProtocolsExpand : delta% Statements.Stated.publishedProtocolsExpand := Statements.Published.expands
