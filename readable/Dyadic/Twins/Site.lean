-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of sites and long numbers. -/
import Dyadic.RelationTwin
import Dyadic.Numbers
import Protocol.Floats.Site
noncomputable section
namespace Readable.Direct.Dy
open Readable.Bfloat Bfloat
instance : Plain KL.Bf16.Entry := {}
instance : Plain KL.Spec.Lin := {}
twin_structureD Site Sites
twinD two exact closeAfter placed spelled sums Readable.Bfloat.formAt Site.form sitesOn Site.summing Site.equals Site.masking Site.id Site.liesIn Site.on sitesOf
twinD entryTable siteTable wordTable numberIn words signedIn squares Site.squareWords
end Readable.Direct.Dy
