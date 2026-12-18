-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the types of houses. -/
import Direct.RunStage
import Protocol.Mixed.Housed
noncomputable section
namespace Readable.Direct
instance : Plain Tenancy := {}
twin_structure Tenant House Veiled Lodging
attribute [instance 2000] Lodging.sem
twin pagesFor houseShape Lodging.tenants Lodging.kept Lodging.unhoused
end Readable.Direct
