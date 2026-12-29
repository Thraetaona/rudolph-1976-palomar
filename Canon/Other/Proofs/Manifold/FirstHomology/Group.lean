module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.Abelianization.Defs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000


/-!
# The abelianised fundamental group

The abelianisation of the fundamental group at a base point, written additively. By the Hurewicz
theorem it is the first integral homology group of the path component of the base point, so the
whole first homology when the space is path-connected.
-/

noncomputable section

namespace Canon

/-- The abelianisation of the fundamental group of a space at a base point, written additively.
For a path-connected space it is isomorphic to first integral singular homology; in general it
sees only the path component of the base point.
-/
abbrev AbelianizedFundamentalGroup (X : Type*) [TopologicalSpace X] (x : X) : Type _ :=
  Additive (Group.Abelianization (FundamentalGroup X x))

end Canon

-- MODIFIED FOR THE RUDOLPH FORMALIZATION. This file was ported from Quantum topology in Lean
-- to Lean 4.34.1 and the pinned Mathlib. See ThirdParty/CHANGES.md and ThirdParty/NOTICE.
