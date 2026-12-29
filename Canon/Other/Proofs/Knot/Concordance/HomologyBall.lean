module

public import Canon.Other.Proofs.Manifold.SingularHomology
public import Canon.Other.Proofs.Manifold.Topological

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000


/-!
# Integral homology four-balls
-/

noncomputable section

namespace Canon

/-- An integral homology four-ball: a compact connected topological four-manifold with boundary
whose integral singular homology vanishes in positive degrees, so that it has the homology of a
point.

-/
structure IsIntegralHomologyFourBall (X : Type) [TopologicalSpace X] : Prop where
  isManifold : IsTopologicalManifoldWithBoundary 4 X
  compactSpace : CompactSpace X
  connectedSpace : ConnectedSpace X
  homology_eq_zero : ∀ k : ℕ, 0 < k → Subsingleton (singularHomology k X)

end Canon

-- MODIFIED FOR THE RUDOLPH FORMALIZATION. This file was ported from Quantum topology in Lean
-- to Lean 4.34.1 and the pinned Mathlib. See ThirdParty/CHANGES.md and ThirdParty/NOTICE.
