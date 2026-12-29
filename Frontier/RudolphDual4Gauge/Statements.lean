module

public import Frontier.RudolphDual4Cover.Proofs
public import Frontier.RudolphSweep.Proofs
public import Canon.Bridge.Proofs.Manifold3.RelativeCapDuality
public import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapTheoryPoint

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Gauge
open Canon Frontier.RudolphDual4Tails
open scoped LaurentPolynomial
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A principal cyclic cover, with no connectedness condition on the
inverse image of the manifold boundary. -/
structure Cyclic (p : C(X,Y)) (t : ℤ → C(X,X)) : Prop extends Shifts t where
  cover : IsCoveringMap p
  onto : Function.Surjective p
  down : ∀ n x, p (t n x) = p x
  orbit : ∀ x y, p x = p y → ∃! n, t n x = y

structure Gauge (p : C(X,Y)) (t : ℤ → C(X,X)) where
  index : X → ℤ
  shift : ∀ n x, index (t n x) = n + index x
  normalized : ∀ {n}, SingularSimplex Y n → SingularSimplex X n
  proj : ∀ {n} (s : SingularSimplex Y n), p.comp (normalized s) = s
  zero : ∀ {n} (s : SingularSimplex Y n), index (normalized s (simplexVertex 0)) = 0
  recover : ∀ {n} (a : SingularSimplex X n),
    (t (index (a (simplexVertex 0)))).comp (normalized (p.comp a)) = a

abbrev Gauge_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X,Y)} {t : ℤ → C(X,X)},
    Cyclic p t → Nonempty (Gauge p t)

/-- The Laurent twist is determined on every simplex by the difference
of the two sheet indices of a lift. -/
abbrev Transport_Stmt : Prop :=
  ∀ (k : Type) [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X,Y)} {t : ℤ → C(X,X)} (G : Gauge p t),
    ∃ θ : EdgeTwist Y k[T;T⁻¹], ∀ {n} (a : SingularSimplex X n) (y : ClosedSimplex n),
      (θ.height (p.comp a) y).val = LaurentPolynomial.T
        (G.index (a y) - G.index (a (simplexVertex 0)))
end
end Frontier.RudolphDual4Gauge
