module

public import Frontier.RudolphAmbientSum.Proofs
public import Frontier.RudolphSmoothReparam.Proofs
public import Mathlib.LinearAlgebra.Complex.Determinant

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphAmbientOriented
open Frontier.RudolphAmbient Frontier.RudolphAmbientMove Frontier.RudolphAmbientSum
  Frontier.RudolphSmoothReparam
open scoped ComplexConjugate

/-- Equality of embedded oriented images. -/
def Oriented (k l : Loop) : Prop :=
  k '' circle1 = l '' circle1 ∧
  ∀ z ∈ circle1, ∀ w ∈ circle1, k z = l w →
    ∃ a : ℝ, 0 < a ∧ tangent k z = a • tangent l w

/-- Ambient isotopy on the sphere as a pair of smooth families.
The inverse identities are only imposed on the sphere, with no
radius condition on the smooth extensions. -/
structure SphereMotion (F G : Timed) : Prop where
  forward : SmoothNear (J ×ˢ sphere3) F
  backward : SmoothNear (J ×ˢ sphere3) G
  start : ∀ x ∈ sphere3, F (0,x) = x
  sphere : ∀ t ∈ J, MapsTo (atTime F t) sphere3 sphere3
  back : ∀ t ∈ J, MapsTo (atTime G t) sphere3 sphere3
  inverse : ∀ t ∈ J, InvOn (atTime G t) (atTime F t) sphere3 sphere3

def Ambient (k l : Loop) : Prop :=
  ∃ F G, SphereMotion F G ∧ Oriented (atTime F 1 ∘ k) l

abbrev Orient_Stmt : Prop :=
  ∀ k l, Knot k → Knot l → Oriented k l → (∃ v, Lift k l v) ∧ Track l k

abbrev Sphere_Stmt : Prop :=
  ∀ k l, Knot k → Knot l → (Isotopic k l ↔ Ambient k l)

def reflection : E →ₗ[ℝ] E :=
  LinearMap.prodMap LinearMap.id Complex.conjAe.toLinearEquiv.toLinearMap

abbrev Mirror_Stmt : Prop :=
  reflection.det = -1 ∧ (∀ x, radiusSq (reflection x) = radiusSq x) ∧
  ∀ k, Knot k → ∀ z ∈ circle1, inverse k z = reflection (k (conj z)) ∧
    tangent (inverse k) z = -reflection (tangent k (conj z))

end Frontier.RudolphAmbientOriented
end
