module

public import Frontier.RudolphAnnulus8K.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion
  Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust
  Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid
  Frontier.RudolphClassical7Wide Frontier.RudolphClassical7Widen
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F Frontier.RudolphAnnulus8G Frontier.RudolphAnnulus8H Frontier.RudolphAnnulus8I Frontier.RudolphAnnulus8J Frontier.RudolphAnnulus8K
namespace Frontier.RudolphAnnulus8L

/-- Product-annulus concordance. The derivative is taken in the two
independent parameters time and angle. The first output coordinate can
have arbitrary critical points. Both endpoint orientations are specified. -/
structure Movie (k l : Loop) (A : Film) : Prop where
  smooth : ∀ p ∈ Cylinder, ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ A x
  inj : InjOn A Cylinder
  rank : ∀ t ∈ J, ∀ z ∈ circle1, Function.Injective (fderiv ℝ (A ∘ coordinates z) (t,0))
  round : ∀ p ∈ Cylinder, (A p).2 ∈ sphere3
  inner : ∀ z ∈ circle1, (A (0,z)).1 = 0
  outer : ∀ z ∈ circle1, (A (1,z)).1 = 1
  lower : ∀ p ∈ Cylinder, 0 < p.1 → 0 < (A p).1
  upper : ∀ p ∈ Cylinder, p.1 < 1 → (A p).1 < 1
  beginOriented : Oriented (fun z => (A (0,z)).2) l
  endOriented : Oriented (fun z => (A (1,z)).2) k

def rolled (r : ℝ) (A : Film) : Loop := pointIn r ∘ A ∘ pullOut r
def unrolled (r : ℝ) (a : Loop) : Film := pointOut r ∘ a ∘ pushIn r

abbrev Rank_Stmt : Prop :=
  ∀ {r A k l}, r ∈ Ioo (0:ℝ) 1 → Movie k l A →
    ∀ z ∈ annulus r, Function.Injective (fderiv ℝ (rolled r A) z)

abbrev Cylinder_Stmt : Prop :=
  ∀ {r a k l}, Knot k → Knot l → Band k l r a →
    ∀ t ∈ J, ∀ z ∈ circle1,
      Function.Injective (fderiv ℝ (unrolled r a ∘ coordinates z) (t,0))

end Frontier.RudolphAnnulus8L
end
