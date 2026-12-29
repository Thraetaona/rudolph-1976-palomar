module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs

@[expose] public section


set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphPatternFlow Frontier.RudolphBook4Frame Frontier.RudolphBook4Graph
  Frontier.RudolphBook4Join Frontier.RudolphPatternChart Frontier.RudolphBookBasis
  Frontier.RudolphBookNest Frontier.RudolphSmoothBranch Frontier.RudolphNestedLink
  Frontier.RudolphSignedBook Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphBookTrace Frontier.RudolphBookScale Frontier.RudolphBook4Axes
open Filter Complex
open scoped ContDiff ComplexConjugate
open Frontier.RudolphBook4Model
open Frontier.RudolphAmbientMove Frontier.RudolphAmbient
namespace Frontier.RudolphJacobi8

def Positive (f : E → E) (x : E) := 0 < (fderiv ℝ f x).det

abbrev Path_Stmt : Prop :=
  ∀ A : ℝ → E →L[ℝ] E, ContinuousOn A (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, Function.Injective (A t)) → A 0 = .id ℝ E → 0 < (A 1).det

abbrev Complex_Stmt : Prop :=
  ∀ (f : E → E) (x : E), DifferentiableAt ℂ f x →
    Function.Injective (fderiv ℝ f x) → Positive f x

abbrev Motion_Stmt : Prop :=
  ∀ {F G : Timed}, Move F G → ∀ x ∈ sphere3, Positive (atTime F 1) x

end Frontier.RudolphJacobi8
end
