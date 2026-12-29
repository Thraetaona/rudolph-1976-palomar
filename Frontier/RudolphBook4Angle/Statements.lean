module

public import Frontier.RudolphBookActual.Proofs
public import Frontier.RudolphMeridianLog.Proofs
public import Frontier.RudolphZeroSurgery.Proofs

@[expose] public section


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

namespace Frontier.RudolphBook4Angle

abbrev Torus := Circle × Circle
abbrev Motion := C(I × Torus,Circle)

def first (f : C(Torus,Circle)) : C(Circle,Circle) :=
  ⟨fun z => f (z,1),by fun_prop⟩

def Untwisted (f : C(Torus,Circle)) : Prop :=
  ∃ y : C₂ Circle, boundary2 y = of ((first f).comp turn.toContinuousMap)

def Fiberwise (f : C(Torus,Circle)) : Prop :=
  ∀ z : Circle, Function.Injective (fun w => f (z,w))

/-- A single sign on every component of the coordinate torus. At all
intermediate radii this is a homeomorphism in the normal direction. -/
def Straightens (f : C(Torus,Circle)) (s : Bool) (A : Motion) : Prop :=
  (∀ z w, A (0,z,w) = orient s w) ∧
  (∀ z w, A (1,z,w) = f (z,w)) ∧
  ∀ t z, Function.Bijective (fun w => A (t,z,w))

abbrev Angle_Stmt : Prop :=
  ∀ f : C(Torus,Circle), Fiberwise f → Untwisted f → ∃ s A, Straightens f s A

abbrev Log_Stmt : Prop :=
  ∀ f : C(Torus,Circle), Untwisted f →
    ∃ g : C(Circle,ℝ), ∀ z, Circle.exp (g z) = f (z,1)

end Frontier.RudolphBook4Angle
end
