module

public import Frontier.RudolphSplice5Turn.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift Frontier.RudolphSplice5Unary
  Frontier.RudolphBook4Angle Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Bridge Frontier.RudolphCapPage Frontier.RudolphDiskExterior
  Frontier.RudolphMeridianLog Frontier.RudolphCircle
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Ring
open Frontier.RudolphSplice5Corridor Frontier.RudolphSplice5Window
open Frontier.RudolphSplice5Turn Frontier.RudolphSplice5Sides
namespace Frontier.RudolphSplice5Mark

def twist (T : Chart) (β : C(Circle,Circle)) : Chart :=
  fun x => T (x.1,(β x.1:ℂ)*x.2)

abbrev Twist_Stmt : Prop :=
  ∀ {T a}, Tube T a → ∀ β, Tube (twist T β) a ∧
    RudolphBookSatellite.outside (twist T β) a = RudolphBookSatellite.outside T a

abbrev Adjust_Stmt : Prop :=
  ∀ {s : ℝ}, s^2 = 1 → ∀ f : C(Torus,Circle), Fiberwise f →
    ∃ (b : Bool) (β : C(Circle,Circle)) (D : C(I × Torus,Torus)), Turn s β ∧ Causes D ∧
      (∀ z, Function.Surjective (fun w => f (z,w))) ∧
      ∀ z w, D (1,z,w) = (z,β z * orient b (f (z,w)))

abbrev Mark_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k e r}, RudolphSplice5Ring.Ring k e r →
    ∀ {a}, 0 < a → a < r → ∀ {P : Type} [TopologicalSpace P] [CompactSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Unmarked W e a P i j →
      ∀ {s : ℝ}, s^2 = 1 → ∃ β, Turn s β ∧
        RudolphSplice5Sides.Signed W (twist (fun x => e (x.1,x.2)) β) a

end Frontier.RudolphSplice5Mark
end
