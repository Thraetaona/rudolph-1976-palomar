module

public import Frontier.Portfolio08Double.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.Portfolio08Exterior
open Set Frontier.Review02Levine Frontier.RudolphSmooth Frontier.RudolphTube
open Frontier.RudolphSingular Frontier.RudolphFilled Frontier.Portfolio08Double

abbrev X (d : Loop) (e : OpenPartialHomeomorph E E) (a : ℝ) := ↥(K d e a)

def edge (d : Loop) (e : OpenPartialHomeomorph E E) (a : ℝ) : Set (X d e a) :=
  Subtype.val ⁻¹' full d e a

/-- Lift the actual meridian, with either orientation, to the connected
two-fold cover, including its entire lifted surgery boundary. -/
def Exterior (d : Loop) (e : OpenPartialHomeomorph E E) (a : ℝ) (b : Bool) : Prop :=
  CompactSpace (X d e a) ∧ IsPathConnected (edge d e a) ∧
  ∃ (x : X d e a) (t : Path x x), Integral t ∧
    (∀ u, (t u).val.val = e (1,(a : ℂ) * RudolphMeridian.angle b u)) ∧
    (∀ u, t u ∈ edge d e a) ∧
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : C(Y,X d e a)) (s : C(Y,Y)),
      Double p s ∧ T2Space Y ∧ CompactSpace Y ∧ PathConnectedSpace Y ∧
      IsPathConnected (p ⁻¹' edge d e a) ∧ Halves Y ∧
      ∃ y, p y = x ∧ ∃ q : Path y (s y), ∀ u, p (q u) = t u

abbrev Exterior_Stmt : Prop :=
  ∀ (k : ℝ → Space), Slice .smooth k →
    ∃ d e r, Disk (Portfolio08Cayley.rim k) d ∧ Tube d e r ∧ 0 < r ∧
    ∀ a, 0 < a → a < r →
      RudolphDiskGluing.Gluing e a false ∧ RudolphDiskGluing.Gluing e a true ∧
      RudolphZeroSurgery.Slopes e a ∧ ∀ b, Exterior d e a b

end Frontier.Portfolio08Exterior
