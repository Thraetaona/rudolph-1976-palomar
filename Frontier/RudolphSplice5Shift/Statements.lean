module

public import Frontier.RudolphSplice5Germ.Proofs
public import Frontier.RudolphAmbientSum.Proofs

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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip Frontier.RudolphSplice5Window
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Axes
open scoped ContDiff
open Frontier.RudolphSplice5Germ Frontier.RudolphAmbientBoost Frontier.RudolphAmbientSum
namespace Frontier.RudolphSplice5Shift

/-- One smooth formula for both moving arcs, including the starting time. -/
def family (a b : Loop) (u : ℝ) : Loop :=
  fun z => RudolphAmbientBoost.push a u z + RudolphAmbientBoost.push b (-u) z - standard z

def FreeSide (s : ℝ) (k : Loop) :=
  Knot k ∧ ∀ z ∈ circle1,
    (s*z.im ≤ 1/2 → k z = standard z) ∧ (1/2 < s*z.im → 1/2 < s*(k z).1.im)

abbrev Smooth_Stmt : Prop :=
  ∀ {a b}, Knot a → Knot b →
    SmoothNear (Icc (0:ℝ) 1 ×ˢ circle1) (fun p => family a b (p.1/2) p.2)

abbrev Moving_Stmt : Prop :=
  ∀ {a b c}, Splice a b c → ∀ u : ℝ, 0 < u → u < 1 →
    Upper (RudolphAmbientBoost.push a u) ∧ Lower (RudolphAmbientBoost.push b (-u)) ∧
    (∀ z ∈ circle1, 0 ≤ z.im → family a b u z = RudolphAmbientBoost.push a u z) ∧
    (∀ z ∈ circle1, z.im ≤ 0 → family a b u z = RudolphAmbientBoost.push b (-u) z)

abbrev Slack_Stmt : Prop :=
  ∀ {a b c}, Splice a b c →
    ∃ x y z, Isotopic a x ∧ Isotopic b y ∧ Isotopic c z ∧
      FreeSide 1 x ∧ FreeSide (-1) y ∧ Splice x y z

end Frontier.RudolphSplice5Shift
end
