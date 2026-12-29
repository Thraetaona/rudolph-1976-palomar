module

public import Frontier.RudolphAtlas4.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphAtlas4
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1 Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphSmooth Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Frontier.RudolphRealCut Frontier.RudolphXHodge Frontier.RudolphReduction Frontier.RudolphGeometry Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphSeamPaths Frontier.RudolphAlternative FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
  {u : G} {h : W.TotalSpace → ℝ} {x : X}
variable {N p : ℕ} [Fact p.Prime]
    {Y C : Type} [AddCommGroup Y] [Module (ZMod p) Y] [AddCommGroup C] [Module (ZMod p) C]

theorem useAtlas : Use_Stmt := by
  intro N p prime X G _ _ _ K A F W l u h x Y C _ _ _ _ k V _ _ _ _ _ B f i le
    R T j s r S z c D div nz tot hc keep fill rank P rest
  refine RudolphDual4Page.node (T := T) (j := j) (r := r) (z := z)
    div nz tot hc keep fill rank ?_
  intro b rd
  exact ⟨(rest b rd).1,P,(rest b rd).2⟩

end
end Frontier.RudolphAtlas4
