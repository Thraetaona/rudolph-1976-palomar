module

public import Frontier.RudolphOrbit5.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphOrbit5

open Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas Frontier.RudolphCaps5Glue
  Frontier.RudolphEichlerDivisors Frontier.RudolphPlaces Frontier.RudolphYLine
  Frontier.RudolphZSurface Frontier.RudolphTowers Frontier.RudolphAtlas4
open Frontier.RudolphFlight Frontier.RudolphMonodromy Frontier.RudolphMeasured
  Frontier.RudolphPageDual Frontier.RudolphDual4Rank Frontier.RudolphReduce5
  Frontier.RudolphRealCut Frontier.RudolphReduction Frontier.RudolphModel5 Frontier.RudolphEichler Frontier.RudolphPhase Frontier.RudolphRimAction Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Open Frontier.RudolphMarked5 Frontier.RudolphXHodge Frontier.RudolphPeriod5

theorem calculus : Calculus_Stmt := by
  intro X _ A two Y E Q _ _ _ p s r n prime _ T K M _ _ _ B f l i a v P c L pos cov hc rep D
  obtain ⟨D',b,rd,nd,iso,eq,fin,ω,t,desc,n,skew,turn,order,⟨S,lag,stable⟩,read⟩ :=
    RudolphPeriod5.resolve two cov hc rep D
  exact ⟨D',b,rd,nd,iso,eq,fin,ω,t,desc,n,skew,turn,order,⟨S,lag,stable⟩,
    RudolphHandles5Hodge.hodge n skew turn lag stable (Nat.mul_pos pos prime.out.pos) order,read⟩

theorem pull : Pull_Stmt := by
  intro X Y Z _ _ _ p f cov A h i above
  have eq : ⇑i = (level p A h).restrictPreimage f :=
    funext fun b => Subtype.ext (above b)
  rw [eq]
  exact cov.restrictPreimage _

end Frontier.RudolphOrbit5
end
