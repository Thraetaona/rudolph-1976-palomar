module

public import Frontier.RudolphPeriod5.Statements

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

namespace Frontier.RudolphPeriod5

open Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas Frontier.RudolphCaps5Glue
  Frontier.RudolphEichlerDivisors Frontier.RudolphPlaces Frontier.RudolphYLine
  Frontier.RudolphZSurface Frontier.RudolphTowers Frontier.RudolphAtlas4
open Frontier.RudolphFlight Frontier.RudolphMonodromy Frontier.RudolphMeasured
  Frontier.RudolphPageDual Frontier.RudolphDual4Rank Frontier.RudolphReduce5
  Frontier.RudolphRealCut Frontier.RudolphReduction Frontier.RudolphModel5 Frontier.RudolphEichler Frontier.RudolphPhase Frontier.RudolphRimAction Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Open Frontier.RudolphMarked5 Frontier.RudolphXHodge

theorem iso : Iso_Stmt := by
  rintro X Y _ _ i A c b ⟨U,V,ou,ov,h,s,t⟩ cov hc rd
  exact inf_eq_left.mpr (RudolphSeparate5.cover i cov A U V ou ov h s t c hc b rd)

theorem resolve : Resolve_Stmt := by
  intro X Y E Q _ _ _ _ p s r n _ _ T K M _ _ _ B f l i a v P c L A two cov hc rep D
  obtain ⟨b,rd,nd,_,data⟩ := rep
  have eq := iso two cov hc rd
  have all := data _ D
  unfold Model at all
  rw [eq] at all
  obtain ⟨fin,ω,t,desc,nondeg,skew,turn,order,_,_,W,lag,stable,_⟩ := all
  have iso' := (inf_eq_left.mp (show vanishing (i ⁻¹' A) ⊓ b.orthogonal (vanishing (i ⁻¹' A)) =
    vanishing (i ⁻¹' A) from eq))
  refine ⟨D,b,rd,nd,iso',eq,fin,ω,t,desc,nondeg,skew,turn,order iso',⟨W,lag,stable⟩,?_⟩
  intro J compat
  refine ⟨RudolphXHodge.hodge ω J t W nondeg compat lag stable,?_⟩
  intro m C mark act
  refine ⟨_,D,b,rd,?_⟩
  rw [eq]
  exact ⟨ω,t,J,desc,compat,m,C,⟨mark⟩,⟨act⟩⟩

end Frontier.RudolphPeriod5
end
