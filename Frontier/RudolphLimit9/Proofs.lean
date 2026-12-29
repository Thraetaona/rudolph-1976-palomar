module

public import Frontier.RudolphLimit9.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4400000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphLimit9



open Frontier.RudolphSpace Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphHeight
  Frontier.RudolphPhase Frontier.RudolphTowers Frontier.RudolphXPage Frontier.RudolphYLine
  Frontier.RudolphTower Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphLift
  Frontier.RudolphTransport Frontier.RudolphSeamOrbit Frontier.RudolphHandleCups
  Frontier.RudolphPageDual Frontier.RudolphZSurface Frontier.RudolphLagFinish

open Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphDeck5


open Frontier.RudolphLocal6 Frontier.RudolphZSurface Frontier.RudolphCaps5Mount
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphCaps5Actual
  Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphRings
  Frontier.RudolphCaps5Select Frontier.RudolphCohom6Blocks Frontier.RudolphRetain7
  Frontier.RudolphPatch7 Frontier.RudolphSense8F Frontier.RudolphSense8E
  Frontier.RudolphMesh8 Frontier.RudolphBridge8 Frontier.RudolphModel5
  Frontier.RudolphRecord8 Frontier.RudolphCohom6Collar
open Frontier.RudolphSmoothSigned Frontier.RudolphBookGlue Frontier.RudolphCaps5Arcs
  Frontier.RudolphPlaces Frontier.RudolphHelix Frontier.RudolphCohom6Disks

open Frontier.RudolphAction9 Frontier.RudolphDown9 Frontier.RudolphExtend9
  Frontier.RudolphBranch9 Frontier.RudolphLabels9 Frontier.RudolphWeight9B
theorem live : Live_Stmt := by
  intro X Y _ _ _ _ _ n m K idx pos A D Z h x G R J V stable _ E Q _ _ p s r hp _ T k M _ _ _
    f l W i v P G₀ _ _ T₀ pr th L a ca es rims U g above hs free data
  obtain ⟨D',J',d,ω,B,fi,ret,read,zero,rest⟩ :=
    RudolphLive8.live stable pr th L a ca es data
  obtain ⟨C⟩ := (RudolphActual7.actual stable pr.cover D').1
  let _ := fi
  let _ := J.symm.t2Space
  have cl : IsClosed U := stable.2.2.1.isClosed.preimage i.continuous
  let _ : CompactSpace ↥U := isCompact_iff_compactSpace.mp cl.isCompact
  let _ : T2Space (Space D'.γ) := (RudolphHaus7.haus D'.γ).2
  have sub : ∀ j c b, Set.range (rims j c b) ⊆ trim V :=
    (stable.2.2.2 G.S dvd_rfl).1
  have inj : ∀ j c b, Function.Injective (rims j c b) := by
    intro j c b z w eq
    exact congrArg Prod.fst (congrArg Prod.snd ((V j).injective eq))
  obtain ⟨δ,ori⟩ := RudolphDown9.orient rims sub
  obtain ⟨along,joint⟩ := RudolphDown9.down pr.cover pr.onto inj D' C ori
  obtain ⟨π,ex,sur,op,fib,cov,pre⟩ := RudolphBranch9.branch along
  obtain ⟨u,acts,sem,body,order⟩ :=
    RudolphAction9.descend hs pr.cover pr.onto inj D' C ori above ex sur
  have no : ¬ ∃ F : C(Space D'.γ,OnePoint ℂ), Cover F D'.w ∧ ∀ b, ∃ c, Germ F c (disk D'.γ b) := by
    rintro ⟨F,cover,germs⟩
    obtain ⟨ι,fin,A₁,B₁,perm,positive,negative,mos,_,nolabel⟩ := rest _ cover
    let _ := fin
    have label := RudolphLabels9.actual D' cover mos (fun b _ => germs b)
    obtain ⟨m₀,deg⟩ := RudolphWeight9J.constant C mos germs
    let weights := fun (j : Fin G.N) (_ : Fin (G.D.copies j)) => m₀
    have par : ∀ b : Keys i rims, Param p b.2.2.1 b.2.2.2 ((inc U).comp (D'.γ b)) := by
      intro b
      rw [show (inc U).comp (D'.γ b) = D'.frames.param b from ContinuousMap.ext (D'.rim b)]
      exact D'.frames.coord b
    obtain ⟨u₀,b,g₀,chain,bd⟩ := RudolphWeight9E.matchRims pr free L rims inj hp.out.pos par weights deg
    refine nolabel (fun j c => weights j c • RudolphWeight9B.loop) u₀ b ?_ bd ⟨g₀,chain⟩ label
    intro j c
    have hc : boundary1 RudolphWeight9B.loop = 0 := by
      change of (RudolphCircle.turn 1) - of (RudolphCircle.turn 0) = 0
      rw [RudolphCircle.turn.target,RudolphCircle.turn.source,sub_self]
    rw [map_zsmul,hc,smul_zero]
  refine ⟨D',J',d,ω,B,fi,C,ret,read,zero,δ,π,u,ori,joint,ex,sur,op,fib,cov,pre,acts,
    sem,body,order,no,?_⟩
  rintro ⟨F,cf,germ⟩
  exact no ⟨F.comp π,RudolphPull9.pull hp.out.pos ex sur fib cov sem cf germ⟩
end Frontier.RudolphLimit9
end
