module

public import Frontier.RudolphPassage.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPassage
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine Frontier.RudolphTowers Frontier.RudolphStokes Frontier.RudolphPageH1 Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphPageDual Frontier.RudolphCircle Frontier.RudolphMonodromy Frontier.RudolphOriented Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphHandleCharacters Frontier.RudolphSeamPaths Frontier.RudolphSeamExact Frontier.RudolphSeamLines Frontier.RudolphSpace Frontier.RudolphLift Frontier.RudolphTransport Frontier.RudolphCharacters Frontier.RudolphWedge Frontier.RudolphTower Frontier.RudolphZHolonomy Frontier.RudolphTube Frontier.RudolphAlternative Frontier.RudolphNodeData Frontier.RudolphTogether Frontier.RudolphLiftSum FreeAddCommGroup
open scoped unitInterval
noncomputable section

theorem unique {X k : Type} [TopologicalSpace X] [Field k] {c : C₂ X}
    {b a : LinearMap.BilinForm k (H1 k X)} (r : reads c b) (s : reads c a) : b = a := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact (r u v).trans (s u v).symm

set_option maxHeartbeats 1600000 in
theorem offer : Offer_Stmt := by
  intro n m p hp kn idx pos G v ζ rev d e a x deg Z t A F h rad sel tube ha lt
    mer reg le D T r s U B H _ _ α M _ _ _ R i cont rot div nz pow seam cyc ref layers
  refine ⟨layers,?_⟩
  intro P rel E
  refine Exists.elim (RudolphHandleCups.cycle P rel) ?_
  intro c ce
  have hc := ce.1
  have ev : Evaluates P c := ce.2
  refine Exists.elim (RudolphHandleSpectrum.identify sel E ev) ?_
  intro q qe
  refine Exists.elim (cyc.2.2.2 c hc) ?_
  intro ω oe
  have rd := oe.1
  have eval := oe.2.2.2
  have readers := qe.2.2.2 ω rd
  have conj := qe.1
  have diag := qe.2.1
  have nd := readers.1
  have split := readers.2.1
  have weight := readers.2.2
  refine ⟨c,q,ω,hc,ev,rd,conj,diag,qe.2.2.1,nd,split,weight,?_⟩
  intro keep
  let L := Classical.choice (RudolphLiftSum.lifts layers.1)
  have y := layers.2 L c hc keep
  refine Exists.elim y.2.2 ?_
  intro w wr
  refine Exists.elim wr ?_
  intro u both
  refine ⟨L,w,u,y.1,y.2.1,both.1,both.2,(eval w both.1).1,?_⟩
  intro base S
  refine Exists.elim (RudolphSeamExact.holonomy sel tube ha lt mer reg le D
    base S T r s rot nz H pow seam c keep q ω rd diag weight) ?_
  intro z zh
  refine ⟨z,zh.1,zh.2.1,zh.2.2.1,zh.2.2.2,?_⟩
  intro boundary
  have ch := touch cont E ev boundary
  refine Exists.elim (RudolphAlternative.orientation le D cyc c hc 1 keep w both.1 ch) ?_
  intro ω' ori
  have o := ori.choose_spec
  have lag := o.2.2.2.2.2
  rw [unique o.1 rd] at lag
  refine ⟨lag,RudolphSeamLines.actual sel le D cyc c keep q ω rd conj diag nd split lag zh.2.1,?_⟩
  intro real cuts
  refine Exists.elim (RudolphAlternative.count G v p ζ rev sel le D cyc c hc keep w both.1 ch) ?_
  intro ω'' count
  have go := count.2
  rw [unique count.1 rd] at go
  exact (go q conj diag nd split
    (fun l hl => node div nz ref y.1 y.2.1 both.2 real (cuts l hl))).2.2

end
end Frontier.RudolphPassage
