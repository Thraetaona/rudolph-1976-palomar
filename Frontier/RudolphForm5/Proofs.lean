module

public import Frontier.RudolphForm5.Statements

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

namespace Frontier.RudolphForm5

open Frontier.RudolphSpace Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphHeight
  Frontier.RudolphPhase Frontier.RudolphTowers Frontier.RudolphXPage Frontier.RudolphYLine
  Frontier.RudolphTower Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphLift
  Frontier.RudolphTransport Frontier.RudolphSeamOrbit Frontier.RudolphHandleCups
  Frontier.RudolphPageDual Frontier.RudolphZSurface Frontier.RudolphLagFinish

theorem witness : Witness_Stmt := by
  intro X k _ _ N B V _ _ c q ω f rd i lo
  by_contra! h
  apply lo.1
  funext u v
  change ω (q.symm (f u)) (q.symm (weight B (RudolphWeights.indicator B i) (f v))) = 0
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (q.symm (f u))
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    (q.symm (weight B (RudolphWeights.indicator B i) (f v)))
  rw [← hw, ← hz, rd, h]

theorem form : Form_Stmt := by
  intro d e rad a tube ha lt path x deg t Z h φ F based m reg good E V _ _ R₀ U α B H _ _ f Y D R i fin
    above moves L c cycle k _ w z nz
  let _ := fin
  let _ : Finite (E × V) := Finite.of_equiv _ H.e
  let _ : Finite E := Finite.of_injective (fun a => (a,(0 : V))) (fun _ _ e => congrArg Prod.fst e)
  let _ : Finite V := Finite.of_injective (fun c => ((0 : E),c)) (fun _ _ e => congrArg Prod.snd e)
  have cov : IsCoveringMap i := by
    have eq : ⇑i = (level Z.proj (full d e a) h).restrictPreimage f :=
      funext fun b => Subtype.ext (above b)
    rw [eq]
    exact H.further.restrictPreimage _
  have pr := RudolphTogether.sheets H.reg
    (fun q => ⟨((H.sheets q).symm (0,0)).val,((H.sheets q).symm (0,0)).property⟩)
    D R i cov above moves
  obtain ⟨t₂, cp, thick⟩ := RudolphThick5.slice tube ha lt reg good D
  obtain ⟨t₂', cp', thick'⟩ :=
    RudolphThick5.slice tube ha lt H.reg (RudolphHeight.pullback m good H) R
  let _ := RudolphThick5.connected path based reg m.one D
  exact RudolphDeck5.whole pr thick thick' L c cycle w z nz

end Frontier.RudolphForm5
end
