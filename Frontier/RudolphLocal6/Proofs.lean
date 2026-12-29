module

public import Frontier.RudolphLocal6.Statements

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

namespace Frontier.RudolphLocal6

open Frontier.RudolphSpace Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphHeight
  Frontier.RudolphPhase Frontier.RudolphTowers Frontier.RudolphXPage Frontier.RudolphYLine
  Frontier.RudolphTower Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphLift
  Frontier.RudolphTransport Frontier.RudolphSeamOrbit Frontier.RudolphHandleCups
  Frontier.RudolphPageDual Frontier.RudolphZSurface Frontier.RudolphLagFinish

open Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphDeck5

open Finsupp Frontier.RudolphShiftHomology

theorem whole : Whole_Stmt := by
  intro X Y G k _ _ _ _ _ _ _ _ _ _ p T pr U V L a ha w z ne c mc
  have h : boundary2 (L.tri a) = 0 := by rw [L.one,ha,map_zero]
  have ny : ∃ y, ¬ IsRelNull ∅ {y} (sweep c (L.tri a)) := by
    by_contra! all
    obtain ⟨d,hd⟩ := RudolphLocal5.zero V _ (sweeps mc _ h) all
    have e := congrArg (pushTwisted ℤ (extend p) 3) hd
    rw [chainBoundary_pushTwisted,RudolphDeck5.transport,(normLaw pr L a).1,sweep,map_nsmul,map_nsmul,
      ← natCast_zsmul] at e
    apply visible mc a w z ne
    apply RudolphLocal5.zero U _ (sweeps mc _ ha)
    intro x
    by_contra bad
    apply (generator U _ (sweeps mc _ ha) x bad).2.1 (Nat.card G)
      (Int.natCast_ne_zero.mpr Nat.card_pos.ne')
    exact ⟨_,by rw [e,sweep,sub_self]; exact zero_mem _⟩
  obtain ⟨⟨y,t⟩,hy⟩ := ny
  rintro ⟨x,u⟩ hx
  let path := PathConnectedSpace.somePath (p y) (p x)
  let q := pr.cover.liftPath path.toContinuousMap y path.source
  have last : p (q 1) = p x :=
    (congrFun (pr.cover.liftPath_lifts _ _ path.source) 1).trans path.target
  obtain ⟨g,hg⟩ := pr.orbit x (q 1) last.symm
  have joined : Joined (y,t) (q 1,u) :=
    ⟨(⟨q,pr.cover.liftPath_zero _ _ path.source,rfl⟩ : Path y (q 1)).prod
      (PathConnectedSpace.somePath t u)⟩
  apply (generator V _ (sweeps mc _ h) _ hy).2.2 _ joined
  have eq : extend (T g) (x,u) = (q 1,u) := Prod.ext hg rfl
  have hh := hx.pushTwisted (extend (T g)) (B' := ∅) (L := {(q 1,u)}) (by simp)
    (fun _ bad he => bad (RudolphDeck5.inject pr g (Eq.trans he eq.symm)))
  rwa [RudolphDeck5.transport,(normLaw pr L a).2 g] at hh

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
  exact ⟨t₂', cp', thick', whole pr thick thick' L c cycle w z nz⟩

end Frontier.RudolphLocal6
end
