module

public import Frontier.RudolphSense8D.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphSense8D

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


open Frontier.RudolphSense8B

theorem away : Away_Stmt := by
  intro X Y _ _ f U hf a b u eq
  let q : C(Y,↥(Uᶜ : Set X)) := ⟨fun y => ⟨f y,hf y⟩,by fun_prop⟩
  refine ⟨push₂ q u,0,?_⟩
  rw [eq,add_sub_cancel_left,map_zero,add_zero,RudolphDeck5.comp]
  rfl

theorem compare : Compare_Stmt := by
  intro X Y G B _ _ _ _ _ _ _ _ p T pr th L a ca es A ne γ C J d ω M cd rt u b bd r cr off
  obtain ⟨c,mc⟩ := RudolphDual4Coordinates.coordinates
  let R := push₂ (inc (interior A)ᶜ) b
  have edge : push₁ (inc (p ⁻¹' A)) (boundary2 u) = -L.edge (boundary2 R) := by
    unfold R
    rwa [natural₂]
  obtain ⟨m,k,hk,same⟩ := RudolphSense8C.orbit pr th L a R A ne u ca es edge c mc
  have rep : Replacement γ (push₂ (inc (p ⁻¹' A)) u + L.tri R) r := by
    refine ⟨u,?_,off⟩
    obtain ⟨v,hv⟩ := RudolphSense8C.support pr L (interior A)ᶜ b
    refine away (inc (p ⁻¹' (interior A)ᶜ)) _ ?_ _ _ v (congrArg (_ + ·) hv)
    intro y h
    exact y.property (pr.cover.isOpenMap.interior_preimage_subset_preimage_interior h)
  have cy : boundary2 (L.tri a) = 0 := by rw [L.one,ca,map_zero]
  exact ⟨m,k,hk,RudolphSense8A.cups mc m k
    (RudolphSense8B.transfer C J M cy cd cr rt rep mc m k same)⟩

end Frontier.RudolphSense8D
end
