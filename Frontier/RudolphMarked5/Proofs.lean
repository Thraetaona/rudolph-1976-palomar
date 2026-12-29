module

public import Frontier.RudolphMarked5.Statements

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

namespace Frontier.RudolphMarked5

open Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas Frontier.RudolphCaps5Glue
  Frontier.RudolphEichlerDivisors Frontier.RudolphPlaces Frontier.RudolphYLine
  Frontier.RudolphZSurface Frontier.RudolphTowers Frontier.RudolphAtlas4
open Frontier.RudolphFlight Frontier.RudolphMonodromy Frontier.RudolphMeasured
  Frontier.RudolphPageDual Frontier.RudolphDual4Rank Frontier.RudolphReduce5
  Frontier.RudolphRealCut Frontier.RudolphReduction Frontier.RudolphModel5 Frontier.RudolphEichler Frontier.RudolphPhase Frontier.RudolphRimAction Frontier.RudolphCaps5Moves

theorem period : Period_Stmt := by
  intro X Y E Q _ _ _ _ p s r n _ _ T K M _ _ _ B f l i a v P A D
  have stay : Set.MapsTo v A A := by
    intro y hy
    obtain ⟨z,_,e⟩ := D.onBase ⟨y,hy⟩
    exact e ▸ z.property
  let u (x : A) : A := ⟨v x.val,stay x.property⟩
  have sm : Function.Semiconj (base D.γ) u D.w := by
    intro y
    obtain ⟨z,h,e⟩ := D.onBase y
    exact (congrArg (base D.γ) (show u y = z from Subtype.ext e.symm)).trans h.symm
  have sv : Function.Semiconj (Subtype.val : ↥A → Y) u v := fun _ => rfl
  refine ⟨stay,?_⟩
  intro y hy
  let x : A := ⟨y,hy⟩
  have act : u^[s*p] x = x := (closes D.γ).injective
    (((sm.iterate_right (s*p)) x).trans (D.order _))
  exact ((sv.iterate_right (s*p)) x).symm.trans (congrArg Subtype.val act)

theorem report : Report_Stmt := by
  intro X G _ _ _ K A F W l u h x N p prime Y C _ _ _ _ k V _ _ _ B f d le R T j s r z
    c E _ i a P D tot hc keep fill enough nd pos v someCap
  obtain ⟨b,read,_⟩ := tot.2.2.2 c hc
  have all (U) (D : Capped i a v U P) :=
    RudolphModel5.actual R tot hc fill enough _ (keep _) U (s*p)
      (period D).1 (Nat.mul_pos pos prime.out.pos) (period D).2 b read (nd b read)
  obtain ⟨U,⟨cap⟩⟩ := someCap
  exact ⟨b,read,nd b read,(all U cap).1,fun U D => (all U D).2⟩

theorem close : Close_Stmt := by
  intro X G _ _ _ K A F W l u h x N p prime Y C _ _ _ _ k V _ _ _ B f d le R T j s r z
    c E _ i a P v data cmp
  obtain ⟨b,read,nd,_,models⟩ := data
  obtain ⟨U,D,b',rd,ω,t,J,desc,compat,m,C',⟨mark⟩,⟨act⟩⟩ := cmp
  obtain rfl := RudolphPassage.unique read rd
  obtain ⟨fin,_,_,_,_,_,_,_,S,eq,_⟩ := models U D
  obtain ⟨atl,_,action,e,angles⟩ := RudolphCaps5Atlas.atlas D mark act
  intro b' rb
  obtain rfl := RudolphPassage.unique read rb
  refine ⟨nd,Page b (seams b U),inferInstance,inferInstance,fin,ω,J,t,compat,?_,m,atl,action,e,angles⟩
  refine ⟨seams b U,?_,?_,projection b (seams b U),Submodule.mkQ_surjective _,desc.1,desc.2⟩
  · rw [← eq]; exact S.iso
  · rw [← eq]; exact S.invariant

end Frontier.RudolphMarked5
end
