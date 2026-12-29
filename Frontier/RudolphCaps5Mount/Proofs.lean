module

public import Frontier.RudolphCaps5Mount.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Mount
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
noncomputable section

open Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue
  Frontier.RudolphTowers Frontier.RudolphEnds4

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}

theorem mount : Mount_Stmt := by
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P hs cov inj fin maps
    avoid agree h A contains stable per
  have f0 (j c d) : Finite (Part i (a j c d)) := by
    let _ := fin j c d
    exact (finite_range _).to_subtype
  have f1 : Finite (Keys i a) := by unfold Keys; infer_instance
  let γ (k : Keys i a) : C(Circle,↥A) :=
    ⟨fun z => ⟨h.param k z,contains _ _ _ (RudolphCaps5Arcs.sub
      (U := k.2.2.2) ((h.coord k).2.1 ▸ mem_range_self z))⟩,by fun_prop⟩
  let u (x : A) : A := ⟨v x.val,stable x.property⟩
  have period (x : A) : u^[s*p] x = x := by
    have sc : Function.Semiconj (Subtype.val : A → Y) u v := fun _ => rfl
    exact Subtype.ext (((sc.iterate_right _) x).trans (per x.val x.property).1)
  have free (x : A) : u x ≠ x := fun he => (per _ x.property).2 (congrArg Subtype.val he)
  obtain ⟨w,orig,discs,order,e,law⟩ := extension (γ := γ) (u := h.delta)
    (Nat.mul_pos hs prime.out.pos) (show Continuous u from by unfold u; fun_prop)
    period free (fun k _ _ he => (h.coord k).1 (congrArg Subtype.val he)) h.period
    (fun k z => Subtype.ext (h.shift k z))
  obtain ⟨m,hm⟩ := RudolphCaps5Moves.centers cov inj maps avoid agree h
  refine ⟨⟨h,f1,γ,fun _ _ => rfl,w,fun x => ⟨u x,orig x,rfl⟩,discs,order,m.trans e,?_⟩⟩
  intro t
  refine ⟨(m t).val,(hm t).2.1,(hm t).2.2,(law (m t)).1,?_,?_⟩
  · rw [← (hm t).1]
    exact (law (m t)).2
  intro z
  rw [discs,(m t).property,(hm t).1]

theorem tangent : Tangent_Stmt := by
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P A D t
  obtain ⟨k,_,_,loc,_,rot⟩ := D.location t
  exact ⟨disk D.γ k,chart D.γ k,loc.symm,rot⟩

end
end Frontier.RudolphCaps5Mount
