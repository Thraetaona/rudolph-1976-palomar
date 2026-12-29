module

public import Frontier.RudolphThree.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphThree
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphStokes Frontier.RudolphSmall Frontier.RudolphShiftHomology Frontier.RudolphFour Frontier.RudolphMayer Frontier.RudolphMeridian Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphProduct FreeAddCommGroup
open scoped unitInterval
noncomputable section

theorem excise : Open_Stmt := by
  intro X _ U V hU hV h all common c hc
  obtain ⟨z,hz⟩ := all (push₃ (incl U) c) (by rw [natural₃,hc,map_zero])
  have sm : boundary4 z ∈ small U V Δ3 := by
    rw [hz]
    exact AddSubgroup.mem_sup.mpr ⟨_,⟨c,rfl⟩,0,AddSubgroup.zero_mem _,add_zero _⟩
  obtain ⟨y,hy,he⟩ := RudolphFour.split U V hU hV h z sm
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp hy
  change boundary4 (push₄ (incl U) a + push₄ (incl V) b) = boundary4 z at he
  rw [map_add,natural₄,natural₄,hz] at he
  obtain ⟨w,hw⟩ := overlap U V (c - boundary4 a) (boundary4 b)
    (show push₃ (incl U) (c - boundary4 a) = push₃ (incl V) (boundary4 b) from
      by rw [map_sub,← he,add_sub_cancel_left])
  change push₃ (left U V) w = _ at hw
  have cl : boundary3 w = 0 := by
    have inj : Function.Injective (push₂ (left U V)) :=
      push_inj (fun e : Tri ↥(U ∩ V) => (left U V).comp e) fun _ _ eq => ContinuousMap.ext fun t =>
        Subtype.ext (congrArg (fun u : U => u.val) (DFunLike.congr_fun eq t))
    apply inj
    rw [← natural₃,hw,map_sub,hc,boundary_boundary,sub_zero,map_zero]
  obtain ⟨u,hu⟩ := common w cl
  exact ⟨push₄ (left U V) u + a,by rw [map_add,natural₄,hu,hw,sub_add_cancel]⟩

theorem retract₃ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X,Y)) (r : C(Y,X)) (H : (r.comp i).Homotopy (ContinuousMap.id _))
    (good : ThirdZero Y) : ThirdZero X := by
  intro c hc
  obtain ⟨z,hz⟩ := good (push₃ i c) (by rw [natural₃,hc,map_zero])
  have comp : push₃ r (push₃ i c) = push₃ (r.comp i) c :=
    (map_comp_apply (f := fun u => i.comp u) (g := fun u => r.comp u) c).symm
  refine ⟨prism₃ H c + push₄ r z,?_⟩
  rw [map_add,prism,natural₄,hz,comp,hc,map_zero,sub_zero,sub_add_cancel]
  exact map_id_apply c

theorem tubular {d : Loop} {e : OpenPartialHomeomorph E E} {r : ℝ} (T : Tube d e r) :
    ThirdZero ↥(puncture d e r) := by
  obtain ⟨a,ha,har⟩ := exists_between T.pos
  let v : C(↥(puncture d e r),↥(ann r)) :=
    ⟨fun x => ⟨normal d e r x,(productCoords T).mem x⟩,by fun_prop⟩
  let j : C(Circle,↥(puncture d e r)) :=
    ⟨fun z => fromPair T (oneDisk,radial ha har z),by fun_prop⟩
  apply retract₃ ((direction r).comp v) j _ RudolphFour.circle
  exact {
    toFun := fun z => fromPair T (expandDisk (z.1,base T z.2),sweep ha har (z.1,v z.2))
    continuous_toFun := by fun_prop
    map_zero_left := by intro x; rw [expandDisk.apply_zero,sweep_start]; rfl
    map_one_left := by intro x; rw [expandDisk.apply_one,sweep_end]; exact (productCoords T).inv x }

theorem exterior : Exterior_Stmt := by
  intro d e r T
  have amb := excise (outside d) (patch e r) (openOutside T) (openPatch _ _)
    (cover T) (contract₃ _ expandBall) (tubular T)
  have raw := retract₃ (toBall d) (toRaw d) (ContinuousMap.Homotopy.refl (ContinuousMap.id _)) amb
  refine ⟨raw,?_⟩
  intro a ha har
  obtain ⟨H,_,last,fix,_⟩ := RudolphDiskExterior.retract d e r T a ha har
  let j : C(↥(complement d),↥(K d e a)) := ⟨fun z => ⟨H (1,z),last _⟩,by fun_prop⟩
  have id : j.comp (incl (K d e a)) = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => Subtype.ext (fix 1 x.val x.property)
  exact retract₃ (incl (K d e a)) j (by rw [id]; exact ContinuousMap.Homotopy.refl _) raw

theorem cyclic : RudolphThree.Cyclic_Stmt := by
  intro X _ good x deg Z R c y hy
  have h : boundary3 (push₃ (project Z) y) = 0 := by
    rw [natural₃,← hy,map_sub]
    have e : (push₂ (project Z)).comp (push₂ (translation R)) = push₂ (project Z) := by
      apply lift_ext
      intro u
      rfl
    rw [← AddMonoidHom.comp_apply,e,sub_self]
  obtain ⟨z,hz⟩ := good _ h
  obtain ⟨w,hw⟩ := liftChains (fun u : Four Z.TotalSpace => (project Z).comp u)
    (liftSimplex R expandFour) z
  change push₄ (project Z) w = z at hw
  obtain ⟨v,hv⟩ := kernel R expandTet (y - boundary4 w)
    (by change push₃ (project Z) _ = _; rw [map_sub,← natural₄,hw,hz,sub_self])
  change push₃ (translation R) v - v = y - boundary4 w at hv
  have e := congrArg boundary3 hv
  rw [map_sub,natural₃,map_sub,boundary_boundary,sub_zero,← hy] at e
  refine ⟨v,sub_eq_zero.mp ?_⟩
  apply differenceFree (fun u : Tri Z.TotalSpace => (translation R).comp u)
    (fun n u => (translate R n).comp u) (fun u => sheet Z (u v₀))
    (fun u => ContinuousMap.ext fun t => atZero R (u t))
    (fun n u => ContinuousMap.ext fun t => after R n (u t))
    (fun u => sheetStep R (u v₀))
  change push₂ (translation R) _ - _ = _
  rw [map_sub,sub_sub_sub_comm,e,sub_self]

end
end Frontier.RudolphThree
