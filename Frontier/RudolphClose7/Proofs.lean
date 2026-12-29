module

public import Frontier.RudolphClose7.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
open Canon Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict Frontier.RudolphCohom6Collar
  Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Cup
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphCaps5Open
variable {X Y S B D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
namespace Frontier.RudolphClose7

open Frontier.RudolphPatch7 Frontier.RudolphPair5
theorem disks : Lift_Stmt := by
  intro X B _ _ _ A γ C
  let F : C(B × Core,Space γ) :=
    ⟨fun p => disk γ p.1 p.2,continuous_prod_of_discrete_left.mpr (fun b => (chart γ b).continuous)⟩
  refine ⟨F,?_,fun _ _ => rfl,?_⟩
  · rintro ⟨b,z⟩ ⟨c,w⟩ h
    obtain ⟨e,g⟩ := RudolphCaps5Glue.inject h
    exact Prod.ext e g
  intro e he
  let a : Edge ↥(inside γ) := ⟨fun t => ⟨C.f (e t),C.enters _ (he t)⟩,(C.f.comp e).continuous.subtype_mk _⟩
  obtain ⟨b,d,h⟩ := in_disk γ a
  exact ⟨⟨fun t => (b,d t),by fun_prop⟩,ContinuousMap.ext fun t => (h t).symm⟩

theorem fills : Fill_Stmt := by
  intro B _ _
  let o : Core := ⟨0,by simp⟩
  let p : C(B × Core,B × Core) := ⟨fun x => (x.1,o),by fun_prop⟩
  let H : p.Homotopy (ContinuousMap.id _) := {
    toFun := fun x => (x.2.1,⟨(x.1:ℝ) • x.2.2.val,by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg x.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) x.1.2.2).trans_lt x.2.2.property⟩)
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => Prod.ext rfl (Subtype.ext (by simp [p,o]))
    map_one_left := fun _ => Prod.ext rfl (Subtype.ext (by simp)) }
  have h (e : Edge (B × Core)) : p.comp e = ContinuousMap.const I (p (e 0)) := by
    have lc : IsLocallyConstant (fun t => (e t).1) :=
      fun s => (isOpen_discrete s).preimage e.continuous.fst
    exact ContinuousMap.ext (fun t => Prod.ext (lc.apply_eq_of_preconnectedSpace t 0) rfl)
  constructor
  · intro z
    obtain ⟨u,hu⟩ := prism ℝ H z
    refine ⟨u,fun e => ?_⟩
    have eq : z.val e - z.val (p.comp e) = u (e 1) - u (e 0) := hu e
    rw [h,constant,sub_zero] at eq
    exact eq
  intro c hc
  let q : C₁ (B × Core) →+ C₂ (B × Core) :=
    lift fun e => of (ContinuousMap.const Δ2 (p (e 0)))
  have eq : boundary2.comp q = push₁ p := by
    apply lift_ext
    intro e
    unfold q
    rw [AddMonoidHom.comp_apply,lift_apply_of,boundary2,lift_apply_of]
    change of (ContinuousMap.const I (p (e 0))) + of (ContinuousMap.const I (p (e 0))) -
      of (ContinuousMap.const I (p (e 0))) = of (p.comp e)
    rw [h,add_sub_cancel_right]
  have id : push₁ (ContinuousMap.id (B × Core)) = AddMonoidHom.id _ := by
    apply lift_ext
    intro e
    rfl
  refine ⟨prism₁ H c + q c,?_⟩
  rw [map_add,prismLaw₁,hc,map_zero,sub_zero,id,AddMonoidHom.id_apply,
    show boundary2 (q c) = push₁ p c from DFunLike.congr_fun eq _,sub_add_cancel]

theorem close : Close_Stmt := by
  classical
  intro X S D _ _ _ U V ou ov cov f F inj on fill c hc
  obtain ⟨u,v,h,hb,e,_⟩ := RudolphCarry7.split U V ou ov cov c hc
  let restrict (a : Edge X) (ha : ∀ t, a t ∈ U) : Edge ↥U :=
    ⟨fun t => ⟨a t,ha t⟩,a.continuous.subtype_mk _⟩
  let l : C₁ X →+ C₁ S :=
    lift fun a => if h : ∀ t, a t ∈ U then of (f.comp (restrict a h)) else 0
  have leq : l.comp (push₁ (inc U)) = push₁ f := by
    apply lift_ext
    intro a
    change l (of ((inc U).comp a)) = of (f.comp a)
    unfold l
    rw [lift_apply_of,dite_eq_left (show ∀ t, ((inc U).comp a) t ∈ U from fun t => (a t).property)]
    rfl
  have smallV (y : C₁ ↥V) : l (push₁ (inc V) y) ∈ (push₁ F).range := by
    induction y using FreeAddCommGroup.induction_on with
    | zero => rw [map_zero,map_zero]; exact zero_mem _
    | neg _ ih => rw [map_neg,map_neg]; exact neg_mem ih
    | add _ _ ih jh => rw [map_add,map_add]; exact add_mem ih jh
    | of a =>
      change l (of ((inc V).comp a)) ∈ _
      unfold l
      rw [lift_apply_of]
      split
      next h =>
        obtain ⟨d,hd⟩ := on (restrict _ h) (fun t => (a t).property)
        exact ⟨of d,congrArg of hd⟩
      exact zero_mem _
  have hm : push₁ f (boundary2 u) ∈ (push₁ F).range := by
    have q := h
    rw [map_add,natural₂,natural₂,add_eq_zero_iff_eq_neg] at q
    rw [← leq,AddMonoidHom.comp_apply,q,map_neg]
    exact neg_mem (smallV _)
  obtain ⟨z,hz⟩ := hm
  have cy : boundary1 z = 0 := by
    apply inject_points F inj
    rw [← natural₁,hz,natural₁,zero₁,map_zero,map_zero]
  obtain ⟨w,rfl⟩ := fill z cy
  refine ⟨push₂ f u - push₂ F w,?_,u,v,w,rfl,h,hb,e,hz.symm⟩
  rw [map_sub,natural₂,natural₂,hz,sub_self]

end Frontier.RudolphClose7
end
