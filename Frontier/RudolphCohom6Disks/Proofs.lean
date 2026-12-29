module

public import Frontier.RudolphCohom6Disks.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Disks

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphPair5
open Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Locus Frontier.RudolphCohom6Restrict
open Frontier.RudolphReduce5 Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Moves
  Frontier.RudolphTowers Frontier.RudolphPlaces Frontier.RudolphYLine Frontier.RudolphRimAction
  Frontier.RudolphZSurface
open Frontier.RudolphCohom6Collar

theorem disks : Lift_Stmt := by
  intro X B _ _ _ _ _ A γ C
  let F : C(B × Disc,Space γ) :=
    ⟨fun p => fill γ p.1 p.2,continuous_prod_of_discrete_left.mpr (cont γ)⟩
  refine ⟨F,?_,fun _ _ => rfl,?_⟩
  · rintro ⟨b,w⟩ ⟨d,t⟩ hw
    change fill γ b w = fill γ d t at hw
    unfold RudolphCaps5Glue.fill at hw
    split at hw <;> split at hw
    · obtain ⟨rfl,e⟩ := inject hw
      exact Prod.ext rfl (Subtype.ext (congrArg (fun a : Core => a.val) e))
    · cases hw
    · cases hw
    next h k =>
      have same := (closes γ).injective hw
      have e : (b,polar w h) = (d,polar t k) := C.joint same
      exact Prod.ext (congrArg (fun p : B × Circle => p.1) e) (Subtype.ext (congrArg (fun p => (p.2:ℂ)) e))
  intro e he
  let j : C(B × Circle,↥A) :=
    ⟨fun p => γ p.1 p.2,continuous_prod_of_discrete_left.mpr (fun b => (γ b).continuous)⟩
  obtain ⟨g,hg⟩ := descend (C.r.comp e) j (j.continuous.isClosedEmbedding C.joint).isEmbedding (by
    intro t
    obtain ⟨b,w,h⟩ := C.lands (e t) (he t)
    exact ⟨(b,w),h.symm⟩)
  refine ⟨⟨fun t => ((g t).1,perim (g t).2),by fun_prop⟩,?_⟩
  apply ContinuousMap.ext
  intro t
  exact (fillEdge (g t).1 (g t).2).trans (congrArg (base γ) (DFunLike.congr_fun hg t))

theorem fills : Fill_Stmt := by
  intro B _ _
  let o : Disc := ⟨0,by simp⟩
  let p : C(B × Disc,B × Disc) := ⟨fun x => (x.1,o),by fun_prop⟩
  let H : p.Homotopy (ContinuousMap.id _) := {
    toFun := fun x => (x.2.1,⟨(x.1:ℝ) • x.2.2.val,by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg x.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) x.1.2.2).trans x.2.2.property⟩)
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => Prod.ext rfl (Subtype.ext (by simp [p,o]))
    map_one_left := fun _ => Prod.ext rfl (Subtype.ext (by simp)) }
  have h (e : Edge (B × Disc)) : p.comp e = ContinuousMap.const I (p (e 0)) := by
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
  let q : C₁ (B × Disc) →+ C₂ (B × Disc) :=
    lift fun e => of (ContinuousMap.const Δ2 (p (e 0)))
  have eq : boundary2.comp q = push₁ p := by
    apply lift_ext
    intro e
    unfold q
    rw [AddMonoidHom.comp_apply,lift_apply_of,boundary2,lift_apply_of]
    change of (ContinuousMap.const I (p (e 0))) + of (ContinuousMap.const I (p (e 0))) -
      of (ContinuousMap.const I (p (e 0))) = of (p.comp e)
    rw [h,add_sub_cancel_right]
  have id : push₁ (ContinuousMap.id (B × Disc)) = AddMonoidHom.id _ := by
    apply lift_ext
    intro e
    rfl
  refine ⟨prism₁ H c + q c,?_⟩
  rw [map_add,prismLaw₁,hc,map_zero,sub_zero,id,AddMonoidHom.id_apply,
    show boundary2 (q c) = push₁ p c from DFunLike.congr_fun eq _,sub_add_cancel]

end Frontier.RudolphCohom6Disks
end
