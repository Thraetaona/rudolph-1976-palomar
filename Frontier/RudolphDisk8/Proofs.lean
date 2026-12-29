module

public import Frontier.RudolphDisk8.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Graph Frontier.RudolphBook4Bridge Frontier.RudolphPatternChart
open Filter
open Frontier.RudolphBook4Join Frontier.RudolphForest8
set_option maxHeartbeats 2000000
open Frontier.RudolphCollar8
open Frontier.RudolphFilled Frontier.RudolphPhase Frontier.RudolphGate8 Frontier.RudolphSurface7IWall Frontier.RudolphZHolonomy
namespace Frontier.RudolphDisk8

theorem fill : Fill_Stmt := by
  intro Y _ p b g edge
  let D : I × Circle → ↥disk2 := fun v =>
    ⟨(1-v.1.val) • (orient b v.2 : ℂ), by
      change ‖(1-v.1.val) • (orient b v.2 : ℂ)‖ ≤ 1
      rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr v.1.property.2)]
      linarith [v.1.property.1]⟩
  have c : Continuous D := by
    unfold D
    apply Continuous.subtype_mk
    cases b <;> simp only [orient,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  refine ⟨{toFun := fun v => g (D v)
           continuous_toFun := g.continuous.comp c
           map_zero_left := ?_
           map_one_left := ?_}⟩
  · intro z
    have he := edge (orient b z)
    rw [twice] at he
    rw [he]
    exact congrArg g (Subtype.ext (by simp [D]))
  intro z
  exact congrArg g (Subtype.ext (by simp [D]))

theorem pin : Pin_Stmt := by
  rintro m W d e a s P _ i j A Q B L fit ⟨l,r,U,b,rs,ord,left,right⟩ H law Y _ J
  have mem (z : P) : j (z,1) ∈ outer e a := by rw [L.cover]; exact Or.inr (mem_range_self _)
  let x : P → ↥(page Q.phase) := fun z => ⟨⟨_,mem z⟩,(fit.2 _ _ _ rfl).1⟩
  have cx : Continuous x := by
    unfold x
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    fun_prop
  let f : C(P,Y) := ⟨fun z => J.symm (H (Quot.mk _ (.inl (x z)))),J.symm.continuous.comp
    (H.continuous.comp (continuous_quot_mk.comp (continuous_inl.comp cx)))⟩
  let g : C(↥disk2,Y) := ⟨fun z => J.symm (H (Quot.mk _ (.inr z))),J.symm.continuous.comp
    (H.continuous.comp (continuous_quot_mk.comp continuous_inr))⟩
  refine ⟨l,f,rs,?_,?_⟩
  · intro z
    simp only [f,ContinuousMap.coe_mk,J.apply_symm_apply]
    simpa only [B.flow.start,Q.flow.start] using law (x z) 0
  let p : C(Circle,Y) := ⟨fun z => f (U (1,z)),by fun_prop⟩
  have one : (f.comp r).Homotopic p :=
    ⟨{toFun := fun v => f (U v)
      continuous_toFun := f.continuous.comp U.continuous
      map_zero_left := fun z => congrArg f (left z)
      map_one_left := fun _ => rfl}⟩
  have last := fill p b g (by
    intro z
    apply congrArg J.symm
    apply congrArg H
    apply Quot.sound
    refine ⟨x (U (1,orient b z)),⟨z,(Circle.norm_coe z).le⟩,Circle.norm_coe z,?_,rfl,rfl⟩
    change j (U (1,orient b z),1) = e (z,(a:ℂ))
    simpa [ringAt,orient,Complex.real_smul] using right z 1)
  intro y paths
  obtain ⟨u,free,eq⟩ := ord f paths
  refine ⟨u,free,?_⟩
  rw [← eq]
  obtain ⟨v,hv⟩ := (toValue paths (f.comp r) (paths _)).reverseFree
  rw [hv,vanish paths _ _ _ (one.trans last)]
  simp [RudolphSurface7DCollect.move]

end Frontier.RudolphDisk8
end
