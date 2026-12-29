module

public import Frontier.RudolphForest8D.Statements

@[expose] public section


set_option maxHeartbeats 1700000
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip Frontier.RudolphSplice5Window
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Axes
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift
open Frontier.RudolphSplice5Unary Frontier.RudolphSplice5Gauge
open Frontier.RudolphCrop7
open Frontier.RudolphSlide7 Frontier.RudolphSingular Frontier.RudolphZHolonomy
  Frontier.RudolphSurface7IWall Frontier.RudolphSurface6KPath Frontier.RudolphCircle
open Frontier.RudolphDiameter7
open Frontier.RudolphBook4Angle Frontier.RudolphBook4Shear Frontier.RudolphBook4Bridge
  Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked Frontier.RudolphSplice5Refit
  Frontier.RudolphSplice5Mark Frontier.RudolphSplice5Corridor Frontier.RudolphSplice5Ring
  Frontier.RudolphSplice5Turn Frontier.RudolphRouted7
namespace Frontier.RudolphForest8

theorem sense : Sense_Stmt := by
  rintro (_|_) g h ⟨H⟩
  · rfl
  let F : C(I × I,Circle) := ⟨fun x => H (x.1,turn x.2),by fun_prop⟩
  let v : C(I,ℝ) := ⟨fun t => 2*Real.pi*t,by fun_prop⟩
  have e (t) : F (0,t) = Circle.exp (v t) := H.map_zero_left _
  let V := Circle.isCoveringMap_exp.liftHomotopy F v e
  have lift (t u) : Circle.exp (V (t,u)) = H (t,turn u) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts F v e) (t,u)
  have same : V (1,1) - V (1,0) = V (0,1) - V (0,0) := by
    apply Circle.isCoveringMap_exp.const_of_comp
      (show Continuous (fun a => V (a,1) - V (a,0)) by fun_prop) _ 1 0
    intro a b
    simp only [Circle.exp_sub,lift,turn.source,turn.target,div_self']
  have endpt : V (1,1) + v 1 = V (1,0) + v 0 := by
    apply Circle.isCoveringMap_exp.const_of_comp
      (show Continuous (fun a => V (1,a) + v a) by fun_prop) _ 1 0
    intro a b
    simp only [Circle.exp_add,lift]
    rw [show H (1,turn a) = g (turn a) from H.map_one_left _, show H (1,turn b) = g (turn b) from H.map_one_left _, h, h]
    change (turn a)⁻¹ * turn a = (turn b)⁻¹ * turn b
    simp
  have z (a) : V (0,a) = v a := Circle.isCoveringMap_exp.liftHomotopy_zero F v e a
  rw [z,z] at same
  simp [v] at same endpt
  exfalso
  linarith [Real.pi_pos]

theorem positive : Positive_Stmt := by
  intro q f u p
  obtain ⟨s,A,h₀,h₁,b⟩ := RudolphBook4Angle.angle q f u
  let g : C(Circle,Circle) := ⟨fun z => A (0,1,z),by fun_prop⟩
  have j : g.Homotopic (row q) := ⟨{
    toFun := fun x => A (x.1,1,x.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => rfl
    map_one_left := h₁ 1 }⟩
  obtain rfl := sense _ g (h₀ 1) (p.trans j.symm)
  exact ⟨A,h₀,h₁,b⟩

theorem homNear (g u : C(Circle,ℂ)) (h : ∀ z, ‖u z - g z‖ < ‖g z‖)
    (v w : C(Circle,Circle)) (hv : ∀ z, v z = direction (g z))
    (hw : ∀ z, w z = direction (u z)) : v.Homotopic w := by
  let U (x : I × Circle) := g x.2 + (x.1:ℝ) • (u x.2 - g x.2)
  have n (x : I × Circle) : U x ≠ 0 := by
    intro e
    have d : (x.1:ℝ) • (u x.2 - g x.2) = -g x.2 := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e)
    have c := congrArg (fun z : ℂ => ‖z‖) d
    change ‖(x.1:ℝ) • (u x.2 - g x.2)‖ = ‖-g x.2‖ at c
    rw [norm_smul_of_nonneg x.1.property.1,norm_neg] at c
    exact ((mul_le_of_le_one_left (norm_nonneg _) x.1.property.2).trans_lt (h x.2)).ne c
  exact ⟨{ toFun := fun x => direction (U x)
           continuous_toFun := direction_cont (by unfold U; fun_prop) n
           map_zero_left := fun x => by simp [U,hv]
           map_one_left := fun x => by simp [U,hw] }⟩

theorem homMeridian {f : Local} (C : Change f) (D : Dominant f) (fix : f pole = pole) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, rowNormal f a v → (ContinuousMap.id Circle).Homotopic v := by
  obtain ⟨α,β,lt,eq⟩ := D
  have pa : 0 < ‖α‖ := (norm_nonneg _).trans_lt lt
  let ε := (‖α‖-‖β‖)/2
  have pe : 0 < ε := half_pos (sub_pos.mpr lt)
  have deriv := ((C.smooth _ (C.defined pole_mem)).1.differentiableAt one_ne_zero).hasFDerivAt.snd
  obtain ⟨δ,pδ,gδ⟩ := Metric.mem_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp deriv.isLittleO) pe)
  filter_upwards [Ioo_mem_nhdsGT pδ,thin f.open_source C.defined] with a b mem
  intro v hv
  let u : C(Circle,ℂ) := ⟨fun w => (f (tip (1,w) a)).2,
    (f.continuousOn.comp_continuous
      (show Continuous (fun w => tip (1,w) a) by unfold tip;fun_prop)
      (fun w => mem _ (Circle.norm_coe 1) _ (tip_norm (1,w) b.1.le).le)).snd⟩
  let g : C(Circle,ℂ) := ⟨fun w => a • (α*(w:ℂ)),by fun_prop⟩
  have h (w : Circle) : ‖u w - g w‖ < ‖g w‖ := by
    have sub : tip (1,w) a - pole = a • ((0:ℂ),(w:ℂ)) := by simp [tip,pole]
    have distEq : ‖tip (1,w) a - pole‖ = a := by
      rw [sub,norm_smul_of_nonneg b.1.le,Prod.norm_def]
      simp
    have hh := gδ (show tip (1,w) a ∈ Metric.ball pole δ by rw [Metric.mem_ball,dist_eq_norm,distEq];exact b.2)
    change ‖(f (tip (1,w) a)).2 - (f pole).2 -
      (fderiv ℝ (⇑f) pole (tip (1,w) a - pole)).2‖ ≤ ε * ‖tip (1,w) a - pole‖ at hh
    rw [distEq,sub,map_smul,Prod.smul_snd,eq,fix,show pole.2 = 0 from rfl,sub_zero,smul_add] at hh
    have add := norm_add_le (u w - (g w + a • (β*conj (w:ℂ)))) (a • (β*conj (w:ℂ)))
    rw [← sub_sub, sub_add_cancel] at add
    rw [← sub_sub] at hh
    have le := add.trans (add_le_add hh le_rfl)
    change ‖u w - g w‖ < ‖a • (α*(w:ℂ))‖
    refine lt_of_le_of_lt le ?_
    rw [norm_smul_of_nonneg b.1.le,norm_mul,norm_conj,Circle.norm_coe,mul_one,
      norm_smul_of_nonneg b.1.le,norm_mul,Circle.norm_coe,mul_one]
    dsimp [ε]
    nlinarith [mul_pos b.1 (sub_pos.mpr lt)]
  let m : C(Circle,Circle) := ⟨fun w => w*direction α,by fun_prop⟩
  have dm (w : Circle) : m w = direction (g w) := by
    change w * direction α = direction (a • (α*(w:ℂ)))
    rw [Complex.real_smul,direction_pos (mul_ne_zero (norm_pos_iff.mp pa) (Circle.coe_ne_zero _)) b.1,
      mul_comm α,direction_mul _ (norm_pos_iff.mp pa)]
  let p := PathConnectedSpace.somePath (1:Circle) (direction α)
  have hm : (ContinuousMap.id Circle).Homotopic m :=
    ⟨{ toFun := fun x => x.2 * p x.1
       continuous_toFun := by fun_prop
       map_zero_left := fun x => by simp
       map_one_left := fun x => by simp [m] }⟩
  exact hm.trans (homNear g u h m v dm hv)



theorem angular : Angular_Stmt := by
  intro k h e H E'
  let f := (h.trans e.symm).symm
  have C : Change f := reverse (RudolphBook4Frame.change H.1 E'.1)
  have exactCore (z : Circle) : f (z,0) = ((z:ℂ),0) := by
    change h.symm (e (z,0)) = _
    rw [E'.2.1,← H.2.1,h.left_inv (H.1.defined (show ((z:ℂ),0) ∈ Core from ⟨Circle.norm_coe z,rfl⟩))]
  have d := homMeridian C (dominates H E') (exactCore 1)
  filter_upwards [thin f.open_source C.defined,d,self_mem_nhdsWithin] with a mem ma pa
  refine ⟨?_,ma⟩
  intro q eq
  let x (p : I × Circle) := tip (p.2,1) ((p.1:ℝ)*a)
  have hs (p) : x p ∈ f.source :=
    mem _ (Circle.norm_coe p.2) _ ((tip_norm (p.2,1)
      (mul_nonneg p.1.property.1 (show 0 ≤ a from le_of_lt pa))).le.trans
        (mul_le_of_le_one_left (le_of_lt pa) p.1.property.2))
  have im (p) : (f (x p)).1 ∈ Metric.sphere (0:ℂ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact (C.round _ (hs p)).mpr (Circle.norm_coe _)
  refine ⟨{ toFun := fun p => ⟨_,im p⟩
            continuous_toFun := (f.continuousOn.comp_continuous
              (show Continuous x by unfold x tip;fun_prop) hs).fst.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro z
    apply Circle.ext
    change (f (x (0,z))).1 = (z:ℂ)
    simp [x,tip,exactCore]
  intro z
  apply Circle.ext
  change (f (x (1,z))).1 = (q (1,z):ℂ)
  simp [x,eq]
  rfl

end Frontier.RudolphForest8
end
