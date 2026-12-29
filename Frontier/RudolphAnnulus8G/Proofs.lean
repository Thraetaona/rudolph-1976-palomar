module

public import Frontier.RudolphAnnulus8G.Statements
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion
  Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust
  Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid
  Frontier.RudolphClassical7Wide Frontier.RudolphClassical7Widen
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F
namespace Frontier.RudolphAnnulus8G

variable {a k l : Loop} {w z : ℂ}

theorem central : Zero_Stmt := by
  intro b t y
  simp [tunnel,normal2,tilt,second,emit,standard]

theorem idle : Idle_Stmt := by
  intro a w z n h
  filter_upwards [continuousAt_fst.eventually (eventually_eventually_nhds.mpr h)] with x e
  change a =ᶠ[𝓝 x.1] standard at e
  have ds : HasFDerivAt standard ((ContinuousLinearMap.id ℝ ℂ).prod
      (0 : ℂ →L[ℝ] ℂ)) x.1 := (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have u : X a x.1 = standard 1 := by rw [X,e.fderiv_eq,ds.fderiv];rfl
  have v : Y a x.1 = standard I := by rw [Y,e.fderiv_eq,ds.fderiv];rfl
  rw [tunnel,u,v,e.self_of_nhds,Frontier.RudolphAnnulus8F.idle n]
  simp [standard]

theorem smoothT (w : ℂ) {x : E} (h : ContDiffAt ℝ ∞ a x.1)
    (p : 0 < radiusSq (X a x.1)) : ContDiffAt ℝ ∞ (tunnel a w) x := by
  obtain ⟨f,g⟩ := dXY h
  obtain ⟨d,e⟩ := coeff h
  have u : ContDiffAt ℝ ∞ (fun y : E => X a y.1) x := f.comp x contDiffAt_fst
  have s : ContDiffAt ℝ ∞ (fun y : E => tilt (X a y.1) (Y a y.1) w y.2) x :=
    (contDiffAt_const.sub (d.comp x contDiffAt_fst)).mul
      (reCLM.contDiff.contDiffAt.comp x (contDiffAt_snd.div_const w))
  have m : ContDiffAt ℝ ∞ (fun y : E => miss (X a y.1) (Y a y.1) w) x :=
    (e.comp x contDiffAt_fst).sub (contDiffAt_const.mul
      (ofRealCLM.contDiff.contDiffAt.comp x (d.comp x contDiffAt_fst)))
  have v := ofRealCLM.contDiff.contDiffAt.comp x s
  have b : ContDiffAt ℝ ∞ (fun y : E => second (X a y.1) (Y a y.1) w y.2) x :=
    (contDiffAt_const.mul v).sub (m.mul (contDiffAt_snd.div_const w))
  have o := v.mul (contDiffAt_const (c := I))
  exact (h.comp x contDiffAt_fst).add (((rsmooth.contDiffAt.comp x u).inv p.ne').smul
    (((u.fst.mul o).sub ((conjCLE.contDiff.contDiffAt.comp x u.snd).mul b)).prodMk
      ((u.snd.mul o).add ((conjCLE.contDiff.contDiffAt.comp x u.fst).mul b))))

theorem linearN (x y : E) (w d : ℂ) (t : ℝ) :
    normal2 x y w (t • d) = t • normal2 x y w d := by
  have e : (t • d)/w = (t:ℂ)*(d/w) := by rw [real_smul,mul_div_assoc]
  have j : tilt x y w (t • d) = t * tilt x y w d := by
    simp only [tilt,e,mul_re,ofReal_re,ofReal_im];ring
  have u : second x y w (t • d) = (t:ℂ)*second x y w d := by
    simp only [second,j,e,ofReal_mul];ring
  rw [normal2,j,u,normal2]
  apply Prod.ext <;>
    simp only [emit,Prod.smul_fst,Prod.smul_snd,real_smul,ofReal_mul] <;> ring

theorem angle (a : Loop) (w z d : ℂ) (h : ContDiffAt ℝ ∞ (tunnel a w) (standard z)) :
    fderiv ℝ (tunnel a w) (standard z) (0,d) = normal2 (X a z) (Y a z) w d := by
  let p : ℝ → E := fun t => (z,t • d)
  have q : HasDerivAt p (0,d) 0 := by
    simpa [p] using! (hasDerivAt_const (0:ℝ) z).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const d)
  have m : p 0 = standard z := by simp [p,standard]
  rw [← m] at h ⊢
  apply (((h.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt _ q).unique
  have u : HasDerivAt (fun t : ℝ => a z + t • normal2 (X a z) (Y a z) w d)
      (normal2 (X a z) (Y a z) w d) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (normal2 (X a z) (Y a z) w d)).const_add (a z))
  apply u.congr_of_eventuallyEq
  filter_upwards with t
  simp only [Function.comp_apply,tunnel,p,linearN]

theorem rank (h : ContDiffAt ℝ ∞ a z) (n : w ≠ 0) (m : miss (X a z) (Y a z) w ≠ 0)
    (i : Function.Injective (fderiv ℝ a z)) : Function.Injective (fderiv ℝ (tunnel a w) (standard z)) := by
  have p := radpos i
  have f := smoothT w (x := standard z) h p
  have ds : HasFDerivAt standard ((ContinuousLinearMap.id ℝ ℂ).prod
      (0 : ℂ →L[ℝ] ℂ)) z := (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have d := (f.differentiableAt (by simp)).hasFDerivAt.comp z ds
  have d' : tunnel a w ∘ standard = a := funext (central a w)
  rw [d'] at d
  have r (v : ℂ) : fderiv ℝ (tunnel a w) (standard z) (v,0) = fderiv ℝ a z v :=
    (DFunLike.congr_fun d.fderiv v).symm
  have ker (v : E) (e : fderiv ℝ (tunnel a w) (standard z) v = 0) : v = 0 := by
    have j : v = v.1.re • ((1:ℂ),(0:ℂ)) + v.1.im • (I,0) + (0,v.2) := by
      apply Prod.ext <;> simp [real_smul,Complex.re_add_im]
    rw [j,map_add,map_add,map_smul,map_smul,r,r,angle a w z _ f] at e
    obtain ⟨e₁,e₂,e₃⟩ := span p n m _ _ _ e
    rw [j,e₁,e₂,e₃];simp
  exact fun x y e => sub_eq_zero.mp (ker (x-y) (by rw [map_sub,e,sub_self]))

theorem framed : Framed_Stmt := by
  intro k l r a H
  obtain ⟨w,n,M⟩ := choose H
  refine ⟨w,n,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have z := rayMem H.1.range.1 ht
  have s := localD H.1.smooth z
  have i := H.1.immersion _ z
  refine ⟨?_,rank s.self_of_nhds n (M t ht) i⟩
  have c : ContinuousAt (fun x : E => radiusSq (X a x.1)) (standard (ray t)) :=
    rsmooth.continuous.continuousAt.comp ((dXY s.self_of_nhds).1.continuousAt.comp_of_eq continuousAt_fst rfl)
  filter_upwards [continuousAt_fst.eventually s,c.eventually (lt_mem_nhds (radpos i))] with x b o
  exact smoothT w b o

end Frontier.RudolphAnnulus8G
end
