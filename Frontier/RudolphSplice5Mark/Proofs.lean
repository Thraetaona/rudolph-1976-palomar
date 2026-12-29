module

public import Frontier.RudolphSplice5Mark.Statements

@[expose] public section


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
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift Frontier.RudolphSplice5Unary
  Frontier.RudolphBook4Angle Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Bridge Frontier.RudolphCapPage Frontier.RudolphDiskExterior
  Frontier.RudolphMeridianLog Frontier.RudolphCircle
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Ring
open Frontier.RudolphSplice5Corridor Frontier.RudolphSplice5Window
open Frontier.RudolphSplice5Turn Frontier.RudolphSplice5Sides
namespace Frontier.RudolphSplice5Mark

theorem twist_tube : Twist_Stmt := by
  intro T a h β
  let F (x : Point) : Point := (x.1,(β x.1:ℂ)*x.2)
  have cont : Continuous F := by unfold F; fun_prop
  have norm (x) : ‖(F x).2‖ = ‖x.2‖ := by simp [F]
  have inj : Function.Injective F := by
    rintro ⟨x,y⟩ ⟨u,v⟩ e
    obtain ⟨rfl,k⟩ := Prod.mk.inj e
    exact Prod.ext rfl (mul_left_cancel₀ (Circle.coe_ne_zero _) k)
  have cov : RudolphBookSatellite.outside (twist T β) a = RudolphBookSatellite.outside T a := by
    unfold RudolphBookSatellite.outside
    congr 1
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨F y,show ‖(F y).2‖ < a by rw [norm]; exact hy,rfl⟩
    rintro ⟨y,hy,rfl⟩
    let z := (y.1,y.2/(β y.1:ℂ))
    have e : F z = y := Prod.ext rfl (mul_div_cancel₀ _ (Circle.coe_ne_zero _))
    exact ⟨z,show ‖z.2‖ < a by rw [← norm,e]; exact hy,congrArg T e⟩
  have m : MapsTo F (solid a) (solid a) := fun x hx => show ‖(F x).2‖ ≤ a by rw [norm]; exact hx
  exact ⟨⟨h.pos,h.cont.comp cont.continuousOn m,h.inj.comp inj.injOn m,h.round.comp m,
    cov.symm ▸ h.compact⟩,cov⟩

theorem adjust : Adjust_Stmt := by
  intro s hs f hf
  let q : C(Torus,Circle) := ⟨fun p => f p / f (p.1,1),by fun_prop⟩
  have inj : Fiberwise q := fun z _ _ e => hf z (div_left_inj.mp e)
  have zero : Untwisted q := RudolphBook4Shear.disk q
    ⟨ContinuousMap.const _ 1,fun w => by simp [q]⟩
  obtain ⟨b,A,h₀,h₁,bij⟩ := angle q inj zero
  have inv : Function.Involutive (orient b) := by intro z; cases b <;> simp [orient]
  let h : C(Circle,Circle) := ⟨fun z => orient b (f (z,1)),
    by cases b <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop⟩
  obtain ⟨β,v,t,spec⟩ := turn_support hs h
  let D : C(I × Torus,Torus) := ⟨fun p => (p.2.1,Circle.exp ((p.1:ℝ)*v p.2.1)*orient b (A p)),
    by cases b <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop⟩
  refine ⟨b,β,D,t,⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨z,w⟩
    change (z,Circle.exp (0*v z) * orient b (A (0,z,w))) = _
    rw [h₀,inv,zero_mul,Circle.exp_zero,one_mul]
  · intro u
    have bb (z) := (Equiv.mulLeft (Circle.exp ((u:ℝ)*v z))).bijective.comp
      (inv.bijective.comp (bij u z))
    constructor
    · rintro ⟨z,x⟩ ⟨y,w⟩ e
      obtain ⟨rfl,he⟩ := Prod.mk.inj e
      exact Prod.ext rfl ((bb z).1 he)
    rintro ⟨z,w⟩
    obtain ⟨x,hx⟩ := (bb z).2 w
    exact ⟨(z,x),Prod.ext rfl hx⟩
  · intro z w
    obtain ⟨x,hx⟩ := (bij 1 z).2 (w/f (z,1))
    change A (1,z,x) = _ at hx
    rw [h₁] at hx
    exact ⟨x,div_left_inj.mp hx⟩
  intro z w
  change (z,Circle.exp (1*v z) * orient b (A (1,z,w))) = _
  rw [one_mul,spec,h₁]
  refine Prod.ext rfl ?_
  change β z * orient b (f (z,1)) * orient b (f (z,w)/f (z,1)) = _
  cases b <;> simp [orient,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

theorem mark : Mark_Stmt := by
  intro m W k e r T a ha lt P _ _ i j L s hs
  choose u hu using L.onFiber
  choose f hf using hu
  let F (p : Torus) := (u p.1,f p.1 p.2)
  have cont : Continuous F := (j.continuous.isClosedEmbedding L.right).isEmbedding.continuous_iff.mpr
    (by rw [show j ∘ F = ringAt e a from funext fun p => hf p.1 p.2]; exact ring_cont₅ T ha lt.le)
  let q : C(Torus,Circle) := ⟨fun p => f p.1 p.2,cont.snd⟩
  have inj : Fiberwise q := by
    intro z x y eq
    have h := (hf z x).symm.trans ((congrArg (fun v => j (u z,v)) eq).trans (hf z y))
    exact (Prod.mk.inj (ring_inj₅ T ha lt.le ha lt.le h).2).2
  obtain ⟨b,β,D,t,ds,sur,done⟩ := adjust hs q inj
  obtain ⟨h,he,_⟩ := extend₅ T ha lt D ds
  obtain ⟨i',j',d,hj⟩ := relocate L.toParts h
  obtain ⟨tb,ec⟩ := RudolphSplice5Ring.tube T ha lt.le
  refine ⟨β,t,b,P,inferInstance,inferInstance,i',j',
    ⟨d.left,d.right,((twist_tube tb β).2.trans ec).trans d.cover,d.seam⟩,?_⟩
  intro z
  refine ⟨u z,?_⟩
  intro w
  obtain ⟨x,hx⟩ := sur z w
  change q (z,x) = w at hx
  let y : ↥(outer e a) := ⟨_,(in_outer T ha lt.le (z,x)).mpr le_rfl⟩
  have eq : y.val = j (u z,w) := (hf z x).symm.trans (congrArg (fun v => j (u z,v)) hx)
  rw [← hj _ _ eq,he y (z,x) rfl]
  change ringAt e a (D (1,z,x)) = _
  rw [done,hx]
  simp only [twist,ray,ringAt,Circle.coe_mul,mul_smul_comm]

end Frontier.RudolphSplice5Mark
end
