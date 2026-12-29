module

public import Frontier.RudolphCone8.Statements

@[expose] public section


set_option maxHeartbeats 2000000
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
open Frontier.RudolphPatternFlow Frontier.RudolphBook4Frame Frontier.RudolphBook4Graph
  Frontier.RudolphBook4Join Frontier.RudolphPatternChart Frontier.RudolphBookBasis
  Frontier.RudolphBookNest Frontier.RudolphSmoothBranch Frontier.RudolphNestedLink
  Frontier.RudolphSignedBook Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphBookTrace Frontier.RudolphBookScale Frontier.RudolphBook4Axes
open Filter Complex
open scoped ContDiff ComplexConjugate
open Frontier.RudolphBook4Model
open Frontier.RudolphJacobi8
namespace Frontier.RudolphCone8

theorem out : Out_Stmt := by
  rintro f ⟨c,dc,pc,eq⟩
  let A := fun z : E => normSq z.1
  let x : E := (1,0)
  have dA : DifferentiableAt ℝ A x :=
    (RudolphAmbientPatch.nsmooth.comp contDiff_fst).differentiable (by simp) _
  have ax : A x = 1 := by simp [A,x]
  have k := (dc.hasFDerivAt.mul (dA.hasFDerivAt.sub_const 1)).add_const 1
  have e : radiusSq ∘ f =ᶠ[𝓝 x] (fun y => c y * (A y-1) + 1) :=
    eq.mono fun y h => sub_eq_iff_eq_add.mp h
  rw [(k.congr_of_eventuallyEq e).fderiv]
  let L : ℝ →L[ℝ] E := ofRealCLM.prod 0
  have lx : L 1 = x := by simp [L,x]
  have d := dA.hasFDerivAt
  rw [← lx] at d
  have k1 := (d.comp (1:ℝ) L.hasFDerivAt).hasDerivAt
  have k2 : HasDerivAt (A ∘ L) (1*1+1*1) (1:ℝ) := by
    have e : A ∘ L = fun z : ℝ => z*z := by ext z; simp [A,L]
    rw [e]
    exact (hasDerivAt_id' _).mul (hasDerivAt_id' _)
  have val : fderiv ℝ A x x = 1*1+1*1 := by
    simpa only [ContinuousLinearMap.comp_apply,lx] using k1.unique k2
  change 0 < c x * fderiv ℝ A x x + (A x - 1) * fderiv ℝ c x x
  rw [ax,val]
  change 0 < c x at pc
  linarith

theorem cover : Cover_Stmt := by
  rintro h F x d ⟨c,dc,pc,e⟩ nx p hp pow
  let A := fun z : E => normSq z.1
  have ax : A x = 1 := by simp [A,normSq_eq_norm_sq,nx]
  have da : DifferentiableAt ℝ A x :=
    (RudolphAmbientPatch.nsmooth.comp contDiff_fst).differentiable (by simp) _
  have fac (n : ℕ) (hn : 0 < n) : ∃ g : E → ℝ, DifferentiableAt ℝ g x ∧ 0 < g x ∧
      ∀ y, A y ^ n - 1 = g y * (A y - 1) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases nz : n = 0
      · subst n
        exact ⟨fun _ => 1,differentiableAt_const _,one_pos,fun _ => by simp⟩
      obtain ⟨g,dg,pg,eg⟩ := ih (Nat.pos_of_ne_zero nz)
      refine ⟨fun y => g y + A y^n,dg.add (da.pow _),by simp only [ax,one_pow]; linarith,fun y => ?_⟩
      rw [pow_succ,add_mul,← eg]
      ring
  obtain ⟨g,dg,pg,eg⟩ := fac p hp
  refine ⟨fun y => c (F y)*g y,(dc.comp _ d).mul dg,mul_pos pc pg,?_⟩
  filter_upwards [d.continuousAt.eventually e] with y hy
  rw [Function.comp_apply,hy,pow,map_pow,mul_assoc]
  exact congrArg (c (F y) * ·) (eg y)

end Frontier.RudolphCone8
end
