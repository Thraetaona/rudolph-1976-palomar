module

public import Frontier.RudolphOrientedLink.Statements
public import Mathlib.Analysis.Calculus.Deriv.Linear

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphOrientedLink

open Frontier.RudolphAmbientOriented Frontier.RudolphImageScope Frontier.RudolphZZNeat

private def wheel (x : ℝ) := (Circle.exp x : ℂ)

private lemma unit_w (x : ℝ) : wheel x ∈ circle1 := Circle.norm_coe _

private lemma wheel_deriv (x : ℝ) : HasDerivAt wheel (I * wheel x) x := by
  have d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using! (ofRealCLM.hasDerivAt (x := x))
  change HasDerivAt (fun t : ℝ => Complex.exp (t * I)) (I * Complex.exp (x * I)) x
  simpa [mul_comm] using! (d.mul_const I).cexp

private lemma turn {x z : ℂ} (hx : x ∈ circle1) (hz : z ∈ circle1) : x*z ∈ circle1 := by
  change ‖x*z‖ = 1
  rw [norm_mul,show ‖x‖ = 1 from hx,one_mul]
  exact hz

private lemma deriv {k : Loop} {z : ℂ} (h : Knot k) (hz : z ∈ circle1) :
    DifferentiableAt ℝ k z := by
  obtain ⟨_,op,sub,d⟩ := h.smooth
  exact (d.contDiffAt (op.mem_nhds (sub hz))).differentiableAt (by simp)

private lemma line {L : E →L[ℂ] ℂ} {v : E} (hL : L ≠ 0) (hv : v ≠ 0) (h : L v = 0) :
    ∀ n, L n = 0 ↔ ∃ c : ℂ, c • v = n := by
  let A := L.toLinearMap
  have ha : A ≠ 0 := fun e => hL (ContinuousLinearMap.ext fun w => DFunLike.congr_fun e w)
  have hsurj : Function.Surjective A := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp ha
    exact fun c => ⟨(c / A x) • x, by simp [div_mul_cancel₀ _ hx]⟩
  have top := LinearMap.range_eq_top.mpr hsurj
  have eq := A.finrank_range_add_finrank_ker
  rw [top] at eq
  simp [Module.finrank_prod,E] at eq
  have sp : Submodule.span ℂ {v} = LinearMap.ker A :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v _).mpr h)
      (by rw [finrank_span_singleton hv]; exact Nat.add_left_cancel (n := 1) eq.symm)
  intro n
  rw [← Submodule.mem_span_singleton,sp]
  rfl

private lemma normal {D : E →L[ℝ] ℝ} {v : E} (h : D v = 0) (c : ℂ) :
    D (c • v) = -c.im * D ((-I) • v) := by
  have e : c • v = c.re • v + c.im • (I • v) := by
    conv => lhs; rw [← re_add_im c,add_smul,mul_smul,coe_smul,coe_smul]
  rw [e,map_add,map_smul,map_smul,h,smul_zero,zero_add,neg_smul,map_neg,smul_eq_mul]
  ring

private lemma orientation {f : E → ℂ} {x v : E}
    (hf : fderiv ℂ f x ≠ 0) (hv : v ≠ 0) (df : fderiv ℂ f x v = 0)
    (ds : fderiv ℝ radiusSq x v = 0) :
    0 < fderiv ℝ radiusSq x ((-I) • v) ↔ Boundary f x v := by
  have L := line hf hv df
  constructor
  · intro p
    refine ⟨hv,df,ds,L,⟨_,(L _).mpr ⟨-I,rfl⟩,p⟩,?_⟩
    intro c h
    rw [normal ds c] at h
    exact pos_of_mul_pos_left h p.le
  · rintro ⟨_,_,_,_,⟨n,hn,p⟩,o⟩
    obtain ⟨c,rfl⟩ := (L n).mp hn
    have q := o c p
    rw [normal ds c] at p
    exact pos_of_mul_pos_right p q.le

private lemma both {f : E → ℂ} {k : Loop} {r : ℝ} (hk : Knot k)
    (full : (fun z => r • k z) '' circle1 = {x | radiusSq x = r^2 ∧ f x = 0})
    {z : ℂ} (hz : z ∈ circle1) (sf : AnalyticAt ℂ f (r • k z)) :
    fderiv ℂ f (r • k z) (r • tangent k z) = 0 ∧
    fderiv ℝ radiusSq (r • k z) (r • tangent k z) = 0 := by
  let g := fun t : ℝ => wheel t*z
  have e : g 0 = z := by simp [g,wheel]
  have dg : HasDerivAt g (I*z) 0 := by
    simpa [wheel] using! (wheel_deriv 0).mul_const z
  let a := fun t => r • k (g t)
  have a0 : a 0 = r • k z := by rw [show a 0 = r • k (g 0) from rfl,e]
  have da : HasDerivAt a (r • tangent k z) 0 := by
    have dk : DifferentiableAt ℝ k (g 0) := by rw [e]; exact deriv hk hz
    have q := dk.hasFDerivAt.comp_hasDerivAt 0 dg
    rw [e] at q
    exact q.const_smul r
  have cl (t) : radiusSq (a t) = r^2 ∧ f (a t) = 0 :=
    show a t ∈ {x | radiusSq x = r^2 ∧ f x = 0} from
      full ▸ (show a t ∈ (fun w => r • k w) '' circle1 from ⟨_,turn (unit_w t) hz,rfl⟩)
  have du : HasDerivAt (f ∘ a) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t => (cl t).2)
  have dv : HasDerivAt (radiusSq ∘ a) 0 0 :=
    (hasDerivAt_const (0:ℝ) (r^2)).congr_of_eventuallyEq (Eventually.of_forall fun t => (cl t).1)
  rw [← a0] at sf ⊢
  exact ⟨((sf.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 da).unique du,
    (((RudolphAmbientPatch.rsmooth.differentiable (by simp)) (a 0)).hasFDerivAt.comp_hasDerivAt 0 da).unique dv⟩

theorem link : Link_Stmt := by
  intro f r k hr reg
  unfold PositiveLink BoundaryLink
  refine and_congr_right fun hk => and_congr_right fun full =>
    forall_congr' fun z => forall_congr' fun hz => ?_
  have mem : r • k z ∈ {x | radiusSq x = r^2 ∧ f x = 0} := by
    rw [← full]
    exact ⟨z,hz,rfl⟩
  obtain ⟨sf,hf⟩ := reg _ mem.1 mem.2
  obtain ⟨df,ds⟩ := both hk full hz sf
  rw [← orientation hf (smul_ne_zero hr.ne' (hk.regular z hz)) df ds,
    smul_comm (-I) r,map_smul _ r,smul_eq_mul,mul_pos_iff_of_pos_left hr]

private lemma algebraic (k) : ImageAlgebraic k ↔ BoundaryAlgebraic k := by
  unfold ImageAlgebraic BoundaryAlgebraic
  refine and_congr_right fun _ => exists_congr fun f => exists_congr fun ε =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun reg => forall_congr' fun r => forall_congr' fun hr =>
    exists_congr fun l => and_congr_left fun _ => link f r l hr.1 ?_
  intro x hx fx
  have e : r^2 < ε^2 := sq_lt_sq' (by linarith [hr.1,hr.2]) hr.2
  obtain ⟨a,b⟩ := reg x (hx.trans_lt e)
  refine ⟨a,b fx ?_⟩
  intro eq
  rw [eq,show radiusSq 0 = 0 by simp [radiusSq]] at hx
  exact (sq_pos_of_pos hr.1).ne hx

theorem compare : Frontier.RudolphOrientedLink.Compare_Stmt := by
  obtain ⟨a,_,b⟩ := Frontier.RudolphImageScope.compare
  refine ⟨fun k => (a k).trans (algebraic k), b.trans ?_⟩
  constructor
  · intro h n K α ha hn hi m idx pos hc k d hs hd
    exact h K α (fun i => (algebraic _).mpr (ha i)) hn hi idx pos hc k d hs hd.1
  · intro h n K α ha hn hi m idx pos hc k d hs hd
    obtain ⟨d',hn',_⟩ := neat k d hd
    exact h K α (fun i => (algebraic _).mp (ha i)) hn hi idx pos hc k d' hs hn'

end Frontier.RudolphOrientedLink
end
