module

public import Frontier.RudolphSplice5Gauge.Statements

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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock
namespace Frontier.RudolphSplice5Gauge

private theorem bound {u v D : ℝ} (hd : 0 < D) (hv : 0 ≤ v) :
    ((u + Real.sqrt (u^2 + D*v))/D ≤ 1 ↔ v+2*u ≤ D) ∧
    ((u + Real.sqrt (u^2 + D*v))/D = 1 ↔ v+2*u = D) := by
  let a := Real.sqrt (u^2 + D*v)
  have nn : 0 ≤ a := Real.sqrt_nonneg _
  have eq : a^2 = u^2 + D*v := Real.sq_sqrt (by positivity)
  have form : a^2 - (D-u)^2 = D*(v+2*u-D) := by rw [eq]; ring
  rw [div_le_iff₀ hd,div_eq_iff hd.ne',one_mul]
  change (u + a ≤ D ↔ _) ∧ (u + a = D ↔ _)
  constructor
  · constructor
    · intro h
      have k : a^2 ≤ (D-u)^2 := by gcongr; linarith
      nlinarith
    intro h
    have k : a^2 ≤ (D-u)^2 := by nlinarith
    nlinarith
  constructor
  · intro h
    have : a = D-u := by linarith
    rw [this,sub_self] at form
    exact sub_eq_zero.mp ((mul_eq_zero.mp form.symm).resolve_left hd.ne')
  intro h
  rw [h,sub_self,mul_zero] at form
  nlinarith

theorem gauges : Gauges_Stmt := by
  intro s t η D hd _
  have sc : Scale (gauge s t D) := by
    refine ⟨by unfold gauge; fun_prop,by simp [gauge],?_,?_⟩
    · intro x nx
      let u := s*t*x.im
      let a := Real.sqrt (u^2 + D*normSq x)
      have p := mul_pos hd (normSq_pos.mpr nx)
      have nn : 0 ≤ a := Real.sqrt_nonneg _
      have eq : a^2 = u^2 + D*normSq x := Real.sq_sqrt (by positivity)
      exact div_pos (show 0 < u+a by nlinarith) hd
    intro a ha x
    have q : normSq (a • x) = a^2 * normSq x := by
      rw [real_smul,normSq_mul,normSq_ofReal,pow_two]
    unfold gauge
    rw [q,smul_im,smul_eq_mul,show (s*t*(a*x.im))^2 + D*(a^2*normSq x) =
      a^2*((s*t*x.im)^2 + D*normSq x) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
    ring
  refine ⟨sc,⟨?_,?_,fun x nx => (sc.pos x nx).trans_le (le_max_left _ _),?_⟩,
    fun x => bound hd (normSq_nonneg x)⟩
  · exact sc.cont.max (by fun_prop)
  · simp [sliced,sc.zero]
  intro a ha x
  unfold sliced
  rw [sc.hom a ha,smul_im,smul_eq_mul,mul_max_of_nonneg _ _ ha.le]
  congr 1
  ring

theorem reverse {g h : ℂ → ℝ} (a : Scale g) (b : Scale h) (x : ℂ) :
    h (project g h x) = g x ∧ project h g (project g h x) = x := by
  by_cases e : x = 0
  · simp [e,project,a.zero,b.zero]
  have p := a.pos x e
  have q := b.pos x e
  have z := div_pos p q
  constructor
  · exact (b.hom _ z _).trans (div_mul_cancel₀ _ q.ne')
  unfold project
  rw [b.hom _ z,a.hom _ z,mul_div_mul_left _ _ z.ne',smul_smul,div_mul_div_cancel₀ p.ne',
    div_self q.ne',one_smul]

theorem projection : Project_Stmt := by
  intro g h a b le
  refine ⟨continuous_iff_continuousAt.mpr ?_,⟨(show Function.LeftInverse (project h g)
    (project g h) from fun x => (reverse a b x).2).injective,
    fun x => ⟨_,(reverse b a x).2⟩⟩,fun x => ⟨(reverse a b x).1,?_⟩⟩
  · intro x
    by_cases e : x = 0
    · subst x
      apply Metric.continuousAt_iff.mpr
      intro ε p
      refine ⟨ε,p,?_⟩
      intro x hx
      rw [dist_zero_right] at hx
      unfold project
      rw [smul_zero,dist_zero_right,norm_smul]
      by_cases k : x = 0
      · simp [k,p]
      have r := div_pos (a.pos x k) (b.pos x k)
      rw [Real.norm_of_nonneg r.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one (b.pos x k)).mpr (le x))) hx
    exact (a.cont.continuousAt.div b.cont.continuousAt (b.pos x e).ne').smul continuousAt_id
  intro eq
  by_cases k : x = 0
  · simp [k,project]
  rw [project,eq,div_self (a.pos x k).ne',one_smul]

end Frontier.RudolphSplice5Gauge
end
