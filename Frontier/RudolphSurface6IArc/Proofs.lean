module

public import Frontier.RudolphSurface6IArc.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6IArc

open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge
open Set Complex Frontier.RudolphSurface6HChart
variable {p q : ℕ}

theorem uniqueness : Uniqueness_Stmt := by
  intro p hp f g cf cg eq ne hit t ht
  let J := Ioo (0:ℝ) 1
  let r (x) := f x / g x
  have cont : ContinuousOn r J := cf.continuousOn.div cg.continuousOn ne
  have conn := isPreconnected_Ioo.image r cont
  let roots (a : Fin p) := (cis (a.val/(p:ℝ)):ℂ)
  have into : r '' J ⊆ Set.range roots := by
    rintro _ ⟨s,hs,rfl⟩
    have po : (r s)^p = 1 := by
      unfold r
      rw [div_pow,eq s,div_self (pow_ne_zero p (ne s hs))]
    have nr : ‖r s‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.ne').mp
      rw [← norm_pow,po,norm_one,one_pow]
    let z : Circle := ⟨r s,by
      change r s ∈ Metric.sphere (0:ℂ) 1
      rw [Metric.mem_sphere,dist_zero_right,nr]⟩
    have e : z^p = 1 := Circle.ext (by rw [Circle.coe_pow,Circle.coe_one];exact po)
    obtain ⟨a,ha⟩ := RudolphBookSlots.root hp e
    exact ⟨a,congrArg (fun u : Circle => (u:ℂ)) ha⟩
  have sub := conn.isDiscrete_iff_subsingleton.mp
    (((Set.finite_range roots).subset into).isDiscrete)
  have hm : (1/2:ℝ) ∈ J := by simp [J]; norm_num
  have rh : r t = r (1/2) := sub ⟨t,ht,rfl⟩ ⟨1/2,hm,rfl⟩
  unfold r at rh
  rwa [hit,div_self (ne _ hm),div_eq_one_iff_eq (ne _ ht)] at rh

theorem half : (cis (1/2):ℂ) = -1 := by
  change (Circle.exp ((1/2)*(2*Real.pi)):ℂ) = -1
  rw [Circle.coe_exp,show 1/2*(2*Real.pi) = Real.pi by ring,exp_pi_mul_I]

theorem slotId (hp : 0 < p) (hq : 0 < q) (v : ℝ) (j : ℕ) (t : ℝ) :
    (slot p q v j t:ℂ)^(p*q) = -(cis v:ℂ) * cis t := by
  have e : slot p q v j t ^ (p*q) = cis (v+j+1/2+t) := by
    rw [slot,← Nat.cast_mul,turn_div _ (Nat.mul_pos hp hq)]
  rw [← Circle.coe_pow,e,cis_add,cis_add,cis_add,cis_nat,mul_one,
    Circle.coe_mul,Circle.coe_mul,half,mul_neg_one]

theorem basis (hp : 0 < p) (hq : 0 < q) (v : ℝ) (j : ℕ) (t : ℝ) :
    (ray p q (slot p q v j t) (cis v)).2 ^ p = (segment p q v j t).2 ^ p := by
  rw [(power hp q _ _ (Circle.norm_coe _).le).1,slotId hp hq]
  unfold segment
  simp only [mul_pow,cpow_nat_inv_pow _ hp.ne',← Circle.coe_pow,turn_div _ hp]
  have h : cis (v + j + 1) = cis v := by
    rw [cis_add,cis_add,cis_nat,show cis 1 = 1 by simpa using cis_nat 1,mul_one,mul_one]
  rw [h]
  ring

theorem midpoint (hp : 0 < p) (hq : 0 < q) (v : ℝ) (j : ℕ) :
    (ray p q (slot p q v j (1/2)) (cis v)).2 = (segment p q v j (1/2)).2 := by
  have e : slot p q v j (1/2)^q = cis ((v+j+1)/p) := by
    rw [slot,turn_pow]
    congr 1
    field_simp
    ring
  simp only [ray,segment,slotId hp hq,← Circle.coe_pow,e,half,neg_mul_neg,mul_one,
    div_self (Circle.coe_ne_zero _),sub_neg_eq_add]

theorem notCis (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (cis t:ℂ) ≠ 1 := by
  intro h
  have eq : Circle.exp (t * (2*Real.pi)) = 1 := Circle.ext h
  obtain ⟨n,h⟩ := Circle.exp_eq_one.mp eq
  have tn : t = (n:ℝ) := mul_right_cancel₀ (by positivity : 2*Real.pi ≠ 0) h
  obtain ⟨a,b⟩ := ht
  rw [tn] at a b
  have pos : 0 < n := by exact_mod_cast a
  have lt : n < 1 := by exact_mod_cast b
  omega

theorem arc : Arc_Stmt := by
  intro p q hp hq v j t
  apply Prod.ext
  · change slot p q v j t ^ p = cis _
    rw [slot,turn_pow]
    congr 1
    field_simp
  let f (u : ℝ) := (ray p q (slot p q v j u) (cis v)).2
  let g (u : ℝ) := (segment p q v j u).2
  have cf : Continuous f :=
    (continuousRay hp q (z := slot p q v j) (by unfold slot; fun_prop)
      (continuous_const (y := (cis v:ℂ))) (fun _ => (Circle.norm_coe _).le)).snd
  have cg : Continuous g := by
    unfold g segment
    apply continuous_const.mul
    apply continuous_iff_continuousAt.mpr
    intro u
    have re : 0 < ((p:ℂ)⁻¹).re := by
      rw [← ofReal_natCast,← ofReal_inv,ofReal_re]
      positivity
    have zr : 0 ≤ (1 - (cis u:ℂ)).re := by
      rw [sub_re,one_re]
      exact sub_nonneg.mpr ((re_le_norm _).trans (Circle.norm_coe _).le)
    let rad (x : ℝ) := 1 - (cis x:ℂ)
    have ee : 0 ≤ (rad u).re := zr
    exact (continuousAt_cpow_const_of_re_pos (.inl ee) re).comp
      (show Continuous rad by unfold rad; fun_prop).continuousAt
  have nz (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : g u ≠ 0 := by
    apply mul_ne_zero (Circle.coe_ne_zero _)
    intro he
    exact notCis u hu (sub_eq_zero.mp ((cpow_eq_zero_iff _ _).mp he).1).symm
  have common (u) : f u ^ p = g u ^ p := basis hp hq v j u
  have ends (u : ℝ) (hu : cis u = 1) : f u = g u := by
    have z : g u = 0 := by
      simp [g,segment,hu,zero_cpow (inv_ne_zero (by exact_mod_cast hp.ne' : (p:ℂ) ≠ 0))]
    rw [z]
    exact eq_zero_of_pow_eq_zero (by rw [common,z,zero_pow hp.ne'] : f u ^ p = 0)
  rcases lt_or_eq_of_le t.2.1 with bot|bot
  · rcases lt_or_eq_of_le t.2.2 with top|top
    · exact uniqueness hp f g cf cg common nz (midpoint hp hq v j) _ ⟨bot,top⟩
    exact ends _ (by rw [top];simpa using cis_nat 1)
  exact ends _ (by rw [← bot,cis_zero])

theorem endpoints : Endpoints_Stmt := by
  intro p hp q v j
  have one : cis 1 = 1 := by simpa using cis_nat 1
  simp [segment,cis_zero,one,zero_cpow (inv_ne_zero (by exact_mod_cast hp.ne' : (p:ℂ) ≠ 0))]
  congr 2
  ring

end Frontier.RudolphSurface6IArc
end

