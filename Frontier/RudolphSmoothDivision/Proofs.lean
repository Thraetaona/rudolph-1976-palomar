module

public import Frontier.RudolphSmoothDivision.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth

open scoped ENNReal NNReal
namespace Frontier.RudolphSmoothDivision

private abbrev MM (n : ℕ) := ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ

private def axis : E →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod 0

private def part {n : ℕ} (i : Fin (n+1)) (j : Fin n) : E →L[ℂ] E :=
  if i.succAbove j < i then ContinuousLinearMap.id ℂ E else axis

private lemma small {n : ℕ} (i : Fin (n+1)) (j : Fin n) : ‖part i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,part]
  split
  · exact le_rfl
  · change ‖(x.1,(0:ℂ))‖ ≤ ‖x‖
    simp [Prod.norm_def]

private def delta {n : ℕ} (p : MM (n+1)) : MM n :=
  ∑ i : Fin (n+1), (p.curryMid i (0,1)).compContinuousLinearMap (part i)

private lemma bound {n : ℕ} (p : MM (n+1)) : ‖delta p‖ ≤ (n+1:ℕ) * ‖p‖ := by
  apply (norm_sum_le _ _).trans
  convert Finset.sum_le_card_nsmul _ _ ‖p‖ (fun i _ => ?_) using 1
  · simp
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have b : (∏ j : Fin n, ‖part i j‖) ≤ 1 := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj]
      exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans (small _ _)
  apply (mul_le_of_le_one_right (norm_nonneg _) b).trans
  simpa [Prod.norm_def] using (p.curryMid i).le_opNorm ((0,1) : E)

private lemma telescoping {n : ℕ} (p : MM (n+1)) (z : E) :
    p (fun _ => z) - p (fun _ => (z.1,0)) = z.2 * delta p (fun _ => z) := by
  have e := p.toMultilinearMap.map_sub_map_piecewise (fun _ => z) (fun _ => (z.1,0)) Finset.univ
  simp only [Finset.piecewise_univ, Finset.mem_univ, true_implies] at e
  refine e.trans ?_
  rw [delta,sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let m := fun j : Fin n => part i j z
  have hm : (fun j => if j < i then z else if i = j then z - (z.1,0) else (z.1,0)) =
      i.insertNth (α := fun _ => E) (z.2 • ((0,1) : E)) m := by
    funext j
    induction j using Fin.succAboveCases i with
    | x => ext <;> simp
    | p j =>
      rw [Fin.insertNth_apply_succAbove]
      simp only [m,part,Ne.symm (i.succAbove_ne j),ite_false]
      split <;> rfl
  rw [hm]
  change p.curryMid i (z.2 • ((0,1) : E)) m = z.2 * p.curryMid i (0,1) m
  rw [map_smul]
  rfl

private def vertical (p : FormalMultilinearSeries ℂ E ℂ) : FormalMultilinearSeries ℂ E ℂ :=
  fun n => delta (p (n+1))

private lemma converges {p : FormalMultilinearSeries ℂ E ℂ} (h : 0 < p.radius) :
    0 < (vertical p).radius := by
  obtain ⟨C,r,hC,hr,le⟩ := p.le_mul_pow_of_radius_pos h
  let s : ℝ≥0 := ⟨(2*r)⁻¹,by positivity⟩
  have sp : 0 < s := by change 0 < (2*r)⁻¹; positivity
  apply lt_of_lt_of_le (ENNReal.coe_pos.mpr sp)
  apply FormalMultilinearSeries.le_radius_of_bound _ (C*r)
  intro n
  have k : ((n+1:ℕ):ℝ) ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  refine (mul_le_mul_of_nonneg_right ((bound _).trans
    (mul_le_mul k (le _) (norm_nonneg _) (by positivity))) (pow_nonneg s.coe_nonneg _)).trans ?_
  change 2^n * (C * r^(n+1)) * ((2*r)⁻¹)^n ≤ C*r
  rw [inv_pow,pow_succ,mul_pow]
  apply le_of_eq
  field_simp

theorem division : Division_Stmt := by
  rintro f ⟨p,h⟩
  have d := ((vertical p).hasFPowerSeriesOnBall (converges h.radius_pos)).hasFPowerSeriesAt
  refine ⟨_,d.analyticAt,?_⟩
  have t : Tendsto (fun z : E => (z.1,(0:ℂ))) (𝓝 0) (𝓝 0) :=
    axis.continuous.tendsto' _ _ (map_zero axis)
  filter_upwards [h.eventually_hasSum,t.eventually h.eventually_hasSum,
    d.eventually_hasSum] with z a b c
  simp only [zero_add] at a b c
  have s := (hasSum_nat_add_iff' 1).mpr (a.sub b)
  simp only [Finset.sum_range_one] at s
  have j : (p 0) (fun _ => z) = (p 0) (fun _ => (z.1,0)) :=
    congrArg (p 0) (funext fun i => Fin.elim0 i)
  rw [j,sub_self,sub_zero] at s
  apply sub_eq_iff_eq_add'.mp
  simp_rw [telescoping] at s
  exact s.unique (c.mul_left z.2)

theorem expand : Expand_Stmt := by
  intro f m
  induction m generalizing f with
  | zero =>
    intro h o
    have b : AnalyticAt ℂ (fun y => f (0,y)) 0 :=
      h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    refine ⟨fun _ _ => 0,f,h,b.analyticOrderAt_eq_zero.mp (by simpa using o),?_,?_⟩
    · simp
    · simp
  | succ m ih =>
    intro h o
    have b : AnalyticAt ℂ (fun y => f (0,y)) 0 :=
      h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have f0 : f (0,0) = 0 := by
      by_contra hn
      have w := b.analyticOrderAt_eq_zero.mpr hn
      rw [w] at o
      exact (Nat.cast_ne_zero.mpr m.succ_ne_zero) o.symm
    obtain ⟨g,hg,eq⟩ := division f h
    have ag : AnalyticAt ℂ (fun y => g (0,y)) 0 :=
      hg.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have ev : (fun y => f (0,y)) =ᶠ[𝓝 (0:ℂ)] id * (fun y => g (0,y)) := by
      have t : Tendsto (fun y : ℂ => ((0:ℂ),y)) (𝓝 0) (𝓝 (0:E)) :=
        (continuous_const.prodMk continuous_id).tendsto _
      filter_upwards [t.eventually eq] with y hy
      simpa only [f0,zero_add,Pi.mul_apply,id_eq] using hy
    rw [analyticOrderAt_congr ev,analyticOrderAt_mul analyticAt_id ag,analyticOrderAt_id,
      Nat.cast_succ,add_comm (1:ℕ∞)] at o
    have og : analyticOrderAt (fun y => g (0,y)) 0 = m := by
      exact ENat.add_left_injective_of_ne_top (by simp : (1:ℕ∞) ≠ ⊤) o
    obtain ⟨a,u,hu,nu,ha,ex⟩ := ih g hg og
    refine ⟨fun i => Nat.casesOn i (fun x => f (x,0)) a,u,hu,nu,?_,?_⟩
    · rintro (_|i) hi
      · exact ⟨h.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl,f0⟩
      · exact ha i (Nat.lt_of_succ_lt_succ hi)
    filter_upwards [eq,ex] with z hz he
    rw [hz,he,Finset.sum_range_succ',mul_add,Finset.mul_sum]
    simp only [pow_zero,mul_one,pow_succ]
    have t : (∑ i ∈ Finset.range m, a i z.1 * (z.2 ^ i * z.2)) =
        ∑ i ∈ Finset.range m, z.2 * (a i z.1 * z.2 ^ i) := by
      apply Finset.sum_congr rfl
      intros
      ring
    rw [t]
    change _ = _ + f (z.1,0) + _
    ring

end Frontier.RudolphSmoothDivision
end
