module

public import Frontier.RudolphBookBasis.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude
namespace Frontier.RudolphBookBasis

theorem compact_sphere : IsCompact sphere3 := by
  have h : sphere3 ⊆ Metric.closedBall (0:ℂ) 1 ×ˢ Metric.closedBall (0:ℂ) 1 := by
    intro x hx
    change normSq x.1 + normSq x.2 = 1 at hx
    rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at hx
    simp only [mem_prod,Metric.mem_closedBall,dist_zero_right]
    constructor <;> nlinarith [sq_nonneg ‖x.1‖,sq_nonneg ‖x.2‖]
  have c : Continuous radiusSq := by unfold radiusSq; fun_prop
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
    (isClosed_eq c continuous_const) h

variable {r : ℝ}

theorem bound {w : ℂ} (h : ‖w‖ < 1) : 0 < 1 - normSq w := by
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg w]

theorem cover (hr : r < 1) : outside initial r = sphere3 ∩ {z | r ≤ ‖z.2‖} := by
  ext z
  constructor
  · intro h
    refine ⟨h.1,show r ≤ ‖z.2‖ from le_of_not_gt fun bad => h.2 ?_⟩
    have e : normSq z.1 + normSq z.2 = 1 := h.1
    have p : Real.sqrt (1 - normSq z.2) = ‖z.1‖ := by
      rw [show 1 - normSq z.2 = normSq z.1 from by linarith,normSq_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    have nz : z.1 ≠ 0 := norm_pos_iff.mp (p ▸ Real.sqrt_pos.mpr (bound (bad.trans hr)))
    refine ⟨(direction z.1,z.2),bad,Prod.ext ?_ rfl⟩
    change Real.sqrt (1 - normSq z.2) • (direction z.1 : ℂ) = z.1
    rw [p,real_smul,direction_val nz,mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz))]
  · intro h
    refine ⟨h.1,?_⟩
    rintro ⟨x,hx,rfl⟩
    exact not_lt_of_ge (show r ≤ ‖x.2‖ from h.2) hx

theorem tube (rp : 0 < r) (hr : r < 1) : Tube initial r := by
  refine ⟨rp,?_,?_,?_,?_⟩
  · unfold initial RudolphLongitude.chart
    fun_prop
  · intro x hx y _ e
    have eq : x.2 = y.2 := congrArg (Prod.snd : E → ℂ) e
    have f := congrArg Prod.fst e
    simp only [initial,RudolphLongitude.chart,← eq] at f
    have k := Real.sqrt_pos.mpr (bound (lt_of_le_of_lt hx hr : ‖x.2‖ < 1))
    exact Prod.ext (Circle.ext (smul_right_injective ℂ k.ne' f)) eq
  · intro x hx
    change normSq (Real.sqrt (1 - normSq x.2) • (x.1:ℂ)) + normSq x.2 = 1
    rw [normSq_eq_norm_sq,norm_smul_of_nonneg (Real.sqrt_nonneg _),Circle.norm_coe,mul_one,
      Real.sq_sqrt (bound (lt_of_le_of_lt hx hr : ‖x.2‖ < 1)).le,sub_add_cancel]
  · rw [cover hr]
    exact compact_sphere.inter_right (isClosed_le continuous_const continuous_snd.norm)

theorem move (rp : 0 < r) (hr : r < 1) (b : ℝ) :
    ∃ B, Marked initial r b B ∧
      (∀ x, B.phase x = direction x.val.2) ∧
      ∀ t x, (B.flow.go (t,x)).val = rotate b t x.val := by
  have mem (t : ℝ) (x : ↥(outside initial r)) : rotate b t x.val ∈ outside initial r := by
    apply (Set.ext_iff.mp (cover hr) _).mpr
    have hx := (Set.ext_iff.mp (cover hr) _).mp x.property
    refine ⟨?_,?_⟩
    · change radiusSq (rotate b t x.val) = 1
      have e : radiusSq x.val = 1 := hx.1
      simp only [rotate,radiusSq,normSq_eq_norm_sq,norm_mul,Circle.norm_coe,one_mul] at e ⊢
      exact e
    · change r ≤ ‖(rotate b t x.val).2‖
      simpa only [rotate,norm_mul,Circle.norm_coe,one_mul] using (show r ≤ ‖x.val.2‖ from hx.2)
  have nz (x : ↥(outside initial r)) : x.val.2 ≠ 0 :=
    norm_pos_iff.mp (rp.trans_le ((Set.ext_iff.mp (cover hr) _).mp x.property).2)
  let P : C(↥(outside initial r),Circle) := ⟨fun x => direction x.val.2,
    direction_cont continuous_subtype_val.snd nz⟩
  let F : C(ℝ × ↥(outside initial r),↥(outside initial r)) := ⟨fun u => ⟨_,mem u.1 u.2⟩,by
    apply Continuous.subtype_mk
    unfold rotate
    fun_prop⟩
  have start (x) : F (0,x) = x := by
    apply Subtype.ext
    change rotate b 0 x.val = x.val
    simp [rotate,cis_zero]
  have add (t u x) : F (t,F (u,x)) = F (t+u,x) := by
    apply Subtype.ext
    change rotate b t (rotate b u x.val) = rotate b (t+u) x.val
    simp only [rotate,add_mul,cis_add,Circle.coe_mul,mul_assoc]
  have adv (t x) : P (F (t,x)) = cis t * P x := direction_mul _ (nz _)
  refine ⟨⟨P,⟨F,start,add⟩,adv⟩,?_,fun _ => rfl,fun _ _ => rfl⟩
  intro x y _ h
  refine ⟨congrArg (fun z : E => direction z.2) h,?_⟩
  intro t
  change rotate b t x.val = _
  rw [h]
  simp only [rotate,initial,RudolphLongitude.chart,roll,Circle.coe_mul,normSq_eq_norm_sq,
    norm_mul,Circle.norm_coe,one_mul,mul_smul_comm]

theorem base : Base_Stmt := by
  refine ⟨fun z => ?_,?_⟩
  · simp [initial,RudolphLongitude.chart,standard]
  intro r rp hr
  refine ⟨cover hr,⟨tube rp hr,?_⟩,move rp hr⟩
  intro b
  obtain ⟨B,h,_⟩ := move rp hr b
  exact ⟨B,h⟩

end Frontier.RudolphBookBasis
end
