module

public import Frontier.RudolphReturn7L.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7L
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology Filter
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6

open Frontier.RudolphSplit6 Frontier.RudolphList6 Frontier.RudolphReturn7J

theorem dense : Dense_Stmt := by
  intro Z _ _ w x fin hx
  by_contra! no
  let V := pathComponent x
  let a : V := ⟨x,Joined.refl x⟩
  have openAt : IsOpen ({a} : Set V) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ rfl
    have avoid : (exceptional w \ {x})ᶜ ∈ 𝓝 x :=
      (show (exceptional w \ {x}).Finite from fin.sdiff).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
    have c : ContinuousAt (Subtype.val : V → Z) a := continuous_subtype_val.continuousAt
    filter_upwards [c.tendsto.eventually no,c avoid] with y hy out
    apply Subtype.ext
    by_contra ne
    exact out ⟨⟨around hx.1 y.property,hy y.property⟩,ne⟩
  let _ : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  have all : ({a} : Set V) = univ := (show IsClopen ({a} : Set V) from
    ⟨isClosed_singleton,openAt⟩).eq_univ (singleton_nonempty _)
  apply hx.2
  intro t fix y join
  have e : (⟨y,join⟩ : V) ∈ ({a} : Set V) := by rw [all];exact mem_univ _
  have eq : y = x := congrArg Subtype.val (show (⟨y,join⟩ : V) = a from e)
  rwa [eq]

theorem primitive : Primitive_Stmt := by
  rintro Z _ _ w x N e q fin hx ⟨u,S,_,z,ms,i,rel⟩ pos clock size
  let d := minimalPeriod w x
  let g := (w : Z → Z)^[d]
  have fix : g x = x := isPeriodicPt_minimalPeriod w x
  have cont : Continuous g := w.continuous.iterate _
  have recstep (n : ℕ) :
      ∀ᶠ y in 𝓝 x, u (g^[n] y) = (q:ℂ)^n * u y := by
    induction n with
    | zero => simp
    | succ n ih =>
      have t : Tendsto g (𝓝 x) (𝓝 x) := by simpa only [fix] using (cont.continuousAt (x := x)).tendsto
      filter_upwards [t.eventually ih,rel] with y h r
      change u (g y) = _ at r
      rw [iterate_succ_apply,h,r,pow_succ,mul_assoc]
  have order (n : ℕ) : (q:ℂ)^n = 1 ↔ e ∣ n := by
    have tg : Tendsto (g^[n]) (𝓝 x) (𝓝 x) := by
      simpa only [iterate_fixed fix] using ((cont.iterate n).continuousAt (x := x)).tendsto
    obtain ⟨y,⟨join,reg⟩,step,hys,hgs⟩ :=
      ((dense fin hx).and_eventually ((recstep n).and ((show ∀ᶠ y in 𝓝 x, y ∈ S from ms).and
       (show ∀ᶠ y in 𝓝 x, g^[n] y ∈ S from tg ms)))).exists
    have nz : u y ≠ 0 := by
      intro h
      exact hx.2 ((i hys (mem_of_mem_nhds ms) (h.trans z.symm)) ▸ reg)
    have hd : 0 < d := by
      change d * e = N at size
      exact Nat.pos_of_ne_zero fun ne => by rw [ne,zero_mul] at size;omega
    rw [← Nat.mul_dvd_mul_iff_left hd,show d * e = N from size,← clock]
    constructor
    · intro h b hb
      rw [h,one_mul] at step
      have ey : w^[d*n] y = y := by rw [iterate_mul];exact i hgs hys step
      exact reg _ ey b (join.symm.trans hb)
    intro h
    have hy : g^[n] y = y := by rw [← iterate_mul w];exact h _ join
    rw [hy] at step
    exact mul_right_cancel₀ nz (step.symm.trans (one_mul _).symm)
  exact ⟨(order e).mpr dvd_rfl,fun n h => (order n).mp h⟩

end Frontier.RudolphReturn7L
end
