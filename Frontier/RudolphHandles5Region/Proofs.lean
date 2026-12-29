module

public import Frontier.RudolphHandles5Region.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Region

open Frontier.RudolphHandles5Rank Frontier.RudolphHandles5Detect
variable {Y : Type} [TopologicalSpace Y] {N S : ℕ} {D : Forest N} {f : C(Y,Y)}
  {k : Type} [Field k] {P : Handles D Y} {B : Family D f}

open Frontier.RudolphHandles5Turn Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe

set_option maxHeartbeats 1800000 in
theorem region : Region_Stmt := by
  intro Y _ _ N S D f U num placed
  unfold Placed at placed
  choose z ι h using placed
  let L (i : Fin N) := ⋃ a, range (ι i a)
  refine ⟨L,?_,?_⟩
  · intro i
    refine ⟨ι i,rfl,?_,?_⟩
    · intro a
      obtain ⟨_,inj,_,inc,_⟩ := h i a
      refine ⟨inj,?_⟩
      intro b c t
      obtain ⟨x,_,e⟩ := inc b c t
      exact ⟨x,e⟩
    intro j ne d b c t inside
    obtain ⟨a,ha⟩ := mem_iUnion.mp inside
    exact (h i a).2.2.2.2 j d (fun e => ne (Prod.mk.inj e).1.symm) b c t ha
  intro x
  obtain ⟨i,a,B,C⟩ := x
  have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  have hq := hp.trans (num.size i).2
  obtain ⟨hz,inj,op,incl,avoid⟩ := h i a
  obtain ⟨F,rims,read⟩ := probe hp hq (num.coprime i) (z i a) hz B C
  let _ := RudolphHandles5Rank.compact (D.p i) (D.q i)
  obtain ⟨G,on,off⟩ := RudolphHandles5Rank.extend (ι i a) inj F (fun x h => rims x (by_contra fun k => h (op x k)))
  have real (b c) : turnRead G (of (arcAt (U i) a b c)) =
      (if c = C then (RudolphHandles5Probe.slope (D.p i) B b:ℝ) else 0) * (2*Real.pi) := by
    obtain ⟨u,h,hu⟩ := read b c
    rw [← h]
    apply turn_arc
    intro t
    obtain ⟨x,he,ex⟩ := incl b c t
    rw [← ex,on,hu _ _ he]
  refine ⟨G,fun y hy => off y (fun m => hy (mem_iUnion.mpr ⟨a,m⟩)),?_⟩
  rintro ⟨j,d,b,c⟩
  change turnRead G (cell (U j) (offset _ _ _ d b c)) = _
  rw [cellDiff,map_sub]
  by_cases id : (i,a.val) = (j,d.val)
  · obtain ⟨rfl,e⟩ := Prod.mk.inj id
    obtain rfl := Fin.ext e
    rw [real,real,← sub_mul]
    by_cases hc : c = C
    · subst c
      simp only [ite_true,slope_jump]
      by_cases hb : b = B <;> simp [hb]
    have ne : (⟨i,a,b,c⟩ : Crop D) ≠ ⟨i,a,B,C⟩ := by simp [hc]
    rw [ite_eq_right ne,ite_eq_right hc,ite_eq_right hc,sub_self,zero_mul]
  have zero (v w) : turnRead G (of (arcAt (U j) d v w)) = 0 := by
    rw [turn_arc _ _ (ContinuousMap.const I 0) (fun t => (off _ (avoid j d id v w t)).trans cis_zero.symm)]
    simp
  have ne : (⟨j,d,b,c⟩ : Crop D) ≠ ⟨i,a,B,C⟩ := by
    intro eq
    exact id (congrArg (fun x : Crop D => (x.1,x.2.1.val)) eq.symm)
  rw [ite_eq_right ne,zero,zero,sub_zero]


theorem dual : Dual_Stmt := by
  intro Y _ N S D f P U L k _ num nz supp a x
  obtain ⟨F,off,di⟩ := supp x
  obtain ⟨l,m,h⟩ := turn F
  obtain ⟨z,hz⟩ := h k inferInstance
  have ne : (D.p x.1:k) ≠ 0 := by
    obtain ⟨w,hw⟩ := num.divides x.1
    intro h
    apply nz
    rw [hw,period,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,h,zero_mul,mul_zero,zero_mul]
  have formula (y : Crop D) :
      l (picked U y) = if y = x then (D.p x.1:ℤ) else 0 := by
    have hc : boundary1 (picked U y) = 0 := (RudolphHandle4Cycles.cycles _).2 _
    have eq := (m _ hc).symm.trans (di y)
    by_cases h : y = x
    · rw [ite_eq_left h] at eq ⊢
      exact_mod_cast mul_right_cancel₀ (by positivity : (2:ℝ)*Real.pi ≠ 0) eq
    rw [ite_eq_right h] at eq ⊢
    exact_mod_cast (mul_eq_zero.mp eq).resolve_right (by positivity)
  refine ⟨(D.p x.1:k)⁻¹ • z,?_,?_⟩
  · intro y
    have eq : lift ((D.p x.1:k)⁻¹ • z : closed k Y).val (picked U y) =
        (D.p x.1:k)⁻¹ • lift z.val (picked U y) := by
      change readCell _ (_ • z) _ = _ • readCell _ z _
      simp only [RudolphHandle4Cycles.read,Submodule.coe_smul,Pi.smul_apply,smul_sub]
    rw [eq,hz,formula,smul_eq_mul]
    split
    · rw [Int.cast_natCast,inv_mul_cancel₀ ne]
    rw [Int.cast_zero,mul_zero]
  intro t hne
  have zz := away a t x.1 hne F off
  have cl : boundary1 (of (P.edge t).toContinuousMap) = 0 := by
    rw [boundary1,lift_apply_of]
    change of (P.edge t 1) - of (P.edge t 0) = 0
    rw [Path.target,Path.source,sub_self]
  rw [m _ cl] at zz
  have ze : l (of (P.edge t).toContinuousMap) = 0 := by
    exact_mod_cast (mul_eq_zero.mp zz).resolve_right (by positivity)
  have he := hz (of (P.edge t).toContinuousMap)
  rw [lift_apply_of,ze,Int.cast_zero] at he
  rw [Submodule.coe_smul,Pi.smul_apply,he,smul_zero]

end Frontier.RudolphHandles5Region
end
