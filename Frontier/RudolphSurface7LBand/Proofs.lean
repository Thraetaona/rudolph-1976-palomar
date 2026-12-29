module

public import Frontier.RudolphSurface7LBand.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface7LBand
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


open Complex Frontier.RudolphHandles5Nest

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink



theorem push : Push_Stmt := by
  rintro T U r s m A B l e ⟨i,⟨_,c,hi,_⟩,val⟩ ⟨H,h,k,q⟩
  refine ⟨i.comp H,fun x => (val _).trans (h x),fun x => (val _).trans (k x),?_⟩
  intro y
  simp only [ContinuousMap.comp_apply,hi,q y]

theorem bounds {a b : ℝ} (le : a ≤ b) (t : I) :
    a ≤ radial a b t ∧ radial a b t ≤ b := by
  unfold radial
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg t.property.1 (sub_nonneg.mpr le))
  nlinarith [t.property.2]

theorem length {a : ℝ} (h : 0 ≤ a) (z : Circle) : ‖(a:ℂ)*z‖ = a := by
  rw [norm_mul,Circle.norm_coe,mul_one,norm_real,Real.norm_of_nonneg h]

theorem dir {a : ℝ} (h : 0 < a) (z : Circle) : direction ((a:ℂ)*z) = z := by
  rw [direction_pos (Circle.coe_ne_zero _) h]
  exact Circle.ext (by rw [direction_val (Circle.coe_ne_zero _),Circle.norm_coe,ofReal_one,div_one])

theorem fill : Fill_Stmt := by
  intro b
  obtain ⟨A,hA,rd,_⟩ := RudolphBookBasis.move (r := 1/4) (by norm_num) (by norm_num) b
  refine ⟨A,hA,?_⟩
  intro z
  let r (t : I) := radial (1/4) 1 t
  let u (y : I × Circle) : Point := (y.2,(r y.1:ℂ)*z)
  have hb (t : I) : 1/4 ≤ r t ∧ r t ≤ 1 := bounds (by norm_num) _
  have hp (t : I) : 0 < r t := lt_of_lt_of_le (by norm_num) (hb t).1
  have mem (y : I × Circle) : initial (u y) ∈ outside initial (1/4) := by
    rw [RudolphBookBasis.cover (by norm_num : (1:ℝ)/4 < 1)]
    have hd : 1 - normSq (u y).2 ≥ 0 := by
      rw [normSq_eq_norm_sq,show ‖(u y).2‖ = r y.1 from length (hp _).le _]
      nlinarith [hb y.1,hp y.1]
    constructor
    · change normSq (Real.sqrt (1 - normSq (u y).2) • ((u y).1 : ℂ)) + normSq (u y).2 = 1
      rw [normSq_eq_norm_sq,norm_smul_of_nonneg (Real.sqrt_nonneg _),Circle.norm_coe,mul_one,
        Real.sq_sqrt hd,sub_add_cancel]
    change 1/4 ≤ ‖(r y.1:ℂ)*z‖
    rw [length (hp _).le]
    exact (hb _).1
  let H : C(I × Circle,↥(outside initial (1/4))) :=
    ⟨fun y => ⟨_,mem y⟩,by
      apply Continuous.subtype_mk
      unfold initial RudolphLongitude.chart u r radial
      fun_prop⟩
  refine ⟨H,?_,?_,?_⟩
  · intro x
    change initial (u (0,x)) = _
    simp [ring,u,r,radial]
  · intro x
    change initial (u (1,x)) = _
    simp [initial,RudolphLongitude.chart,u,r,radial,normSq_eq_norm_sq]
  intro y
  rw [rd,rd]
  change direction ((r y.1:ℂ)*z) = direction ((r 0:ℂ)*z)
  rw [dir (hp _),dir (hp _)]

theorem resizeBand : ResizeBand_Stmt := by
  intro T h s ns le b A hA
  let a := 4*‖s‖
  have ha : 0 < a := mul_pos (by norm_num) (norm_pos_iff.mpr ns)
  obtain ⟨C,hc,mc⟩ := band_book (r := 1/4) ha b
  have cb : IsCompact (band a (1/4)) := (solid_compact _).inter_right
    (isClosed_le continuous_const continuous_snd.norm)
  have cov := shrink_cover h.1 le
  obtain ⟨_,D,ld,rd⟩ := merge (U := band a (1/4)) h.1 inter_subset_left cb cov A A C hA (identity A)
    (fun y _ => ⟨by rw [hc,pow_one],fun t => by rw [mc]; simp⟩)
  have md : Marked T a b D := by
    intro x y hy he
    let u : ↥(band a (1/4)) := ⟨y,hy.le.trans le,hy.ge⟩
    obtain ⟨l,n⟩ := rd u x he
    exact ⟨l.trans (hc u),fun t => (n t).trans (congrArg T (mc t u))⟩
  have ad : IncAt A D 1 := incAt (identity A) ld
    (fun x => (Set.ext_iff.mp cov _).mpr (Or.inl x.property))
  obtain ⟨B,mb,db⟩ := reframeHere (shrink h ha le) (U := resize T s) (a := 4)
    ns rfl (fun _ => rfl) md
  refine ⟨B,mb,by simpa using composeAt ad db,?_⟩
  intro z
  apply push db
  let w := direction s * z
  let r (t : I) := radial a (1/4) t
  let u (y : I × Circle) : Point := (y.2,(r y.1:ℂ)*w)
  have hb (t : I) : a ≤ r t ∧ r t ≤ 1/4 := bounds le _
  have hp (t : I) : 0 < r t := ha.trans_le (hb t).1
  have mem (y : I × Circle) : u y ∈ band a (1/4) := by
    have eq : ‖(u y).2‖ = r y.1 := length (hp _).le w
    exact ⟨eq.le.trans (hb _).2,(hb _).1.trans eq.ge⟩
  have outside' (y : I × Circle) : T (u y) ∈ outside T a :=
    (Set.ext_iff.mp cov _).mpr (Or.inr ⟨_,mem y,rfl⟩)
  let H : C(I × Circle,↥(outside T a)) :=
    ⟨fun y => ⟨_,outside' y⟩, (h.1.cont.comp_continuous
      (show Continuous u by unfold u r radial; fun_prop) (fun x => (mem x).1)).subtype_mk _⟩
  refine ⟨H,?_,?_,?_⟩
  · intro x
    change T (x,(r 0:ℂ)*w) = T (x,s*(((4:ℝ):ℂ)*z))
    congr 2
    rw [show r 0 = 4*‖s‖ by simp [r,radial,a],ofReal_mul,
      show (w:ℂ) = (direction s:ℂ)*z from Circle.coe_mul _ _,direction_val ns]
    have hns : (‖s‖:ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ns)
    field_simp
  · intro x
    change T (x,(r 1:ℂ)*w) = T (x,((1/4:ℝ):ℂ)*w)
    rw [show r 1 = 1/4 by simp [r,radial]]
  have read (y : I × Circle) : D.phase (H y) = w :=
    ((rd ⟨_,mem y⟩ (H y) rfl).1.trans (hc _)).trans (dir (hp y.1) w)
  exact fun y => (read y).trans (read _).symm

end Frontier.RudolphSurface7LBand
end

