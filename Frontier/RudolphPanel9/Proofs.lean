module

public import Frontier.RudolphPanel9.Statements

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
namespace Frontier.RudolphPanel9
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology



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


open Frontier.RudolphHandles5Cover

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink
open Frontier.RudolphHandles5Nest Frontier.RudolphDiskExterior Frontier.RudolphFilled

open Frontier.RudolphTrace Frontier.RudolphCapPage Frontier.RudolphBookAnnuli
  Frontier.RudolphBookSlots Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphCaps5Actual

open Frontier.RudolphXTurn

open Frontier.RudolphCaps5Site Frontier.RudolphRings

open Frontier.RudolphCaps5Cuts

open Frontier.RudolphCaps5Band
open Complex Frontier.RudolphSurface7LBand
open Frontier.RudolphSurface7MTower Frontier.RudolphSurface7OBelt
open Frontier.RudolphCaps5Sweep

open Frontier.RudolphReturn7F Frontier.RudolphReturn7B Frontier.RudolphReturn7A
open Frontier.RudolphSurface7UJoint Frontier.RudolphWide9
open Frontier.RudolphBelt9
theorem shellWide {T : Chart} {R : ℝ} {p q : ℕ} (w : 4 ≤ R) (h : Tube T R) (hp : 0 < p) (cop : p.Coprime q) :
    outside (cable T p q) (1/4) = outside T R ∪ T '' layer R p q := by
  ext z
  constructor
  · intro hz
    by_cases e : z ∈ T '' {u | ‖u.2‖ < R}
    · obtain ⟨x,hx,rfl⟩ := e
      change ‖x.2‖ < R at hx
      refine Or.inr ⟨x,⟨hx.le,?_⟩,rfl⟩
      change 1/4 ≤ ‖value p q x‖
      by_contra! bad
      obtain ⟨y,hy⟩ := onto hp cop (x := x) (bad.le.trans (by norm_num))
      exact hz.2 ⟨(y,value p q x),bad,congrArg T hy⟩
    exact Or.inl ⟨hz.1,e⟩
  · rintro (u|⟨x,hx,rfl⟩)
    · refine ⟨u.1,?_⟩
      rintro ⟨y,hy,rfl⟩
      change ‖y.2‖ < 1/4 at hy
      have k := (normal_value hp q (x := y) (hy.le.trans (by norm_num))).2
      exact u.2 ⟨normal p q y,k.trans (by linarith),rfl⟩
    · refine ⟨h.round hx.1,?_⟩
      rintro ⟨y,hy,he⟩
      change ‖y.2‖ < 1/4 at hy
      have mem : y ∈ solid (1/2) := hy.le.trans (by norm_num)
      have eq := h.inj (le_trans (in_tube hp q mem) w) hx.1 he
      have k : 1/4 ≤ ‖value p q x‖ := hx.2
      rw [← eq,(normal_value hp q mem).1] at k
      exact hy.not_ge k


theorem outsideEq {T : Chart} {s : ℂ} (ns : s ≠ 0) :
    outside (resize T s) (extent s) = outside T (1/4) := by
  unfold outside
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨(y.1,s*y.2),?_,rfl⟩
    change ‖s*y.2‖ < 1/4
    rw [norm_mul,mul_comm]
    exact (lt_div_iff₀ (norm_pos_iff.mpr ns)).mp hy
  rintro ⟨y,hy,rfl⟩
  refine ⟨(y.1,y.2/s),?_,by simp [resize,mul_div_cancel₀ _ ns]⟩
  change ‖y.2/s‖ < (1/4)/‖s‖
  rw [norm_div,div_lt_div_iff_of_pos_right (norm_pos_iff.mpr ns)]
  exact hy

theorem divide : Split_Stmt := by
  intro T ready s ns le p q hp cop
  have lo := (le_div_iff₀ (norm_pos_iff.mpr ns)).mpr le
  have eq : extent s * ‖s‖ = 1/4 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ns)
  have tube := (reframe ready (U := resize T s) ns eq (fun _ => rfl)).1
  refine ⟨ns,lo,tube,?_,?_,?_⟩
  · rw [shellWide (R := extent s) lo tube hp cop,outsideEq ns]
    rfl
  · intro y hy
    rw [← outsideEq (T := T) ns]
    exact RudolphBookSatellite.rim tube hy.1
  intro y hy
  constructor
  · rintro ⟨x,hx,e⟩
    have mem : x ∈ solid (1/2) := le_trans hx (by norm_num : (1:ℝ)/4 ≤ 1/2)
    have eq' := tube.inj (show normal p q x ∈ solid (extent s) from
      le_trans (in_tube hp q mem) lo) hy.1 e
    refine le_antisymm ?_ hy.2
    rw [← eq',(normal_value hp q mem).1]
    exact hx
  intro eq'
  obtain ⟨z,e⟩ := RudolphPatternChart.onto hp cop (x := y) (eq'.le.trans (by norm_num))
  exact ⟨(z,value p q y),eq'.le,congrArg (resize T s) e⟩

theorem layerReads : Layer_Stmt := by
  intro T ready s ns small p q hp hq cop B _ belt D ad C e b pat site he
  obtain ⟨_,w,tube,_⟩ := divide ready ns small hp cop
  obtain ⟨j,⟨_,a,ph,go⟩,ej⟩ := ad
  obtain ⟨_,c,ph',go',_⟩ := site
  have along (y : Point) (lo : 4 ≤ ‖y.2‖) (hi : ‖y.2‖ ≤ extent s) :
      ∃ x : ↥(outside (cable (resize T s) p q) (1/4)), x.val = resize T s y ∧
        D.phase x = a * direction (value p q y) ∧
        ∀ t, (D.flow.go (t,x)).val = resize T s (spin p q t y) := by
    have mem : resize T s y ∈ outside (resize T s) 4 := by
      refine ⟨tube.round hi,?_⟩
      rintro ⟨z,hz,eq⟩
      change ‖z.2‖ < 4 at hz
      rw [tube.inj (hz.le.trans w) hi eq] at hz
      exact lo.not_gt hz
    let x := (⟨_,mem⟩ : ↥(outside (resize T s) 4))
    obtain ⟨hx,hg⟩ := belt y lo hi x rfl
    refine ⟨j x,ej _,?_,?_⟩
    · rw [ph,hx,value,cutoff_zero (by linarith : 3 ≤ ‖y.2‖),ofReal_zero,
        zero_mul,sub_zero,direction_pow (norm_pos_iff.mp (by linarith))]
    intro t
    have eq : t / p * (p / q : ℝ) = t / q := by field_simp
    rw [go,ej,hg]
    simp only [spin,RudolphPatternChart.roll,eq]
  have ac : a = c := by
    let y : Point := (1,4)
    have hy : ‖y.2‖ = 4 := by norm_num [y]
    let t : ↥(shell p q) := ⟨y,hy.le,(show 1/4 ≤ (1:ℝ)/2 by norm_num).trans (edge_body hp hy)⟩
    obtain ⟨x,ex,px,_⟩ := along y hy.ge (hy.le.trans w)
    have same : e t = x := Subtype.ext ((he t).trans ex.symm)
    have eq := ph' t
    rw [pat.phase,pow_one,same,px] at eq
    exact mul_right_cancel eq
  refine ⟨c,fun y hy => ?_⟩
  rcases le_total 4 ‖y.2‖ with h|h
  · obtain ⟨x,ex,px,gx⟩ := along y h hy.1
    exact ⟨x,ex,by rw [px,ac,pow_one],fun _ t => by rw [Nat.cast_one,div_one,gx]⟩
  let x : ↥(shell p q) := ⟨y,h,hy.2⟩
  refine ⟨e x,he x,?_,?_⟩
  · rw [ph',pat.phase]
  intro large t
  rw [go',he,pat.rigid x large]

end Frontier.RudolphPanel9
end
