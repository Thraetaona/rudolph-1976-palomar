module

public import Frontier.RudolphBelt9.Statements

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
namespace Frontier.RudolphBelt9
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
private theorem old {T U r a n} {A : Book ↥(outside T r)} {D : Book ↥(outside U a)}
    (h : Tube T r) (k : IncAt A D n) (hn : 0 < n) (sa : Rotational A (faceSet T r))
    (le : U '' solid a ⊆ T '' solid r) :
    Across D (faceSet U a) {x | x.val ∈ outside T r} := by
  let _ := isCompact_iff_compactSpace.mp h.compact
  obtain ⟨j,inc,ej⟩ := k
  have eq : {x : ↥(outside U a) | x.val ∈ outside T r} = range j := by
    ext x
    constructor
    · exact fun hx => ⟨⟨x.val,hx⟩,Subtype.ext (ej _)⟩
    rintro ⟨y,rfl⟩
    change (j y).val ∈ outside T r
    rw [ej]
    exact y.property
  rw [eq]
  apply RudolphReturn7F.patch inc hn sa
  intro x av
  change x.val ∉ T '' solid r at av
  have avoid : (j x).val ∉ T '' solid r := by rwa [ej]
  refine ⟨mem_interior_iff_mem_nhds.mpr ?_,fun m => avoid (le m)⟩
  have op := ((solid_compact _).image_of_continuousOn h.cont).isClosed.isOpen_compl
  have c := op.preimage (continuous_subtype_val (p := fun z => z ∈ outside U a))
  filter_upwards [c.mem_nhds (x := j x) avoid] with y hy
  have ok : y.val ∈ outside T r := by
    refine ⟨y.property.1,?_⟩
    rintro ⟨u,hu,eu⟩
    exact hy ⟨u,(show ‖u.2‖ < r from hu).le,eu⟩
  exact ⟨⟨_,ok⟩,Subtype.ext (ej _)⟩

theorem widen : Widen_Stmt := by
  intro T h s ns le p q hq A hA sep
  let a := 4*‖s‖
  have ha : 0 < a := mul_pos (by norm_num) (norm_pos_iff.mpr ns)
  obtain ⟨C,hc,mc⟩ := band_book (r := 1/4) ha (p/q:ℝ)
  have cb : IsCompact (band a (1/4)) := (solid_compact _).inter_right
    (isClosed_le continuous_const continuous_snd.norm)
  have cov := shrink_cover h.1 le
  obtain ⟨_,D,ld,rd⟩ := merge (U := band a (1/4)) h.1 inter_subset_left cb cov A A C hA (identity A)
    (fun y _ => ⟨by rw [hc,pow_one],fun t => by rw [mc]; simp⟩)
  have md : Marked T a (p/q:ℝ) D := by
    intro x y hy he
    let u : ↥(band a (1/4)) := ⟨y,hy.le.trans le,hy.ge⟩
    obtain ⟨l,n⟩ := rd u x he
    exact ⟨l.trans (hc u),fun t => (n t).trans (congrArg T (mc t u))⟩
  have ad : IncAt A D 1 := incAt (identity A) ld
    (fun x => (Set.ext_iff.mp cov _).mpr (Or.inl x.property))
  have sa : Rotational D (faceSet T a) := by
    have o := old h.1 ad (by decide) sep (image_mono (show solid a ⊆ solid (1/4) from
      fun _ hx => le_trans hx le))
    let S := {x : ↥(outside T a) | x.val ∈ T '' band a (1/4)}
    refine RudolphReturn7F.combine o (R := S) ?_ (fun x => (Set.ext_iff.mp cov _).mp x.property)
    intro u t _ x _ fix
    left
    by_cases hx : x ∈ S
    · obtain ⟨y,hy,ey⟩ := hx
      let v : ↥(band a (1/4)) := ⟨y,hy⟩
      have ex : T (RudolphPatternChart.roll (p/q:ℝ) t y) = T y := by
        have e := (rd v x ey.symm).2 t
        rw [show D.flow.go (t,x) = x from fix] at e
        change x.val = T (C.flow.go (t,v)).val at e
        rw [mc] at e
        exact e.symm.trans ey.symm
      have ok : RudolphPatternChart.roll (p/q:ℝ) t y ∈ solid (1/4) := by
        change ‖(RudolphPatternChart.roll _ _ _).2‖ ≤ (1/4)
        rw [roll_norm]
        exact hy.1
      have same := h.1.inj ok hy.1 ex
      have a₁ : cis (t * (p/q:ℝ)) = 1 :=
        mul_right_cancel ((congrArg Prod.fst same).trans (one_mul _).symm)
      have a₂ := RudolphReturn7B.advance_one fix
      filter_upwards with z hz _
      obtain ⟨w,hw,ew⟩ := hz
      apply Subtype.ext
      rw [(rd ⟨w,hw⟩ z ew.symm).2]
      change T (C.flow.go (t,⟨w,hw⟩)).val = z.val
      rw [mc,RudolphPatternChart.roll,a₁,a₂,Circle.coe_one,one_mul,one_mul]
      exact ew
    have closed : IsClosed S :=
      (cb.image_of_continuousOn (h.1.cont.mono inter_subset_left)).isClosed.preimage continuous_subtype_val
    filter_upwards [closed.isOpen_compl.mem_nhds hx] with y hy mem
    exact (hy mem).elim
  obtain ⟨B,mb,db⟩ := reframeHere (shrink h ha le) (U := resize T s) (a := 4)
    ns rfl (fun _ => rfl) md
  have per : ∀ x : ↥(outside T a), x.val ∉ outside T (1/4) → Turns D q x := by
    intro x ex
    obtain ⟨y,hy,ey⟩ := ((Set.ext_iff.mp cov _).mp x.property).resolve_left ex
    let u : ↥(band a (1/4)) := ⟨y,hy⟩
    have nq : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have k : (q:ℝ)*(p/q:ℝ) = p := mul_div_cancel₀ _ nq
    apply Subtype.ext
    rw [(rd u x ey.symm).2]
    change T (C.flow.go (_,u)).val = x.val
    rw [mc,RudolphPatternChart.roll,k,RudolphCaps5Band.integral,RudolphCaps5Band.integral,one_mul,Circle.coe_one,one_mul]
    exact ey
  have inside (x : ↥(outside (resize T s) 4)) : x.val ∈ outside T (4 * ‖s‖) := by
    refine ⟨x.property.1,?_⟩
    rintro ⟨y,hy,ey⟩
    refine x.property.2 ⟨(y.1,y.2/s),?_,?_⟩
    · change ‖y.2/s‖ < 4
      rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr ns)]
      exact hy
    simpa [resize,mul_div_cancel₀ _ ns] using ey
  have sub : resize T s '' solid 4 ⊆ T '' solid (4 * ‖s‖) := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨(u.1,s*u.2),?_,rfl⟩
    change ‖s*u.2‖ ≤ 4 * ‖s‖
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have o := old (shrink h ha le).1 db (by decide) sa sub
  have complete : Belt T s (p/q:ℝ) B := by
    obtain ⟨j,⟨_,c,ph,go⟩,ej⟩ := db
    have read (y : Point) (lo : 4 ≤ ‖y.2‖) (hi : ‖y.2‖ ≤ extent s) :
        ∃ x : ↥(outside (resize T s) 4), x.val = resize T s y ∧
          B.phase x = c * (direction s * direction y.2) ∧
          ∀ t, (B.flow.go (t,x)).val = resize T s (RudolphPatternChart.roll (p/q:ℝ) t y) := by
      let d := (y.1,s*y.2)
      have e : ‖d.2‖ = ‖y.2‖ * ‖s‖ := (norm_mul _ _).trans (mul_comm _ _)
      have md' : d ∈ band a (1/4) := by
        change ‖d.2‖ ≤ 1/4 ∧ a ≤ ‖d.2‖
        rw [e]
        exact ⟨(le_div_iff₀ (norm_pos_iff.mpr ns)).mp hi,
          mul_le_mul_of_nonneg_right lo (norm_nonneg _)⟩
      let v : ↥(outside T a) := ⟨T d,(Set.ext_iff.mp cov _).mpr (Or.inr ⟨_,md',rfl⟩)⟩
      obtain ⟨l,n⟩ := rd ⟨d,md'⟩ v rfl
      refine ⟨j v,ej _,?_,?_⟩
      · rw [ph,pow_one,l,hc]
        have nz : y.2 ≠ 0 := norm_pos_iff.mp (by linarith)
        congr 1
        apply Circle.ext
        change (direction (s*y.2):ℂ) = _
        rw [direction_val (mul_ne_zero ns nz),Circle.coe_mul,direction_val ns,direction_val nz,
          norm_mul,ofReal_mul,div_mul_div_comm]
      intro t
      rw [go,ej,Nat.cast_one,div_one,n]
      simp only [mc,resize,d,RudolphPatternChart.roll,mul_left_comm]
    have ext : 4 ≤ extent s := (le_div_iff₀ (norm_pos_iff.mpr ns)).mpr le
    have un : c * direction s = 1 := by
      let o' : Point := (1,4)
      have eq : ‖o'.2‖ = 4 := by norm_num [o']
      obtain ⟨x,ex,px,_⟩ := read o' eq.ge (eq.le.trans ext)
      have same := px.symm.trans (mb x o' eq ex).1
      rw [← mul_assoc] at same
      exact mul_right_cancel (same.trans (one_mul _).symm)
    intro y lo hi x hx
    obtain ⟨w,ew,pw,gw⟩ := read y lo hi
    rw [show x = w from Subtype.ext (hx.trans ew.symm)]
    rw [← mul_assoc,un,one_mul] at pw
    exact ⟨pw,gw⟩
  refine ⟨B,mb,by simpa using composeAt ad db,⟨?_,RudolphReturn7F.combine o o (fun x => Or.inl (inside x)),?_⟩,complete⟩
  · intro x ex
    obtain ⟨j,inc,ej⟩ := db
    have hv := delay inc (by decide) (by rw [one_mul] : 1*q ∣ q)
      ⟨x.val,inside x⟩ (per _ ex)
    rwa [show j ⟨_,inside x⟩ = x from Subtype.ext (ej _)] at hv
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


end Frontier.RudolphBelt9
end
