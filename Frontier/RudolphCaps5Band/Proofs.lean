module

public import Frontier.RudolphCaps5Band.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Band
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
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

theorem multi {X : Type} [TopologicalSpace X] {D : Book X} {s q : ℕ}
    (d : q ∣ s) {x} (h : Turns D q x) : Turns D s x := by
  obtain ⟨k,rfl⟩ := d
  unfold Turns at h ⊢
  induction k with
  | zero => rw [mul_zero,Nat.cast_zero,D.flow.start]
  | succ k ih => rw [Nat.mul_succ,Nat.cast_add,← D.flow.add,h,ih]

theorem delay : Delay_Stmt := by
  rintro X Y _ _ n q s A B j ⟨_,_,_,go⟩ hn d x h
  apply multi d
  unfold Turns at h ⊢
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [go,Nat.cast_mul,mul_div_cancel_left₀ _ nn,h]

theorem integral (n : ℕ) : cis n = 1 := by exact_mod_cast cis_int n

private theorem shorter {T r} (h : Ready T r) {a : ℝ} (ha : 0 < a) (le : a ≤ r)
    {p q : ℕ} (hq : 0 < q) {A} (hA : Marked T r (p/q:ℝ) A) :
    ∃ D, Marked T a (p/q:ℝ) D ∧ IncAt A D 1 ∧
      ∀ x, x.val ∉ outside T r → Turns D q x := by
  obtain ⟨C,hc,mc⟩ := band_book (r := r) ha (p/q:ℝ)
  have cb : IsCompact (band a r) := (solid_compact r).inter_right
    (isClosed_le continuous_const continuous_snd.norm)
  have cov := shrink_cover h.1 le
  obtain ⟨_,D,ld,rd⟩ := merge (U := band a r) h.1 inter_subset_left cb cov A A C hA (identity A)
    (fun y _ => ⟨by rw [hc,pow_one],fun t => by rw [mc]; simp⟩)
  refine ⟨D,?_,incAt (identity A) ld
    (fun x => (Set.ext_iff.mp cov _).mpr (Or.inl x.property)),?_⟩
  · intro x y hy he
    let u : ↥(band a r) := ⟨y,hy.le.trans le,hy.ge⟩
    obtain ⟨l,n⟩ := rd u x he
    exact ⟨l.trans (hc u),fun t => (n t).trans (congrArg T (mc t u))⟩
  intro x ex
  obtain ⟨y,hy,ey⟩ := ((Set.ext_iff.mp cov _).mp x.property).resolve_left ex
  let u : ↥(band a r) := ⟨y,hy⟩
  have nq : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have k : (q:ℝ)*(p/q:ℝ) = p := mul_div_cancel₀ _ nq
  apply Subtype.ext
  rw [(rd u x ey.symm).2]
  change T (C.flow.go (_,u)).val = x.val
  rw [mc,RudolphPatternChart.roll,k,integral,integral,one_mul,Circle.coe_one,one_mul]
  exact ey

theorem widen : Band_Stmt := by
  intro T r h s ns le p q hq A ma
  have hp := mul_pos (by norm_num : (0:ℝ) < 4) (norm_pos_iff.mpr ns)
  obtain ⟨B,mb,e,periodic⟩ := shorter h hp le hq ma
  obtain ⟨D,md,d⟩ := reframeHere (shrink h hp le) (U := resize T s) (a := 4)
    ns rfl (fun _ => rfl) mb
  refine ⟨D,md,by simpa using composeAt e d,?_⟩
  intro x ex
  have inside : x.val ∈ outside T (4 * ‖s‖) := by
    refine ⟨x.property.1,?_⟩
    rintro ⟨y,hy,ey⟩
    refine x.property.2 ⟨(y.1,y.2/s),?_,?_⟩
    · change ‖y.2/s‖ < 4
      rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr ns)]
      exact hy
    simpa [resize,mul_div_cancel₀ _ ns] using ey
  obtain ⟨j,inc,ej⟩ := d
  have h := delay inc (by decide) (by rw [one_mul] : 1*q ∣ q)
    ⟨x.val,inside⟩ (periodic _ ex)
  rwa [show j ⟨_,inside⟩ = x from Subtype.ext (ej _)] at h

end
end Frontier.RudolphCaps5Band
