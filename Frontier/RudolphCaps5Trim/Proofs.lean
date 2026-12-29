module

public import Frontier.RudolphCaps5Trim.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Trim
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

variable {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}

variable {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}

/-- The affine formula on an annulus detects *every* point of its
shell where the normal radius is at most one half. -/
private theorem locate (H : Placed G J V) (i : Fin G.N) (y)
    (u) (eu : (V i).family.place u = (J y).val)
    (le : ‖value (G.D.p i) (G.D.q i) u.val‖ ≤ 1/2) :
    ∃ c z r, r.val = ‖value (G.D.p i) (G.D.q i) u.val‖ ∧
      (V i).circles (c,z,r) = y := by
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  obtain ⟨z,hz⟩ := RudolphPatternChart.onto hp (num.coprime i) (x := u.val) le
  let w := value (G.D.p i) (G.D.q i) u.val
  let r : Radial := ⟨‖w‖,u.property.2,le⟩
  let s := G.D.positive (G.D.root i)
  have nz : w ≠ 0 := norm_pos_iff.mp (positive r)
  have eq : u.val = location (G.D.p i) (G.D.q i) s (direction w) (longitude s z) r := by
    have l : longitude s (longitude s z) = z := by cases s <;> simp [longitude]
    rw [location,l,direction_val nz]
    change u.val = normal _ _ (z,(‖w‖:ℂ)*(w/(‖w‖:ℂ)))
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz))]
    exact hz.symm
  obtain ⟨c,_,ec⟩ := (V i).family.all _ _ _ u eq (by rw [eu]; exact (J y).property)
  obtain ⟨_,f⟩ := H
  exact ⟨c,_,r,rfl,J.injective (Subtype.ext (((f i).2.2.2 _).trans (ec.trans eu)))⟩

set_option maxHeartbeats 800000 in
theorem compact : Compact_Stmt := by
  intro X _ _ n m K idx pos A D Z h x G R J V H
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  obtain ⟨tag,f⟩ := H
  have op (i) : IsOpen (Wall (G := G) V J i) := by
    let e := (V i).family.place
    let w := fun u : ↥(shell (G.D.p i) (G.D.q i)) => ‖value (G.D.p i) (G.D.q i) u.val‖
    have cw : Continuous w := ((cont_value _ _).comp continuous_subtype_val).norm
    let band := w ⁻¹' Ioo (1/4) (1/2)
    have cl : IsClosed (bandᶜ) := (isOpen_Ioo.preimage cw).isClosed_compl
    have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
    let _ : CompactSpace ↥(shell (G.D.p i) (G.D.q i)) := isCompact_iff_compactSpace.mp
      (RudolphPatternFlow.flow _ _ hp (hp.trans (num.size i).2) (num.coprime i)).1
    have bad := (cl.isCompact.image e.continuous).isClosed
    let π := fun y => (J y).val
    have cπ : Continuous π := by unfold π; fun_prop
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨u,eu,lo,hi⟩
    have core : Core u := by
      have sm := RudolphPatternChart.small hp (q := G.D.q i) (x := u.val) hi.le
      exact ⟨ne_of_lt (lt_trans sm (by norm_num)),lo.ne'⟩
    have inside : π y ∈ interior (range e) := by
      unfold π
      rw [← eu]
      exact ((f i).2.1 u core).1
    have avoid : π y ∉ e '' bandᶜ := by
      rintro ⟨v,hv,ev⟩
      have eq : v = u := (V i).family.embeds (ev.trans eu.symm)
      exact hv (eq ▸ (show u ∈ band from ⟨lo,hi⟩))
    filter_upwards [cπ.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp inside),
      cπ.continuousAt.preimage_mem_nhds (bad.isOpen_compl.mem_nhds avoid)] with z hz good
    obtain ⟨v,ev⟩ := (show π z ∈ range e from hz)
    have vv : v ∈ band := by
      by_contra no
      exact good ⟨v,no,ev⟩
    exact ⟨v,ev,vv⟩
  have eq : (trim V)ᶜ = ⋃ i, Wall (G := G) V J i := by
    ext y
    change (¬ ¬ ∃ i c z r, r ≠ RudolphBookCyclic.inner ∧ r ≠ outerRim ∧ (V i).circles (c,z,r) = y) ↔ _
    rw [not_not,mem_iUnion]
    constructor
    · rintro ⟨i,c,z,r,lo,hi,rfl⟩
      obtain ⟨u,eu,ex⟩ := (V i).family.inside c z r
      have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
      refine ⟨i,u,ex.symm.trans ((f i).2.2.2 _).symm,?_⟩
      rw [eu,loc_value hp,RudolphBookAnnuli.norm]
      exact ⟨lt_of_le_of_ne r.property.1 (fun e => lo (Subtype.ext e.symm)),
        lt_of_le_of_ne r.property.2 (fun e => hi (Subtype.ext e))⟩
    rintro ⟨i,u,eu,lo,hi⟩
    obtain ⟨c,z,r,er,ey⟩ := locate ⟨tag,f⟩ i y u eu hi.le
    rw [← er] at lo hi
    exact ⟨i,c,z,r,fun e => lo.ne (congrArg Subtype.val e.symm),
      fun e => hi.ne (congrArg Subtype.val e),ey⟩
  have cl : IsClosed (trim V) := isOpen_compl_iff.mp (eq.symm ▸ isOpen_iUnion op)
  let _ : CompactSpace (Slice Z A h) := isCompact_iff_compactSpace.mp R.compact
  exact ⟨op,eq,cl.isCompact⟩

set_option maxHeartbeats 1000000 in
theorem periodic : Periodic_Stmt := by
  intro X _ _ n m K idx pos A D Z h x G R J V H hj s div
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have lift (k : ℕ) (y) (hy : D.flow.go (k,(J y).val) = (J y).val) : R.act k y = y := by
    apply J.injective
    apply Subtype.ext
    apply Subtype.ext
    have e : (⟨Z.proj y.val,y.property.1⟩ : ↥A) = (J y).val := Subtype.ext (hj y).symm
    rw [hj,R.above,e,AddMonoidHom.id_apply,Int.cast_natCast,hy]
  have inShell (y) (hy : y ∈ trim V) (mem : ∃ i, (J y).val ∈ range (V i).family.place) :
      R.act s y = y := by
    obtain ⟨i,u,eu⟩ := mem
    rcases lt_or_ge ‖value (G.D.p i) (G.D.q i) u.val‖ (1/2) with hi|hi
    · obtain ⟨c,z,r,er,rfl⟩ := locate H i y u eu hi.le
      have rim : r = RudolphBookCyclic.inner := by
        by_contra ne
        exact hy ⟨i,c,z,r,ne,fun e => hi.ne (er.symm.trans (congrArg Subtype.val e)),rfl⟩
      subst r
      simpa [RudolphBookLoops.seam,RudolphRings.rim] using (RudolphRings.rotation num div (V i) c true z).2 1
    obtain ⟨_,f⟩ := H
    obtain ⟨C,pat,_,_,_,go,_⟩ := (f i).1
    have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
    have fixed := (RudolphPatternFlow.returns _ _ hp (hp.trans (num.size i).2) _ _ pat).1 u hi
    have eq : R.act (period G.D i) y = y := by
      apply lift
      have hn : (G.D.copies i : ℝ) ≠ 0 := by exact_mod_cast (num.level i).ne'
      rw [← eu,go,period,Nat.cast_mul,Nat.cast_mul,mul_div_cancel_left₀ _ hn,fixed]
    obtain ⟨k,rfl⟩ := dvd_trans (num.divides i) div
    clear div
    induction k with
    | zero =>
      rw [mul_zero,Nat.cast_zero]
      apply (R.act 0).injective
      rw [← R.mul,zero_add]
    | succ k ih =>
      rw [Nat.mul_succ,Nat.cast_add,R.mul,eq,ih]
  refine ⟨inShell,fun cov => (RudolphCaps5Actual.region num div V).2
    (RudolphCaps5Cuts.disjoint H).2 ?_⟩
  intro y hy
  by_cases fixed : D.flow.go (s,(J y).val) = (J y).val
  · exact lift s y fixed
  exact inShell y hy (cov _ fixed)

end
end Frontier.RudolphCaps5Trim
