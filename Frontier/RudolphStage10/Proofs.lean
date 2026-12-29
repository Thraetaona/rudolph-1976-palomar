module

public import Frontier.RudolphStage10.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical
namespace Frontier.RudolphStage10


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

open Frontier.RudolphSurface7PSweep Frontier.RudolphSurface7NLink

open Frontier.RudolphSurface7QSigned Frontier.RudolphCaps5Confine

open Frontier.RudolphSurface7RSites Frontier.RudolphSurface7IWall
  Frontier.RudolphSurface7NLink
variable {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}

open Frontier.RudolphCaps5Trim Frontier.RudolphCaps5Select Frontier.RudolphSurface7SIndex


open Frontier.RudolphSurface7TSelect Frontier.RudolphLine8 Frontier.RudolphRoot8
open Frontier.RudolphAlign10 Frontier.RudolphWide9 Frontier.RudolphTower9


theorem mount : Mount_Stmt := by
  intro X _ n m K idx pos A D Z h x G R ρ J V γ cuts k xs t ys eq
  have mem : row t ∈ spine (G.rep (idx k)).ts := by
    rw [eq,spine]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,by simp,rfl⟩)
  have inNodes : (k,row t) ∈ RudolphSmoothForest.nodes
      (fun j => spine (G.rep (idx j)).ts) :=
    Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,mem,rfl⟩⟩
  let l := G.label.number.symm ⟨_,inNodes⟩
  have idl : Assigned G k t l := congrArg Subtype.val (G.label.number.apply_symm_apply _)
  refine ⟨l,?_,fun j hj => G.label.number.injective (Subtype.ext (hj.1.trans idl.symm))⟩
  have idk : (G.label.number l).val.1 = k := congrArg Prod.fst idl
  have sg : G.D.positive (G.D.root l) = pos k := by rw [G.label.above,G.label.rootSign,idk]
  have card : (G.D.copies l,G.D.p l,G.D.q l) = row t :=
    (G.label.entry _).symm.trans (congrArg Prod.snd idl)
  simp only [row,Prod.mk.injEq] at card
  have coords := (cuts l).1
  rw [idk] at coords
  obtain ⟨us,u,vs,eu,hu,charts⟩ := coords
  have ord := (RudolphSurface7PSweep.ordered (G.rep (idx k)).tower.1).2
  rw [eq] at ord
  obtain ⟨rfl,rfl⟩ := uniquePrefix ord (eq.symm.trans eu)
    (card.1.symm.trans (congrArg Prod.fst hu).symm)
  refine ⟨idl,card.1,card.2.1,card.2.2,sg,charts,?_,?_⟩
  · intro c z r
    obtain ⟨y,ey,hy⟩ := (V l).family.inside c z r
    obtain ⟨w,ew,e⟩ := charts y
    refine ⟨w,?_,((cuts l).2 _).trans (hy.trans e)⟩
    rw [ew,ey]
    generalize (V l).family.slots.label c = v
    rw [sg,card.2.1,card.2.2]
  intro y lo hi w ew ph
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have hp : 0 < G.D.p l := lt_of_lt_of_le (by decide : 0 < 2) (num.size l).1
  have ht : 0 < t.p := card.2.1 ▸ hp
  have cop : t.p.Coprime t.q := by rw [← card.2.1,← card.2.2]; exact num.coprime _
  let r : Radial := ⟨‖value t.p t.q y‖,lo,hi⟩
  let v := direction (value t.p t.q y)
  have nz : value t.p t.q y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) lo)
  have rv : (r.val:ℂ)*v = value t.p t.q y := by
    rw [show (v:ℂ) = _ from direction_val nz]
    exact mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz))
  obtain ⟨z,ez⟩ := RudolphPatternChart.onto ht cop (x := y) hi
  let b := longitude (pos k) z
  have loc : location t.p t.q (pos k) v b r = y := by
    unfold location
    rw [rv,show longitude (pos k) b = z by cases s : pos k <;> simp [b,s,longitude]]
    exact ez
  have atV : location (G.D.p l) (G.D.q l) (G.D.positive (G.D.root l)) v b r = y := by
    rw [card.2.1,card.2.2,sg,loc]
  have inside : y ∈ shell (G.D.p l) (G.D.q l) :=
    atV ▸ belongs hp (G.D.q l) (G.D.positive (G.D.root l)) v b r
  let a : ↥(shell (G.D.p l) (G.D.q l)) := ⟨y,inside⟩
  have qa : (V l).family.place a = γ k w := by
    obtain ⟨w',ew',hw'⟩ := charts a
    exact hw'.trans (congrArg (γ k) (Subtype.ext (ew'.trans ew.symm)))
  obtain ⟨j,ej,hj⟩ := (V l).family.all v b r a atV.symm (by rw [qa,ph])
  have eqj := ((cuts l).2 (j,b,r)).trans (hj.trans qa)
  refine ⟨(j,b,r),⟨?_,rfl,ej,eqj⟩,?_⟩
  · exact (congrArg (fun a => location t.p t.q (pos k) a b r) ej).trans loc
  intro u hu
  exact (V l).injective (J.injective (Subtype.ext (hu.2.2.2.trans eqj.symm)))

theorem across : Across_Stmt := by
  intro X _ n m K idx pos A D Z h x G R ρ J V γ cuts k M C complete phase xs t ys eq
  obtain ⟨l,matchL,unique⟩ := mount cuts k xs t ys eq
  obtain ⟨split,co,run⟩ := complete.1.2 xs t ys eq
  refine ⟨l,⟨matchL,?_⟩,fun j hj => unique j hj.1⟩
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have hp : 0 < t.p := by
    rw [← matchL.2.2.1]
    exact lt_of_lt_of_le (by decide : 0 < 2) (num.size l).1
  let j : Fin (G.D.copies l) := ⟨0,num.level _⟩
  let z := (V l).family.slots.label j
  let r := RudolphBookCyclic.inner
  let u := location t.p t.q (pos k) z 1 r
  have atShell := belongs hp t.q (pos k) z 1 r
  have far : ‖u.2‖ ≤ extent (step M.a ρ 0 1 xs t) :=
    le_trans atShell.1 split.2.1
  obtain ⟨w,ew,hw⟩ := matchL.2.2.2.2.2.2.1 j 1 r
  obtain ⟨v,ev,pv,_⟩ := run u ⟨far,atShell.2⟩
  have vw : v = w := Subtype.ext (ev.trans ew.symm)
  have one : C.phase v = 1 := by
    rw [vw,← phase,← hw]
    exact (J _).property
  have eqc : co = (V l).family.c := by
    have dz : direction (value t.p t.q u) = z := by
      unfold u
      rw [loc_value hp,unit]
    rw [one,dz,← matchL.2.1] at pv
    exact mul_right_cancel (pv.symm.trans ((V l).family.slots.one j).symm)
  rw [← eqc]
  exact run

theorem trimmed : Trim_Stmt := by
  intro X _ n m K idx pos A D Z h x G R ρ J V γ cuts y
  constructor
  · intro stay k xs t ys eq u w ew e
    by_contra! bad
    obtain ⟨l,mountL,_⟩ := mount cuts k xs t ys eq
    obtain ⟨⟨c,z,r⟩,⟨_,er,_,hc⟩,_⟩ := mountL.2.2.2.2.2.2.2 u bad.1.le bad.2.le w ew
      (by rw [← e]; exact (J y).property)
    change r.val = _ at er
    refine stay ⟨l,c,z,r,?_,?_,J.injective (Subtype.ext (hc.trans e.symm))⟩
    · intro same
      rw [same] at er
      exact bad.1.ne er
    intro same
    rw [same] at er
    exact bad.2.ne er.symm
  intro stay bad
  obtain ⟨l,c,z,r,ne1,ne2,rfl⟩ := bad
  obtain ⟨xs,t,ys,eq,et,coords⟩ := (cuts l).1
  obtain ⟨v,ev,hv⟩ := (V l).family.inside c z r
  obtain ⟨w,ew,hw⟩ := coords v
  have e := stay _ xs t ys eq v.val w ew (((cuts l).2 _).trans (hv.trans hw))
  simp only [row,Prod.mk.injEq] at et
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size l).1
  rw [et.2.1,et.2.2,ev,loc_value hp,RudolphBookAnnuli.norm] at e
  rcases e with e|e
  · exact ne1 (Subtype.ext (le_antisymm e r.property.1))
  exact ne2 (Subtype.ext (le_antisymm r.property.2 e))

end Frontier.RudolphStage10
end
