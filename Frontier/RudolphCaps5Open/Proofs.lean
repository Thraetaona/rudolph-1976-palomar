module

public import Frontier.RudolphCaps5Open.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Open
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

open Frontier.RudolphCaps5Band

open Frontier.RudolphCaps5Sweep

open Frontier.RudolphCaps5Confine Frontier.RudolphCaps5Trim

open Frontier.RudolphCaps5Select

variable {Y B : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace B] [CompactSpace B]

set_option maxHeartbeats 1200000 in
private theorem retract (e : C(B × Radial,Y)) (inj : Function.Injective e)
    (cl : IsClosed (remainder e)) (m : Radial)
    (lo : RudolphBookCyclic.inner < m) (hi : m < outerRim) :
    Into (remainder e) (range (fun b => e (b,m)))ᶜ := by
  let U := (range (fun b => e (b,m)))ᶜ
  let π : I × ↥U → Y := fun p => p.2.val
  have cπ : Continuous π := by unfold π; fun_prop
  let core := π ⁻¹' remainder e
  let band := π ⁻¹' range e
  have hcore : IsClosed core := cl.preimage cπ
  have hband : IsClosed band := (isCompact_range e.continuous).isClosed.preimage cπ
  have whole : core ∪ band = univ := by
    apply Set.eq_univ_of_forall
    intro p
    by_cases h : p ∈ core
    · exact Or.inl h
    change ¬ ¬ ∃ b r, r ≠ RudolphBookCyclic.inner ∧ r ≠ outerRim ∧ e (b,r) = π p at h
    obtain ⟨b,r,_,_,eq⟩ := not_not.mp h
    exact Or.inr ⟨(b,r),eq⟩
  let inv := (e.continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph
  let coord : ↥band → B × Radial := fun u => inv.symm ⟨π u.val,u.property⟩
  have ce : Continuous coord :=
    inv.symm.continuous.comp ((cπ.comp continuous_subtype_val).subtype_mk _)
  have eq (u : ↥band) : e (coord u) = π u.val :=
    congrArg Subtype.val (inv.apply_symm_apply _)
  let side : ↥band → Radial := fun u =>
    if (coord u).2 < m then RudolphBookCyclic.inner else outerRim
  have cs : Continuous side := by
    apply continuous_iff_continuousAt.mpr
    intro u
    rcases lt_trichotomy (coord u).2 m with a|a|a
    · apply (continuousAt_const (y := RudolphBookCyclic.inner)).congr_of_eventuallyEq
      filter_upwards [ce.snd.continuousAt.eventually (gt_mem_nhds a)] with v hv
      exact ite_eq_left hv
    · apply (u.val.2.property _).elim
      exact ⟨(coord u).1,by rw [← a]; exact eq u⟩
    apply (continuousAt_const (y := outerRim)).congr_of_eventuallyEq
    filter_upwards [ce.snd.continuousAt.eventually (lt_mem_nhds a)] with v hv
    exact ite_eq_right (not_lt_of_ge (le_of_lt hv))
  let move : ↥band → Y := fun u =>
    e ((coord u).1, Set.Icc.convexComb (coord u).2 (side u) u.val.1)
  have cm : Continuous move := by
    unfold move Set.Icc.convexComb
    fun_prop
  have overlap (u : ↥band) (h : u.val ∈ core) : move u = π u.val := by
    have same : side u = (coord u).2 := by
      by_cases a : (coord u).2 = RudolphBookCyclic.inner
      · unfold side
        rw [a,ite_eq_left lo]
      have b : (coord u).2 = outerRim := by
        by_contra b
        exact h ⟨_,_,a,b,eq u⟩
      unfold side
      rw [b,ite_eq_right hi.not_gt]
    unfold move
    rw [same,Set.Icc.convexComb_eq]
    exact eq u
  let moveAll : I × ↥U → Y := fun p =>
    if h : p ∈ band then move ⟨p,h⟩ else π p
  have onBand (p) (h : p ∈ band) : moveAll p = move ⟨p,h⟩ := dite_eq_left h
  have onCore : Set.EqOn moveAll π core := by
    intro p h
    by_cases b : p ∈ band
    · exact (onBand _ b).trans (overlap _ h)
    exact dite_eq_right b
  have cont : Continuous moveAll := by
    have con : ContinuousOn moveAll band := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact cm.congr (fun u => (onBand u.val u.property).symm)
    apply continuousOn_univ.mp
    rw [← whole]
    exact (cπ.continuousOn.congr onCore).union_of_isClosed con hcore hband
  let F : C(↥U,Y) := ⟨fun x => moveAll (1,x),by fun_prop⟩
  refine ⟨F,?_,⟨⟨⟨moveAll,cont⟩,?_,fun _ => rfl⟩⟩⟩
  · rintro _ ⟨x,rfl⟩
    change moveAll (1,x) ∈ remainder e
    by_cases h : (1,x) ∈ band
    · rw [onBand _ h]
      let u : ↥band := ⟨(1,x),h⟩
      change e ((coord u).1,Set.Icc.convexComb (coord u).2 (side u) 1) ∈ remainder e
      rw [Set.Icc.convexComb_one]
      rintro ⟨b,r,a,c,ex⟩
      have same : r = side u := congrArg Prod.snd (inj ex)
      unfold side at same
      split at same
      · exact a same
      · exact c same
    have hx : (1,x) ∈ core := ((Set.ext_iff.mp whole _).mpr (mem_univ _)).resolve_right h
    rw [onCore hx]
    exact hx
  intro x
  change moveAll (0,x) = π (0,x)
  by_cases h : (0,x) ∈ band
  · rw [onBand _ h]
    let u : ↥band := ⟨(0,x),h⟩
    change e ((coord u).1,Set.Icc.convexComb (coord u).2 (side u) 0) = _
    rw [Set.Icc.convexComb_zero]
    exact eq u
  exact dite_eq_right h

theorem split : Split_Stmt := by
  intro Y B _ _ _ _ e inj cl
  let a : Radial := ⟨1/3,by norm_num⟩
  let b : Radial := ⟨5/12,by norm_num⟩
  have ne : a ≠ b := by
    intro eq
    have h : (1:ℝ)/3 = 5/12 := congrArg Subtype.val eq
    norm_num at h
  have op (u : Radial) : IsOpen (range fun x => e (x,u))ᶜ :=
    (isCompact_range (e.continuous.comp (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  refine ⟨_,_,op a,op b,?_,retract e inj cl _ (by change (1:ℝ)/4 < 1/3; norm_num)
    (by change (1:ℝ)/3 < 1/2; norm_num),
    retract e inj cl _ (by change (1:ℝ)/4 < 5/12; norm_num)
    (by change (5:ℝ)/12 < 1/2; norm_num)⟩
  apply Set.eq_univ_of_forall
  intro y
  by_cases mem : y ∈ Set.range (fun x => e (x,a))
  · obtain ⟨x,rfl⟩ := mem
    right
    rintro ⟨z,eq⟩
    exact ne (congrArg Prod.snd (inj eq.symm))
  exact Or.inl mem

set_option maxHeartbeats 1000000 in
theorem cover : Cover_Stmt := by
  intro X _ _ n m K idx pos A D Z h x G R J V stable
  let _ := J.symm.t2Space
  let B := Σ i : Fin G.N, Fin (G.D.copies i)
  let bands : (B × Circle) × Radial → Slice Z A h := fun x =>
    (V x.1.1.1).circles (x.1.1.2,x.1.2,x.2)
  have cont : Continuous bands := by
    let f : B × Circle × Radial → Slice Z A h :=
      fun y => (V y.1.1).circles (y.1.2,y.2)
    have cf : Continuous f := by
      apply continuous_prod_of_discrete_left.mpr
      rintro ⟨i,c⟩
      exact (V i).circles.continuous.comp
        (show Continuous (fun x : Circle × Radial => (c,x)) by fun_prop)
    exact cf.comp (show Continuous (fun y : (B × Circle) × Radial => (y.1.1,y.1.2,y.2)) by fun_prop)
  let e : C((B × Circle) × Radial,Slice Z A h) := ⟨bands,cont⟩
  have eq : trim V = remainder e := by
    ext y
    constructor
    · rintro hy ⟨⟨⟨i,c⟩,z⟩,r,lo,hi,k⟩
      exact hy ⟨i,c,z,r,lo,hi,k⟩
    rintro hy ⟨i,c,z,r,lo,hi,k⟩
    exact hy ⟨(⟨i,c⟩,z),r,lo,hi,k⟩
  rw [eq]
  refine split e ?_ (eq ▸ stable.2.2.1.isClosed)
  have inside (i : Fin G.N) (c z r) :
      (J ((V i).circles (c,z,r))).val ∈ range (V i).family.place := by
    obtain ⟨_,f⟩ := stable.1
    rw [(f i).2.2.2]
    obtain ⟨u,_,eu⟩ := (V i).family.inside c z r
    exact ⟨u,eu.symm⟩
  rintro ⟨⟨⟨i,c⟩,z⟩,r⟩ ⟨⟨⟨j,d⟩,w⟩,t⟩ same
  change (V i).circles (c,z,r) = (V j).circles (d,w,t) at same
  have ij : i = j := by
    by_contra ne
    have dis := (RudolphCaps5Cuts.disjoint stable.1).1 i j ne
    exact Set.disjoint_left.mp dis (inside i c z r) (same.symm ▸ inside j d w t)
  subst j
  obtain ⟨rfl,rfl,rfl⟩ := (show c = d ∧ z = w ∧ r = t by
    simpa only [Prod.mk.injEq] using (V i).injective same)
  rfl

end
end Frontier.RudolphCaps5Open
