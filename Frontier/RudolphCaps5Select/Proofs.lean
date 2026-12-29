module

public import Frontier.RudolphCaps5Select.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Select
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

private theorem annuliAt {X : Type} [TopologicalSpace X] {D : Book X} {n p q : ℕ}
    (hn : 0 < n) (hp : 0 < p) (cop : p.Coprime q)
    {b : ℝ} {C : Book ↥(shell p q)} (pat : Pattern p q b C)
    {i : C(↥(shell p q),X)} (h : Site C D n i) (s : Bool) :
    ∃ f : Annuli D n p q b s, f.place = i := by
  obtain ⟨inj,c,ph,mo,_⟩ := h
  obtain ⟨L⟩ := slots n hn c
  let f : C(Rings n,X) := i.comp ⟨_,cont hp q s L⟩
  have member (v z : Circle) (r : Radial) :
      D.phase (i (point hp q s v z r)) = c * v ^ n := by
    rw [ph,pat.phase]
    change c * direction (value p q (location p q s v z r)) ^ n = _
    rw [loc_value hp,unit]
  have move (k : ℕ) (j : Fin n) (z : Circle) (r : Radial) :
      D.flow.go (k,f (j,z,r)) = f (L.step^[k] j,cis ((k/(n:ℝ))*rate p q b s r) * z,r) := by
    let v := L.label j
    change D.flow.go (k,i (point hp q s v z r)) = i (point hp q s (L.label (L.step^[k] j))
      (cis ((k/(n:ℝ))*rate p q b s r) * z) r)
    rw [mo]
    apply congrArg i
    apply Subtype.ext
    rw [pat.collar _ _ (coord s v z r) rfl,twist,L.turn]
    rfl
  refine ⟨⟨c,L,i,inj,f,inj.comp (inject hp cop s L),?_,?_,?_,move,?_⟩,rfl⟩
  · rintro ⟨j,z,r⟩
    exact (member _ _ _).trans (L.one j)
  · intro j z r
    exact ⟨point hp q s (L.label j) z r,rfl,rfl⟩
  · intro v z r y e h
    have ey : y = point hp q s v z r := Subtype.ext e
    rw [ey,member] at h
    obtain ⟨j,eq⟩ := L.onto v h
    refine ⟨j,eq,?_⟩
    rw [ey,← eq]
    rfl
  intro j z r
  rw [move,L.cycle,div_self (by positivity : (n:ℝ) ≠ 0),one_mul]


set_option maxHeartbeats 1200000 in
theorem select : Select_Stmt := by
  rintro X _ _ n m K idx pos A D Z h x G ⟨tag,cov,sites⟩ J hj R
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  suffices every : ∀ i, ∃ V : Cut G.D i R,
      (∃ C, Pattern (G.D.p i) (G.D.q i) V.b C ∧ Site C D (G.D.copies i) V.family.place) ∧
      Clear V.family.place ∅ ∧
      (∀ y, tag (V.family.place y) = some (G.label.number i).val) ∧
      (∀ u, (J (V.circles u)).val = V.family.chart u) ∧
      (∀ x, ¬ Turns D G.S x → tag x = some (G.label.number i).val → x ∈ range V.family.place) by
    choose V good using every
    have placed : RudolphCaps5Cuts.Placed G J V := by
      refine ⟨tag,fun i => ?_⟩
      obtain ⟨a,b,c,d,_⟩ := good i
      exact ⟨a,b,c,d⟩
    have covered : Covered (G := G) V G.S := by
      intro y ne
      obtain ⟨i,e⟩ := cov y ne
      exact ⟨i,(good i).2.2.2.2 _ ne e⟩
    refine ⟨V,placed,covered,(RudolphCaps5Trim.compact placed).2.2,fun s div =>
      (RudolphCaps5Trim.periodic placed hj div).2 ?_⟩
    exact fun y ne => covered y (fun f => ne (multi div f))
  intro i
  obtain ⟨b,C,e,pat,site,cl,labels,inc,reach⟩ := sites i
  have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  obtain ⟨f,rfl⟩ := annuliAt (num.level i) hp (num.coprime i) pat site (G.D.positive (G.D.root i))
  have first := ((endpoints (G.D.p i) (G.D.q i) b _ RudolphBookCyclic.inner).1 rfl).trans inc
  have last : rate (G.D.p i) (G.D.q i) b (G.D.positive (G.D.root i)) outerRim =
      turns (G.D.outgoing i) := by
    rw [(endpoints _ _ _ _ outerRim).2 rfl,Frontier.RudolphTowers.Forest.outgoing]
    cases G.D.positive (G.D.root i) <;> simp [turns,oriented,neg_div]
  let F : C(Rings (G.D.copies i), Slice Z A h) :=
    ⟨fun y => J.symm ⟨f.chart y,f.inPage y⟩,J.symm.continuous.comp
      (f.chart.continuous.subtype_mk _)⟩
  have defn (y) : J (F y) = ⟨f.chart y,f.inPage y⟩ := J.apply_symm_apply _
  have above (y) : Z.proj (F y).val = (f.chart y).val := by
    rw [← hj,defn]
  have inj : Function.Injective F := by
    intro y z e
    apply f.inj
    exact Subtype.ext ((above y).symm.trans ((congrArg (fun u : Slice Z A h => Z.proj u.val) e).trans
      (above z)))
  have push (k : ℕ) (u v) (ev : D.flow.go (k,f.chart u) = f.chart v) :
      R.act k (F u) = F v := by
    apply J.injective
    apply Subtype.ext
    apply Subtype.ext
    rw [hj,hj,R.above,above v]
    have e : (⟨Z.proj (F u).val,(F u).property.1⟩ : ↥A) = f.chart u := Subtype.ext (above _)
    rw [e,AddMonoidHom.id_apply,Int.cast_natCast,ev]
  refine ⟨⟨b,f,first,last,F,inj,above,?_,?_,?_⟩,⟨C,pat,site⟩,cl,labels,(fun u => congrArg Subtype.val (defn u)),reach⟩
  · intro k j z r
    exact push k _ _ (f.moves k j z r)
  · intro j z
    apply push
    rw [f.after,first]
    rfl
  intro j z
  apply push
  rw [f.after,last]
  rfl


theorem whole : Whole_Stmt := by
  rintro X _ n m K idx pos A D Z h x G R J V ⟨_,_,_,all⟩ s div
  have fixed := (all s div).2.2
  have next := (all G.S dvd_rfl).2.1
  refine ⟨?_,?_,fun _ hy => fixed _ hy⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [fixed y hy]
    exact fun hx => ⟨x,hx,fixed _ hx⟩
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr next) ?_
  intro y hy
  have keeps (k : ℕ) : R.act k y ∈ trim V := by
    induction k with
    | zero =>
      have eq : R.act 0 y = y := (R.act 0).injective (by rw [← R.mul,zero_add])
      rwa [Nat.cast_zero,eq]
    | succ k ih =>
      rw [Nat.cast_succ,add_comm,R.mul]
      exact next ih
  refine ⟨_,keeps (G.S-1),?_⟩
  have eq : (1:ℤ) + ↑(G.S-1) = ↑G.S := by have := G.nz; omega
  rw [← R.mul,eq]
  exact (all G.S dvd_rfl).2.2 y hy

end
end Frontier.RudolphCaps5Select
