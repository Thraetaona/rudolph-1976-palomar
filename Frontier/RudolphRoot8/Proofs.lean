module

public import Frontier.RudolphRoot8.Statements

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
namespace Frontier.RudolphRoot8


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


open Frontier.RudolphSurface7TSelect Frontier.RudolphLine8
theorem last : Last_Stmt := by
  intro n m K idx pos G k xs t ys eq ht
  cases ys with
  | nil => rfl
  | cons u us =>
    have ord := (RudolphSurface7PSweep.ordered (G.rep (idx k)).tower.1).2
    rw [eq] at ord
    have lt := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 u List.mem_cons_self
    have mem : row u ∈ profile G.D (G.label.root k).val := by
      rw [G.label.readback,eq,spine]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by simp))
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp mem
    have he : G.D.copies i = u.after := congrArg Prod.fst h
    have one := (G.label.numeric G.D.block).level i
    change 0 < G.D.copies i at one
    change u.after < t.after at lt
    omega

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


set_option maxHeartbeats 3500000 in
theorem exactSelect : Select_Stmt := by
  rintro X _ _ n m K idx pos A D Z h x G ρ l f₀ ⟨γ,source,anc,tag,cov,sites⟩ J hj R
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  suffices every : ∀ i, ∃ V : Cut G.D i R,
      (∃ C, Pattern (G.D.p i) (G.D.q i) V.b C ∧ Site C D (G.D.copies i) V.family.place) ∧
      Clear V.family.place ∅ ∧
      Coordinates (γ (G.label.number i).val.1) (G.D.copies i) (G.D.p i) (G.D.q i) V.family.place ∧
      (∀ y, tag (V.family.place y) = some (G.label.number i).val) ∧
      (∀ u, (J (V.circles u)).val = V.family.chart u) ∧
      (∀ x, ¬ Turns D G.S x → tag x = some (G.label.number i).val → x ∈ range V.family.place) by
    choose V good using every
    have placed : RudolphCaps5Cuts.Placed G J V := by
      refine ⟨tag,fun i => ?_⟩
      obtain ⟨a,b,_,c,d,_⟩ := good i
      exact ⟨a,b,c,d⟩
    have covered : Covered (G := G) V G.S := by
      intro y ne
      obtain ⟨i,e⟩ := cov y ne
      exact ⟨i,(good i).2.2.2.2.2 _ ne e⟩
    refine ⟨V,⟨⟨placed,covered,(RudolphCaps5Trim.compact placed).2.2,fun s div =>
      (RudolphCaps5Trim.periodic placed hj div).2 ?_⟩,γ,source,fun i => (good i).2.2.1⟩,?_⟩
    · exact fun y ne => covered y (fun f => ne (multi div f))
    intro k c z
    let i := (G.label.root k).val
    have idr : G.D.root i = i := (G.label.root k).property
    have lev := (num.top i).1
    rw [idr] at lev
    have slot : (G.label.number i).val.1 = k :=
      G.label.root.injective (Subtype.ext ((G.label.above i).symm.trans idr))
    have sg : G.D.positive (G.D.root i) = pos k := by rw [idr]; exact G.label.rootSign k
    have co := (good i).2.2.1
    rw [slot] at co
    obtain ⟨xs,t,ys,eq,et,atSite⟩ := co
    have ht : t.after = 1 := (congrArg Prod.fst et).trans lev
    have emp := last G k eq ht
    subst ys
    have pq : t.p = G.D.p i ∧ t.q = G.D.q i := by
      simpa only [row,Prod.mk.injEq] using (congrArg Prod.snd et)
    obtain ⟨y,ey,hy⟩ := (V i).family.inside c z inner
    obtain ⟨u,eu,hu⟩ := atSite y
    have data : (J (seam (V i) inner c z)).val = γ k u :=
      ((good i).2.2.2.2.1 (c,z,inner)).trans (hy.trans hu)
    let w := (V i).family.slots.label c
    have faceEq : u.val = face (model (G.rep (idx k)).a ρ (G.rep (idx k)).ts)
        (longitude (pos k) z) w := by
      rw [eu,ey]
      change shellAt _ _ _ _ (location _ _ _ w z _) = _
      generalize w = v
      rw [sg]
      unfold face model
      rw [eq,RudolphSurface7MTower.nextChart]
      simp only [location,RudolphBookCyclic.inner,ofReal_div,ofReal_one,ofReal_ofNat]
      rw [← pq.1,← pq.2]
      rfl
    have ph : D.phase (γ k u) = 1 := by
      rw [← data]
      exact (J _).property
    rw [data, anc k u _ _ faceEq ph]
    cases pos k <;> simp [longitude]
  intro i
  obtain ⟨b,C,e,pat,site,cl,coords,labels,inc,reach⟩ := sites i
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
  refine ⟨⟨b,f,first,last,F,inj,above,?_,?_,?_⟩,⟨C,pat,site⟩,cl,coords,labels,(fun u => congrArg Subtype.val (defn u)),reach⟩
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




end Frontier.RudolphRoot8
end
