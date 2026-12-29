module

public import Frontier.RudolphPartition10.Statements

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
namespace Frontier.RudolphPartition10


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



open Frontier.RudolphStage10 Frontier.RudolphWalls10
  Frontier.RudolphPattern10A Frontier.RudolphPattern10B Frontier.RudolphPattern10C
open Frontier.RudolphCaps5Glue (Disc edge Core includeCore)


open Frontier.RudolphFrame10

theorem index : Index_Stmt := by
  intro X _ n m K idx pos A D Z h x G R ρ J V γ k xs t ys eq l idl c y
  constructor
  · rintro ⟨j,us,v,vs,e',idl',hg⟩
    have same : (k,row t) = (j,row v) := idl.symm.trans idl'
    obtain ⟨rfl,hr⟩ := Prod.mk.inj same
    have ord := (RudolphSurface7PSweep.ordered (G.rep (idx k)).tower.1).2
    rw [eq] at ord
    obtain ⟨rfl,rfl⟩ := uniquePrefix ord (eq.symm.trans e') (congrArg Prod.fst hr)
    exact hg
  · intro H
    exact ⟨k,xs,t,ys,eq,idl,H⟩

variable {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}
  {γ : Places G ρ ↥A} {S : Set (Slice Z A h)}

theorem coreOutside (a : ℕ → ℂ) (ρ : ℝ) (σ : Bool) (b : Circle) (z : Core) :
    start σ b (includeCore z) ∉ closedTube a ρ [] := by
  obtain ⟨out,_,lim⟩ := RudolphPattern10C.inside σ b (includeCore z)
  rintro ⟨u,hu,e⟩
  have radial : ‖u.2‖ = 1/4 := le_antisymm hu (le_of_not_gt (fun lt => out.2 ⟨u,lt,e⟩))
  apply z.property.ne
  apply lim.mp
  rw [← e]
  exact radial

theorem inFirst (prep : Prepared G ρ J V γ) {k : Fin m} {xs : List Stage}
    {t : Stage} {ys : List Stage} (eq : (G.rep (idx k)).ts = xs ++ t::ys)
    {u : Point} (hu : ‖u.2‖ ≤ height (G.rep (idx k)).a ρ xs t) :
    shellAt (G.rep (idx k)).a ρ xs t u ∈ closedTube (G.rep (idx k)).a ρ [] := by
  obtain ⟨C,deep,_,_⟩ := prep.2.2.2 k
  let M := G.rep (idx k)
  have sub : closedTube M.a ρ xs ⊆ closedTube M.a ρ [] :=
    RudolphWalls10.subset M.tower deep (xs := []) (ds := xs) (ys := t::ys) (by simpa using eq)
  exact sub (RudolphWalls10.contain deep eq hu)

theorem strict {a : ℕ → ℂ} {xs : List Stage} {t : Stage} {u : Point}
    (hu : u ∈ rigid (height a ρ xs t) t.p t.q) : u ∈ strictLayer a ρ xs t :=
  ⟨hu.1,lt_of_lt_of_le (by norm_num : (1:ℝ)/4 < 1/2) hu.2⟩

theorem reachEq (prep : Prepared G ρ J V γ) {k : Fin m} {y : Slice Z A h} {u v : E}
    (e : Reaches (G := G) (ρ := ρ) J γ k u y) (e' : Reaches (G := G) (ρ := ρ) J γ k v y) :
    u = v := by
  obtain ⟨w,hw,eq⟩ := e
  obtain ⟨w',hw',eq'⟩ := e'
  have same := prep.2.1 k (eq.symm.trans eq')
  exact hw.symm.trans ((congrArg Subtype.val same).trans hw')

theorem outsideDomain (prep : Prepared G ρ J V γ)
    (split : RudolphAmbient10.Split G ρ γ (fun y => (J y).val) S)
    {l : Fin G.N} {c : Fin (G.D.copies l)} {y : Slice Z A h}
    (hy : InSheet G ρ J V γ l c y) : y ∉ S := by
  obtain ⟨k,xs,t,ys,eq,_,hit⟩ := hy
  obtain ⟨C,deep,_,_⟩ := prep.2.2.2 k
  let M := G.rep (idx k)
  intro hS
  rcases hit with ⟨u,hu,w,ew,hw⟩ | ⟨_,b,z,w,ew,hw⟩
  · refine ((nested M.tower deep xs t ys eq).2.1 u (strict hu.1)).1 ?_
    rw [← ew]
    exact (split.2.2.2 y k w hw).mp hS
  · have sub : closedTube M.a ρ M.ts ⊆ closedTube M.a ρ [] :=
      RudolphWalls10.subset M.tower deep (xs := []) (ds := M.ts) (ys := []) (by simp [M])
    apply coreOutside M.a ρ (pos k) (direction (step M.a ρ 0 1 xs t)*b.val) z
    rw [← ew]
    exact sub ((split.2.2.2 y k w hw).mp hS)

theorem uniqueSheet (prep : Prepared G ρ J V γ)
    {l l' : Fin G.N} {c : Fin (G.D.copies l)} {c' : Fin (G.D.copies l')} {y : Slice Z A h}
    (hy : InSheet G ρ J V γ l c y) (hy' : InSheet G ρ J V γ l' c' y) :
    (⟨l,c⟩ : Σ l, Fin (G.D.copies l)) = ⟨l',c'⟩ := by
  obtain ⟨k,xs,t,ys,eq,ass,H⟩ := hy
  obtain ⟨k',us,v,vs,eq',ass',H'⟩ := hy'
  have ek : k = k' := by
    rcases H with ⟨_,_,_,_,e⟩|⟨_,_,_,_,_,e⟩ <;>
      rcases H' with ⟨_,_,_,_,e'⟩|⟨_,_,_,_,_,e'⟩ <;>
        exact prep.2.2.1 _ _ _ _ (e.symm.trans e')
  subst k'
  let M := G.rep (idx k)
  obtain ⟨C,deep,_,_⟩ := prep.2.2.2 k
  have same : t = v ∧ (V l).family.slots.label c = (V l').family.slots.label c' := by
    rcases H with ⟨u,hu,hit⟩|⟨rfl,b,z,hit⟩ <;> rcases H' with ⟨w,hw,hit'⟩|⟨rfl,b',z',hit'⟩
    · obtain ⟨rfl,rfl,rfl⟩ := (nested M.tower deep xs t ys eq).2.2 us v vs eq'
        u (strict hu.1) w (strict hw.1) (reachEq prep hit hit')
      exact ⟨rfl,hu.2.symm.trans hw.2⟩
    · have H := inFirst prep (k := k) eq hu.1.1
      rw [reachEq prep hit hit'] at H
      exact (coreOutside _ _ _ _ _ H).elim
    · have H := inFirst prep (k := k) eq' hw.1.1
      rw [reachEq prep hit' hit] at H
      exact (coreOutside _ _ _ _ _ H).elim
    · have tv := (List.cons.inj (show t::ys = v::vs from eq.symm.trans eq')).1
      subst v
      let s := step M.a ρ 0 1 [] t
      have eb : b.val = b'.val := by
        apply mul_left_cancel (a := direction s)
        exact (RudolphPattern10C.inside (pos k) _ (includeCore z)).2.1.symm.trans
          ((congrArg (fun a : E => direction a.2) (reachEq prep hit hit')).trans
            (RudolphPattern10C.inside (pos k) _ (includeCore z')).2.1)
      exact ⟨rfl,b.property.symm.trans ((congrArg (fun a : Circle => a^t.p) eb).trans b'.property)⟩
  obtain ⟨rfl,hl⟩ := same
  have el : l = l' := G.label.number.injective (Subtype.ext (ass.trans ass'.symm))
  subst l'
  have ec : c = c' := (V l).family.slots.injective hl
  subst c'
  rfl

theorem sheetExists (prep : Prepared G ρ J V γ) (hj : ∀ y, (J y).val.val = Z.proj y.val)
    (split : RudolphAmbient10.Split G ρ γ (fun y => (J y).val) S)
    {y : Slice Z A h} (hy : y ∈ trim V) (hs : y ∉ S) :
    ∃ l c, InSheet G ρ J V γ l c y := by
  obtain hyS|⟨k,w,hit⟩ := split.1 y
  · exact (hs hyS).elim
  let M := G.rep (idx k)
  have hr : Reaches (G := G) (ρ := ρ) J γ k w.val y := ⟨w,rfl,hit⟩
  have fromStrips (hw : w.val ∈ strips M.a ρ M.ts) : ∃ l c, InSheet G ρ J V γ l c y := by
    obtain ⟨xs,t,ys,eq,u,hu,he⟩ := hw
    obtain ⟨l,mounted,_⟩ := RudolphStage10.mount prep.1 k xs t ys eq
    have hit' : Reaches (G := G) (ρ := ρ) J γ k (shellAt M.a ρ xs t u) y := ⟨w,he.symm,hit⟩
    obtain ⟨c,hc,_⟩ := ((rigidCharts prep hj k xs t ys eq l mounted.1).2 y u hu hit').2
    exact ⟨l,c,k,xs,t,ys,eq,mounted.1,.inl ⟨u,hc,hit'⟩⟩
  rcases (trimIff prep k y _ hr).mp hy with out|tube|strip
  · obtain ⟨t,ys,eq⟩ : ∃ t ys, M.ts = t::ys := List.exists_cons_of_ne_nil M.nonempty
    obtain ⟨l,mounted,_⟩ := RudolphStage10.mount prep.1 k [] t ys eq
    obtain ⟨c,b,z,hb,ew⟩ := ((initialCharts prep hj k t ys eq l mounted.1).2 y _ out hr).2
    by_cases hz : ‖z.val‖ < 1
    · exact ⟨l,c,k,[],t,ys,eq,mounted.1,.inr ⟨rfl,⟨b,hb⟩,⟨z.val,hz⟩,w,ew,hit⟩⟩
    let s := step M.a ρ 0 1 [] t
    let v := RudolphCaps5Glue.polar z hz
    have edgeW : w.val = initial (longitude (pos k) v,(1/4:ℂ)*((direction s*b : Circle):ℂ)) :=
      ew.trans (RudolphPattern10C.startEdge _ _ v)
    have tube : w.val ∈ closedTube M.a ρ [] := by
      refine ⟨_,?_,edgeW.symm⟩
      change ‖(1/4:ℂ)*((direction s*b : Circle):ℂ)‖ ≤ 1/4
      norm_num
    obtain ⟨C,deep,_,_⟩ := prep.2.2.2 k
    exact fromStrips (rimRigid M.tower deep (xs := []) (t := t) (ys := ys) eq out tube)
  · exact (hs ((split.2.2.2 y k w hit).mpr tube)).elim
  · exact fromStrips strip

theorem partition : Partition_Stmt := by
  intro X _ n m K idx pos A D Z h x G R ρ J V γ S prep hj split y hy
  by_cases hs : y ∈ S
  · refine ⟨none,hs,?_⟩
    rintro (_|⟨l,c⟩) hi
    · rfl
    · exact (outsideDomain prep split (l := l) (c := c) hi hs).elim
  obtain ⟨l,c,H⟩ := sheetExists prep hj split hy hs
  refine ⟨some ⟨l,c⟩,H,?_⟩
  rintro (_|⟨j,b⟩) hi
  · exact (hs hi).elim
  · exact congrArg some (uniqueSheet prep (l := j) (c := b) hi H)

end Frontier.RudolphPartition10
end
