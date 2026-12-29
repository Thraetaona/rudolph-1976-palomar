module

public import Frontier.RudolphIndex10.Statements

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
namespace Frontier.RudolphIndex10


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


open Frontier.RudolphStage10

theorem find : Find_Stmt := by
  intro n m K idx pos G k xs t ys eq
  have mem : row t ∈ spine (G.rep (idx k)).ts := by
    rw [eq,spine]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,by simp,rfl⟩)
  have inNodes : (k,row t) ∈ RudolphSmoothForest.nodes
      (fun j => spine (G.rep (idx j)).ts) :=
    Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,mem,rfl⟩⟩
  let i := G.label.number.symm ⟨_,inNodes⟩
  have hi : Assigned G k t i := congrArg Subtype.val (G.label.number.apply_symm_apply _)
  exact ⟨i,hi,fun j hj => G.label.number.injective (Subtype.ext (hj.trans hi.symm))⟩

theorem every : Every_Stmt := by
  intro n m K idx pos G i
  have ni := (G.label.number i).property
  obtain ⟨k,_,mem⟩ := Finset.mem_biUnion.mp ni
  obtain ⟨r,hr,er⟩ := Finset.mem_image.mp mem
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
  obtain ⟨xs,ys,eq⟩ := List.mem_iff_append.mp ht
  exact ⟨k,xs,t,ys,eq,er.symm⟩

theorem unique : Unique_Stmt := by
  intro n m K idx pos G i k j xs us t v ys vs h₁ a h₂ b
  have kj : k = j := congrArg Prod.fst (a.symm.trans b)
  subst j
  have ord := (RudolphSurface7PSweep.ordered (G.rep (idx k)).tower.1).2
  rw [h₁] at ord
  have eq := h₁.symm.trans h₂
  have atLevel : t.after = v.after := congrArg (fun r => r.2.1) (a.symm.trans b)
  obtain ⟨rfl,rfl⟩ := uniquePrefix ord eq atLevel
  exact ⟨rfl,rfl,rfl,(List.cons.inj (List.append_cancel_left eq)).2⟩

theorem endCount {xs : List Stage} {t : Stage} {a : ℕ → ℂ} {u : List Stage} {e l b : ℕ}
    (h : Chain a u e l b (xs ++ [t])) : t.after = 1 := by
  induction xs generalizing u e l b with
  | nil => exact h.2
  | cons s xs ih => exact ih h.2

theorem more : More_Stmt := by
  intro n m K idx pos G i ne
  obtain ⟨k,xs,v,ys,eq,a⟩ := every G i
  cases ys with
  | cons t ys => exact ⟨k,xs,v,t,ys,eq,a⟩
  | nil =>
    have ch := (G.rep (idx k)).tower.1
    rw [eq] at ch
    have one := endCount ch
    have ci : G.D.copies i = v.after :=
      congrArg Prod.fst ((G.label.entry _).symm.trans (congrArg Prod.snd a))
    have num : Numeric G.D G.S := G.label.numeric G.D.block
    have id : G.D.root (G.D.root i) = G.D.root i := by
      rw [G.label.above i]
      exact (G.label.root _).property
    exact (ne (num.unique _ _ id ((num.top i).1.trans (ci.trans one).symm))).elim

theorem prior : Prior_Stmt := by
  intro n m K idx pos G i
  obtain ⟨k,xs,t,ys,eq,a⟩ := every G i
  cases he : xs.reverse with
  | nil =>
    have hx : xs = [] := by simpa using congrArg List.reverse he
    subst xs
    refine ⟨none,⟨k,[],t,ys,eq,a,.inl ⟨rfl,rfl⟩⟩,?_⟩
    rintro j ⟨b,us,v,vs,hv,ev,test⟩
    have h := (unique G eq a hv ev).2.1
    rcases test with ⟨_,rfl⟩|⟨ds,d,l,rfl,_⟩
    · rfl
    simp at h
  | cons v vs =>
    let us := vs.reverse
    have hu : xs = us ++ [v] := by simpa [us] using congrArg List.reverse he
    have ev : (G.rep (idx k)).ts = us ++ v :: t :: ys := by rw [eq,hu];simp
    obtain ⟨l,hl,only⟩ := find G k us v (t::ys) ev
    refine ⟨some l,⟨k,xs,t,ys,eq,a,.inr ⟨us,v,l,hu,hl,rfl⟩⟩,?_⟩
    rintro j ⟨b,bs,d,ds,hv,hd,test⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := unique G eq a hv hd
    rcases test with ⟨emp,_⟩|⟨ws,w,r,hw,hr,rfl⟩
    · simp [hu] at emp
    have last : v = w := (List.cons.inj (show v::us.reverse = w::ws.reverse by
      simpa using congrArg List.reverse (hu.symm.trans hw))).1
    subst w
    exact congrArg some (only r hr)

end Frontier.RudolphIndex10
end
