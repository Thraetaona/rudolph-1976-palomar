module

public import Frontier.RudolphSurface7SIndex.Statements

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
namespace Frontier.RudolphSurface7SIndex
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


theorem previous : Prev_Stmt := by
  intro N S B i xs t ys num ord pr hn
  have stage (j) (same : B.root j = B.root i) :
      ∃ v ∈ xs ++ t::ys, v.after = B.copies j := by
    have mem : (B.copies j,B.p j,B.q j) ∈ spine (xs ++ t::ys) := by
      rw [← pr]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩,rfl⟩
    obtain ⟨v,hv,ev⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    exact ⟨v,hv,congrArg Prod.fst ev⟩
  have dec := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
  cases he : xs.reverse with
  | nil =>
    have eq : xs = [] := by simpa using congrArg List.reverse he
    refine Or.inl ⟨eq,?_⟩
    intro j hj
    obtain ⟨v,hv,nv⟩ := stage j hj.1
    rw [eq,List.nil_append] at hv
    apply num.unique j i hj.1
    rcases List.mem_cons.mp hv with rfl|hv
    · exact nv.symm.trans hn
    have := dec v hv
    have := hj.2
    omega
  | cons u us =>
    let ws := us.reverse
    have eq : xs = ws ++ [u] := by simpa [ws] using congrArg List.reverse he
    obtain ⟨_,_,high⟩ := List.pairwise_append.mp ord
    have lt : t.after < u.after := high u (by rw [eq];simp) t List.mem_cons_self
    have mem : row u ∈ profile B (B.root i) := by
      rw [pr,spine]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,by rw [eq]; simp,rfl⟩)
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp mem
    have same : B.root j = B.root i := (Finset.mem_filter.mp hj).2
    simp only [row,Prod.mk.injEq] at h
    have nj := h.1
    have ij : B.copies i < B.copies j := by omega
    have prev (k) (hk : B.Below k j) (ne : k ≠ j) : B.Below k i := by
      have root : B.root k = B.root i := hk.1.symm.trans same
      have low : B.copies k < B.copies j :=
        lt_of_le_of_ne hk.2 (fun e => ne (num.unique k j hk.1.symm e))
      obtain ⟨v,hv,nv⟩ := stage k root
      refine ⟨root.symm,?_⟩
      rcases List.mem_append.mp hv with hl|hr
      · rw [eq] at hl
        rcases List.mem_append.mp hl with hh|hh
        · have ord' := (List.pairwise_append.mp ord).1
          rw [eq] at ord'
          have := (List.pairwise_append.mp ord').2.2 v hh u (by simp)
          omega
        have := List.mem_singleton.mp hh
        subst v
        omega
      rcases List.mem_cons.mp hr with rfl|hv
      · omega
      have := dec v hv
      omega
    refine Or.inr ⟨j,⟨same,ij,?_,prev⟩,ws,u,eq,h⟩
    rcases num.step j with ⟨top,_⟩|⟨k,r,step,_,_,next⟩
    · have nj1 := (congrArg B.copies top).trans (num.top j).1
      have := num.level i
      omega
    have kj : B.copies k < B.copies j := by
      rw [step]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
        (show 1 < B.p k from (num.size _).1) (num.level k)
    have ki := (prev k ⟨r.symm,kj.le⟩ (fun eq => kj.ne (congrArg B.copies eq))).2
    have ik := (next i ⟨same,ij.le⟩ (fun eq => ij.ne (congrArg B.copies eq))).2
    have eq' := num.unique k i (r.trans same) (le_antisymm ki ik)
    rwa [eq'] at step

theorem uniquePrefix {xs ys as bs : List Stage} {u t : Stage}
    (ord : ChainOrder (xs ++ u :: ys)) (eq : xs ++ u :: ys = as ++ t :: bs)
    (same : u.after = t.after) : xs = as ∧ u = t := by
  induction xs generalizing as with
  | nil =>
    cases as with
    | nil => exact ⟨rfl,(List.cons.inj eq).1⟩
    | cons v vs =>
      have hy : ys = vs ++ t::bs := (List.cons.inj eq).2
      have := (List.pairwise_cons.mp ord).1 t (by rw [hy];simp)
      omega
  | cons v vs ih =>
    cases as with
    | nil =>
      have vt := (List.cons.inj eq).1
      subst v
      have := (List.pairwise_cons.mp ord).1 u (by simp)
      omega
    | cons w ws =>
      obtain ⟨h,k⟩ := List.cons.inj eq
      obtain ⟨m,n⟩ := ih (List.pairwise_cons.mp ord).2 k
      exact ⟨by rw [h,m],n⟩

theorem locate : Locate_Stmt := by
  rintro X _ n m K idx pos A D Z h x G R V ρ ⟨γ,source,coords⟩ i
  let k := (G.label.number i).val.1
  let L := G.rep (idx k)
  have all (j) (same : G.D.root j = G.D.root i) :
      Coordinates (γ k) (G.D.copies j) (G.D.p j) (G.D.q j) (V j).family.place := by
    have jk : (G.label.number j).val.1 = k :=
      G.label.root.injective (Subtype.ext ((G.label.above j).symm.trans (same.trans (G.label.above i))))
    have q := coords j
    rwa [jk] at q
  obtain ⟨xs,t,ys,eq,et,chart⟩ := all i rfl
  have pr : profile G.D (G.D.root i) = spine L.ts := by rw [G.label.above,G.label.readback]
  have ord : ChainOrder L.ts := (RudolphSurface7PSweep.ordered L.tower.1).2
  change L.ts = xs ++ t :: ys at eq
  rw [eq] at pr ord
  obtain ⟨F,f,_,c,phase,_⟩ := source k
  obtain ⟨label,cs⟩ := (RudolphSurface7PSweep.read f).2
  have carry (u v) (same : F.phase u = F.phase v) :
      D.phase (γ k u) = D.phase (γ k v) := by rw [phase,phase,same]
  have pack : ∃ (F : Book (Model L.a ρ (xs ++ t :: ys)))
      (e : C(Model L.a ρ (xs ++ t :: ys),↥A)), ∃ l,
      (∀ u v, F.phase u = F.phase v → D.phase (e u) = D.phase (e v)) ∧
      Core F ∧ ChainSites L.a ρ 0 1 initial F (xs ++ t :: ys) 0 l univ ∧
      ExactChart (V i) e (shellAt L.a ρ xs t) ∧
      ∀ j, G.D.root j = G.D.root i →
        Coordinates e (G.D.copies j) (G.D.p j) (G.D.q j) (V j).family.place := by
    rw [← eq]
    exact ⟨F,γ k,label,carry,f.1,cs,chart,all⟩
  obtain ⟨F',e,l,ph,co,tr,id,marks⟩ := pack
  refine ⟨L.a,ρ,xs,t,ys,F',e,0,l,ph,co,tr,id,?_⟩
  rcases previous i (B := G.D) (G.label.numeric G.D.block) ord pr (congrArg Prod.fst et) with
    last|⟨j,child,ws,u,hu,nj,pj,qj⟩
  · exact Or.inl last
  refine Or.inr ⟨j,child,ws,u,hu,pj,qj,?_⟩
  obtain ⟨as,v,bs,ev,hv,place⟩ := marks j child.1
  have hval : v.after = G.D.copies j := congrArg Prod.fst hv
  rw [hu,List.append_assoc,List.singleton_append] at ev ord
  obtain ⟨rfl,rfl⟩ := uniquePrefix ord ev (hval.trans nj).symm
  exact place

end Frontier.RudolphSurface7SIndex
end
