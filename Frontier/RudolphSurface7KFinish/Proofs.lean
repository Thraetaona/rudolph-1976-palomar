module

public import Frontier.RudolphSurface7KFinish.Statements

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
namespace Frontier.RudolphSurface7KFinish
open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Rim
  Frontier.RudolphHandle4Radial Frontier.RudolphCircle
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe
  Frontier.RudolphHandles5Layer Frontier.RudolphHandles5Rank Frontier.RudolphSurface7AGrid
  Frontier.RudolphSurface7BTree Frontier.RudolphSurface7CTour Frontier.RudolphSurface7DCollect
  Frontier.RudolphSurface7EInk
open Frontier.RudolphSurface7FProbe Frontier.RudolphSurface6CPaths 
  Frontier.RudolphPageH1 Frontier.RudolphHandles5Turn FreeAddCommGroup
open Frontier.RudolphSurface7GSignal Frontier.RudolphSurface6DTable Frontier.RudolphSurface6AWord
  Frontier.RudolphSurface6EScan Frontier.RudolphZRoots
open Frontier.RudolphSurface7HPanel Frontier.RudolphHandles5Order
  Frontier.RudolphSeamPaths Frontier.RudolphSurface6GFrame Frontier.RudolphHandlePeriods
  Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Detect Frontier.RudolphHandles5Patch
open Frontier.RudolphSurface7IWall
open Frontier.RudolphSurface7JPropagate
variable {k : Type} [Field k]
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


theorem glue : Edges_Stmt := by
  rintro N S B Y _ y a f E num join ⟨w,cap⟩ perm read
  let T (i : Fin N) := Fin (B.copies i) → Travel y
  let law (i j : Fin N) (u : T i) (v : T j) :=
    ∃ holes : Fin (B.copies i) → List (Fin (B.copies j)),
      (∀ d, (∑ c, (holes c).count d) = 1) ∧
      ∀ c, lineAt B a E i u c = ringAt B a f i u c - ((holes c).map (ringAt B a f j v)).sum
  have localEq (i) (u : T i) (c : Fin (B.copies i)) :
      ∃ h : ℕ → Travel y, lineAt B a E i u c = ringAt B a f i u c -
        ((order B i).map fun b => RudolphSurface7DCollect.move (h b) (names B a E i c b)).sum := by
    obtain ⟨h,eq⟩ := read (Function.update w i u) i c
    change lineAt B a E i (Function.update w i u i) c =
      ringAt B a f i (Function.update w i u i) c - _ at eq
    rw [Function.update_self] at eq
    exact ⟨h,eq⟩
  have go (i j) (ch : Child B i j) (u : T i) : ∃ v, law i j u v := by
    rcases join i with ⟨tip,_⟩|⟨j',ch',eq,rel⟩
    · have ji := tip j ⟨ch.1,ch.2.1.le⟩
      exact False.elim (ch.2.1.ne (congrArg B.copies ji.symm))
    obtain rfl := successor num ch ch'
    choose h hh using localEq i u
    choose r hr using rel
    let base (x : Fin (B.copies i) × Fin (B.p i)) := h x.1 x.2.val + r x.1 x.2
    let v : T j := fun d => base (eq.symm d)
    have conjugate (c) (b : Fin (B.p i)) :
        ringAt B a f j v (eq (c,b)) =
          RudolphSurface7DCollect.move (h c b.val) (names B a E i c b.val) := by
      simp [ringAt,total,v,base,hr,RudolphSurface7DCollect.move,sub_eq_add_neg,add_assoc]
    obtain ⟨count,mapped⟩ := rasterFacts _ (perm i) eq
    refine ⟨v,fun c => (raster _ _ (perm i)).map (fun b => eq (c,b)),count,?_⟩
    intro c
    rw [mapped (ringAt B a f j v) c
      (fun b => RudolphSurface7DCollect.move (h c b) (names B a E i c b)) (conjugate c),hh]
  obtain ⟨g,root,valid⟩ := propagate num w law go
  refine ⟨g,?_,?_⟩
  · intro i
    rcases join i with ⟨tip,nil⟩|⟨j,ch,_⟩
    · refine Or.inl ⟨tip,?_⟩
      intro c
      obtain ⟨u,eq⟩ := read g i c
      have z : ((order B i).map fun b => RudolphSurface7DCollect.move (u b) (names B a E i c b)) =
          (order B i).map fun _ => (0:Travel y) := by
        apply List.map_congr_left
        intro b hb
        rw [nil c b (List.mem_range.mp ((perm i).mem_iff.mp hb))]
        simp [RudolphSurface7DCollect.move]
      rw [eq,z,List.map_const',List.sum_replicate,smul_zero,sub_zero]
    exact Or.inr ⟨j,ch.1,ch.2.1,ch.2.2.2,valid i j ch⟩
  obtain ⟨roots,o,cnt,zero⟩ := cap
  refine ⟨roots,o,cnt,?_⟩
  refine Eq.trans (congrArg List.sum (List.map_congr_left ?_)) zero
  intro i hi
  have pos := List.count_pos_iff.mpr hi
  rw [cnt] at pos
  have ri : B.root i = i := by by_contra h; simp [h] at pos
  change ringAt B a f i (g i) (o i) = ringAt B a f i (w i) (o i)
  rw [root i ri]

theorem initial : Initial_Stmt := by
  intro X _ _ n m K idx pos A D Z h x G R J V y a f k _ st hj rd pn nz adj close
  obtain ⟨E,view,perm,all⟩ := panel st hj rd
  obtain ⟨join,cap⟩ := walls rd view adj close
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  obtain ⟨g,edges,cap⟩ := glue num join cap perm (fun g => (all g).2.1)
  obtain ⟨z,w,u,v,hz,hw,cost⟩ := (all g).2.2 pn k inferInstance nz
  obtain ⟨m,b,c,node,q,own,bg,att,sees,wd⟩ :=
    RudolphSurface6DTable.assemble (all g).1 hz hw cost
  obtain ⟨d,hd⟩ := rd.2 g
  let P : Handles G.D (Slice Z A h) := ⟨y,m,b,c,node⟩
  refine ⟨P,⟨fun _ => inner,d,q,own,bg,?_⟩,att,sees⟩
  have eq : (fun i c => -cls (RudolphBookLoops.based (V i) inner c (d i c))) =
      outline G.D a f g := funext fun i => funext (hd i)
  dsimp only
  rw [eq]
  refine ⟨?_,cap⟩
  intro i
  rcases edges i with ⟨tip,te⟩|⟨j,rj,cj,pj,holes,bj,tj⟩
  · exact Or.inl ⟨tip,fun e => (wd i e).trans (te e)⟩
  refine Or.inr ⟨j,rj,cj,pj,holes,bj,fun e => ?_⟩
  exact eq_sub_iff_add_eq.mp ((wd i e).trans (tj e))

end Frontier.RudolphSurface7KFinish
end

