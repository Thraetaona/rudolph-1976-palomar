module

public import Frontier.RudolphCaps5Site.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Site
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

private theorem ordered {a : ℕ → ℂ} {e l b : ℕ} {xs ts : List Stage}
    (h : Chain a xs e l b ts) :
    (∀ t ∈ ts, t.after < e) ∧ ts.Pairwise (fun t u => u.after < t.after) := by
  induction ts generalizing xs e l b with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨st,more⟩ := h
    obtain ⟨lt,p⟩ := ih more
    refine ⟨?_,List.pairwise_cons.mpr ⟨lt,p⟩⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|q
    · exact st.drops
    exact (lt _ q).trans st.drops

open Frontier.RudolphZRoots Frontier.RudolphTrace
variable {N : ℕ} {F : Forest N} {S : ℕ} {s : List Stage}
    {i : Fin N} {xs ys : List Stage} {t : Stage}

/-- Identify the first larger-count node on the inside with its actual
outside neighbour. Repeated occurrences are distinguished by root. -/
private theorem adjacent (num : Numeric F S) (pw : s.Pairwise (fun t u => u.after < t.after))
    (profileEq : profile F (F.root i) = spine s)
    (eq : s = xs ++ t :: ys) (n : t.after = F.copies i) :
    oriented (F.positive (F.root i)) (velocity ys 0) = turns (F.incoming i) := by
  have node (u : Stage) (hu : u ∈ s) :
      ∃ j, F.root j = F.root i ∧ F.copies j = u.after ∧ F.p j = u.p ∧ F.q j = u.q := by
    have mem : row u ∈ profile F (F.root i) := by
      rw [profileEq,spine]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hu)
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp mem
    simp only [row,Prod.mk.injEq] at h
    exact ⟨j,(Finset.mem_filter.mp hj).2,h⟩
  subst s
  obtain ⟨_,tail,high⟩ := List.pairwise_append.mp pw
  obtain ⟨down,low⟩ := List.pairwise_cons.mp tail
  rcases num.step i with ⟨root,angle⟩|⟨j,same,step,_,angle,next⟩
  · have one : t.after = 1 := n.trans ((congrArg F.copies root).trans (num.top i).1)
    cases ys with
    | nil => simp [velocity,angle,turns,oriented]
    | cons u us =>
      obtain ⟨j,_,nj,_⟩ := node u (by simp)
      have hp := num.level j
      have lt := down u (by simp)
      omega
  · have lt : F.copies j < t.after := by
      rw [n,step]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
        (show 1 < F.p j from (num.size _).1) (num.level j)
    have mem : (F.copies j,F.p j,F.q j) ∈ spine (xs ++ t :: ys) := by
      rw [← profileEq]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩,rfl⟩
    obtain ⟨v,hv,ev⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    have nv : v.after = F.copies j := congrArg Prod.fst ev
    have vy : v ∈ ys := by
      rcases List.mem_append.mp hv with vu|vu
      · have bad := high _ vu t (List.mem_cons_self)
        omega
      rcases List.mem_cons.mp vu with rfl|u
      · omega
      exact u
    cases ys with
    | nil => simp at vy
    | cons u us =>
      obtain ⟨k,hk,nk,pk,qk⟩ := node u (by simp)
      have uk : F.copies k < F.copies i := by rw [nk,← n]; exact down _ (by simp)
      have below : F.Below k i := ⟨hk.symm,uk.le⟩
      have ne : k ≠ i := fun e => uk.ne (congrArg F.copies e)
      have lower := (next k below ne).2
      have le : v.after ≤ u.after := by
        rcases List.mem_cons.mp vy with rfl|hv
        · exact le_rfl
        exact ((List.pairwise_cons.mp low).1 v hv).le
      have jk := num.unique j k (same.trans hk.symm) (by omega)
      rw [angle,jk,pk,qk]
      cases F.positive (F.root i) <;> simp [velocity,turns,oriented,neg_div]

set_option maxHeartbeats 1000000 in
theorem timed : Timed_Stmt := by
  intro n m K idx pos G W A ready root d e r a tube ha lt side P _ _ i j L Q fit D cap
  obtain ⟨g,inj,_,gl⟩ := RudolphHandles5Cover.embed ready tube ha lt L fit cap
  choose label tag using root
  let name := fun x : PiecesOf W => some (x.1,label x.1 x.2)
  let names := Function.extend g name (fun _ => none)
  have on (x) : names (g x) = some (x.1,label x.1 x.2) := inj.extend_apply _ _ _
  refine ⟨names,?_⟩
  intro l
  let k := (G.label.number l).val.1
  let R := G.rep (idx k)
  have pr : profile G.D (G.D.root l) = spine R.ts := by
    rw [G.label.above,G.label.readback]
  have mem : (G.D.copies l,G.D.p l,G.D.q l) ∈ spine R.ts := by
    rw [← pr]
    exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  obtain ⟨t,ht,et⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  obtain ⟨xs,ys,eq⟩ := List.mem_iff_append.mp ht
  have inc0 := adjacent (G.label.numeric G.D.block) (ordered R.tower.1).2 pr eq (congrArg Prod.fst et)
  obtain ⟨C,u,pat,inc,cl,mark⟩ := tag k xs t ys eq
  obtain ⟨f,inc',ef,openf⟩ := gl k
  have id (x) : names ((f.comp u) x) = some (G.label.number l).val := by
    rw [ContinuousMap.comp_apply,ef,on,(mark x).1,et,← G.label.entry]
  have same := RudolphHandles5Socket.shift inc inc'
  rw [one_mul] at same
  simp only [row,Prod.mk.injEq] at et
  rw [← et.1,← et.2.1,← et.2.2]
  refine ⟨_,C,f.comp u,pat,same,?_,id,inc0⟩
  intro x hx
  let _ : CompactSpace (Piece W k) := isCompact_iff_compactSpace.mp (ready k).1.compact
  exact ⟨post u f (f.continuous.isClosedEmbedding inc'.1).isEmbedding
    (cl x hx).1 (openf _ (cl x hx).2),notMem_empty _⟩

theorem read : Read_Stmt := by
  rintro X _ n m K idx pos G D ⟨tag,h⟩
  refine ⟨tag,fun i => ?_⟩
  obtain ⟨b,C,e,p,s,c,t,_⟩ := h i
  exact ⟨b,C,e,p,s,c,t⟩

end
end Frontier.RudolphCaps5Site
