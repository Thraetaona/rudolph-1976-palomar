module

public import Frontier.RudolphSurface7HPanel.Statements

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
namespace Frontier.RudolphSurface7HPanel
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
variable {k : Type} [Field k]
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


theorem localSheet : Local_Stmt := by
  intro Y _ p q f S E hp hq co gr y a g s
  obtain ⟨z,hz,d,acc⟩ := access gr a g
  obtain ⟨_,_,pa,len,_⟩ := tourFacts hp hq co
  have weight := paintFacts s (glyph q (labels a E) g) (letters p q)
  refine ⟨⟨z,hz,d,?_⟩,weight.1 pa,weight.2.1.trans len⟩
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact acc _ _ (cellBound hp hq co (s := s) ht).2

variable [T2Space X] {V : ∀ i, Cut G.D i R}
  {y : Slice Z A h} {a : ∀ z, Path y z} {f : ∀ i, Fin (G.D.copies i) → C(ℝ,Slice Z A h)}
  {E : Matrices G.D (Slice Z A h)}

theorem colored (st : Stable G J V) (rd : ReadsGraph J V a f) (view : Display J V a f E)
    (g : Bases G.D y) (nz : (G.S:k) ≠ 0)
    (i : Fin G.N) (l : Fin (G.D.copies i)) (C : Fin (G.D.q i-1)) :
    ∃ (z : closed k (Slice Z A h)) (u : Travel y →+ k), RudolphSurface6CPaths.Reads z u ∧
    ∀ j (d : Fin (G.D.copies j)) b c, b < G.D.p j → c+1 < G.D.q j →
      u (glyph (G.D.q j) (labels a (E j d)) (g j d) (b,c)) =
        if (j,d.val) = (i,l.val) ∧ b = G.D.p j-1 ∧ c = C.val then 1 else 0 := by
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have ne : (G.D.p i:k) ≠ 0 := by
    obtain ⟨w,hw⟩ := num.divides i
    intro he
    apply nz
    rw [hw,RudolphWinding.period,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,he,zero_mul,mul_zero,zero_mul]
  obtain ⟨F,ef⟩ := RudolphSurface7GSignal.place st rd.1 (fun j d => (view j d).1) i l C
  obtain ⟨z,u,read,vals⟩ := signal a F k
  let α := (G.D.p i:k)⁻¹
  refine ⟨α • z,α • u,fun w => congrArg (fun t => α • t) (read w),?_⟩
  intro j d b c hb hc
  change α * u _ = _
  rw [vals (view j d).1 (g j d) b c hc _ (ef j d b c hb hc)]
  by_cases e : (j,d.val) = (i,l.val)
  · have ij := (Prod.mk.inj e).1
    subst j
    simp only [e,ite_true,true_and,delta]
    split
    · rw [Int.cast_natCast,inv_mul_cancel₀ ne]
    rw [Int.cast_zero,mul_zero]
  simp [e]

theorem hit (st : Stable G J V) (rd : ReadsGraph J V a f) (view : Display J V a f E)
    (g : Bases G.D y) (posN : 0 < G.N) (nz : (G.S:k) ≠ 0) :
    Impact G.D (pages G.D a E g) k := by
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  let i : Fin G.N := ⟨0,posN⟩
  let l : Fin (G.D.copies i) := ⟨0,num.level i⟩
  obtain ⟨hp,hq⟩ := num.size i
  obtain ⟨z,u,ru,hu⟩ := colored st rd view g nz i l ⟨G.D.q i-G.D.p i,by omega⟩
  obtain ⟨w,v,rv,hv⟩ := colored st rd view g nz i l ⟨0,by omega⟩
  refine ⟨z,w,u,v,ru,rv,?_⟩
  have cost (j : Fin G.N) (d : Fin (G.D.copies j)) :
      RudolphSurface6BArea.area u v id (pages G.D a E g j d) =
      if (j,d.val) = (i,l.val) then (if G.D.positive (G.D.root j) then -1 else 1) else 0 := by
    have ev := charge (num.size j).1 (num.size j).2 (num.coprime j) u v
      (labels a (E j d)) (g j d) (G.D.positive (G.D.root j)) (decide ((j,d.val) = (i,l.val)))
    simp only [decide_eq_true_eq] at ev
    apply ev
    intro b c hb hc
    rw [hu j d b c hb hc,hv j d b c hb hc]
    by_cases e : (j,d.val) = (i,l.val)
    · have ij := (Prod.mk.inj e).1
      subst j
      by_cases bs : b = G.D.p i-1
      · by_cases cc : c = G.D.q i-G.D.p i
        · have nc : c ≠ 0 := by omega
          simp [e,bs,cc,mark,red,show G.D.q i-G.D.p i ≠ 0 by omega]
        by_cases z : c = 0 <;> simp [e,bs,mark,cc,blue,z,show (0:ℕ) ≠ G.D.q i-G.D.p i by omega]
      simp [e,bs,mark]
    simp [e]
  unfold Costs
  simp only [cost]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single l]
    · simp only [ite_true];split <;> simp
    · intro d _ ne
      exact ite_eq_right (fun e => ne (Fin.ext (Prod.mk.inj e).2))
    · simp
  · intro j _ ne
    exact Finset.sum_eq_zero fun d _ => ite_eq_right (fun e => ne (Prod.mk.inj e).1)
  · simp

theorem panel : Panel_Stmt := by
  intro X _ _ n m K idx pos A D Z h x G R J V y a f st hj rd
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have hp (i) := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  have hq (i) := (hp i).trans (num.size i).2
  choose v E eq using fun i c => grid st hj (rd.1 i c) a
  have view : Display J V a f E := fun i c =>
    ⟨(eq i c).2.1,v i c,(eq i c).1,(eq i c).2.2⟩
  refine ⟨E,view,?_,?_⟩
  · intro i
    exact (RudolphSurface7DCollect.collect (hp i) (hq i) (num.coprime i)
      (fun _ _ => (0:ℤ)) 0 (G.D.positive (G.D.root i))).1
  intro g
  refine ⟨?_,?_,fun pn _ _ nz => hit st rd view g pn nz⟩
  · intro i c
    obtain ⟨loc,pa,len⟩ := localSheet (hp i) (hq i) (num.coprime i) (view i c).1 a
      (g i c) (G.D.positive (G.D.root i))
    exact ⟨loc,pa,len.le⟩
  intro i c
  have er : route a (f i c) (G.D.p i*G.D.q i) =
      thread (G.D.p i) (G.D.q i) (labels a (E i c)) := by
    simp only [route,thread,labels,(view i c).1.1]
  rw [outline,er]
  exact (RudolphSurface7DCollect.collect (hp i) (hq i) (num.coprime i)
    (labels a (E i c)) (g i c) (G.D.positive (G.D.root i))).2

end Frontier.RudolphSurface7HPanel
end

