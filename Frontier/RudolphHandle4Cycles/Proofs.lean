module

public import Frontier.RudolphHandle4Cycles.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Cycles

open Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphCircle FreeAddCommGroup
variable {Y : Type} [TopologicalSpace Y] {n p q : ℕ} {f : C(Y,Y)}
  {k : Type} [Field k]

theorem atTime (f : C(Y,Y)) (e : Edge Y) (j : ℕ) (s : I) :
    orbit f e j s = f^[j] (e s) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Frontier.RudolphHandlePeriods.orbit, ContinuousMap.comp_apply, ih, Function.iterate_succ_apply']

theorem join (f : C(Y,Y)) (e : Edge Y) (i j : ℕ) :
    orbit f e (i+j) = orbit f (orbit f e j) i := by
  ext s
  simp only [atTime,Function.iterate_add_apply]

def future (f : C(Y,Y)) (j : ℕ) : C(Y,Y) :=
  ⟨f^[j],f.continuous.iterate j⟩

theorem after (f : C(Y,Y)) (e : Edge Y) (j : ℕ) :
    orbit f e j = (future f j).comp e := ContinuousMap.ext (atTime f e j)

theorem stop (B : Bridge f n p q) (j : ℕ) :
    orbit f B.edge (j+n*(p*q)) = orbit f B.edge j := by
  ext s
  rw [atTime,Function.iterate_add_apply,B.rigid,atTime]

theorem second (B : Bridge f n p q) :
    (f^[n*q] (B.edge 1)) = B.edge 1 := by
  rw [B.endPoint,(Function.Commute.refl (⇑f)).iterate_iterate,B.startFixed]

theorem cycles : Cycles_Stmt := by
  intro Y _ n p q f B
  constructor
  · let v (c : ℕ) := of (f^[n*(p*c)] (B.edge 0))
    unfold strip
    rw [map_sum]
    have eq (c : ℕ) : boundary1 (of (orbit f B.edge (n*(p*c)))) = v (c+1) - v c := by
      simp only [boundary1,lift_apply_of,v,atTime,B.endPoint,Nat.mul_add,Nat.mul_one,
        Function.iterate_add_apply]
    simp only [eq]
    rw [Finset.sum_range_sub v]
    simp only [v,B.rigid,Nat.mul_zero,Function.iterate_zero_apply,sub_self]
  · intro j
    simp only [cell,boundary1,map_sub,lift_apply_of,atTime,Function.iterate_add_apply,
      second B,B.startFixed,sub_self]

theorem addPath {x y u : Y} (z : closed k Y) (a : Path x y) (b : Path y u) :
    z.val (a.trans b).toContinuousMap = z.val a.toContinuousMap + z.val b.toContinuousMap := by
  obtain ⟨d,l,m,r⟩ := (fill a b _).mp (.refl _)
  rw [← l,← m,← r]
  exact (z.property d).symm

theorem negPath {x y : Y} (z : closed k Y) (a : Path x y) :
    z.val a.symm.toContinuousMap = -z.val a.toContinuousMap := by
  have zero : z.val (Path.refl x).toContinuousMap = 0 := by
    obtain ⟨d,l,m,r⟩ := (fill (Path.refl x) _ _).mp (.refl_trans (Path.refl x))
    have h := z.property d
    rw [l,m,r] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  obtain ⟨d,l,m,r⟩ := (fill a _ _).mp (.trans_symm a)
  have h := z.property d
  rw [l,m,r,zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact h)

theorem read (B : Bridge f n p q) (z : closed k Y) (j : ℕ) :
    readCell B z j = z.val (orbit f B.edge j) - z.val (orbit f B.edge (j+n*q)) := by
  simp only [readCell,cell,map_sub,lift_apply_of]

theorem repeatCell (B : Bridge f n p q) (z : closed k Y) (j : ℕ) :
    readCell B z (j+n*(p*q)) = readCell B z j := by
  rw [read,read,stop,add_right_comm,stop]

theorem loop : Loop_Stmt := by
  intro Y _ n p q f B y a
  let u : Path (B.edge 0) (B.edge 1) := ⟨orbit f B.edge (n*q),
    (atTime _ _ _ _).trans B.startFixed,(atTime _ _ _ _).trans (second B)⟩
  refine ⟨u,(a.trans ((raw B.edge).trans u.symm)).trans a.symm,rfl,rfl,?_⟩
  intro k _ z j
  refine ⟨?_,repeatCell B z j⟩
  rw [after,read,join f _ j (n*q),after,after]
  let w := pre k (future f j) z
  change w.val _ = w.val B.edge - w.val u.toContinuousMap
  rw [RudolphHandleCharacters.conjugate,addPath,negPath,sub_eq_add_neg]
  rfl

theorem boundary (z : closed k Y) (w : C₂ Y) : lift z.val (boundary2 w) = 0 := by
  induction w using FreeAddCommGroup.induction_on with
  | zero => simp
  | of x => simp only [boundary2,lift_apply_of,map_add,map_sub, z.property x,sub_self]
  | neg _ h => rw [map_neg,map_neg,h,neg_zero]
  | add _ _ h g => rw [map_add,map_add,h,g,zero_add]

theorem rows (B : Bridge f n p q) (z : closed k Y) (bound : ∃ w, boundary2 w = strip B)
    (j : ℕ) : (∑ c ∈ Finset.range q, z.val (orbit f B.edge (j + n*(p*c)))) = 0 := by
  obtain ⟨w,hw⟩ := bound
  have eq := boundary (pre k (future f j) z) w
  rw [hw,strip,map_sum] at eq
  simp only [lift_apply_of] at eq
  refine Eq.trans (Finset.sum_congr rfl ?_) eq
  intro c _
  rw [join,after]
  rfl

theorem balance : Balance_Stmt := by
  intro Y _ n p q f B k _ z bound
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a _ c _
    let v (b : ℕ) := z.val (orbit f B.edge (offset n p q a b c))
    have eq (b : ℕ) : board B z a b c = v b - v (b+1) := by
      unfold board v
      rw [read,show offset n p q a b c+n*q = offset n p q a (b+1) c by unfold offset;ring]
    simp only [eq,Finset.sum_range_sub']
    unfold v
    rw [show offset n p q a p c = offset n p q a 0 c+n*(p*q) by unfold offset;ring,
      stop,sub_self]
  · intro a _ b _
    let d := a+n*(q*b)
    have eq (c : ℕ) : board B z a b c =
        z.val (orbit f B.edge (d+n*(p*c))) - z.val (orbit f B.edge ((d+n*q)+n*(p*c))) := by
      unfold board
      rw [read,show offset n p q a b c = d+n*(p*c) by unfold offset d; ring,add_right_comm d (n*(p*c))]
    simp only [eq,Finset.sum_sub_distrib,rows B z bound,sub_self]
  intro x
  let j := offset n p q x.1 x.2.1 x.2.2
  let l := n*(p*q)
  have per : Function.Periodic (readCell B z) l := repeatCell B z
  have eq := per.nat_mul (j/l) (j%l)
  rw [Nat.cast_id,Nat.mul_comm (j/l),Nat.mod_add_div] at eq
  exact eq.symm

end Frontier.RudolphHandle4Cycles
end
