module

public import Frontier.RudolphClassical7Null.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Triple
  Frontier.RudolphClassical7Double Frontier.RudolphClassical6Shell
  Frontier.RudolphAmbientOriented
open scoped Classical
open Frontier.RudolphClassical7Monoid
namespace Frontier.RudolphClassical7Null

open Frontier.RudolphClassical7Mirror

theorem equiv {k} (K : Knot k) : Slice (cls k) ↔ ToUnknot k :=
  transport _ _ (regular _) K ((quotient.1 (regular _) K).mp (onRep _))

theorem mirrorSplice {a b c} (s : Splice a b c) : Splice (echo b) (echo a) (echo c) := by
  have f {z} (hz : z ∈ circle1) : conj z ∈ circle1 := by simpa [circle1] using hz
  refine ⟨(rotateBoth s.right).1,(rotateBoth s.left).1,(rotateBoth s.result).1,?_,?_,?_,?_⟩
  · intro z hz p
    obtain ⟨u,v⟩ := s.lower _ (f hz) (by simp [p])
    simp [echo,u,v,standard]
  · intro z hz p
    obtain ⟨u,v⟩ := s.upper _ (f hz) (by simp [p])
    simp [echo,u,v,standard]
  · intro z hz p
    simpa [echo] using s.below _ (f hz) (by simp [p])
  intro z hz p
  simpa [echo] using s.above _ (f hz) (by simp [p])

theorem reflect {k} (K : Knot k) : cls (inverse k) = back (cls k) :=
  (orbit (inverse_laws.2.1 _ K) (inverse_laws.2.1 _ (regular _))).mpr
    (inverse_laws.2.2.2 _ _ (repIso K))

theorem image {k} (K : Knot k) : cls (echo k) = back (cls k) :=
  ((orbit (inverse_laws.2.1 _ K) (rotateBoth K).1).mpr (.rel _ _ (rotateBoth K).2)).symm.trans
    (reflect K)

theorem split (x y : Orbits) :
    ∃ a b c, Splice a b c ∧ cls a = x ∧ cls b = y ∧ cls c = x + y := by
  obtain ⟨_,_,_,a,b,c,i,j,s,_⟩ := material x y
  have p := ((orbit (regular _) s.left).mpr i).symm.trans (onRep _)
  have q := ((orbit (regular _) s.right).mpr j).symm.trans (onRep _)
  exact ⟨a,b,c,s,p,q,(cls_add (actual s)).symm.trans (congrArg₂ (· + ·) p q)⟩

theorem inverseSum (x : Orbits) : Slice (x + back x) := by
  obtain ⟨c,P,T⟩ := zeroSum (rep x) (regular x)
  have e := cls_add P
  rw [onRep] at e
  change Slice (x + cls (inverse (rep x)))
  rw [e]
  exact (equiv P.2.2.1).mpr T

theorem sliceLaw : Slice_Stmt := by
  have e (k) (K : Knot k) := (equiv K).trans (criterion _ K).symm
  refine ⟨fun K => e _ K,?_⟩
  have n : Upper standard := ⟨standard_knot,fun _ _ p => p,1,zero_lt_one,fun _ _ _ => rfl⟩
  have q := disk n
  have z : doubled standard = standard := by
    funext x
    simp [doubled,Frontier.RudolphClassical7Shrink.sumLoop,echo,standard]
  rw [z] at q
  exact (e _ standard_knot).mpr ⟨_,q⟩

theorem invLaws : Inverse_Stmt := by
  refine ⟨inverseSum,?_,?_⟩
  · intro x y
    obtain ⟨a,b,c,s,u,v,w⟩ := split x y
    have l := cls_add (actual (mirrorSplice s))
    rw [image s.left,image s.right,image s.result,u,v,w,add_comm] at l
    exact l.symm
  intro x h
  obtain ⟨d,q⟩ := (criterion _ (regular x)).mpr h
  exact (sliceLaw.1 (inverse_laws.2.1 _ (regular x))).mpr ⟨_,inverse_laws.2.2.1 _ _ q⟩

theorem deletion : Delete_Stmt := by
  constructor
  · intro D
    have sub {x y} (p : Slice x) (q : Slice (x+y)) : Slice y := by
      obtain ⟨a,b,c,s,u,v,w⟩ := split x y
      rw [← u] at p
      rw [← w] at q
      rw [← v]
      obtain ⟨d,h⟩ := (sliceLaw.1 s.left).mp p
      obtain ⟨e,g⟩ := (sliceLaw.1 s.result).mp q
      exact (sliceLaw.1 s.right).mpr (D a b c s d e h g)
    intro x y h
    refine ⟨sub h,fun g => sub (invLaws.2.2 _ g) (sub (invLaws.2.2 _ h) ?_)⟩
    have u := inverseSum (x+y)
    rw [invLaws.2.1] at u
    convert u using 1
    ac_rfl
  intro D a b c s d e x y
  apply (sliceLaw.1 s.right).mp
  apply (D _ _ ((sliceLaw.1 s.left).mpr ⟨d,x⟩)).mp
  rw [cls_add (actual s)]
  exact (sliceLaw.1 s.result).mpr ⟨e,y⟩

end Frontier.RudolphClassical7Null
end

