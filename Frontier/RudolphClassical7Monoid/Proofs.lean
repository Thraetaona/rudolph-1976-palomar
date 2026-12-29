module

public import Frontier.RudolphClassical7Monoid.Statements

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
namespace Frontier.RudolphClassical7Monoid

theorem chosen (k : Loop) (h : Knot k) : cls k = Quotient.mk orientedSetoid ⟨k,h⟩ := by
  simp [cls,h]

theorem orbit {a b} (A : Knot a) (B : Knot b) : cls a = cls b ↔ Isotopic a b := by
  rw [chosen a A,chosen b B]
  exact ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem regular (x : Orbits) : Knot (rep x) := x.out.property

theorem onRep (x : Orbits) : cls (rep x) = x :=
  (chosen _ (regular x)).trans x.out_eq

theorem repIso {k} (hk : Knot k) : Isotopic k (rep (cls k)) :=
  (orbit hk (regular _)).mp (onRep _).symm

theorem joined (x y : Orbits) : Plus (rep x) (rep y) (positioned x y) :=
  (laws.1 x.out.property y.out.property).choose_spec

theorem cls_add {a b c} (p : Plus a b c) : cls a + cls b = cls c := by
  have q := joined (cls a) (cls b)
  exact (orbit q.2.2.1 p.2.2.1).mpr (laws.2.2.2 q p (.symm _ _ (repIso p.1))
    (.symm _ _ (repIso p.2.1)))

theorem quotient : Quotient_Stmt := by
  refine ⟨fun A B => (orbit A B).trans (sphere_iff _ _ A B),?_⟩
  intro a b c A B C
  refine ⟨?_,cls_add⟩
  intro e
  obtain ⟨w,p⟩ := laws.1 A B
  have i := (orbit p.2.2.1 C).mp ((cls_add p).symm.trans e)
  obtain ⟨_,_,_,x,y,z,m,n,s,t⟩ := p
  exact ⟨A,B,C,x,y,z,m,n,s,.trans _ _ _ t i⟩

theorem material (x y : Orbits) : Plus (rep x) (rep y) (rep (x+y)) := by
  apply (quotient.2 (regular _) (regular _) (regular _)).mp
  rw [onRep,onRep,onRep]

theorem monoidLaws : Monoid_Stmt := by
  refine ⟨?_,?_,?_⟩
  · intro x y z
    have a := associative (material x y) (material y z) (material (x+y) z) (material x (y+z))
    simpa only [onRep] using (orbit (regular _) (regular _)).mpr a
  · intro x y
    simpa only [onRep] using (cls_add (laws.2.1 (material y x)))
  intro x
  change x + cls standard = x
  simpa only [onRep] using cls_add (laws.2.2.1 (regular x))

instance : AddCommMonoid Orbits where
  add_assoc := monoidLaws.1
  add_comm := monoidLaws.2.1
  add_zero := monoidLaws.2.2
  zero_add x := (monoidLaws.2.1 0 x).trans (monoidLaws.2.2 x)
  nsmul := nsmulRec

theorem readSum {xs : List Loop} {k} (h : Frontier.RudolphSmooth.HasSum xs k) :
    Knot k ∧ cls k = (xs.map cls).sum := by
  induction h with
  | nil k hk i =>
    exact ⟨hk,((orbit standard_knot hk).mpr i).symm⟩
  | one a k ha hk i =>
    exact ⟨hk,by simpa using ((orbit ha hk).mpr i).symm⟩
  | join _ _ s hk i u v =>
    refine ⟨hk,?_⟩
    rw [← (orbit s.result hk).mpr i,← cls_add (actual s),u.2,v.2,List.map_append,List.sum_append]

theorem same_sum : Sums_Stmt := by
  intro xs ys k l p s t
  obtain ⟨a,u⟩ := readSum s
  obtain ⟨b,v⟩ := readSum t
  have e : cls k = cls l := u.trans ((p.map cls).sum_eq.trans v.symm)
  exact ⟨(orbit a b).mp e,transport k l a b ((quotient.1 a b).mp e)⟩

end Frontier.RudolphClassical7Monoid
end

