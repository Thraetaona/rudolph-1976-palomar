module

public import Frontier.RudolphSurface6CPaths.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6CPaths

open Frontier.RudolphSurface6AWord Frontier.RudolphSurface6BArea
  Frontier.RudolphHandleCups Frontier.RudolphPageH1
variable {Y k : Type} [TopologicalSpace Y] [Field k] {x y : Y} {S : Set Y}

theorem periods : Period_Stmt := by
  intro Y k _ _ x z
  choose r hr using (representative (x := x))
  let e (g : Travel x) := z.val (r g).toContinuousMap
  have plus (a b : Travel x) : e a + e b = e (a+b) := by
    obtain ⟨_,_,_,q⟩ := triangle (r a) (r b) (r (a+b)) (by simp only [hr])
    exact q z
  have zero : e 0 = 0 := add_left_cancel
    ((plus 0 0).trans (by rw [zero_add,add_zero]))
  let u : Travel x →+ k := ⟨⟨e,zero⟩,fun a b => (plus a b).symm⟩
  refine ⟨u,fun l => ?_⟩
  obtain ⟨_,_,_,q⟩ := triangle (r (cls l)) (r 0) l (by simp only [hr,add_zero])
  exact (add_zero (e (cls l))).symm.trans ((congrArg (e (cls l) + ·) zero.symm).trans (q z))

theorem merge (a : Path x y) (p q : Path y y) :
    cls ((a.trans (p.trans q)).trans a.symm) =
    cls ((a.trans p).trans a.symm) + cls ((a.trans q).trans a.symm) := by
  apply congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w)))
  change Path.Homotopic.Quotient.mk ((a.trans (p.trans q)).trans a.symm) =
    Path.Homotopic.Quotient.mk (((a.trans p).trans a.symm).trans ((a.trans q).trans a.symm))
  simp only [Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk a).symm,
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

theorem still (a : Path x y) :
    cls ((a.trans (Path.refl y)).trans a.symm) = 0 := by
  change cls _ = cls (Path.refl x)
  apply congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w)))
  simp only [Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_symm]

theorem resident : Resident_Stmt := by
  intro Y _ x y S a hy
  let H : AddSubgroup (Travel x) :=
    { carrier := {g | Along S a g}
      zero_mem' := ⟨Path.refl y,fun _ => hy,still a⟩
      add_mem' := by
        rintro g h ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
        refine ⟨p.trans q,fun t => ?_,merge a p q⟩
        rw [Path.trans_apply]
        split
        · apply hp
        · apply hq
      neg_mem' := by
        rintro g ⟨p,hp,rfl⟩
        refine ⟨p.symm,fun t => hp _,?_⟩
        apply eq_neg_of_add_eq_zero_right
        rw [← merge,← still a]
        apply congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w)))
        simp only [Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
          Path.Homotopic.Quotient.trans_symm] }
  exact ⟨H,fun _ => Iff.rfl⟩

theorem congrWalk {α Q : Type} [AddGroup Q] (L : List (Dart α)) (f g : α → Q)
    (eq : ∀ d ∈ L, f d.1 = g d.1) : walk f L = walk g L := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro d hd
  simp only [Frontier.RudolphSurface6AWord.read,eq _ hd]

theorem localHandles : Local_Stmt := by
  rintro Y k _ _ x S L ⟨y,hy,a,h⟩ pa u v
  obtain ⟨B,hB⟩ := resident a hy
  let f (i : Travel x) : B := if hi : i ∈ B then ⟨i,hi⟩ else 0
  have eq (d : Dart (Travel x)) (hd : d ∈ L) : (B.subtype ∘ f) d.1 = id d.1 := by
    simp [f,(hB _).mpr (h d hd)]
  obtain ⟨P,e,b,c⟩ := measured (u.comp B.subtype) (v.comp B.subtype) f L pa
  refine ⟨P.map fun p => (B.subtype p.1,B.subtype p.2),?_,by simpa,?_,?_⟩
  · rw [← traceWord,e,traceWalk,congrWalk L _ _ eq]
  · rw [change] at c
    rw [List.map_map]
    refine c.trans ?_
    unfold area
    apply congrArg Lift.cost
    exact congrWalk _ _ _ (fun d hd => by rw [eq d hd])
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨⟨y,a,(hB _).mp p.1.property⟩,⟨y,a,(hB _).mp p.2.property⟩⟩

end Frontier.RudolphSurface6CPaths
end

