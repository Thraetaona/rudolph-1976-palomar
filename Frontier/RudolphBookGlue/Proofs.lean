module

public import Frontier.RudolphBookGlue.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart
namespace Frontier.RudolphBookGlue

theorem scale : Scale_Stmt := by
  intro X _ A
  constructor
  · let F : C(ℝ × X,X) := ⟨fun u => A.flow.go (-u.1,u.2),by fun_prop⟩
    have start (x) : F (0,x) = x := by
      change A.flow.go (-0,x) = x
      rw [neg_zero,A.flow.start]
    have add (t u x) : F (t,F (u,x)) = F (t+u,x) := by
      change A.flow.go (-t,A.flow.go (-u,x)) = A.flow.go (-(t+u),x)
      rw [A.flow.add,neg_add]
    let P : C(X,Circle) := ⟨fun x => (A.phase x)⁻¹,by fun_prop⟩
    refine ⟨⟨P,⟨F,start,add⟩,?_⟩,fun _ => rfl,fun _ _ => rfl⟩
    intro t x
    change (A.phase (A.flow.go (-t,x)))⁻¹ = cis t * (A.phase x)⁻¹
    rw [A.advance,← zero_sub t,cis_sub,cis_zero,one_div,mul_inv,inv_inv]
  · intro p hp
    let F : C(ℝ × X,X) := ⟨fun u => A.flow.go (u.1/p,u.2),by fun_prop⟩
    have start (x) : F (0,x) = x := by
      change A.flow.go (0/p,x) = x
      rw [zero_div,A.flow.start]
    have add (t u x) : F (t,F (u,x)) = F (t+u,x) := by
      change A.flow.go (t/p,A.flow.go (u/p,x)) = A.flow.go ((t+u)/p,x)
      rw [A.flow.add,add_div]
    let P : C(X,Circle) := ⟨fun x => A.phase x ^ p,by fun_prop⟩
    refine ⟨⟨P,⟨F,start,add⟩,?_⟩,fun _ => rfl,fun _ _ => rfl⟩
    intro t x
    change A.phase (A.flow.go (t/p,x))^p = cis t * A.phase x ^ p
    rw [A.advance,mul_pow,turn_div _ hp]

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CompactSpace X] [CompactSpace Y] [T2Space Z]

theorem paste {W : Type} [TopologicalSpace W]
    (i : X → Z) (j : Y → Z) (ci : Continuous i) (cj : Continuous j)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (cover : ∀ z, (∃ x, z = i x) ∨ ∃ y, z = j y)
    (f : C(X,W)) (g : C(Y,W)) (same : ∀ x y, i x = j y → f x = g y) :
    ∃ F : C(Z,W), (∀ x, F (i x) = f x) ∧ ∀ y, F (j y) = g y := by
  let P := Sum.elim i j
  let V := Sum.elim (⇑f) (⇑g)
  have cp : Continuous P := ci.sumElim cj
  have onto : Function.Surjective P := by
    intro z
    rcases cover z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr y,rfl⟩
  have factor : ∀ x y, P x = P y → V x = V y := by
    rintro (x|x) (y|y) e
    · exact congrArg f (hi e)
    · exact same _ _ e
    · exact (same _ _ e.symm).symm
    · exact congrArg g (hj e)
  let U := V ∘ Function.surjInv onto
  have eq : U ∘ P = V := funext fun x => factor _ _ (Function.surjInv_eq onto _)
  have cu : Continuous U := (cp.isClosedMap.isQuotientMap cp onto).continuous_iff.mpr
    (eq.symm ▸ (show Continuous V from f.continuous.sumElim g.continuous))
  exact ⟨⟨U,cu⟩,fun x => congrFun eq (.inl x),fun y => congrFun eq (.inr y)⟩

theorem glue : Glue_Stmt := by
  intro X Y Z _ _ _ _ _ _ A B i j ci cj hi hj eq S hS
  let I : X → ↥S := fun x => ⟨i x,by rw [hS]; exact Or.inl ⟨x,rfl⟩⟩
  let J : Y → ↥S := fun y => ⟨j y,by rw [hS]; exact Or.inr ⟨y,rfl⟩⟩
  have cI : Continuous I := ci.subtype_mk _
  have cJ : Continuous J := cj.subtype_mk _
  have hI : Function.Injective I := fun _ _ h => hi (congrArg Subtype.val h)
  have hJ : Function.Injective J := fun _ _ h => hj (congrArg Subtype.val h)
  have cover : ∀ z : ↥S, (∃ x, z = I x) ∨ ∃ y, z = J y := by
    intro z
    have hz := (Set.ext_iff.mp hS z.val).mp z.property
    rcases hz with ⟨x,h⟩ | ⟨y,h⟩
    · exact Or.inl ⟨x,Subtype.ext h.symm⟩
    · exact Or.inr ⟨y,Subtype.ext h.symm⟩
  obtain ⟨P,pl,pr⟩ := paste I J cI cJ hI hJ cover A.phase B.phase
    (fun _ _ h => (eq _ _ (congrArg Subtype.val h)).1)
  let f : C(X × ℝ,↥S) := ⟨fun u => I (A.flow.go (u.2,u.1)),by fun_prop⟩
  let g : C(Y × ℝ,↥S) := ⟨fun u => J (B.flow.go (u.2,u.1)),by fun_prop⟩
  obtain ⟨R,rl,rr⟩ := paste I J cI cJ hI hJ cover f.curry g.curry
    (fun _ _ h => ContinuousMap.ext (fun t =>
      Subtype.ext ((eq _ _ (congrArg Subtype.val h)).2 t)))
  let F : C(ℝ × ↥S,↥S) := ⟨fun u => R.uncurry (u.2,u.1),by fun_prop⟩
  have l (t x) : F (t,I x) = I (A.flow.go (t,x)) := DFunLike.congr_fun (rl x) t
  have r (t y) : F (t,J y) = J (B.flow.go (t,y)) := DFunLike.congr_fun (rr y) t
  have start (x) : F (0,x) = x := by
    rcases cover x with ⟨a,rfl⟩|⟨b,rfl⟩
    · rw [l,A.flow.start]
    · rw [r,B.flow.start]
  have add (t u x) : F (t,F (u,x)) = F (t+u,x) := by
    rcases cover x with ⟨a,rfl⟩|⟨b,rfl⟩
    · rw [l,l,l,A.flow.add]
    · rw [r,r,r,B.flow.add]
  have adv (t x) : P (F (t,x)) = cis t * P x := by
    rcases cover x with ⟨a,rfl⟩|⟨b,rfl⟩
    · rw [l,pl,pl,A.advance]
    · rw [r,pr,pr,B.advance]
  refine ⟨by rw [hS]; exact (isCompact_range ci).union (isCompact_range cj),
    ⟨P,⟨F,start,add⟩,adv⟩,?_,?_⟩
  · intro x z h
    rw [show z = I x from Subtype.ext h]
    exact ⟨pl x,fun t => congrArg Subtype.val (l t x)⟩
  · intro y z h
    rw [show z = J y from Subtype.ext h]
    exact ⟨pr y,fun t => congrArg Subtype.val (r t y)⟩

end Frontier.RudolphBookGlue
end
