module

public import Frontier.RudolphCross5.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphCross5

open Finsupp Frontier.RudolphPrism5 Frontier.RudolphLocal5
variable {c : Coordinates} {R : Type} [CommRing R]

lemma simple {A : Type} [TopologicalSpace A] {n : ℕ} (e : A ≃ₜ ClosedSimplex n)
    (a : SingularSimplex X n) :
    simplex e (a.comp ⟨e,e.continuous⟩) = a :=
  ContinuousMap.ext fun x => congrArg a (e.apply_symm_apply x)

lemma read3 (c : Coordinates) (a : Tet X) : r3 c (simplex c.three a) = a :=
  ContinuousMap.ext fun x => congrArg a (c.three.symm_apply_apply x)

theorem bnd {n : ℕ} (a : SingularSimplex X (n+1)) :
    chainBoundary X R n (single a 1) =
      ∑ i : Fin (n+2), (-1 : R) ^ (i:ℕ) • single (a.face i) 1 := by
  rw [chainBoundary,EdgeTwist.boundary,linearCombination_single,one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [trivial_height]
  simp

theorem sync (mc : Matches c) (b : C₃ X) :
    chainBoundary X ℤ 2 (encode c.three b) = encode c.two (boundary3 b) := by
  suffices e : (chainBoundary X ℤ 2).toAddMonoidHom.comp (encode c.three) =
      (encode c.two).comp (boundary3 (X := X)) from DFunLike.congr_fun e b
  apply lift_ext
  intro d
  let a := simplex c.three d
  rw [← read3 c d]
  change chainBoundary X ℤ 2 (encode c.three (of (r3 c a))) = encode c.two (boundary3 (of (r3 c a)))
  obtain ⟨u,v,w,x⟩ := mc.tri a
  rw [boundary3,lift_apply_of,← u,← v,← w,← x,map_sub,map_add,map_sub]
  simp only [encode,lift_apply_of,r3,r2,simple,bnd]
  rw [Fin.sum_univ_four]
  simp only [show ((2:Fin 4):ℕ) = 2 from rfl,show ((3:Fin 4):ℕ) = 3 from rfl,
    Fin.val_zero,Fin.val_one,show (-1:ℤ)^2 = 1 by decide,show (-1:ℤ)^3 = -1 by decide,
    pow_one,pow_zero,neg_smul,one_smul]
  abel

theorem sweeps : Sweep_Stmt := by
  intro X _ c mc a ha
  rw [sweep,sync mc,prismLaw₂,sub_self,ha,map_zero,sub_self,map_zero]

theorem eval3 (c : Coordinates) (g : Tet X → k) (y : C₃ X) :
    linearCombination k (fun v => g (r3 c v)) (mapCoeffs (Int.castRingHom k) 3 (encode c.three y))
      = lift g y := by
  induction y using FreeAddCommGroup.induction_on with
  | zero => simp
  | add _ _ h j => rw [map_add,map_add,map_add,h,j,map_add]
  | neg _ h => rw [map_neg,map_neg,map_neg,h,map_neg]
  | of d => rw [encode,lift_apply_of,lift_apply_of,mapCoeffs_single,map_one,linearCombination_single,
      one_smul,read3]

theorem test (mc : Matches c) (g : Tet X → k) (dg : differential g = 0) (w : TwistedChains X k 4) :
    linearCombination k (fun v => g (r3 c v)) (chainBoundary X k 3 w) = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h j => rw [map_add,map_add,h,j,zero_add]
  | single a r =>
    obtain ⟨i,j,l,m,n⟩ := mc.tet a
    rw [← smul_single_one a r,map_smul,map_smul,bnd,Fin.sum_univ_five]
    have he := congrFun dg (r4 c a)
    simp only [differential,Pi.zero_apply,sub_eq_add_neg] at he
    norm_num [linearCombination_single,i,j,l,m,n,sub_eq_add_neg,he]

theorem visible : Visible_Stmt := by
  rintro X k _ _ c mc a w z ne ⟨d,hd⟩
  obtain ⟨b,hb,e⟩ := detect w z
  let q := pre k (project X) z
  have h : differential (back b q.val) = 0 := by
    rw [RudolphDual4Cap.right b q.val hb]
    funext v
    rw [RudolphDual4Cap.product,RudolphStokes.dg,q.property _,sub_self,mul_zero];rfl
  apply ne
  rw [← e,← eval3 c,← show chainBoundary _ ℤ 3 d = encode c.three (prism₂ (spin X) a) from hd,
    mapCoeffs_chainBoundary]
  exact test mc _ h _

end Frontier.RudolphCross5
end
