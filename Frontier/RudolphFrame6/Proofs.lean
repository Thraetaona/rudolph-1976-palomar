module

public import Frontier.RudolphFrame6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphFrame6
open Frontier.RudolphCircle Frontier.RudolphStokes Frontier.RudolphPageCups Frontier.RudolphOriented
open Frontier.RudolphCohom6Blocks Frontier.RudolphCohom6Parts Frontier.RudolphTest6
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphEichler Module
open scoped Classical
variable {X : Type} [TopologicalSpace X] {d : C₂ X} {η : LinearMap.BilinForm ℝ (H1 ℝ X)}
  {B : Blocks d η} {h m : ℕ} {C : Fin h → Curve} {v : X ≃ₜ X}


theorem assemble : Assemble_Stmt := by
  intro X _ d η B ι label e
  let F : (ι → ℝ) ≃ₗ[ℝ] ((q : ZerothHomotopy X) → Coh q) := {
    toFun := fun w q => e q (restrictTo label q w)
    invFun := fun x i => (e (label i)).symm (x (label i)) ⟨i,rfl⟩
    left_inv := by
      intro w
      funext i
      dsimp only
      rw [LinearEquiv.symm_apply_apply]
      rfl
    right_inv := by
      intro x
      funext q
      apply (e q).eq_symm_apply.mp
      funext i
      obtain ⟨i,rfl⟩ := i
      rfl
    map_add' := by
      intro x y
      funext q
      exact map_add (e q) (restrictTo label q x) (restrictTo label q y)
    map_smul' := by
      intro r x
      funext q
      exact map_smul (e q) r (restrictTo label q x) }
  refine ⟨F.trans B.chart.symm, fun w q => ?_⟩
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

private theorem away {ι : Type} [Fintype ι] {label : ι → ZerothHomotopy X}
    (e : Pieces label) (j : ι) (q) (ne : q ≠ label j) : column e j q = 0 := by
  unfold column
  rw [← map_zero (e q)]
  congr 1
  funext i
  have n : i.val ≠ j := fun h => ne (by rw [← h,i.property])
  simp [restrictTo,Pi.basisFun_apply,Pi.single_eq_of_ne n]

theorem frame : Frame_Stmt := by
  intro X _ d η B h m C v f
  obtain ⟨E,row⟩ := assemble B f.label f.e
  let U := pull ℝ (⟨v,v.continuous⟩ : C(X,X))
  let A : Module.End ℝ (H1 ℝ X) :=
    B.chart.symm.toLinearMap.comp (LinearMap.pi (fun q => (f.J q).comp
      ((LinearMap.proj q).comp B.chart.toLinearMap)))
  let b := Pi.basisFun ℝ (BasisIndex C m)
  have atA (x q) : B.chart (A x) q = f.J q (B.chart x q) := by
    change B.chart (B.chart.symm _) q = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have atU (x q) : B.chart (U x) q = pull ℝ (arrow v q) (B.chart x (next v q)) :=
    B.action v x q
  have col (j q) : B.chart (E (b j)) q = column f.e j q := row _ _
  have square (x) : A (A x) = -x := by
    apply B.chart.injective
    funext q
    rw [atA,atA,f.square,map_neg,Pi.neg_apply]
  have commute (x) : A (U x) = U (A x) := by
    apply B.chart.injective
    funext q
    rw [atA,atU,atU,atA,f.commute]
  have pair (a) : A (E (b (.inl (a,false)))) = E (b (.inl (a,true))) := by
    apply B.chart.injective
    funext q
    rw [atA,col,col,f.pair]
  have rotate (a) : U (E (b (.inl (a,false)))) =
      (eigen C a).re • E (b (.inl (a,false))) - (eigen C a).im • E (b (.inl (a,true))) := by
    apply B.chart.injective
    funext q
    rw [atU,col,map_sub,map_smul,map_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,col,col,f.action]
  refine ⟨⟨m,E.toLinearMap,A.comp E.toLinearMap,?_,?_,pair,?_,rotate,?_,?_⟩⟩
  · rw [← E.finrank_eq,finrank_pi]
  · intro w nw
    change 0 < η (E w) (A (E w))
    rw [B.orthogonal]
    have ex : ∃ q, B.chart (E w) q ≠ 0 := by
      by_contra! no
      exact nw (E.injective (B.chart.injective (by rw [map_zero,map_zero]; exact funext no)))
    obtain ⟨q,nq⟩ := ex
    have mem : q ∈ B.finite := by
      by_contra nh
      have t := f.positive q _ nq
      rw [absent B q nh] at t
      exact (lt_irrefl _ t)
    apply Finset.sum_pos'
    · intro j _
      rw [atA]
      by_cases z : B.chart (E w) j = 0
      · simp [z]
      exact (f.positive j _ z).le
    exact ⟨q,mem,by rw [atA]; exact f.positive q _ nq⟩
  · intro a
    exact (congrArg A (pair a).symm).trans (square _)
  · intro a
    have eq := congrArg A (rotate a)
    rw [commute,map_sub,map_smul,map_smul,pair,← pair a,square,smul_neg,sub_neg_eq_add,add_comm,pair] at eq
    exact eq
  intro i
  let x := U (A (E (b (.inr i))))
  let w := E.symm x
  have coord (j : BasisIndex C m) (ne : next v (f.label j) ≠ f.label (.inr i)) : w j = 0 := by
    have z : B.chart (E w) (f.label j) = 0 := by
      rw [show E w = x from E.apply_symm_apply x]
      unfold x
      rw [atU,atA,col,away _ _ _ ne,map_zero,map_zero]
    rw [row] at z
    exact congrFun ((f.e _).injective (z.trans (map_zero _).symm)) ⟨j,rfl⟩
  have fix0 (a) : w (.inl a) = 0 := by
    apply coord
    rw [f.fixed]
    intro eq
    exact f.moved i (eq ▸ f.fixed a)
  have expand : x = ∑ j : Fin m, w (.inr j) • E (b (.inr j)) := by
    have pr := b.sum_repr w
    have val (j) : b.repr w j = w j := by simp [b]
    simp only [val,Fintype.sum_sum_type,fix0,zero_smul,Finset.sum_const_zero,zero_add] at pr
    rw [← show E w = x from E.apply_symm_apply x,← pr,map_sum]
    simp only [map_smul,pr]
  refine ⟨fun j => w (.inr j),coord _ (f.moved i),expand,?_⟩
  have result := congrArg A expand
  unfold x at result
  rw [commute,square,map_neg,map_sum] at result
  simp only [map_smul] at result
  exact result

end Frontier.RudolphFrame6
end
