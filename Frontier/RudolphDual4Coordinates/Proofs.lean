module

public import Frontier.RudolphDual4Coordinates.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Coordinates
open Canon Frontier.RudolphSingular Frontier.RudolphStokes
open scoped unitInterval
noncomputable section


private def one : I ≃ₜ ClosedSimplex 1 where
  toFun t := ⟨![1-t.val,t.val], by
    constructor
    · intro i; fin_cases i
      · exact sub_nonneg.mpr t.prop.2
      · exact t.prop.1
    simp [Fin.sum_univ_two]⟩
  invFun x := ⟨x.val 1,x.prop.1 1,by
    have h := x.prop.2
    rw [Fin.sum_univ_two] at h
    linarith [x.prop.1 0]⟩
  left_inv _ := rfl
  right_inv x := by
    have h := x.prop.2
    rw [Fin.sum_univ_two] at h
    apply Subtype.ext
    funext i
    fin_cases i
    · change 1-x.val 1 = x.val 0; linarith
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; exact (continuous_apply _).comp continuous_subtype_val

private def two : Δ2 ≃ₜ ClosedSimplex 2 where
  toFun t := ⟨![1-t.val.1.val,t.val.1.val-t.val.2.val,t.val.2.val],by
    constructor
    · intro i; fin_cases i
      · exact sub_nonneg.mpr t.val.1.prop.2
      · exact sub_nonneg.mpr t.prop
      · exact t.val.2.prop.1
    simp [Fin.sum_univ_three]⟩
  invFun x := by
    have h := x.prop.2
    rw [Fin.sum_univ_three] at h
    exact ⟨(⟨x.val 1+x.val 2,add_nonneg (x.prop.1 1) (x.prop.1 2),by linarith [x.prop.1 0]⟩,
      ⟨x.val 2,x.prop.1 2,by linarith [x.prop.1 0,x.prop.1 1]⟩),le_add_of_nonneg_left (x.prop.1 1)⟩
  left_inv t := by
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · exact sub_add_cancel _ _
    · rfl
  right_inv x := by
    have h := x.prop.2
    rw [Fin.sum_univ_three] at h
    apply Subtype.ext
    funext i
    fin_cases i <;> simp; linarith
  continuous_invFun := by dsimp only; apply Continuous.subtype_mk; apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> repeat' first | apply Continuous.add | exact (continuous_apply _).comp continuous_subtype_val
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop

private def three : Δ3 ≃ₜ ClosedSimplex 3 where
  toFun t := ⟨![1-t.val.1.val,t.val.1.val-t.val.2.1.val,t.val.2.1.val-t.val.2.2.val,t.val.2.2.val],by
    constructor
    · intro i; fin_cases i
      · exact sub_nonneg.mpr t.val.1.prop.2
      · exact sub_nonneg.mpr t.prop.2
      · exact sub_nonneg.mpr t.prop.1
      · exact t.val.2.2.prop.1
    simp [Fin.sum_univ_four]⟩
  invFun x := by
    have h := x.prop.2
    rw [Fin.sum_univ_four] at h
    have h₀ := x.prop.1 0
    have h₁ := x.prop.1 1
    have h₂ := x.prop.1 2
    have h₃ := x.prop.1 3
    exact ⟨(⟨x.val 1 + (x.val 2 + x.val 3),by linarith,by linarith⟩,
            ⟨x.val 2 + x.val 3, by linarith,by linarith⟩,⟨x.val 3,h₃,by linarith⟩),
            le_add_of_nonneg_left h₂,le_add_of_nonneg_left h₁⟩
  left_inv t := by
    apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Subtype.ext <;> simp
  right_inv x := by
    have h := x.prop.2
    rw [Fin.sum_univ_four] at h
    apply Subtype.ext
    funext i
    fin_cases i <;> simp; linarith
  continuous_invFun := by dsimp only; apply Continuous.subtype_mk; refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_) <;> apply Continuous.subtype_mk <;> repeat' first | apply Continuous.add | exact (continuous_apply _).comp continuous_subtype_val
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop

private def four : C(Δ4,ClosedSimplex 4) := ⟨fun t =>
  ⟨![1-t.val.1.val,t.val.1.val-t.val.2.1.val,t.val.2.1.val-t.val.2.2.1.val,
      t.val.2.2.1.val-t.val.2.2.2.val,t.val.2.2.2.val],by
    constructor
    · intro i; fin_cases i
      · exact sub_nonneg.mpr t.val.1.prop.2
      · exact sub_nonneg.mpr t.prop.2.2
      · exact sub_nonneg.mpr t.prop.2.1
      · exact sub_nonneg.mpr t.prop.1
      · exact t.val.2.2.2.prop.1
    simp [Fin.sum_univ_five]⟩,by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop⟩

private def cs : Coordinates := ⟨one,two,three,four⟩

variable {n : ℕ}
private def facePt (i : Fin (n+2)) (x : ClosedSimplex n) : ClosedSimplex (n+1) :=
  (SingularSimplex.face (ContinuousMap.id (ClosedSimplex (n+1))) i) x

private lemma hit (i : Fin (n+2)) (x : ClosedSimplex n) (j : Fin (n+1)) :
    (facePt i x).val (i.succAbove j) = x.val j :=
  stdSimplex_map_apply_of_injective Fin.succAbove_right_injective x j

private lemma miss (i : Fin (n+2)) (x : ClosedSimplex n) :
    (facePt i x).val i = 0 := stdSimplex_map_apply_of_notMem x (Fin.succAbove_ne i)

private lemma coord {x y : ClosedSimplex (n+1)} (i : Fin (n+2)) (z : ClosedSimplex n)
    (hx : x = facePt i z) (hz : y.val i = 0)
    (he : ∀ j, y.val (i.succAbove j) = z.val j) : x = y := by
  subst x
  apply Subtype.ext
  funext j
  induction j using Fin.succAboveCases i with
  | p j => exact (hit i z j).trans (he j).symm
  | x => exact (miss i z).trans hz.symm

set_option maxHeartbeats 1500000 in
private theorem edge {X : Type} [TopologicalSpace X] (a : SingularSimplex X 2) :
    r1 cs (a.face 0) = e12 (r2 cs a) ∧ r1 cs (a.face 1) = e02 (r2 cs a) ∧
    r1 cs (a.face 2) = e01 (r2 cs a) := by
  refine ⟨?_,?_,?_⟩ <;> apply ContinuousMap.ext <;> intro x <;> apply congrArg a
  · apply coord 0 (one x) rfl
    · exact sub_self _
    · intro j; fin_cases j <;> rfl
  · apply coord 1 (one x) rfl
    · exact sub_self _
    · intro j; fin_cases j <;> rfl
  · apply coord 2 (one x) rfl
    · rfl
    · intro j; fin_cases j
      · rfl
      · exact sub_zero _

private theorem tri {X : Type} [TopologicalSpace X] (a : SingularSimplex X 3) :
    r2 cs (a.face 0) = f0 (r3 cs a) ∧ r2 cs (a.face 1) = f1 (r3 cs a) ∧
    r2 cs (a.face 2) = f2 (r3 cs a) ∧ r2 cs (a.face 3) = f3 (r3 cs a) := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply ContinuousMap.ext <;> intro x <;> apply congrArg a
  · apply coord 0 (two x) rfl
    · exact sub_self _
    · intro j; fin_cases j <;> rfl
  · apply coord 1 (two x) rfl
    · exact sub_self _
    · intro j; fin_cases j <;> rfl
  · apply coord 2 (two x) rfl
    · exact sub_self _
    · intro j; fin_cases j <;> rfl
  · apply coord 3 (two x) rfl
    · rfl
    · intro j; fin_cases j
      · rfl
      · rfl
      · exact sub_zero _

private theorem tet {X : Type} [TopologicalSpace X] (a : SingularSimplex X 4) :
    r3 cs (a.face 0) = d0 (r4 cs a) ∧ r3 cs (a.face 1) = d1 (r4 cs a) ∧
    r3 cs (a.face 2) = d2 (r4 cs a) ∧ r3 cs (a.face 3) = d3 (r4 cs a) ∧ r3 cs (a.face 4) = d4 (r4 cs a) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply ContinuousMap.ext <;> intro x <;> apply congrArg a
  · apply coord 0 (three x) rfl
    · exact sub_self _
    · intro j; fin_cases j <;> rfl
  · apply coord 1 (three x) rfl
    · exact sub_self _
    · intro j; fin_cases j <;> rfl
  · apply coord 2 (three x) rfl
    · exact sub_self _
    · intro j; fin_cases j <;> rfl
  · apply coord 3 (three x) rfl
    · exact sub_self _
    · intro j; fin_cases j <;> rfl
  · apply coord 4 (three x) rfl
    · rfl
    · intro j; fin_cases j
      · rfl
      · rfl
      · rfl
      · exact sub_zero _

private lemma twoFaces {X : Type} [TopologicalSpace X] (a : SingularSimplex X 4)
    (i : Fin 5) (j : Fin 4) : (a.face i).face j =
      a.comp (affineSimplex ((simplexVertex ∘ i.succAbove) ∘ j.succAbove)) := by
  have h : affineSimplex (simplexVertex (n := 4)) = ContinuousMap.id (ClosedSimplex 4) :=
    ContinuousMap.ext affineSimplex_simplexVertex
  rw [← affineSimplex_face,← affineSimplex_face,h]
  rfl

theorem coordinates : Coordinates_Stmt := by
  refine ⟨cs,@edge,@tri,@tet,?_,?_⟩
  · intro X _ a
    have e : (simplexVertex ∘ frontIndex (show 2 ≤ 4 by decide)) =
        (simplexVertex ∘ (4:Fin 5).succAbove) ∘ (3:Fin 4).succAbove := by
      funext i; fin_cases i <;> rfl
    rw [e,← twoFaces,(tri _).2.2.2,(tet _).2.2.2.2]
  intro X _ a
  have e : (simplexVertex ∘ backIndex (show 2 + 2 = 4 from rfl)) =
      (simplexVertex ∘ (0:Fin 5).succAbove) ∘ (0:Fin 4).succAbove := by
    funext i; fin_cases i <;> rfl
  rw [e,← twoFaces,(tri _).1,(tet _).1]
end
end Frontier.RudolphDual4Coordinates
