module

public import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Convex
public import Frontier.RudolphConvert.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace Frontier.RudolphConvert
open Canon Frontier.RudolphCircle Frontier.RudolphSingular FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A] {n : ℕ}

-- The coordinate formulas and face checks adapt Portfolio08Simplex.
private abbrev Cell (n : ℕ) := ClosedSimplex n

private def interval : Cell 1 ≃ₜ I where
  toFun x := ⟨x.val 1,x.prop.1 1,by
    have h := x.prop.2
    rw [Fin.sum_univ_two] at h
    linarith [x.prop.1 0]⟩
  invFun t := ⟨![1-t.val,t.val], by
    constructor
    · intro i; fin_cases i
      · exact sub_nonneg.mpr t.prop.2
      · exact t.prop.1
    simp [Fin.sum_univ_two]⟩
  left_inv x := by
    have h := x.prop.2
    rw [Fin.sum_univ_two] at h
    apply Subtype.ext
    funext i
    fin_cases i
    · change 1-x.val 1 = x.val 0; linarith
    · rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; exact (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop

private def triangle : Cell 2 ≃ₜ Δ2 where
  toFun x := by
    have h := x.prop.2
    rw [Fin.sum_univ_three] at h
    exact ⟨(⟨x.val 1+x.val 2,add_nonneg (x.prop.1 1) (x.prop.1 2),by linarith [x.prop.1 0]⟩,
      ⟨x.val 2,x.prop.1 2,by linarith [x.prop.1 0,x.prop.1 1]⟩),le_add_of_nonneg_left (x.prop.1 1)⟩
  invFun t := ⟨![1-t.val.1.val,t.val.1.val-t.val.2.val,t.val.2.val],by
    constructor
    · intro i; fin_cases i
      · exact sub_nonneg.mpr t.val.1.prop.2
      · exact sub_nonneg.mpr t.prop
      · exact t.val.2.prop.1
    simp [Fin.sum_univ_three]⟩
  left_inv x := by
    have h := x.prop.2
    rw [Fin.sum_univ_three] at h
    apply Subtype.ext
    funext i
    fin_cases i <;> simp; linarith
  right_inv t := by
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · exact sub_add_cancel _ _
    · rfl
  continuous_toFun := by dsimp only; apply Continuous.subtype_mk; apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> repeat' first | apply Continuous.add | exact (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop

private def tetra : C(Cell 3,Δ3) := ⟨fun x => by
    have h := x.prop.2
    rw [Fin.sum_univ_four] at h
    have h₀ := x.prop.1 0
    have h₁ := x.prop.1 1
    have h₂ := x.prop.1 2
    have h₃ := x.prop.1 3
    exact ⟨(⟨x.val 1 + (x.val 2 + x.val 3),by linarith,by linarith⟩,
            ⟨x.val 2 + x.val 3, by linarith,by linarith⟩,⟨x.val 3,h₃,by linarith⟩),
            le_add_of_nonneg_left h₂,le_add_of_nonneg_left h₁⟩,by dsimp only; apply Continuous.subtype_mk; refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_) <;> apply Continuous.subtype_mk <;> repeat' first | apply Continuous.add | exact (continuous_apply _).comp continuous_subtype_val⟩

private def threeD : Cell 3 ≃ₜ Δ3 where
  toFun := tetra
  invFun t := ⟨![1-t.val.1.val,t.val.1.val-t.val.2.1.val,
    t.val.2.1.val-t.val.2.2.val,t.val.2.2.val],by
      constructor
      · intro i; fin_cases i
        · exact sub_nonneg.mpr t.val.1.prop.2
        · exact sub_nonneg.mpr t.prop.2
        · exact sub_nonneg.mpr t.prop.1
        · exact t.val.2.2.prop.1
      simp [Fin.sum_univ_four]⟩
  left_inv x := by
    have h := x.prop.2
    rw [Fin.sum_univ_four] at h
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [tetra]; linarith
  right_inv t := by
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Subtype.ext <;> simp [tetra]
  continuous_toFun := tetra.continuous
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop

private def convertBy (e : Cell n ≃ₜ A) :
    FreeAddCommGroup C(A,X) ≃+ singularChains X n :=
  let s := e.symm.arrowCongr (Homeomorph.refl X)
  let f : FreeAddCommGroup C(A,X) →+ singularChains X n :=
    lift (fun v => SingularSimplex.toChain (s v))
  let g : singularChains X n →+ FreeAddCommGroup C(A,X) :=
    evalChain (fun v => of (s.symm v))
  { f with
    invFun := g
    left_inv := fun v => by
      have h : g.comp f = AddMonoidHom.id _ := by
        apply lift_ext
        intro i
        simp only [AddMonoidHom.comp_apply,g,f,lift_apply_of,evalChain_toChain,
          Homeomorph.symm_apply_apply,AddMonoidHom.id_apply]
      exact DFunLike.congr_fun h v
    right_inv := fun v => by
      have h : f.comp g = AddMonoidHom.id _ := by
        apply singularChains_addHom_ext
        intro i
        simp only [AddMonoidHom.comp_apply,g,f,evalChain_toChain,lift_apply_of,
          Homeomorph.apply_symm_apply,AddMonoidHom.id_apply]
      exact DFunLike.congr_fun h v }

private lemma convert_of (e : Cell n ≃ₜ A) (f : C(A,X)) :
    convertBy e (of f) = SingularSimplex.toChain (f.comp ⟨e,e.continuous⟩) := by
  change lift (fun v => SingularSimplex.toChain ((e.symm.arrowCongr (Homeomorph.refl X)) v)) (of f) = _
  rw [lift_apply_of]
  rfl

private def facePt (i : Fin (n+2)) (x : Cell n) : Cell (n+1) :=
  (SingularSimplex.face (ContinuousMap.id (Cell (n+1))) i) x

private lemma hit (i : Fin (n+2)) (x : Cell n) (j : Fin (n+1)) :
    (facePt i x).val (i.succAbove j) = x.val j :=
  stdSimplex_map_apply_of_injective Fin.succAbove_right_injective x j

private lemma miss (i : Fin (n+2)) (x : Cell n) :
    (facePt i x).val i = 0 := stdSimplex_map_apply_of_notMem x (Fin.succAbove_ne i)

private lemma ed (f : Tri X) :
    let g : SingularSimplex X 2 := f.comp (⟨triangle,triangle.continuous⟩ : C(Cell 2,Δ2))
    g.face 0 = (e12 f).comp ⟨interval,interval.continuous⟩ ∧
    g.face 1 = (e02 f).comp ⟨interval,interval.continuous⟩ ∧
    g.face 2 = (e01 f).comp ⟨interval,interval.continuous⟩ := by
  refine ⟨?_,?_,?_⟩ <;> apply ContinuousMap.ext <;> intro x <;> apply congrArg f <;> apply Subtype.ext <;>
    apply Prod.ext <;> apply Subtype.ext
  · change (facePt 0 x).val 1 + (facePt 0 x).val 2 = 1
    have h := (facePt (0 : Fin 3) x).prop.2
    rwa [Fin.sum_univ_three,miss,zero_add] at h
  · exact hit 0 x 1
  · change (facePt 1 x).val 1 + (facePt 1 x).val 2 = x.val 1
    rw [miss,zero_add]; exact hit 1 x 1
  · exact hit 1 x 1
  · change (facePt 2 x).val 1 + (facePt 2 x).val 2 = x.val 1
    rw [miss,add_zero]; exact hit 2 x 1
  · exact miss 2 x

private lemma fc (f : Tet X) :
    let g : SingularSimplex X 3 := f.comp tetra
    g.face 0 = (f0 f).comp ⟨triangle,triangle.continuous⟩ ∧
    g.face 1 = (f1 f).comp ⟨triangle,triangle.continuous⟩ ∧
    g.face 2 = (f2 f).comp ⟨triangle,triangle.continuous⟩ ∧
    g.face 3 = (f3 f).comp ⟨triangle,triangle.continuous⟩ := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply ContinuousMap.ext <;> intro x <;> apply congrArg f <;>
    apply Subtype.ext <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Subtype.ext
  · change (facePt 0 x).val 1 + ((facePt 0 x).val 2 + (facePt 0 x).val 3) = 1
    have h := (facePt (0 : Fin 4) x).prop.2
    rwa [Fin.sum_univ_four,miss,zero_add,add_assoc] at h
  · exact congrArg₂ (· + ·) (hit 0 x 1) (hit 0 x 2)
  · exact hit 0 x 2
  · change (facePt 1 x).val 1 + ((facePt 1 x).val 2 + (facePt 1 x).val 3) = x.val 1 + x.val 2
    rw [miss,zero_add]
    exact congrArg₂ (· + ·) (hit 1 x 1) (hit 1 x 2)
  · exact congrArg₂ (· + ·) (hit 1 x 1) (hit 1 x 2)
  · exact hit 1 x 2
  · change (facePt 2 x).val 1 + ((facePt 2 x).val 2 + (facePt 2 x).val 3) = x.val 1 + x.val 2
    rw [miss,zero_add]
    exact congrArg₂ (· + ·) (hit 2 x 1) (hit 2 x 2)
  · change (facePt 2 x).val 2 + (facePt 2 x).val 3 = x.val 2
    rw [miss,zero_add]
    exact hit 2 x 2
  · exact hit 2 x 2
  · change (facePt 3 x).val 1 + ((facePt 3 x).val 2 + (facePt 3 x).val 3) = x.val 1 + x.val 2
    rw [miss,add_zero]
    exact congrArg₂ (· + ·) (hit 3 x 1) (hit 3 x 2)
  · change (facePt 3 x).val 2 + (facePt 3 x).val 3 = x.val 2
    rw [miss,add_zero]
    exact hit 3 x 2
  · exact miss 3 x

theorem conversion : Conversion_Stmt := by
  intro X _
  refine ⟨convertBy interval,convertBy triangle,convertBy threeD,?_,?_⟩
  · intro v
    induction v using FreeAddCommGroup.induction_on with
    | zero => simp
    | neg _ ih => simp only [map_neg,ih]
    | add _ _ ih jh => simp only [map_add,ih,jh]
    | of f =>
      obtain ⟨a,b,c⟩ := ed f
      rw [convert_of,singularBoundary_toChain,Fin.sum_univ_three,boundary2,lift_apply_of,
        map_sub,map_add,convert_of,convert_of,convert_of,a,b,c]
      norm_num
      abel
  intro w
  induction w using FreeAddCommGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih jh => simp only [map_add,ih,jh]
  | of f =>
    obtain ⟨a,b,c,d⟩ := fc f
    rw [convert_of]
    change singularBoundary X 2 (SingularSimplex.toChain (f.comp tetra)) = _
    rw [singularBoundary_toChain,Fin.sum_univ_four,boundary3,lift_apply_of,map_sub,map_add,map_sub,
      convert_of,convert_of,convert_of,convert_of,a,b,c,d]
    norm_num
    abel

theorem compare : Compare_Stmt := by
  intro X _
  obtain ⟨a,b,c,h,g⟩ := conversion X
  constructor
  · intro v z hz
    obtain ⟨y,rfl⟩ := b.surjective z
    obtain ⟨w,hw⟩ := v y (a.injective (by rw [← h,hz,map_zero]))
    exact ⟨c w,by rw [g,hw]⟩
  intro v z hz
  obtain ⟨w,hw⟩ := v (b z) (by rw [h,hz,map_zero])
  exact ⟨c.symm w,b.injective (by rw [← g,c.apply_symm_apply,hw])⟩

end
end Frontier.RudolphConvert
