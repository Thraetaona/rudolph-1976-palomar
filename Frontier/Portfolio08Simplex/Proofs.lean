module

public import Frontier.Portfolio08Simplex.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000

noncomputable section
namespace Frontier.Portfolio08Simplex
open Canon Finsupp Frontier.Portfolio07Link Frontier.RudolphSingular FreeAddCommGroup
open scoped unitInterval
variable {X A : Type} [TopologicalSpace X] [TopologicalSpace A] {n : ℕ}

private def interval : ClosedSimplex 1 ≃ₜ I where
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

private def triangle : ClosedSimplex 2 ≃ₜ Δ2 where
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

private def tetra : C(ClosedSimplex 3,Δ3) := ⟨fun x => by
    have h := x.prop.2
    rw [Fin.sum_univ_four] at h
    have h₀ := x.prop.1 0
    have h₁ := x.prop.1 1
    have h₂ := x.prop.1 2
    have h₃ := x.prop.1 3
    exact ⟨(⟨x.val 1 + (x.val 2 + x.val 3),by linarith,by linarith⟩,
            ⟨x.val 2 + x.val 3, by linarith,by linarith⟩,⟨x.val 3,h₃,by linarith⟩),
            le_add_of_nonneg_left h₂,le_add_of_nonneg_left h₁⟩,by dsimp only; apply Continuous.subtype_mk; refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_) <;> apply Continuous.subtype_mk <;> repeat' first | apply Continuous.add | exact (continuous_apply _).comp continuous_subtype_val⟩

private def convertBy (e : ClosedSimplex n ≃ₜ A) :
    FreeAddCommGroup C(A,X) ≃+ Cn X n :=
  (equivFinsupp _).trans (Finsupp.domLCongr (R := ℤ)
    (e.symm.arrowCongr (Homeomorph.refl X)).toEquiv).toAddEquiv

private lemma convert_of (e : ClosedSimplex n ≃ₜ A) (f : C(A,X)) :
    convertBy e (of f) = single (f.comp ⟨e,e.continuous⟩) 1 := by
  change (Finsupp.domLCongr (R := ℤ) (e.symm.arrowCongr (Homeomorph.refl X)).toEquiv)
    (toFinsupp (of f)) = _
  rw [toFinsupp_of,domLCongr_single]
  rfl

private def poly : FreeAddCommGroup (Tet X) →+ Cn X 3 :=
  lift (fun f => single (f.comp tetra) 1)

private lemma vertices (c : FreeAddCommGroup (Edge X)) (h : (D X).boundary 0
    (convertBy interval c) = 0) : boundary1 c = 0 := by
  let p : Cn X 0 →ₗ[ℤ] FreeAddCommGroup X :=
    linearCombination ℤ (fun a => of (a (simplexVertex 0)))
  have H : p ((D X).boundary 0 (convertBy interval c)) = boundary1 c := by
    clear h
    induction c using FreeAddCommGroup.induction_on with
    | zero => simp
    | neg _ ih => simp only [map_neg,ih]
    | add _ _ ih jh => simp only [map_add,ih,jh]
    | of e =>
      have he : e.comp ⟨interval,interval.continuous⟩ = Hurewicz.pathSimplex (raw e) := rfl
      rw [convert_of,he,trivial_boundary_pathSimplex,map_sub,boundary1,lift_apply_of]
      simp only [p,linearCombination_single,one_smul]
      rfl
  rw [h,map_zero] at H
  exact H.symm

private def facePt (i : Fin (n+2)) (x : ClosedSimplex n) : ClosedSimplex (n+1) :=
  (SingularSimplex.face (ContinuousMap.id (ClosedSimplex (n+1))) i) x

private lemma hit (i : Fin (n+2)) (x : ClosedSimplex n) (j : Fin (n+1)) :
    (facePt i x).val (i.succAbove j) = x.val j :=
  stdSimplex_map_apply_of_injective Fin.succAbove_right_injective x j

private lemma miss (i : Fin (n+2)) (x : ClosedSimplex n) :
    (facePt i x).val i = 0 := stdSimplex_map_apply_of_notMem x (Fin.succAbove_ne i)

private lemma ed (f : Tri X) :
    let g : SingularSimplex X 2 := f.comp (⟨triangle,triangle.continuous⟩ : C(ClosedSimplex 2,Δ2))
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

private lemma two (c : FreeAddCommGroup (Tri X)) :
    (D X).boundary 1 (convertBy triangle c) = convertBy interval (boundary2 c) := by
  induction c using FreeAddCommGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih jh => simp only [map_add,ih,jh]
  | of f =>
    obtain ⟨a,b,c⟩ := ed f
    rw [convert_of,EdgeTwist.boundary,linearCombination_single,one_smul,Fin.sum_univ_three,
      boundary2,lift_apply_of,map_sub,map_add,convert_of,convert_of,convert_of]
    simp only [a,b,c,D,trivial_height,Units.val_one,mul_one]
    norm_num
    abel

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

private lemma three (c : FreeAddCommGroup (Tet X)) :
    (D X).boundary 2 (poly c) = convertBy triangle (boundary3 c) := by
  induction c using FreeAddCommGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih jh => simp only [map_add,ih,jh]
  | of f =>
    obtain ⟨a,b,c,d⟩ := fc f
    rw [poly,lift_apply_of,EdgeTwist.boundary,linearCombination_single,one_smul,Fin.sum_univ_four,
      boundary3,lift_apply_of,map_sub,map_add,map_sub,convert_of,convert_of,convert_of,convert_of]
    simp only [a,b,c,d,D,trivial_height,Units.val_one,mul_one]
    norm_num
    abel

private lemma cyclic {x : X} (t : Path x x) (h : Integral t)
    (c : Cn X 1) (hc : (D X).boundary 0 c = 0) :
    ∃! n : ℤ, ∃ w, (D X).boundary 1 w = c - n • single (Hurewicz.pathSimplex t) 1 := by
  obtain ⟨z,rfl⟩ := (convertBy interval).surjective c
  obtain ⟨m,⟨w,hw⟩,uniq⟩ := h.one z (vertices z hc)
  have he : convertBy interval (of t.toContinuousMap) =
      single (Hurewicz.pathSimplex t) 1 := convert_of _ _
  refine ⟨m,⟨convertBy triangle w,by rw [two,hw,map_sub,map_zsmul,he]⟩,?_⟩
  rintro n ⟨v,hv⟩
  obtain ⟨u,rfl⟩ := (convertBy triangle).surjective v
  apply uniq
  refine ⟨u,(convertBy interval).injective ?_⟩
  rw [← two,hv,map_sub,map_zsmul,he]

theorem simplex : Simplex_Stmt := by
  intro X _ x t ht
  refine ⟨⟨?_,?_⟩,cyclic t ht⟩
  · intro c hc
    obtain ⟨z,rfl⟩ := (convertBy triangle).surjective c
    rw [two] at hc
    obtain ⟨w,hw⟩ := ht.two z ((convertBy interval).map_eq_zero_iff.mp hc)
    exact ⟨poly w,by rw [three,hw]⟩
  · rintro c n hn ⟨w,hw⟩
    have hc : (D X).boundary 0 c = 0 := by
      have he := (D X).boundary_boundary w
      rw [hw,map_smul] at he
      exact (smul_eq_zero.mp he).resolve_left hn
    obtain ⟨m,⟨z,hz⟩,_⟩ := cyclic t ht c hc
    have he : n*m = 0 := by
      have hk : (D X).boundary 0 (n • c) = 0 := by rw [map_smul,hc,smul_zero]
      apply (cyclic t ht (n • c) hk).unique
      · exact ⟨n • z,by rw [map_smul,hz,smul_sub,mul_smul]⟩
      · exact ⟨w,by rw [hw,zero_smul,sub_zero]⟩
    rw [(mul_eq_zero.mp he).resolve_left hn,zero_smul,sub_zero] at hz
    exact ⟨z,hz⟩

end Frontier.Portfolio08Simplex
