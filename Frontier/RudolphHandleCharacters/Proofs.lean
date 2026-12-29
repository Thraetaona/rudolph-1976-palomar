module

public import Frontier.RudolphHandleCharacters.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHandleCharacters
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphCircle
  Frontier.RudolphSpace Frontier.RudolphLift Frontier.RudolphTransport
  Frontier.RudolphCharacters Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphPageDual Frontier.RudolphMeasured
variable {N p : ℕ} [Fact p.Prime] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {k : Type} [Field k] {F : Type} [Field F] [Algebra F k]

theorem span : Span_Stmt := by
  intro F k X _ _ _ _ _
  let b := Module.finBasis F k
  apply Submodule.eq_top_iff'.mpr
  intro y
  obtain ⟨z,rfl⟩ := (exacts k X).mkQ_surjective y
  let co (i : Fin (Module.finrank F k)) : closed F X :=
    ⟨fun t => b.equivFun (z.val t) i, fun d => (congrFun (b.equivFun.map_add _ _) i).symm.trans
      (congrArg (fun u => b.equivFun u i) (z.property d))⟩
  have eq : z = ∑ i, (b i) • enlarge k (co i) := by
    apply Subtype.ext
    funext t
    rw [Submodule.coe_sum,Finset.sum_apply,← b.sum_equivFun (z.val t)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def,mul_comm]
    rfl
  rw [eq,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(exacts F X).mkQ (co i),rfl⟩)

theorem natural (f : C(X,Y)) (y : H1 F Y) :
    pull k f (changeField k y) = changeField k (pull F f y) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

private theorem sumPath {x y v : X} (z : closed k X) (a : Path x y) (b : Path y v)
    (r : Path x v) (eq : (a.trans b).Homotopic r) :
    z.val a.toContinuousMap + z.val b.toContinuousMap = z.val r.toContinuousMap := by
  obtain ⟨d,l,m,n⟩ := (fill _ _ _).mp eq
  rw [← l,← m,← n]
  exact z.property d

theorem conjugate {x y : X} (z : closed k X) (a : Path x y) (b : Path y y) :
    z.val ((a.trans b).trans a.symm).toContinuousMap = z.val b.toContinuousMap := by
  have zero : z.val (Path.refl x).toContinuousMap = 0 := add_left_cancel
    ((sumPath z (Path.refl x) _ _ (.refl_trans (Path.refl x))).trans (add_zero _).symm)
  rw [← sumPath z _ _ _ (.refl _),← sumPath z a b _ (.refl _),
    add_comm (z.val a.toContinuousMap),add_assoc,sumPath z _ _ _ (.trans_symm a),zero,add_zero]

set_option maxHeartbeats 850000 in
theorem rows : Rows_Stmt := by
  intro N p _ D d e r a tube pos lt x deg Z t m reg A le F h R P base T α rot k walk
  let fromPage : C(Slice Z A h,Z.TotalSpace) := ⟨Subtype.val,continuous_subtype_val⟩
  let W := Z.proj ⁻¹' RudolphFilled.K d e a
  let incl : C(↥W,Z.TotalSpace) := ⟨Subtype.val,continuous_subtype_val⟩
  let j := (sub Z.proj le).comp (slice R.lines 0)
  have square : incl.comp j = fromPage := by
    apply ContinuousMap.ext
    intro y
    change (R.lines.product (y,0)).val = y.val
    rw [R.lines.line,R.lines.up.start]
  let D1 : C(Z.TotalSpace,Z.TotalSpace) := ⟨deck Z 1,reg.acts 1⟩
  let h1 : C(Slice Z A h,Slice Z A h) := ⟨R.act 1,(R.act 1).continuous⟩
  have sq : (pull k fromPage).comp (pull k D1) = (pull k h1).comp (pull k fromPage) := by
    rw [← square]
    exact (RudolphPageH1.image k R.lines (incl.comp (sub Z.proj le)) D1 h1
      ((AddMonoidHom.id ℤ 1 : ℤ) : ℝ) (R.split 1) 0).1
  let lift (i) := (base.trans ((P.edge i).map continuous_subtype_val)).trans base.symm
  have zero (i) : deg (walk i) = 0 := by
    obtain ⟨L,HL⟩ := RudolphPeriods.loops reg
    exact (congrArg deg (HL (lift i)).symm).trans (L (cls (lift i))).property
  obtain ⟨L,ev,time⟩ := RudolphPeriods.compare reg p
  have step := time t m.one T rot
  let toRaw : (values deg.ker p →+ ZMod p) → H1 (ZMod p) Z.TotalSpace :=
    fun f => L.symm (f.toZModLinearMap p)
  have onto : Function.Surjective toRaw := by
    intro y
    refine ⟨(L y).toAddMonoidHom,?_⟩
    exact L.symm_apply_apply y
  let test := (pull k incl) ∘ ((changeField k) ∘ toRaw)
  have testEq (f) : restriction k le R.lines 0 (test f) =
      pull k fromPage (changeField k (toRaw f)) := by
    change ((pull k j).comp (pull k incl)) _ = _
    rw [compose,square]
    rfl
  refine ⟨zero,⟨test,?_,?_,?_⟩⟩
  · obtain ⟨_,_,_,comp⟩ := RudolphCocycles.lift tube pos lt Z.proj reg.cover
    obtain ⟨φ,cφ,_⟩ := comp k
    have all : Function.Surjective (pull k incl) := by
      intro u
      obtain ⟨w,rfl⟩ := φ.surjective u
      obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
      exact ⟨Submodule.Quotient.mk z,(cφ z).symm⟩
    dsimp only [test]
    rw [Set.range_comp,Set.range_comp,Set.range_eq_univ.mpr onto,Set.image_univ,
      Submodule.span_image,span,Submodule.map_top,LinearMap.range_eq_top.mpr all]
  · intro f i
    rw [testEq]
    obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective (exacts (ZMod p) Z.TotalSpace) (toRaw f)
    rw [← hz]
    have rep : (strip m (walk i)).val = cls ((lift i).map reg.cover.continuous) := by
      change walk i - deg (walk i) • cls t = walk i
      rw [zero,zero_smul,sub_zero]
    have eq := ev z (lift i) _ rep
    have LL : L (Submodule.Quotient.mk z) = f.toZModLinearMap p :=
      (congrArg L hz).trans (L.apply_symm_apply _)
    rw [LL,AddMonoidHom.coe_toZModLinearMap] at eq
    exact congrArg (algebraMap (ZMod p) k)
      ((conjugate z base ((P.edge i).map continuous_subtype_val)).symm.trans eq.symm)
  · intro f
    let ft := f.comp T.toLinearMap.toAddMonoidHom
    have eq : toRaw ft = pull (ZMod p) D1 (toRaw f) := by
      apply L.injective
      have cmp (w : H1 (ZMod p) Z.TotalSpace) :
          L (pull (ZMod p) D1 w) = T.toLinearMap.dualMap (L w) := by
        obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
        exact step z
      rw [cmp]
      change L (L.symm _) = T.toLinearMap.dualMap (L (L.symm _))
      rw [L.apply_symm_apply,L.apply_symm_apply]
      rfl
    rw [testEq,testEq,eq,← natural]
    exact LinearMap.congr_fun sq _

end
end Frontier.RudolphHandleCharacters
