module

public import Frontier.RudolphCocycles.Statements
public import Frontier.RudolphDiskExterior.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCocycles
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphFilled
open scoped unitInterval
noncomputable section
variable {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]

def induced (k : Type) [Field k] (f : C(X,Y)) : H1 k Y →ₗ[k] H1 k X :=
  (coboundary k Y).mapQ (coboundary k X)
    { toFun := pull f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (by
      rintro z ⟨u,hu⟩
      exact ⟨u ∘ f,fun e => hu (f.comp e)⟩)

lemma comparison {f g : C(X,Y)} (H : f.Homotopy g) (z : closed k Y) :
    pull g z - pull f z ∈ coboundary k X := by
  let p (x : X) : Edge Y := ⟨fun u => H (u,x),by fun_prop⟩
  refine ⟨fun x => z.val (p x),?_⟩
  intro e
  let a : Tri Y := ⟨fun w => H (w.val.1,e w.val.2),by fun_prop⟩
  let b : Tri Y := ⟨fun w => H (w.val.2,e w.val.1),by fun_prop⟩
  have l : e12 a = g.comp e := ContinuousMap.ext fun _ => H.apply_one _
  have r : e01 b = f.comp e := ContinuousMap.ext fun _ => H.apply_zero _
  have eq := (z.property a).trans (z.property b).symm
  rw [l,r] at eq
  change z.val (p (e 0)) + z.val (g.comp e) = z.val (f.comp e) + z.val (p (e 1)) at eq
  change z.val (g.comp e) - z.val (f.comp e) = z.val (p (e 1)) - z.val (p (e 0))
  rw [add_comm (z.val (p (e 0))),add_comm (z.val (f.comp e))] at eq
  exact sub_eq_sub_iff_add_eq_add.mpr eq

lemma on_one {i : C(X,Y)} {r : C(Y,X)} (H : (ContinuousMap.id Y).Homotopic (i.comp r)) :
    (induced k r).comp (induced k i) = LinearMap.id := by
  apply LinearMap.ext
  intro c
  obtain ⟨z,rfl⟩ := (coboundary k Y).mkQ_surjective c
  exact (Submodule.Quotient.eq _).mpr (comparison H.some z)

theorem compare (k : Type) [Field k] (i : C(X,Y)) (r : C(Y,X)) (hi : ∀ x, r (i x) = x)
    (h : (ContinuousMap.id Y).Homotopic (i.comp r)) : Compare k i r := by
  have H : (ContinuousMap.id X).Homotopic (r.comp i) := by
    rw [show r.comp i = ContinuousMap.id X from ContinuousMap.ext hi]
  exact ⟨LinearEquiv.ofLinearMap (induced k i) (induced k r) (on_one H) (on_one h),
    fun _ => rfl,fun _ => rfl⟩

lemma homeo (k : Type) [Field k] (e : X ≃ₜ Y) :
    Compare k (⟨e,e.continuous⟩ : C(X,Y)) (⟨e.symm,e.symm.continuous⟩ : C(Y,X)) := by
  apply compare k _ _ e.symm_apply_apply
  rw [show (⟨e,e.continuous⟩ : C(X,Y)).comp (⟨e.symm,e.symm.continuous⟩ : C(Y,X)) = ContinuousMap.id Y from
    ContinuousMap.ext e.apply_symm_apply]

theorem product : Product_Stmt := by
  intro X Y _ _ h k _
  apply compare
  · intro x
    change (h.symm (h (x,(0:ℝ)))).1 = x
    rw [h.symm_apply_apply]
  · refine ⟨{ toFun := fun z => h ((h.symm z.2).1,(1-(z.1:ℝ)) * (h.symm z.2).2)
              continuous_toFun := by fun_prop
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro y
      simp
    · intro y
      simp

theorem lift : Lift_Stmt := by
  intro d e r a T ha lt Y _ p hp
  obtain ⟨B,start,last,fix,_⟩ := RudolphDiskExterior.retract d e r T a ha lt
  let D := p ⁻¹' K d e a
  let i : C(↥D,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  let F : C(I × Y,↥(complement d)) :=
    ⟨fun z => B (z.1,p z.2),B.continuous.comp (continuous_fst.prodMk (hp.continuous.comp continuous_snd))⟩
  have init : ∀ y, F (0,y) = p (ContinuousMap.id Y y) := fun y => start _
  let J := hp.liftHomotopy F _ init
  have proj (t : I) (y) : p (J (t,y)) = B (t,p y) :=
    congrFun (hp.liftHomotopy_lifts F _ init) (t,y)
  have endD (y) : J (1,y) ∈ D := by
    change p (J (1,y)) ∈ K d e a
    rw [proj]
    exact last _
  let q : C(Y,↥D) := ⟨fun y => ⟨J (1,y),endD _⟩,by fun_prop⟩
  have hq (y : ↥D) : q y.val = y := by
    have eq : (fun t => J (t,y.val)) = (fun _ => y.val) := by
      refine hp.eq_of_comp_eq (by fun_prop) continuous_const ?_ 0 (hp.liftHomotopy_zero F _ init _)
      exact funext fun t => (proj _ _).trans (fix t (p y.val) y.property)
    exact Subtype.ext (congrFun eq 1)
  have H : (ContinuousMap.id Y).Homotopic (i.comp q) :=
    ⟨{ toFun := J, continuous_toFun := J.continuous, map_zero_left := hp.liftHomotopy_zero F _ init,
       map_one_left := fun _ => rfl }⟩
  exact ⟨q,hq,H,fun k _ => compare k i q hq H⟩

end
end Frontier.RudolphCocycles
