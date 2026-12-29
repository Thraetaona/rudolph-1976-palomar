module

public import Frontier.RudolphPageH1.Statements
public import Frontier.RudolphFlight.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPageH1
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSingular
open scoped unitInterval
noncomputable section

variable (k : Type) [Field k] {X Y V : Type} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace V]

theorem compare : Compare_Stmt := by
  intro Y _
  exact ⟨rfl,fun _ _ => rfl⟩

theorem prism {f g : C(X,Y)} (H : f.Homotopy g) (z : closed k Y) :
    pre k g z - pre k f z ∈ exacts k X := by
  let v (x : X) : Edge Y := ⟨fun t => H (t,x),by fun_prop⟩
  refine ⟨fun x => z.val (v x),?_⟩
  intro e
  let a : Tri Y := ⟨fun t => H (t.val.1,e t.val.2),by fun_prop⟩
  let b : Tri Y := ⟨fun t => H (t.val.2,e t.val.1),by fun_prop⟩
  have ha : e12 a = g.comp e := ContinuousMap.ext (fun t => H.apply_one (e t))
  have hb : e01 b = f.comp e := ContinuousMap.ext (fun t => H.apply_zero (e t))
  have eq := (z.property a).trans (z.property b).symm
  rw [ha,hb] at eq
  change z.val (v (e 0)) + z.val (g.comp e) = z.val (f.comp e) + z.val (v (e 1)) at eq
  change z.val (g.comp e) - z.val (f.comp e) = z.val (v (e 1)) - z.val (v (e 0))
  rw [← sub_eq_zero,show z.val (g.comp e) - z.val (f.comp e) - (z.val (v (e 1)) - z.val (v (e 0))) = z.val (v (e 0)) + z.val (g.comp e) -
    (z.val (f.comp e) + z.val (v (e 1))) from by abel,eq,sub_self]

theorem homotopy {f g : C(X,Y)} (H : f.Homotopy g) : pull k f = pull k g := by
  apply LinearMap.ext
  intro w
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact ((Submodule.Quotient.eq (exacts k X)).mpr (prism k H z)).symm

theorem compose (f : C(X,Y)) (g : C(Y,V)) :
    (pull k f).comp (pull k g) = pull k (g.comp f) := by
  apply LinearMap.ext
  intro w
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rfl

theorem identity : pull k (ContinuousMap.id X) = LinearMap.id := by
  apply LinearMap.ext
  intro w
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rfl

variable {A : Set X} {F : Motion ↥A} {p : Y → X} {h : Y → ℝ}

def slab (L : Lines F p h) (s t : ℝ) : (slice L s).Homotopy (slice L t) where
  toFun z := L.product (z.2,s + z.1.val * (t-s))
  continuous_toFun := by fun_prop
  map_zero_left := by intro x; simp [slice]
  map_one_left := by intro x; simp [slice]

theorem iso : Iso_Stmt := by
  intro k _ X Y _ _ A F p h L
  let π : C(↥(p ⁻¹' A),↥(level p A h)) := ⟨fun y => (L.product.symm y).1,by fun_prop⟩
  let i := slice L 0
  have left : (pull k i).comp (pull k π) = LinearMap.id := by
    have eq : π.comp i = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro y
      exact congrArg Prod.fst (L.product.symm_apply_apply (y,0))
    rw [compose,eq,identity]
  let H : (i.comp π).Homotopy (ContinuousMap.id _) := {
    toFun z := L.product ((L.product.symm z.2).1,z.1.val * (L.product.symm z.2).2)
    continuous_toFun := by fun_prop
    map_zero_left := by intro x; simp [i,slice,π]
    map_one_left := by intro x; simp }
  have right : (pull k π).comp (pull k i) = LinearMap.id := by
    rw [compose,homotopy k H,identity]
  exact ⟨LinearEquiv.ofLinearMap _ _ left right,fun v => homotopy k (slab L 0 v)⟩

theorem image : Image_Stmt := by
  intro k _ X Y V _ _ _ A F p h L i d b c eq t r
  have act : r.comp (pull k d) = (pull k b).comp r := by
    have square : d.comp (i.comp (slice L t)) = (i.comp (slice L (t-c))).comp b :=
      ContinuousMap.ext (fun y => eq y t)
    unfold r
    rw [compose,square,← compose,← compose,homotopy k (slab L (t-c) t),compose k (slice L t)]
  refine ⟨act,?_⟩
  rintro _ ⟨y,rfl⟩
  exact ⟨pull k d y,LinearMap.congr_fun act y⟩

end
end Frontier.RudolphPageH1
