module

public import Frontier.RudolphReduce5.Statements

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

namespace Frontier.RudolphReduce5

open Frontier.RudolphRealCut Frontier.RudolphReduction
variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem reduce : Reduce_Stmt := by
  intro V _ _ _ b t L J nd skew lag iso isom inv stable
  have refl : b.IsRefl := by
    intro x y h
    exact (skew y x).trans (by rw [h,neg_zero])
  have keep (x) (hx : x ∈ b.orthogonal J) : t x ∈ b.orthogonal J := by
    intro y hy
    obtain ⟨z,rfl⟩ := t.surjective y
    exact (isom z x).trans (hx _ ((inv z).mp hy))
  let O := b.orthogonal J
  let K := cuts b J
  let q := projection b J
  let d := K.liftQ (b.restrict O) (by
    intro x hx
    exact LinearMap.ext (fun y => y.property x.val hx))
  have ker (x) : K ≤ LinearMap.ker (d x) := by
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    intro w hw
    exact refl _ _ (z.property w.val hw)
  let ω : LinearMap.BilinForm ℝ (Page b J) := {
    toFun := fun x => K.liftQ (d x) (ker x)
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro z
      obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
      change d (x+y) w = d x w + d y w
      rw [map_add,LinearMap.add_apply]
    map_smul' := by
      intro c x
      apply LinearMap.ext
      intro z
      obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
      change d (c • x) w = c • d x w
      rw [map_smul,LinearMap.smul_apply] }
  let t' := t.toLinearMap.restrict (p := O) (q := O) keep
  let U := K.mapQ K t' (by intro x hx; exact (inv x.val).mpr hx)
  have cap (x y : O) : ω (q x) (q y) = b x.val y.val := rfl
  have onto : Function.Surjective q := Submodule.mkQ_surjective _
  have skew' (x y) : ω x y = -ω y x := by
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    exact skew u.val v.val
  have motion (x y : O) (h : t x.val = y.val) : U (q x) = q y :=
    congrArg q (show t' x = y from Subtype.ext h)
  have right (x) (hx : ∀ y, ω y x = 0) : x = 0 := by
    obtain ⟨z,rfl⟩ := onto x
    apply (Submodule.Quotient.mk_eq_zero K).mpr
    change z.val ∈ J
    apply (LinearMap.BilinForm.orthogonal_orthogonal nd refl J).le
    exact fun y hy => hx (q ⟨y,hy⟩)
  refine ⟨ω,U,⟨cap,motion⟩,⟨?_,right⟩,skew',?_,⟨J,iso,inv,q,onto,cap,motion⟩,rfl,?_⟩
  · intro x hx
    apply right
    intro y
    rw [skew',hx,neg_zero]
  · intro x y
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    exact isom u.val v.val
  obtain ⟨_,le,e,stable'⟩ := RudolphReduction.cut b L J t nd refl lag iso isom inv stable
  let D := reduced b L J
  let A := (D.comap O.subtype).map q
  have read (x : O) : q x ∈ ω.orthogonal A ↔ x.val ∈ D := by
    constructor
    · intro h
      rw [show D = b.orthogonal D from e.symm]
      intro y hy
      let z : O := ⟨y,le hy⟩
      exact h (q z) ⟨z,hy,rfl⟩
    intro h y hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact (show x.val ∈ b.orthogonal D from e.symm ▸ h) z.val hz
  have eq : ω.orthogonal A = A := by
    ext y
    constructor
    · obtain ⟨x,rfl⟩ := onto y
      exact fun h => ⟨x,(read x).mp h,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact (read x).mpr hx
  refine ⟨A,eq,?_,fun x => by rw [← eq]; exact read x⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨t' x,stable' x.val hx,rfl⟩

theorem order : Order_Stmt := by
  intro V _ _ b J t ω U h keep m
  have step (x : b.orthogonal J) (n : ℕ) :
      ∃ y : b.orthogonal J, (t^n) x.val = y.val ∧ (U^n) (projection b J x) = projection b J y := by
    induction n with
    | zero => exact ⟨x,by rw [pow_zero]; rfl,by rw [pow_zero]; rfl⟩
    | succ n ih =>
      obtain ⟨y,hy,eq⟩ := ih
      refine ⟨⟨t y.val,keep _ y.property⟩,?_,?_⟩
      · rw [pow_succ',Module.End.mul_apply,hy]
      · rw [pow_succ',Module.End.mul_apply,eq]
        exact h.2 y _ rfl
  constructor
  · intro hu x hx
    let u : b.orthogonal J := ⟨x,hx⟩
    obtain ⟨y,hy,eq⟩ := step u m
    rw [hu,Module.End.one_apply] at eq
    change (t^m) u.val - u.val ∈ J
    rw [hy]
    apply (Submodule.Quotient.mk_eq_zero (cuts b J) (x := y-u)).mp
    change projection b J (y-u) = 0
    rw [map_sub,eq,sub_self]
  intro ht
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (cuts b J) z
  obtain ⟨y,hy,eq⟩ := step x m
  have h' := ht x.val x.property
  rw [hy] at h'
  have hz : projection b J (y-x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h'
  rw [map_sub,sub_eq_zero] at hz
  exact eq.trans hz

end Frontier.RudolphReduce5
end
