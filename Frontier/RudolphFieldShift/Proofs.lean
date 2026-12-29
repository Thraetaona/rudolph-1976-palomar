module

public import Frontier.RudolphFieldShift.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFieldShift
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphShiftHomology
  Frontier.RudolphCochainEnds Frontier.RudolphCochainCover Frontier.RudolphCircle
  FreeAddCommGroup
open scoped Classical unitInterval
noncomputable section
variable {X D k : Type} [TopologicalSpace X] [TopologicalSpace D] [Field k]

abbrev Basis (X D : Type) [TopologicalSpace X] [TopologicalSpace D] :=
  RudolphCochainCover.Rel (∅ : Set X) D

theorem factors {V U : Type} [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    (b : V →ₗ[k] U) (f : V →ₗ[k] k) (h : ∀ c, b c = 0 → f c = 0) :
    ∃ g : U →ₗ[k] k, f = g.comp b := by
  obtain ⟨s,hs⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  obtain ⟨g,hg⟩ := (f.comp s).exists_extend
  refine ⟨g,LinearMap.ext fun c => ?_⟩
  have eq : b (s (b.rangeRestrict c)) = b c :=
    congrArg Subtype.val (LinearMap.ext_iff.mp hs (b.rangeRestrict c))
  have t := h (c - s (b.rangeRestrict c)) (by rw [map_sub,eq,sub_self])
  rw [map_sub,sub_eq_zero] at t
  exact t.trans (LinearMap.ext_iff.mp hg (b.rangeRestrict c)).symm

def restrict (f : Cochains k (Basis X D)) : FreeAddCommGroup C(D,X) →+ k :=
  lift fun e => f (gen k ∅ e)

def extend (k : Type) [Field k] (g : FreeAddCommGroup C(D,X) →+ k) :
    Cochains k (Basis X D) :=
  Finsupp.llift k k k _ fun e => g (of e.val)

theorem extend_gen (w : D) (g : FreeAddCommGroup C(D,X) →+ k) (u : C(D,X)) :
    extend k g (gen k ∅ u) = g (of u) := by
  have h : ¬∀ t, u t ∈ (∅ : Set X) := fun f => f w
  rw [gen,dite_eq_right h]
  simp [extend]

theorem ext_gen (f g : Cochains k (Basis X D))
    (h : ∀ e : C(D,X), f (gen k ∅ e) = g (gen k ∅ e)) : f = g := by
  apply LinearMap.ext
  intro c
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | single a x =>
    have hv := h a.val
    rw [gen,dite_eq_right a.property] at hv
    have eq : Finsupp.single a x = x • Finsupp.single a (1:k) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [eq,map_smul,map_smul,hv]

theorem face₂ (k : Type) [Field k] (a : Tri X) : rel2 k ∅ (gen k ∅ a) =
    gen k ∅ (e01 a) + gen k ∅ (e12 a) - gen k ∅ (e02 a) := by
  have ha : ¬∀ t, a t ∈ (∅ : Set X) := fun h => h RudolphSmall.v₀
  rw [gen,dite_eq_right ha]
  simp [rel2]

theorem face₃ (k : Type) [Field k] (a : Tet X) : rel3 k ∅ (gen k ∅ a) =
    gen k ∅ (f0 a) - gen k ∅ (f1 a) + gen k ∅ (f2 a) - gen k ∅ (f3 a) := by
  have ha : ¬∀ t, a t ∈ (∅ : Set X) := fun h => h ⟨(0,0,0),le_rfl,le_rfl⟩
  rw [gen,dite_eq_right ha]
  simp [rel3]

variable {x : X} {deg : Travel x →+ ℤ} {Z : FiberBundleCore X X ℤ}

theorem act_gen (R : Regular deg Z) (a : Tri Z.TotalSpace) :
    act k R (gen k ∅ a) = gen k ∅ ((translation R).comp a) := by
  have ha : ¬∀ t, a t ∈ (∅ : Set Z.TotalSpace) := fun h => h RudolphSmall.v₀
  have hb : ¬∀ t, ((translation R).comp a) t ∈ (∅ : Set Z.TotalSpace) :=
    fun h => h RudolphSmall.v₀
  rw [gen,dite_eq_right ha,gen,dite_eq_right hb,act,push,Finsupp.domLCongr_single]
  rfl

theorem exact_field [PathConnectedSpace X] (t : Path x x) (H : Integral t)
    (ht : deg (cls t) = 1) (R : Regular deg Z)
    (f : Cochains k (Basis Z.TotalSpace Δ2)) (hf : ∀ w, f (rel3 k ∅ w) = 0)
    (h : ∀ c, rel2 k ∅ c = 0 → f (act k R c - c) = 0) :
    ∃ g : Cochains k (Basis Z.TotalSpace I), f = g.comp (rel2 k ∅) := by
  obtain ⟨q,hq⟩ := factors (rel2 k ∅) (f.comp ((act k R).toLinearMap - LinearMap.id)) h
  have hc : (restrict f).comp boundary3 = 0 := by
    apply lift_ext
    intro u
    have e := hf (gen k ∅ u)
    rw [face₃,map_sub,map_add,map_sub] at e
    simpa only [restrict,boundary3,AddMonoidHom.comp_apply,lift_apply_of,map_sub,map_add,
      AddMonoidHom.zero_apply] using e
  have hx : (restrict f).comp (push₂ (translation R)) - restrict f =
      (restrict q).comp boundary2 := by
    apply lift_ext
    intro u
    have e := LinearMap.ext_iff.mp hq (gen k ∅ u)
    change f (act k R (gen k ∅ u) - gen k ∅ u) = q (rel2 k ∅ (gen k ∅ u)) at e
    rw [act_gen,map_sub,face₂,map_sub,map_add] at e
    change restrict f (of ((translation R).comp u)) - restrict f (of u) =
      restrict q (boundary2 (of u))
    simp only [restrict,boundary2,lift_apply_of,map_sub,map_add]
    exact e
  obtain ⟨g,hg⟩ := (RudolphShiftCoefficients.coefficients t H deg ht Z R k).2
    (restrict f) (restrict q) (DFunLike.congr_fun hc) (DFunLike.congr_fun hx)
  refine ⟨extend k g,ext_gen _ _ fun u => ?_⟩
  have e := hg (of u)
  simp only [restrict,boundary2,lift_apply_of,map_sub,map_add] at e
  rw [LinearMap.comp_apply,face₂,map_sub,map_add,extend_gen 0,extend_gen 0,extend_gen 0]
  exact e

theorem field : Field_Stmt := by
  intro X _ _ x t H deg ht Z R k _ c hc
  let b := rel2 k (∅ : Set Z.TotalSpace)
  let p := rel3 k (∅ : Set Z.TotalSpace)
  let D := (act k R).toLinearMap - LinearMap.id
  let S := (LinearMap.ker b).map D ⊔ LinearMap.range p
  have hc' : c ∈ S := by
    by_contra h
    obtain ⟨f,hf,hS⟩ := Submodule.exists_le_ker_of_notMem h
    obtain ⟨g,hg⟩ := exact_field t H ht R f
      (fun w => hS (Submodule.mem_sup_right (LinearMap.mem_range_self p w)))
      (fun v hv => hS (Submodule.mem_sup_left (show D v ∈ (LinearMap.ker b).map D from ⟨v,hv,rfl⟩)))
    exact hf (by rw [hg,LinearMap.comp_apply,hc,map_zero])
  obtain ⟨_,⟨v,hv,rfl⟩,_,⟨y,rfl⟩,eq⟩ := Submodule.mem_sup.mp hc'
  exact ⟨v,y,hv,eq_sub_of_add_eq eq⟩

end
end Frontier.RudolphFieldShift
