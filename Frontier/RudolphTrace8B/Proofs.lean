module

public import Frontier.RudolphTrace8B.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3800000
noncomputable section
open Frontier.RudolphXHodge Frontier.RudolphHandles5Metric Module Function
open scoped Classical
namespace Frontier.RudolphTrace8B
open Frontier.RudolphTrace8A
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {ω : LinearMap.BilinForm ℝ E} {η : LinearMap.BilinForm ℝ F}
  {u : End ℝ E} {v : End ℝ F} {r s : ℝ}


lemma metabolic (h : Reads ω u r) (t : F →ₗ[ℝ] E)
    (stable : ∀ x, ∃ y, u (t x) = t y)
    (iso : ∀ x y, ω (t x) (t y) = 0)
    (full : ∀ z, (∀ x, ω (t x) z = 0) → ∃ y, ∀ w, ω w (t y) = ω w z) :
    r = 0 := by
  obtain ⟨A,iA,mA,fA,a,g,p,I,ps,an,i,pa,pg,rfl⟩ := h
  apply hodge a I g (LinearMap.range (p ∘ₗ t)) an i
  · ext z
    constructor
    · obtain ⟨z,rfl⟩ := ps z
      intro hz
      obtain ⟨y,e⟩ := full z (fun x => (pa _ _).symm.trans (hz _ ⟨x,rfl⟩))
      refine ⟨y,?_⟩
      change p (t y) = p z
      apply sub_eq_zero.mp
      apply an.2
      intro w
      obtain ⟨w,rfl⟩ := ps w
      rw [map_sub,pa,pa,e,sub_self]
    rintro ⟨y,rfl⟩ _ ⟨x,rfl⟩
    exact (pa _ _).trans (iso _ _)
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := stable x
  exact ⟨y,((pg _).trans (congrArg p hy)).symm⟩

theorem descent : Descent_Stmt := by
  intro E F _ _ _ _ ω η u v r s h k t commute form onto
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  apply metabolic (RudolphTrace8A.add h (RudolphTrace8A.neg k)) (t.prod LinearMap.id)
  · exact fun x => ⟨v x,Prod.ext (commute x) rfl⟩
  · intro x y
    change ω (t x) (t y) + -(η x y) = 0
    rw [form,add_neg_cancel]
  rintro ⟨x,y⟩ hy
  obtain ⟨z,eq⟩ := onto (x - t y) (by
    intro a
    have c : ω (t a) x + -η a y = 0 := hy a
    rw [map_sub,form,sub_eq_add_neg]
    exact c)
  refine ⟨z+y,?_⟩
  rintro ⟨a,b⟩
  change ω a (t (z+y)) + -(η b (z+y)) = ω a x + -(η b y)
  have nz : η b z = 0 := by
    rw [← form,eq,map_sub,sub_eq_add_neg]
    rw [form]
    exact hy b
  rw [map_add,eq,sub_add_cancel,map_add,nz,zero_add]

theorem unique : Unique_Stmt := by
  intro E _ _ ω u r s h k
  exact descent h k LinearMap.id (fun _ => rfl) (fun _ _ => rfl) (fun z _ => ⟨z,rfl⟩)

theorem realization : Realization_Stmt := by
  intro E _ _ _ ω u h
  have e := existence h
  rw [character,dite_eq_left e]
  exact e.choose_spec

end Frontier.RudolphTrace8B
end
