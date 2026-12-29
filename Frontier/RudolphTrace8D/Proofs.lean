module

public import Frontier.RudolphTrace8D.Statements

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
namespace Frontier.RudolphTrace8D
open Frontier.RudolphTrace8A Frontier.RudolphTrace8B
variable {E : Type} [AddCommGroup E] [Module ℝ E]
open Frontier.RudolphTrace8Corners
variable {g : Ambient E} (A B C D : Face g)


def merge : (↥(tri A B C) × ↥(tri A C D)) →ₗ[ℝ] ↥(quad A B C D) where
  toFun t := ⟨(t.1.val.1+t.2.val.1,t.1.val.2.1,t.1.val.2.2+t.2.val.2.1,t.2.val.2.2),
    A.L.add_mem t.1.property.1 t.2.property.1,t.1.property.2.1,
    C.L.add_mem t.1.property.2.2.1 t.2.property.2.1,t.2.property.2.2.1,by
      dsimp only
      rw [last t.1.property.2.2.2,last t.2.property.2.2.2]
      abel⟩
  map_add' x y := by apply Subtype.ext; simp only [Prod.fst_add,Prod.snd_add,
    Submodule.coe_add,Prod.mk_add_mk,Prod.mk.injEq]; exact ⟨by abel,trivial,by abel,trivial⟩
  map_smul' a x := by apply Subtype.ext; simp [smul_add]

lemma merged (x y : ↥(tri A B C) × ↥(tri A C D)) :
    polygon A B C D (merge A B C D x) (merge A B C D y) =
      plus (area A B C) (area A C D) x y := by
  change g.b (x.1.val.1 + x.2.val.1) y.1.val.2.1 +
    g.b (x.1.val.1 + x.2.val.1 + x.1.val.2.1) (y.1.val.2.2 + y.2.val.2.1) =
    g.b x.1.val.1 y.1.val.2.1 + g.b x.2.val.1 y.2.val.2.1
  have h : g.b x.2.val.1 (y.1.val.2.1 + y.1.val.2.2) = 0 := by
    rw [last y.1.property.2.2.2,show y.1.val.2.1 + -(y.1.val.1 + y.1.val.2.1) =
      -y.1.val.1 by abel,map_neg,vanish A x.2.property.1 y.1.property.1,neg_zero]
  have j : g.b (x.1.val.1+x.1.val.2.1) (y.1.val.2.2 + y.2.val.2.1) = 0 := by
    rw [eq_neg_of_add_eq_zero_left x.1.property.2.2.2,map_neg,LinearMap.neg_apply,
      vanish C x.1.property.2.2.1 (C.L.add_mem y.1.property.2.2.1 y.2.property.2.1),neg_zero]
  simp only [map_add,LinearMap.add_apply] at h j ⊢
  linarith

lemma coiso [FiniteDimensional ℝ E] :
    Coisotropic (polygon A B C D) (merge A B C D) := by
  intro z h
  have b : z.val.2.1 ∈ g.b.orthogonal (A.L ⊓ C.L) := by
    intro u hu
    let x : tri A B C := ⟨(u,0,-u),hu.1,B.L.zero_mem,C.L.neg_mem hu.2,by simp⟩
    have c : g.b (u + 0) z.val.2.1 + g.b (u + 0 + 0) z.val.2.2.1 = 0 := h (x,0)
    rwa [add_zero,add_zero,vanish C hu.2 z.property.2.2.1,add_zero] at c
  have both : g.b.orthogonal (A.L ⊔ C.L) = A.L ⊓ C.L := by
    rw [show g.b.orthogonal (A.L ⊔ C.L) = g.b.orthogonal A.L ⊓ g.b.orthogonal C.L from
      Submodule.orthogonalBilin_sup (B:=g.b) _ _,A.self,C.self]
  have ref : g.b.IsRefl := fun x y h => (g.sym y x).trans h
  rw [← both,LinearMap.BilinForm.orthogonal_orthogonal g.nd ref] at b
  obtain ⟨a,ha,c,hc,e⟩ := Submodule.mem_sup.mp b
  let x : tri A B C := ⟨(-a,z.val.2.1,-c),A.L.neg_mem ha,z.property.2.1,C.L.neg_mem hc,
    by dsimp only;rw [← e]; abel⟩
  let y : tri A C D := ⟨(z.val.1+a,z.val.2.2.1+c,z.val.2.2.2),A.L.add_mem z.property.1 ha,
    C.L.add_mem z.property.2.2.1 hc,z.property.2.2.2.1,by
      dsimp only
      rw [last z.property.2.2.2.2,← e]
      abel⟩
  refine ⟨(x,y),?_⟩
  apply Subtype.ext
  change (-a+(z.val.1+a),z.val.2.1,-c+(z.val.2.2.1+c),z.val.2.2.2) = _
  rw [show -a+(z.val.1+a) = z.val.1 by abel,show -c+(z.val.2.2.1+c) = z.val.2.2.1 by abel]

theorem divide : Divide_Stmt := by
  intro E _ _ _ g A B C D
  apply descent (realization (quadrangle A B C D))
    (RudolphTrace8A.add (realization (triangle A B C)) (realization (triangle A C D)))
    (merge A B C D) _ (merged A B C D) (coiso A B C D)
  intro x
  apply Subtype.ext
  change (g.u (x.1.val.1 + x.2.val.1),g.u x.1.val.2.1,g.u (x.1.val.2.2 + x.2.val.2.1),
    g.u x.2.val.2.2) = _
  rw [map_add,map_add]
  rfl

def triShift : ↥(tri A B C) →ₗ[ℝ] ↥(tri B C A) where
  toFun x := ⟨(x.val.2.1,x.val.2.2,x.val.1),x.property.2.1,x.property.2.2.1,x.property.1,
    by dsimp only; rw [last x.property.2.2.2]; abel⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def quadShift : ↥(quad A B C D) →ₗ[ℝ] ↥(quad B C D A) where
  toFun x := ⟨(x.val.2.1,x.val.2.2.1,x.val.2.2.2,x.val.1),x.property.2.1,x.property.2.2.1,
    x.property.2.2.2.1,x.property.1,by dsimp only; rw [last x.property.2.2.2.2]; abel⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cycle : Cycle_Stmt := by
  intro E _ _ _ g A B C D
  constructor
  · symm
    refine descent (realization (triangle B C A)) (realization (triangle A B C))
      (triShift A B C) (fun _ => rfl) ?_ (fun z _ =>
        ⟨triShift C A B (triShift B C A z),rfl⟩)
    intro x y
    change g.b x.val.2.1 y.val.2.2 = g.b x.val.1 y.val.2.1
    rw [last y.property.2.2.2,map_neg,map_add,vanish B x.property.2.1 y.property.2.1,add_zero,
      g.sym x.val.2.1 y.val.1]
    exact ((triangle A B C).skew x y).symm
  symm
  refine descent (realization (quadrangle B C D A)) (realization (quadrangle A B C D))
    (quadShift A B C D) (fun _ => rfl) ?_ (fun z _ =>
      ⟨quadShift D A B C (quadShift C D A B (quadShift B C D A z)),rfl⟩)
  intro x y
  change g.b x.val.2.1 y.val.2.2.1 + g.b (x.val.2.1 + x.val.2.2.1) y.val.2.2.2 =
    g.b x.val.1 y.val.2.1 + g.b (x.val.1+x.val.2.1) y.val.2.2.1
  have q : g.b (x.val.1 + x.val.2.1 + x.val.2.2.1) y.val.2.2.2 = 0 := by
    rw [eq_neg_of_add_eq_zero_left x.property.2.2.2.2,map_neg,LinearMap.neg_apply,
      vanish D x.property.2.2.2.1 y.property.2.2.2.1,neg_zero]
  rw [last y.property.2.2.2.2] at q ⊢
  simp only [map_add,map_neg,LinearMap.add_apply,vanish A x.property.1 y.property.1] at q ⊢
  linarith

theorem cocycle : Cocycle_Stmt := by
  intro E _ _ _ g A B C D
  rw [← divide A B C D,(cycle A B C D).2,divide B C D A,(cycle A B D C).1,add_comm]

end Frontier.RudolphTrace8D
end
