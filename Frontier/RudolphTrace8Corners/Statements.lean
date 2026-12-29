module

public import Frontier.RudolphTrace8B.Proofs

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
namespace Frontier.RudolphTrace8Corners
open Frontier.RudolphTrace8A Frontier.RudolphTrace8B
variable {E : Type} [AddCommGroup E] [Module ℝ E]


structure Ambient (E : Type) [AddCommGroup E] [Module ℝ E] where
  b : LinearMap.BilinForm ℝ E
  sym : ∀ x y, b x y = b y x
  nd : b.Nondegenerate
  u : End ℝ E
  iso : ∀ x y, b (u x) (u y) = b x y
  period : ∃ n : ℕ, 0 < n ∧ u^n = 1

structure Face (g : Ambient E) where
  L : Submodule ℝ E
  self : g.b.orthogonal L = L
  stable : ∀ x ∈ L, g.u x ∈ L

variable {g : Ambient E} (A B C D : Face g)

def tri : Submodule ℝ (E × E × E) where
  carrier := {x | x.1 ∈ A.L ∧ x.2.1 ∈ B.L ∧ x.2.2 ∈ C.L ∧ x.1 + x.2.1 + x.2.2 = 0}
  zero_mem' := ⟨A.L.zero_mem,B.L.zero_mem,C.L.zero_mem,by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨A.L.add_mem hx.1 hy.1,B.L.add_mem hx.2.1 hy.2.1,C.L.add_mem hx.2.2.1 hy.2.2.1,?_⟩
    simp only [Prod.fst_add,Prod.snd_add]
    trans (x.1 + x.2.1 + x.2.2) + (y.1 + y.2.1 + y.2.2)
    · abel
    rw [hx.2.2.2,hy.2.2.2,zero_add]
  smul_mem' := by
    intro a x hx
    refine ⟨A.L.smul_mem a hx.1,B.L.smul_mem a hx.2.1,C.L.smul_mem a hx.2.2.1,?_⟩
    simp only [Prod.smul_fst,Prod.smul_snd,← smul_add,hx.2.2.2,smul_zero]

def quad : Submodule ℝ (E × E × E × E) where
  carrier := {x | x.1 ∈ A.L ∧ x.2.1 ∈ B.L ∧ x.2.2.1 ∈ C.L ∧ x.2.2.2 ∈ D.L ∧
    x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = 0}
  zero_mem' := ⟨A.L.zero_mem,B.L.zero_mem,C.L.zero_mem,D.L.zero_mem,by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨A.L.add_mem hx.1 hy.1,B.L.add_mem hx.2.1 hy.2.1,C.L.add_mem hx.2.2.1 hy.2.2.1,
      D.L.add_mem hx.2.2.2.1 hy.2.2.2.1,?_⟩
    simp only [Prod.fst_add,Prod.snd_add]
    trans (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) + (y.1 + y.2.1 + y.2.2.1 + y.2.2.2)
    · abel
    rw [hx.2.2.2.2,hy.2.2.2.2,zero_add]
  smul_mem' := by
    intro a x hx
    refine ⟨A.L.smul_mem a hx.1,B.L.smul_mem a hx.2.1,C.L.smul_mem a hx.2.2.1,
      D.L.smul_mem a hx.2.2.2.1,?_⟩
    simp only [Prod.smul_fst,Prod.smul_snd,← smul_add,hx.2.2.2.2,smul_zero]

def turn : End ℝ ↥(tri A B C) where
  toFun x := ⟨(g.u x.val.1,g.u x.val.2.1,g.u x.val.2.2),A.stable _ x.property.1,
    B.stable _ x.property.2.1,C.stable _ x.property.2.2.1,
    by simp only [← map_add,x.property.2.2.2,map_zero]⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

def step : End ℝ ↥(quad A B C D) where
  toFun x := ⟨(g.u x.val.1,g.u x.val.2.1,g.u x.val.2.2.1,g.u x.val.2.2.2),
    A.stable _ x.property.1,B.stable _ x.property.2.1,C.stable _ x.property.2.2.1,
    D.stable _ x.property.2.2.2.1,by simp only [← map_add,x.property.2.2.2.2,map_zero]⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

def area : LinearMap.BilinForm ℝ ↥(tri A B C) :=
  LinearMap.mk₂ ℝ (fun x y => g.b x.val.1 y.val.2.1)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def polygon : LinearMap.BilinForm ℝ ↥(quad A B C D) :=
  LinearMap.mk₂ ℝ (fun x y => g.b x.val.1 y.val.2.1 +
    g.b (x.val.1 + x.val.2.1) y.val.2.2.1)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

def index := character (area A B C) (turn A B C)
def square := character (polygon A B C D) (step A B C D)

abbrev Triangle_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {g : Ambient E} (A B C : Face g),
    Action (area A B C) (turn A B C)

abbrev Quadrangle_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {g : Ambient E} (A B C D : Face g),
    Action (polygon A B C D) (step A B C D)

end Frontier.RudolphTrace8Corners
end
