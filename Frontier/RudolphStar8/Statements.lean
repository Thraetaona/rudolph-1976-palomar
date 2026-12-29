module

public import Frontier.RudolphGluing8.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphStar8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphGluing8
variable {ι : Type} {A B u : Equiv.Perm ι} {p n : ι → Tri X}

def Along (U V : Set X) (a : X → ι) (i : ι) (e : Edge X) :=
  ∃ d : Tri X, e02 d = e ∧ InSet U (e01 d) ∧ InSet V (e12 d) ∧
    a (e01 d 1) = i ∧ e 0 ∉ V ∧ e 1 ∉ U

def Constant (U V : Set X) (a : X → ι) :=
  ∀ e : Edge X, InSet U e → InSet V e → a (e 1) = a (e 0)

/-- The three unions of open stars. The labels on each double overlap
are constant on paths. The triple overlaps are indexed by the two
colours of triangles. Only incidences and edge locations are inputs. -/
structure Stars (A B : Equiv.Perm ι) (p : ι → Tri X) where
  U : Set X
  V : Set X
  W : Set X
  ou : IsOpen U
  ov : IsOpen V
  ow : IsOpen W
  cover : U ∪ V ∪ W = univ
  a : X → ι
  b : X → ι
  c : X → ι
  ab : Constant U V a
  bc : Constant V W b
  ac : Constant U W c
  triple : ∀ x, x ∈ U → x ∈ V → x ∈ W →
    (b x = a x ∧ c x = a x) ∨ (b x = A.symm (a x) ∧ c x = (A*B).symm (a x))
  first : ∀ i, Along U V a i (e01 (p i))
  second : ∀ i, Along V W b i (e12 (p i))
  third : ∀ i, Along U W c i (e02 (p i))
  vertex : ∀ i, e12 (p i) 0 ∉ U ∧ e02 (p i) 1 ∉ V

def Both (A B : Equiv.Perm ι) (p n : ι → Tri X) :=
  ∀ i, e01 (n i) = e01 (p i) ∧ e12 (n i) = e12 (p (A.symm i)) ∧
    e02 (n i) = e02 (p ((A*B).symm i))

def rot (A : Equiv.Perm ι) (x : ι → ℝ) (i : ι) := x (A.symm i)

abbrev Rows (ι : Type) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

def ev (p : ι → Tri X) : closed ℝ X →ₗ[ℝ] Rows ι where
  toFun z := (fun i => z.val (e01 (p i)),fun i => z.val (e12 (p i)),fun i => -z.val (e02 (p i)))
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by ext <;> simp

abbrev Rows_Stmt : Prop :=
  ∀ {X ι : Type} [TopologicalSpace X] {A B : Equiv.Perm ι} {p n : ι → Tri X},
    Stars A B p → Both A B p n → ∀ x y z,
    (x,y,z) ∈ LinearMap.range (ev p) ↔
      x + y + z = 0 ∧ x + rot A y + rot (A*B) z = 0

abbrev Lift_Stmt : Prop :=
  ∀ {X ι : Type} [TopologicalSpace X] {A B : Equiv.Perm ι} {p : ι → Tri X},
    Stars A B p → ∀ x y z, x + y + z = 0 → x + rot A y + rot (A*B) z = 0 →
    ∃ t : closed ℝ X, ev p t = (x,y,z)

end Frontier.RudolphStar8
end
