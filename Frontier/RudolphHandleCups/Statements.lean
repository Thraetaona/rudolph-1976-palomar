module

public import Frontier.RudolphHandlePeriods.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHandleCups
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphHandlePeriods Frontier.RudolphPageCups Frontier.RudolphCircle
  Frontier.RudolphOriented Frontier.RudolphZHolonomy FreeAddCommGroup
variable {N : ℕ} {D : Forest N} {X : Type} [TopologicalSpace X] {x : X} {h : C(X,X)}
  {k : Type} [Field k]

def formAt (g : ℕ) (u v : Fin g × Bool → k) (i : Fin g) : k :=
  u (i,true) * v (i,false) - u (i,false) * v (i,true)

/-- A punctured polygon. The interior commutator word has opposite orientation
to the actual boundary. No cohomology classes are chosen to build the chain. -/
abbrev Polygon_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {x : X} (g : ℕ) (a b : Fin g → Path x x)
    (r : Path x x), word (List.ofFn fun i => (cls (a i),cls (b i))) = cls r →
    ∃ c : C₂ X, boundary2 c = -of r.toContinuousMap ∧
      ∀ {k : Type} [Field k] (z w : closed k X), cup z w c =
        ∑ i, (z.val (a i).toContinuousMap * w.val (b i).toContinuousMap -
          z.val (b i).toContinuousMap * w.val (a i).toContinuousMap)

def Evaluates (P : Handles D X) (c : C₂ X) : Prop :=
  ∀ {k : Type} [Field k] (z w : closed k X), cup z w c =
    ∑ i, formAt P.g (P.rows k (Submodule.Quotient.mk z))
      (P.rows k (Submodule.Quotient.mk w)) i

abbrev Cycle_Stmt : Prop :=
  ∀ {N : ℕ} {D : Forest N} {X : Type} [TopologicalSpace X] (P : Handles D X),
    P.relation → ∃ c : C₂ X, boundary2 c = 0 ∧ Evaluates P c

abbrev Pairing_Stmt : Prop :=
  ∀ {N : ℕ} {D : Forest N} {X : Type} [TopologicalSpace X] {P : Handles D X}
    {c : C₂ X}, Evaluates P c →
    ∀ {k : Type} [Field k], Function.Bijective (P.rows k) →
    ∀ (ω : LinearMap.BilinForm k (H1 k X)), reads c ω →
      ω.Nondegenerate ∧ ∀ (q : H1 k X ≃ₗ[k] Space D k),
        (∀ x v i, P.rows k (q.symm (weight D x (q v))) i = x (P.node i.1) * P.rows k v i) →
        let b := LinearMap.BilinForm.congr q ω
        (∀ x u v, b (weight D x u) v = b u (weight D x v)) ∧
        ∀ x u v, b (q u) (weight D x (q v)) =
          ∑ i, x (P.node i) * formAt P.g (P.rows k u) (P.rows k v) i

end
end Frontier.RudolphHandleCups
