module

public import Frontier.RudolphHandleCharacters.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHandleAverage
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphHandleCharacters
  Frontier.RudolphWedge Frontier.RudolphWeights
variable {N g p M s : ℕ} [Fact p.Prime] {D : Forest N}
  {E V U k : Type} [Field k] [Algebra (ZMod p) k] [AddCommGroup E] [Module (ZMod p) E]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  {T : E ≃ₗ[ZMod p] E} {A : Fin g × Bool → E}
  {r : U →ₗ[k] V} {op : V →ₗ[k] V} {rows : V →ₗ[k] (Fin g × Bool → k)}

/-- Total central coordinate before dividing by the number of copies.
No information about the order of the handles within a copy is used here. -/
def mass (D : Forest N) (node : Fin g → Fin N) (T : E ≃ₗ[ZMod p] E) (M s : ℕ)
    (A : Fin g × Bool → E) (i : Fin N) : Form E p :=
  ∑ j, if D.Below i (node j) then avg T M s (A (j,true)) (A (j,false)) else 0

/-- Prime characters are evaluated on the geometric restriction in the
extension field. The average cancels on a whole subtree even if it does
not cancel on a single handle. -/
abbrev Mass_Stmt : Prop :=
  ∀ {N g p M s : ℕ} [Fact p.Prime] {D : Forest N}
    {E V U k : Type} [Field k] [Algebra (ZMod p) k] [AddCommGroup E] [Module (ZMod p) E]
    [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    {T : E ≃ₗ[ZMod p] E} {A : Fin g × Bool → E}
    {r : U →ₗ[k] V} {op : V →ₗ[k] V} {rows : V →ₗ[k] (Fin g × Bool → k)}
    (H : ReadsRows T A r op rows) (node : Fin g → Fin N)
    (q : V ≃ₗ[k] Space D k) (b : LinearMap.BilinForm k (Space D k))
    (ρ : ℕ → k),
    (s : ZMod p) ≠ 0 →
    (∀ v, q (op v) = time D ρ (q v)) →
    (∀ u v, b (q (op u)) (q (op v)) = b (q u) (q v)) →
    (∀ x u v, b (q u) (weight D x (q v)) =
      ∑ j, x (node j) * formAt g (rows u) (rows v) j) →
    let f := cups D b (q.toLinearMap.comp r)
    ∀ i χ ξ, algebraMap (ZMod p) k (mass D node T M s A i χ ξ) =
      label D f i (H.test χ) (H.test ξ)

/-- All prime-field linear relations among the forms are reflected and
preserved after extension. -/
abbrev Detect_Stmt : Prop :=
  ∀ {N p : ℕ} [Fact p.Prime] {D : Forest N}
    {E U k : Type} [Field k] [Algebra (ZMod p) k] [AddCommGroup E]
    [AddCommGroup U] [Module k U]
    (test : (E →+ ZMod p) → U) (b : LinearMap.BilinForm k (Space D k))
    (r : U →ₗ[k] Space D k) (m : Fin N → Form E p),
    Submodule.span k (Set.range test) = ⊤ →
    (∀ i χ ξ, algebraMap (ZMod p) k (m i χ ξ) =
      label D (cups D b r) i (test χ) (test ξ)) →
    ∀ x : Fin N → ZMod p, (∑ i, x i • m i) = 0 ↔
      (∑ i, (algebraMap (ZMod p) k (x i)) • label D (cups D b r) i) = 0

end
end Frontier.RudolphHandleAverage
