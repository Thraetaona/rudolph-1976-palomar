module

public import Frontier.RudolphWinding.Statements
public import Frontier.RudolphReduction.Statements
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.Algebra.Pi

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphXPage
open Frontier.RudolphTowers Frontier.RudolphWeights Frontier.RudolphReduction
  Frontier.RudolphWinding

variable {N : ℕ} {k X Y : Type} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] (D : Forest N)

/-- Coordinates of the simple spectra, in a common splitting field. -/
abbrev Ix := (i : Fin N) × ↥(D.atoms i)
abbrev Space (k : Type) := Ix D → k

noncomputable def weight (x : Fin N → k) : Module.End k (Space D k) :=
  LinearMap.mul k _ (fun i : Ix D => x i.1)

noncomputable def time (ρ : ℕ → k) : Module.End k (Space D k) :=
  LinearMap.mul k _ (fun i : Ix D => ρ i.2.val)

/-- All central coordinates, evaluated on *pairs* of interior covectors. -/
noncomputable def cups (ω : LinearMap.BilinForm k (Space D k))
    (r : X →ₗ[k] Space D k) : (Fin N → k) →ₗ[k] (X → X → k) where
  toFun x u v := ω (r u) (weight D x (r v))
  map_add' x y := by
    funext u v
    have e : weight D (x + y) (r v) = weight D x (r v) + weight D y (r v) := by
      funext j
      change (x j.1 + y j.1)*r v j = x j.1*r v j + y j.1*r v j
      exact add_mul _ _ _
    rw [e,map_add]
    rfl
  map_smul' c x := by
    funext u v
    change ω (r u) (weight D (c • x) (r v)) = c • ω (r u) (weight D x (r v))
    have e : weight D (c • x) (r v) = c • weight D x (r v) := by
      funext j
      change (c*x j.1)*r v j = c*(x j.1*r v j)
      exact mul_assoc _ _ _
    rw [e,map_smul]

def preserves (P : Submodule k (Space D k)) (x : Fin N → k) :=
  ∀ v ∈ P, weight D x v ∈ P

/-- Frobenius permutes reciprocal eigenlines inside each node. The return
is diagonal, and the form is orthogonal between nodes. -/
structure Page (ω : LinearMap.BilinForm k (Space D k)) (r : X →ₗ[k] Space D k)
    (ρ : ℕ → k) (rev : Equiv.Perm (Ix D)) (σ : k ≃+* k) : Prop where
  nd : ω.Nondegenerate
  names : ∀ a b : Ix D, ρ a.2.val = ρ b.2.val → a.2.val = b.2.val
  inside : ∀ a, (rev a).1 = a.1
  reciprocal : ∀ a, ρ a.2.val * ρ (rev a).2.val = 1
  conjugate : ∀ a, σ (ρ a.2.val) = ρ (rev a).2.val
  fixed : ∀ v, rev.arrowCongr σ.toEquiv v ∈ LinearMap.range r ↔ v ∈ LinearMap.range r
  stable : ∀ v ∈ LinearMap.range r, time D ρ v ∈ LinearMap.range r
  symplectic : ∀ u v, ω (time D ρ u) (time D ρ v) = ω u v
  split : ∀ x u v, ω (weight D x u) v = ω u (weight D x v)
  blocks : ∀ i j, D.block i = D.block j ↔
    ∀ x, preserves D (LinearMap.range r) x → x i = x j

abbrev Cups_Stmt : Prop :=
  ∀ {n : ℕ} {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (D : Forest n) (ω : LinearMap.BilinForm K (Space D K)) (r : E →ₗ[K] Space D K),
    ω.orthogonal (LinearMap.range r) = LinearMap.range r →
    ∀ x, cups D ω r x = 0 ↔ preserves D (LinearMap.range r) x

abbrev Geometry_Stmt : Prop :=
  ∀ {n : ℕ} {K E Y : Type} [Field K] [Finite K] [AddCommGroup E] [Module K E]
    [AddCommGroup Y] [Module K Y] (D : Forest n)
    (ω : LinearMap.BilinForm K (Space D K)) (r : E →ₗ[K] Space D K)
    (pair : E →ₗ[K] Y →ₗ[K] K) (δ : Space D K →ₗ[K] Y)
    (ρ : ℕ → K) (rev : Equiv.Perm (Ix D)) (σ : K ≃+* K),
    DualSequence ω pair r δ → Page D ω r ρ rev σ →
    Multipliers D (cups D ω r) ∧ Spectrum D ω (LinearMap.range r) (rev.arrowCongr σ.toEquiv) ∧
      D.Parity

end Frontier.RudolphXPage
