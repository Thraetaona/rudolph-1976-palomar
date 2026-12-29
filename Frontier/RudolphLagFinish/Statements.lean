module

public import Frontier.RudolphSmoothSigned.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open scoped Classical
namespace Frontier.RudolphLagFinish
open Frontier.RudolphSmooth Frontier.RudolphFinish Frontier.RudolphTrace
  Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots Frontier.RudolphXPage
  Frontier.RudolphSmoothForest Frontier.RudolphYLine Frontier.RudolphSmoothSigned
  Frontier.RudolphReduction Frontier.RudolphZSurface

variable {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}

/-- The finite-field step uses only self-annihilation on the geometric
restriction image. The real trace bridge remains at a least defect. -/
def Close (G : Diagram K idx pos) (a : Fin n → ℤ) (ℓ : ℕ) [Fact ℓ.Prime]
    (ζ : GaloisField ℓ 2) (rev : Equiv.Perm (Ix G.D)) : Prop :=
  let k := GaloisField ℓ 2
  ∀ {X : Type} [AddCommGroup X] [Module k X]
    (ω : LinearMap.BilinForm k (Space G.D k)) (f : X →ₗ[k] Space G.D k),
    ω.orthogonal (LinearMap.range f) = LinearMap.range f →
    ω.Nondegenerate →
    (∀ v, rev.arrowCongr (frobeniusEquiv k ℓ).toEquiv v ∈ LinearMap.range f ↔
      v ∈ LinearMap.range f) →
    (∀ v ∈ LinearMap.range f, time G.D (fun a => ζ ^ a) v ∈ LinearMap.range f) →
    (∀ u v, ω (time G.D (fun a => ζ ^ a) u) (time G.D (fun a => ζ ^ a) v) = ω u v) →
    (∀ x u v, ω (weight G.D x u) v = ω u (weight G.D x v)) →
    let D := marked G.D (LinearMap.range f)
    (∀ i, least D (cups D ω f) i → Return D (cups D ω f) i ℓ G.S) →
    D.Paired ∧ (∀ t, coefficient D t = 0) ∧ ∀ i, a i = 0

def Selected (G : Diagram K idx pos) (a : Fin n → ℤ) (ℓ : ℕ) [Fact ℓ.Prime]
    (ζ : GaloisField ℓ 2) (rev : Equiv.Perm (Ix G.D)) : Prop :=
    3 < ℓ ∧
    (ℓ : ZMod G.S) = -1 ∧ (2 : ZMod ℓ) ≠ 0 ∧ (G.S : ZMod ℓ) ≠ 0 ∧
    orderOf ζ = G.S ∧
    Cable G.D (fun a => orderOf (ζ ^ a)) ∧
    (∀ a b : Ix G.D, ζ ^ a.2.val = ζ ^ b.2.val → a.2.val = b.2.val) ∧
    (∀ a, (rev a).1 = a.1) ∧
    (∀ a, ζ ^ a.2.val * ζ ^ (rev a).2.val = 1) ∧
    (∀ a, frobeniusEquiv (GaloisField ℓ 2) ℓ (ζ ^ a.2.val) = ζ ^ (rev a).2.val) ∧
    Close G a ℓ ζ rev

abbrev Select_Stmt : Prop :=
  ∀ {n m : ℕ} (K : Fin n → Loop) (a : Fin n → ℤ) (idx : Fin m → Fin n)
    (pos : Fin m → Bool), (∀ i, Algebraic (K i)) → (∀ i, ¬ Isotopic (K i) standard) →
    (∀ i j, Isotopic (K i) (K j) → i = j) → (∀ i, count idx pos i = a i) →
  ∃ (G : Diagram K idx pos) (ℓ : ℕ) (_ : Fact ℓ.Prime)
    (ζ : GaloisField ℓ 2) (rev : Equiv.Perm (Ix G.D)), Selected G a ℓ ζ rev

end Frontier.RudolphLagFinish
end
