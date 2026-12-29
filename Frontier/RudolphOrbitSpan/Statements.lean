module

public import Frontier.RudolphDeckModule.Proofs
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphOrbitSpan
open Frontier.RudolphSingular Frontier.RudolphSpace
open LaurentPolynomial
noncomputable section

variable {V R : Type} [CommRing R] [AddCommGroup V] [Module R V]

def orbit (D : ℤ → Module.End R V) (s : Set V) : Set V :=
  {x | ∃ y ∈ s, ∃ n, x = D n y}

/-- Passing from chains to cycles, including over the integers. -/
abbrev Seeds_Stmt : Prop :=
  ∀ {R V : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup V] [Module R V]
    (D : ℤ → Module.End R V), (∀ v, D 0 v = v) →
    (∀ n m v, D n (D m v) = D (n+m) v) →
    ∀ Z : Submodule R V, (∀ n v, v ∈ Z → D n v ∈ Z) →
    ∀ s : Set V, s.Finite → ∃ t : Set V, t.Finite ∧ t ⊆ Z ∧
      ∀ v ∈ Z, v ∈ Submodule.span R (orbit D s) → v ∈ Submodule.span R (orbit D t)

/-- All lifts of finitely many triangles have finitely many orbits for
the chosen translation, even with a nonnormal cyclic subgroup. -/
abbrev Lifts_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {π : Travel x →+ G} {W : FiberBundleCore X X G} (h : Regular π W)
    (l : G →+ ℤ) [Finite l.ker] (a : G), l a = 1 →
    ∀ s : Set (Tri X), s.Finite → ∃ t : Set (Tri W.TotalSpace), t.Finite ∧
      ∀ u : Tri W.TotalSpace, (⟨W.proj,W.continuous_proj⟩ : C(W.TotalSpace,X)).comp u ∈ s →
        ∃ v ∈ t, ∃ n : ℤ, u = (⟨deck W (n • a), h.acts _⟩ : C(W.TotalSpace,W.TotalSpace)).comp v

end
end Frontier.RudolphOrbitSpan
