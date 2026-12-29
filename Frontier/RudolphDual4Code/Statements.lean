module

public import Frontier.RudolphDual4Coordinates.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Code
open Canon Frontier.RudolphDual4Gauge Frontier.RudolphDual4Coordinates
  Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphFlux
  Frontier.RudolphDual4Tails Frontier.RudolphCochainCover Frontier.RudolphCochainEnds
open scoped LaurentPolynomial
noncomputable section
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
  {p : C(X,Y)} {t : ℤ → C(X,X)} {n : ℕ}

def P (k : Type) [Field k] (G : Gauge p t) (a : SingularSimplex X n) :
    TwistedChains Y k[T;T⁻¹] n :=
  Finsupp.single (p.comp a) (LaurentPolynomial.T (G.index (a (simplexVertex 0))))

def Weight (G : Gauge p t) (θ : EdgeTwist Y k[T;T⁻¹]) : Prop :=
  ∀ {n} (a : SingularSimplex X n) (y : ClosedSimplex n),
    (θ.height (p.comp a) y).val = LaurentPolynomial.T (G.index (a y) - G.index (a (simplexVertex 0)))

def decode (G : Gauge p t) (c : Coordinates) (φ : SingularSimplex Y 2 → k[T;T⁻¹]) (a : Tri X) : k :=
  let b := a.comp (⟨c.two.symm,c.two.symm.continuous⟩ : C(ClosedSimplex 2,Δ2))
  (φ (p.comp b)).coeff (G.index (b (simplexVertex 0)))

/-- Laurent coefficients are actual sheet indices. -/
abbrev Differential_Stmt : Prop :=
  ∀ {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
    {p : C(X,Y)} {t : ℤ → C(X,X)} {G : Gauge p t} {θ : EdgeTwist Y k[T;T⁻¹]},
    Weight G θ → ∀ {n} (a : SingularSimplex X (n+1)),
      θ.boundary n (P k G a) = ∑ i : Fin (n+2), (-1 : k[T;T⁻¹]) ^ (i:ℕ) • P k G (a.face i)

abbrev Decode_Stmt : Prop :=
  ∀ {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
    {p : C(X,Y)} {t : ℤ → C(X,X)} {G : Gauge p t} {θ : EdgeTwist Y k[T;T⁻¹]} {c : Coordinates},
    Cyclic p t → Matches c → Weight G θ → ∀ φ, θ.inv.coboundary 2 φ = 0 →
    Short t (decode G c φ) ∧ ∀ d, delta (decode G c φ) d = 0

end
end Frontier.RudolphDual4Code
