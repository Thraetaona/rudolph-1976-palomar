module

public import Frontier.RudolphSeamExact.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamLines
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphSeamExact Frontier.RudolphWeights Frontier.RudolphYLine
  Frontier.RudolphGeometry Frontier.RudolphOriented Frontier.RudolphCircle
  Frontier.RudolphFlight Frontier.RudolphPageDual Frontier.RudolphMeasured Frontier.RudolphMonodromy
variable {N p : ℕ} [Fact p.Prime] {D : Forest N}
  {k V C : Type} [Field k] [Algebra (ZMod p) k] [AddCommGroup V] [Module k V]
    [AddCommGroup C] [Module (ZMod p) C] {f : (Fin N → k) →ₗ[k] V} {z : Fin N → C}

/-- The geometric seam lines across every level, prior to choosing a
least node. Translation along a returning seam uses the actual sign. -/
structure Classified (p : ℕ) [Fact p.Prime] {k V C : Type} [Field k] [AddCommGroup V]
    [Module k V] [AddCommGroup C] [Module (ZMod p) C] (D : Forest N)
    (f : (Fin N → k) →ₗ[k] V) (z : Fin N → C) : Prop where
  nonzero : ∀ i, z i ≠ 0
  lines : ∀ i j, onLine D f i j ↔ ∃ a : ZMod p, a ≠ 0 ∧ z j = a • z i
  equal : ∀ i j, D.copies j • z j = D.copies i • z i ↔ j = i
  unique : ∀ i j, onLine D f i j → j ≠ i → D.copies j • z j = -(D.copies i • z i)
  signs : ∀ i, least D f i → ∀ j ∈ returning D f i, D.copies j = D.copies i ∧
    z j = (if j = i then z i else -z i) ∧
    (RudolphWeights.label D f j = RudolphWeights.label D f i ↔ j = i)

abbrev Classify_Stmt : Prop :=
  ∀ {N p : ℕ} [Fact p.Prime] {D : Forest N}
    {k V C : Type} [Field k] [Algebra (ZMod p) k] [AddCommGroup V] [Module k V]
    [AddCommGroup C] [Module (ZMod p) C] {f : (Fin N → k) →ₗ[k] V} {z : Fin N → C},
    Relations (p := p) D f z → (∀ i, (D.copies i : ZMod p) ≠ 0) →
    (1:k) ≠ -1 → D.Regular → D.Parity → Multipliers D f → Classified p D f z

abbrev Actual_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n}
    {pos : Fin m → Bool} {G : Diagram kn idx pos} {v : Fin n → ℤ} {ζ : GaloisField p 2}
    {rev : Equiv.Perm (Ix G.D)}, Selected G v p ζ rev →
    ∀ {X : Type} [TopologicalSpace X] {K A : Set X} {F : Motion ↥A} {Z : FiberBundleCore X X ℤ}
      {h : Z.TotalSpace → ℝ} {x : X} (le : A ⊆ K) (R : Return F Z h (AddMonoidHom.id ℤ) 1 x),
    let k := GaloisField p 2
    Total k le R →
    ∀ (c : C₂ (Slice Z A h)), RudolphOriented.preserves (R.act 1) c →
    let V := H1 k (Slice Z A h)
    ∀ (q : V ≃ₗ[k] Space G.D k) (ω : LinearMap.BilinForm k V), reads c ω →
    conjugates p G rev q →
    (∀ u, q (action k R 1 u) = time G.D (fun j => ζ ^ j) (q u)) →
    let r := restriction k le R.lines 0
    let f := q.toLinearMap.comp r
    let b := LinearMap.BilinForm.congr q ω
    let D := marked G.D (LinearMap.range f)
    ω.Nondegenerate → (∀ x u v, b (weight G.D x u) v = b u (weight G.D x v)) →
    ω.orthogonal (LinearMap.range r) = LinearMap.range r →
    ∀ {C : Type} [AddCommGroup C] [Module (ZMod p) C] {z : Fin G.N → C},
    Relations (p := p) D (cups D b f) z → Classified p D (cups D b f) z

end
end Frontier.RudolphSeamLines
