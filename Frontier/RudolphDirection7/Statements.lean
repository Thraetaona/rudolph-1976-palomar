module

public import Frontier.RudolphCurrent7.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDirection7
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphSeamExact Frontier.RudolphWeights Frontier.RudolphYLine
  Frontier.RudolphGeometry Frontier.RudolphOriented Frontier.RudolphCircle
  Frontier.RudolphFlight Frontier.RudolphPageDual Frontier.RudolphMeasured Frontier.RudolphMonodromy
open Frontier.RudolphSpace Frontier.RudolphZSurface
  Frontier.RudolphCaps Frontier.RudolphTrace Frontier.RudolphXTurn
set_option maxHeartbeats 2200000

def Same {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (D : Forest n) (F : (Fin n → K) →ₗ[K] V) (i : Fin n) :=
  ∀ j ∈ returning D F i, D.positive (D.root j) = D.positive (D.root i)

def directed (b : Bool) (x y : ℝ) := if b then x < y else y < x

abbrev Select_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n}
    {pos : Fin m → Bool} {G : Diagram kn idx pos} {v : Fin n → ℤ} {ζ : GaloisField p 2}
    {rev : Equiv.Perm (Ix G.D)}, Selected G v p ζ rev →
    ∀ {X : Type} [TopologicalSpace X] {K A : Set X} {F : Motion ↥A} {Z : FiberBundleCore X X ℤ}
      {h : Z.TotalSpace → ℝ} {x : X} (le : A ⊆ K) (R : Return F Z h (AddMonoidHom.id ℤ) 1 x),
    let k := GaloisField p 2
    (∀ i j, Isotopic (kn i) (kn j) → i = j) → (∀ i, count idx pos i = v i) →
    ∀ {deg : Travel x →+ ℤ}, Regular deg Z →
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
    (∃ j, v j ≠ 0) → ∃ i, least D (cups D b f) i ∧ Same D (cups D b f) i

abbrev Sign_Stmt : Prop :=
  ∀ {n p S : ℕ} {D : Forest n} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {F : (Fin n → K) →ₗ[K] V} {i : Fin n} {ord : ℕ → ℕ},
    Numeric D S → Cable D ord → Same D F i → 3 < p → (p : ZMod S) = -1 →
    ∀ {R A W : Type} [Field R] [AddCommGroup A] [Module R A] [Finite A]
      [AddCommGroup W] [Module R W] [Finite W] {s r : ℕ} {T : A →ₗ[R] A},
    S ∣ s → p.Coprime s → (s : R) ≠ 0 → ∀ P : Points D F i p s r T W,
      directed (D.positive (D.root i)) 0 (total D F P)

end
end Frontier.RudolphDirection7
