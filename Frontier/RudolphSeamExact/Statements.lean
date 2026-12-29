module

public import Frontier.RudolphSeamPaths.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamExact
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphHandleCharacters
  Frontier.RudolphHandleAverage Frontier.RudolphHandleSpectrum Frontier.RudolphSeamOrbit
  Frontier.RudolphSeamPaths Frontier.RudolphSpace Frontier.RudolphLift Frontier.RudolphTransport
  Frontier.RudolphCharacters Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphPageDual Frontier.RudolphTower Frontier.RudolphWedge Frontier.RudolphOriented
  Frontier.RudolphCircle Frontier.RudolphZHolonomy Frontier.RudolphYLine
variable {N p : ℕ} [Fact p.Prime] {D : Forest N}

/-- Equality of all prime linear relations in the actual center and on
the geometric cup labels. Each positively oriented child loop corresponds
to the negative of the polygon total divided by the copy count. -/
def Relations {k V C : Type} [Field k] [Algebra (ZMod p) k] [AddCommGroup V] [Module k V]
    [AddCommGroup C] [Module (ZMod p) C] (D : Forest N) (f : (Fin N → k) →ₗ[k] V)
    (z : Fin N → C) : Prop :=
  ∀ x : Fin N → ZMod p, (∑ i, x i • -(D.copies i • z i)) = 0 ↔
    (∑ i, (algebraMap (ZMod p) k (x i)) • RudolphWeights.label D f i) = 0

abbrev Holonomy_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n}
    {pos : Fin m → Bool} {G : Diagram kn idx pos} {v : Fin n → ℤ} {ζ : GaloisField p 2}
    {rev : Equiv.Perm (Ix G.D)}, Selected G v p ζ rev →
    ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {radius a : ℝ},
    RudolphTube.Tube d e radius → 0 < a → a < radius →
    ∀ {x : ↥(complement d)} {deg : Travel x →+ ℤ} {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ}
    {t : Path x x} (m : Meridian deg (cls t)) (reg : Regular deg Z)
    {A : Set ↥(complement d)} (le : A ⊆ RudolphFilled.K d e a)
    {F : Motion ↥A} {h : Z.TotalSpace → ℝ} (R : Return F Z h (AddMonoidHom.id ℤ) 1 x)
    {P : Handles G.D (Slice Z A h)} (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) P.home.val)
    (L : ∀ i, Seams P (forward R) i),
    let k := GaloisField p 2
    let E := values deg.ker p
    let α := abelian deg.ker p
    ∀ (T : E ≃ₗ[ZMod p] E) (r s : ℕ),
    let M := p^(2*r+1)
    let C := center T M s
    (∀ g, α (rotate deg (cls t) g) = T (α g)) → (s : ZMod p) ≠ 0 →
    ∀ {U : C ≃ₗ[ZMod p] C} {B : E →+ E →+ C}
      (H : Refinement deg (cls t) Z (action deg T) (action deg U) (α ∘ strip m) B),
      let _ := H.add
      U^M = 1 →
      (∀ l, based deg l → ∃ e : deg (word l) = 0,
        let w := H.e ⟨H.π (word l),(H.over _).trans e⟩
        w.1 = 0 ∧ w.2.val = ((ab (α ∘ strip m) l).map fun z => avg T M s z.1 z.2).sum) →
      ∀ (c : C₂ (Slice Z A h)), RudolphOriented.preserves (R.act 1) c →
      ∀ (q : H1 k (Slice Z A h) ≃ₗ[k] Space G.D k)
        (ω : LinearMap.BilinForm k (H1 k (Slice Z A h))), reads c ω →
      (∀ u, q (RudolphMeasured.action k R 1 u) = time G.D (fun j => ζ ^ j) (q u)) →
      let b := LinearMap.BilinForm.congr q ω
      (∀ x u v, b (q u) (weight G.D x (q v)) =
        ∑ i, x (P.node i) * formAt P.g (P.rows k u) (P.rows k v) i) →
      let r₀ := restriction k le R.lines 0
      let f := q.toLinearMap.comp r₀
      let D := marked G.D (LinearMap.range f)
      let W := cups D b f
      ∃ z : Fin G.N → C,
        (∀ i, U (z i) = z i ∧ (∀ w, AddCommute w (H.e.symm (0,z i)).val) ∧
          ∀ j, H.π (project reg base ((L i).loop j)) = (H.e.symm (0,z i)).val) ∧
        Relations (p := p) D W z ∧
        (∃ test : (E →+ ZMod p) → H1 k ↥(Z.proj ⁻¹' RudolphFilled.K d e a),
          Submodule.span k (Set.range test) = ⊤ ∧
          ∀ i χ ξ, algebraMap (ZMod p) k ((-(D.copies i • (z i).val)) χ ξ) =
            RudolphWeights.label D W i (test χ) (test ξ)) ∧
        ∀ i, least D W i → z i ≠ 0

end
end Frontier.RudolphSeamExact
