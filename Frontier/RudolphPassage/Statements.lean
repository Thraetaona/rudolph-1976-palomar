module

public import Frontier.RudolphNodeData.Proofs
public import Frontier.RudolphSeamLines.Proofs
public import Frontier.RudolphTogether.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPassage
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine Frontier.RudolphTowers Frontier.RudolphStokes Frontier.RudolphPageH1 Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphPageDual Frontier.RudolphCircle Frontier.RudolphMonodromy Frontier.RudolphOriented Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphHandleCharacters Frontier.RudolphSeamPaths Frontier.RudolphSeamExact Frontier.RudolphSeamLines Frontier.RudolphSpace Frontier.RudolphLift Frontier.RudolphTransport Frontier.RudolphCharacters Frontier.RudolphWedge Frontier.RudolphTower Frontier.RudolphZHolonomy Frontier.RudolphTube Frontier.RudolphAlternative Frontier.RudolphNodeData Frontier.RudolphTogether Frontier.RudolphLiftSum FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n}
    {pos : Fin m → Bool} {G : Diagram kn idx pos} {v : Fin n → ℤ} {ζ : GaloisField p 2}
    {rev : Equiv.Perm (Ix G.D)} {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ}
    {x : ↥(complement d)} {deg : Travel x →+ ℤ} {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ}
    {t : Path x x} {A : Set ↥(complement d)} {F : Motion ↥A} {h : Z.TotalSpace → ℝ}

def Offer (G : Diagram kn idx pos) (v : Fin n → ℤ) (ζ : GaloisField p 2)
    (rev : Equiv.Perm (Ix G.D))
    (m : Meridian deg (cls t)) (reg : Regular deg Z)
    (le : A ⊆ RudolphFilled.K d e a) (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
    (T : values deg.ker p ≃ₗ[ZMod p] values deg.ker p) (r s : ℕ)
    {U : ↥(center T (p^(2*r+1)) s) ≃ₗ[ZMod p] ↥(center T (p^(2*r+1)) s)}
    {B : values deg.ker p →+ values deg.ker p →+ ↥(center T (p^(2*r+1)) s)}
    (H : Refinement deg (cls t) Z (action deg T) (action deg U) (abelian deg.ker p ∘ strip m) B) :
    let _ := H.add
    let _ := H.top
    ∀ [Finite H.l.ker]
    (_R : Return F H.W (h ∘ forget Z H.W H.l) H.l (H.π (cls t)) x)
    (_i : C(Slice H.W A (h ∘ forget Z H.W H.l),Slice Z A h)), Prop := by
  let _ := H.add
  let _ := H.top
  exact fun [_] R i =>
    let k := GaloisField p 2
    let C := center T (p^(2*r+1)) s
    let Y := Slice Z A h
    let f := forget Z H.W H.l
    let j := fun c : C => H.e.symm (0,c)
    OnBoth le D R i ∧
    ∀ P : Handles G.D Y, P.relation → ∀ E : Tests P (forward D) k,
    ∃ (c : C₂ Y) (q : H1 k Y ≃ₗ[k] Space G.D k)
      (ω : LinearMap.BilinForm k (H1 k Y)),
      boundary2 c = 0 ∧ Evaluates P c ∧ reads c ω ∧
      RudolphGeometry.conjugates p G rev q ∧
      (∀ u, q (RudolphMeasured.action k D 1 u) = time G.D (fun a => ζ^a) (q u)) ∧
      (∀ z, q (Submodule.Quotient.mk z) = transform E ζ z) ∧
      let b := LinearMap.BilinForm.congr q ω
      let f₀ := q.toLinearMap.comp (restriction k le D.lines 0)
      let B := marked G.D (LinearMap.range f₀)
      let W := cups B b f₀
      ω.Nondegenerate ∧ (∀ x u v, b (weight G.D x u) v = b u (weight G.D x v)) ∧
      (∀ x u v, b (q u) (weight G.D x (q v)) =
        ∑ a, x (P.node a) * formAt P.g (P.rows k u) (P.rows k v) a) ∧
      (RudolphOriented.preserves (D.act 1) c →
      ∃ (L : Lifts i (action0 R)) (w : C₄ ↥(Z.proj ⁻¹' RudolphFilled.K d e a))
        (u : C₄ ↥(H.W.proj ⁻¹' RudolphFilled.K d e a)),
        let y := L.tri c
        let P₀ := LinearMap.range (restriction k le D.lines 0)
        boundary2 y = 0 ∧ (∀ g, RudolphOriented.preserves (R.act g) y) ∧
        Filling D.lines (sub Z.proj le) (fun x => h x.val) c w ∧
        Filling R.lines (sub H.W.proj le) (fun x => h (f x.val)) y u ∧
        P₀ ≤ ω.orthogonal P₀ ∧
        ∀ (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) P.home.val) (S : ∀ l, Seams P (forward D) l),
        ∃ z : Fin G.N → C,
          (∀ l, U (z l) = z l ∧ (∀ g, AddCommute g (j (z l)).val) ∧
            ∀ a, H.π (project reg base ((S l).loop a)) = (j (z l)).val) ∧
          Relations (p := p) B W z ∧
          (∃ test : (values deg.ker p →+ ZMod p) → H1 k ↥(Z.proj ⁻¹' RudolphFilled.K d e a),
            Submodule.span k (Set.range test) = ⊤ ∧
            ∀ l χ ξ, algebraMap (ZMod p) k ((-(B.copies l • (z l).val)) χ ξ) =
              RudolphWeights.label B W l (test χ) (test ξ)) ∧
          (∀ l, least B W l → z l ≠ 0) ∧
          (Touch k le D P w →
            ω.orthogonal P₀ = P₀ ∧ Classified p B W z ∧
            (Check ℝ le R y u → (∀ l, least B W l → Cut B W l R T j s r (z l) y) →
              ∀ i, v i = 0)))

abbrev Offer_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n}
    {pos : Fin m → Bool} {G : Diagram kn idx pos} {v : Fin n → ℤ} {ζ : GaloisField p 2}
    {rev : Equiv.Perm (Ix G.D)} {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ}
    {x : ↥(complement d)} {deg : Travel x →+ ℤ} {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ}
    {t : Path x x} {A : Set ↥(complement d)} {F : Motion ↥A} {h : Z.TotalSpace → ℝ}
    {rad : ℝ}, Selected G v p ζ rev → Tube d e rad → 0 < a → a < rad →
  ∀
    (m : Meridian deg (cls t)) (reg : Regular deg Z)
    (le : A ⊆ RudolphFilled.K d e a) (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
    (T : values deg.ker p ≃ₗ[ZMod p] values deg.ker p) (r s : ℕ)
    {U : ↥(center T (p^(2*r+1)) s) ≃ₗ[ZMod p] ↥(center T (p^(2*r+1)) s)}
    {B : values deg.ker p →+ values deg.ker p →+ ↥(center T (p^(2*r+1)) s)}
    (H : Refinement deg (cls t) Z (action deg T) (action deg U) (abelian deg.ker p ∘ strip m) B),
    let _ := H.add
    let _ := H.top
    let α := abelian deg.ker p
    let M := p^(2*r+1)
    ∀ [Finite (values deg.ker p)] [Finite ↥(center T M s)] [Finite H.l.ker]
    (R : Return F H.W (h ∘ forget Z H.W H.l) H.l (H.π (cls t)) x)
    (i : C(Slice H.W A (h ∘ forget Z H.W H.l),Slice Z A h)),
    Continuous h → (∀ g, α (rotate deg (cls t) g) = T (α g)) →
    G.S ∣ s → (s : ZMod p) ≠ 0 → U^M = 1 →
    (∀ l, based deg l → ∃ e : deg (word l) = 0,
      let w := H.e ⟨H.π (word l),(H.over _).trans e⟩
      w.1 = 0 ∧ w.2.val = ((ab (α ∘ strip m) l).map fun z => avg T M s z.1 z.2).sum) →
    RudolphMeasured.Total (GaloisField p 2) le D → RudolphMeasured.Total ℝ le R →
    OnBoth le D R i → Offer G v ζ rev m reg le D T r s H R i

end
end Frontier.RudolphPassage
