module

public import Frontier.RudolphThick5.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphForm5

open Frontier.RudolphSpace Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphHeight
  Frontier.RudolphPhase Frontier.RudolphTowers Frontier.RudolphXPage Frontier.RudolphYLine
  Frontier.RudolphTower Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphLift
  Frontier.RudolphTransport Frontier.RudolphSeamOrbit Frontier.RudolphHandleCups
  Frontier.RudolphPageDual Frontier.RudolphZSurface Frontier.RudolphLagFinish

abbrev Witness_Stmt : Prop :=
  ∀ {X k : Type} [TopologicalSpace X] [Field k] {N : ℕ} (B : Forest N)
    {V : Type} [AddCommGroup V] [Module k V] (c : C₂ X)
    (q : H1 k X ≃ₗ[k] Space B k) (ω : LinearMap.BilinForm k (H1 k X))
    (f : V →ₗ[k] Space B k), reads c ω →
    ∀ i, least B (cups B (LinearMap.BilinForm.congr q ω) f) i →
      ∃ w z : closed k X, cup w z c ≠ 0

abbrev Form_Stmt : Prop :=
  ∀ {d e rad a}, Tube d e rad → 0 < a → a < rad → IsPathConnected (full d e a) →
    ∀ {x : ↥(complement d)} {deg : Travel x →+ ℤ} {t : Path x x}
      {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ} {h : Z.TotalSpace → ℝ}
      {φ : C(↥(full d e a),Circle)} {F : Motion ↥(full d e a)},
      Based t φ F → Meridian deg (cls t) → Regular deg Z → Good Z (AddMonoidHom.id ℤ) h →
      ∀ {E V : Type} [AddCommGroup E] [AddCommGroup V]
        {R₀ : RudolphLift.Action (Travel x) E} {U : RudolphLift.Action (Travel x) V}
        {α : Travel x → E} {B : E →+ E →+ V} (H : Refinement deg (cls t) Z R₀ U α B),
        let _ := H.add
        let _ := H.top
        let f := RudolphTower.forget Z H.W H.l
        let Y := Slice Z (full d e a) h
        ∀ (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
          (R : Return F H.W (h ∘ f) H.l (H.π (cls t)) x)
          (i : C(Slice H.W (full d e a) (h ∘ f),Y)) (_ : Finite H.l.ker),
          (∀ b, (i b).val = f b.val) → (∀ g y, i (R.act g y) = D.act (H.l g) (i y)) →
          ∀ (L : Lifts i (action0 R)) (c : C₂ Y), boundary2 c = 0 →
          ∀ {k : Type} [Field k] (w z : closed k Y), cup w z c ≠ 0 →
          ∀ b : LinearMap.BilinForm ℝ (H1 ℝ (Slice H.W (full d e a) (h ∘ f))),
            reads (L.tri c) b → b.Nondegenerate

end Frontier.RudolphForm5
end
