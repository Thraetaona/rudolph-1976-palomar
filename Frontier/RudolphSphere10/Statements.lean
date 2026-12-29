module

public import Frontier.RudolphPorts10.Proofs
public import Frontier.RudolphPattern10A.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
  Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8 Frontier.RudolphLabels9
open scoped Classical OnePoint
open Frontier.RudolphWide9 Frontier.RudolphTiles8Rims Frontier.RudolphTiles8
  Frontier.RudolphPattern10A Frontier.RudolphSew10 Frontier.RudolphPorts10
  Frontier.RudolphConnector9
namespace Frontier.RudolphSphere10

def Painted (r : ℝ) (p q : ℕ) (σ : Bool) (u : Circle)
    (γ : Option (Roots p u) → C(Circle,↥(sheet r p q u))) (F : C(Space γ,R)) : Prop :=
  (∀ z, (γ none z).val = near p q σ u z) ∧
  (∀ b z, (γ (some b) z).val = far r σ b.val z) ∧
  Cover F (Homeomorph.refl _) ∧ IsOpenMap F ∧
  (∀ x, F (base γ x) = ↑(view σ (proj p q x.val))) ∧
  (∀ z, F (fill γ none z) = ↑(1 + small σ u * z.val^(p*q))) ∧
  (∀ b z, F (fill γ (some b) z) = poleAt (big r p σ b.val * z.val^q)) ∧
  Germ F .one (disk γ none) ∧ ∀ b, Germ F .pole (disk γ (some b))

abbrev Paint_Stmt : Prop :=
  ∀ {r : ℝ}, 4 ≤ r → ∀ {p q : ℕ}, 0 < p → 0 < q → p.Coprime q →
    ∀ (σ : Bool) (u : Circle), ∃ γ F, Painted r p q σ u γ F

end Frontier.RudolphSphere10
end
