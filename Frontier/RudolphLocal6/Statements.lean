module

public import Frontier.RudolphCurrent5.Proofs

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

namespace Frontier.RudolphLocal6

open Frontier.RudolphSpace Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphHeight
  Frontier.RudolphPhase Frontier.RudolphTowers Frontier.RudolphXPage Frontier.RudolphYLine
  Frontier.RudolphTower Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphLift
  Frontier.RudolphTransport Frontier.RudolphSeamOrbit Frontier.RudolphHandleCups
  Frontier.RudolphPageDual Frontier.RudolphZSurface Frontier.RudolphLagFinish

open Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphDeck5

def Essential {X : Type} [TopologicalSpace X] (a : C₂ X) :=
  ∀ c : Coordinates, Matches c → ∀ x, ¬ IsRelNull ∅ {x} (sweep c a)

abbrev Whole_Stmt : Prop :=
  ∀ {X Y G k : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CompactSpace X] [CompactSpace Y] [PathConnectedSpace X] [AddGroup G] [Finite G] [Field k]
    {p : C(Y,X)} {T : G → C(Y,Y)}, Principal p T →
    Thick (X × Circle) → Thick (Y × Circle) →
    ∀ (L : Lifts p T) (a : C₂ X), boundary2 a = 0 →
    ∀ (w z : closed k X), cup w z a ≠ 0 →
    Essential (L.tri a)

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
          let X := Slice H.W (full d e a) (h ∘ f)
          T2Space X ∧ CompactSpace X ∧ Thick (X × Circle) ∧ Essential (L.tri c)

end Frontier.RudolphLocal6
end
