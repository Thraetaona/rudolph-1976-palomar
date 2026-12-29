module

public import Frontier.RudolphDeck5.Proofs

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

namespace Frontier.RudolphThick5

open Frontier.RudolphLocal5 Frontier.RudolphSpace Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphHeight
  Frontier.RudolphPhase Set Topology

abbrev Product_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y],
    Thick X → ∀ p : Y × ℝ → X, IsLocalHomeomorph p → Thick (Y × Circle)

abbrev Slice_Stmt : Prop :=
  ∀ {d e r a}, Tube d e r → 0 < a → a < r →
    ∀ {G : Type} [AddGroup G] [TopologicalSpace G]
      {x : ↥(complement d)} {ρ : Travel x →+ G} {W : FiberBundleCore ↥(complement d) ↥(complement d) G}
      {l : G →+ ℤ} {h : W.TotalSpace → ℝ} {u : G} {F : Motion ↥(full d e a)},
      Regular ρ W → Good W l h → Return F W h l u x →
      let Y := Slice W (full d e a) h
      T2Space Y ∧ CompactSpace Y ∧ Thick (Y × Circle)

abbrev Connected_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {x : X} {t : Path x x}
    {deg : Travel x →+ ℤ} {Z : FiberBundleCore X X ℤ} {φ : C(↥A,Circle)}
    {h : Z.TotalSpace → ℝ} {F : Motion ↥A},
    IsPathConnected A → Based t φ F → Regular deg Z → deg (cls t) = 1 →
    Return F Z h (AddMonoidHom.id ℤ) 1 x → PathConnectedSpace (Slice Z A h)

end Frontier.RudolphThick5
end
