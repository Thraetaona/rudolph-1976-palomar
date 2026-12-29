module

public import Frontier.RudolphSeat10B.Proofs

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
  Frontier.RudolphPattern10A Frontier.RudolphPattern10B Frontier.RudolphPattern10C
  Frontier.RudolphPattern10D Frontier.RudolphSphere10 Frontier.RudolphCluster10
  Frontier.RudolphPatternChart Frontier.RudolphBookSatellite Frontier.RudolphSmooth
open Frontier.RudolphFlight Frontier.RudolphPatternFlow
open Frontier.RudolphConnector9 (poleAt)
open Frontier.RudolphPanel9 (Split)
open Frontier.RudolphBookBasis (initial)
open Frontier.RudolphAction9 (Acts)
open Frontier.RudolphSeat10
namespace Frontier.RudolphMarch10
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set E}
    {A : Set X} {p q : ℕ} {s : ℂ} {u : Circle}
    {J : X → Y} {H : C(↥D,Y)} {δ : B → C(Circle,↥A)} {σ : Bool} {T : Chart}

def Along (J : X → Y) (H : C(↥D,Y)) (g : X → X) (a b : E) :=
  ∀ x, At J H x a → At J H (g x) b

abbrev Move_Stmt : Prop :=
  ∀ {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set E}
    {A : Set X} {p q : ℕ} {s : ℂ} {u : Circle}
    {J : X → Y} {H : C(↥D,Y)} {δ : B → C(Circle,↥A)} {σ : Bool} {T : Chart}
    {g : X → X} {w : Space δ ≃ₜ Space δ},
    Function.Injective J → 0 < p → 0 < q → Split T s p q → Acts δ g w →
    ∀ (t : ℝ) {v : Circle}, v = cis t*u →
    ∀ {a a' : B} {c : Roots p u → Option B} {c' : Roots p v → Option B}
      {P Q : Part δ}, Describes P J H T s p q σ u a c → Describes Q J H T s p q σ v a' c' →
    (∀ z, At J H (δ a z).val (resize T s (near p q σ u z))) →
    (∀ z, At J H (δ a' z).val (resize T s (near p q σ v z))) →
    (∀ y ∈ sheet (extent s) p q u, Along J H g (resize T s y)
      (resize T s (RudolphPatternChart.spin p q t y))) →
    (((∀ b, c b = none) ∧ (∀ b, c' b = none) ∧
      ∀ (b : Roots p u) (z : Core), Along J H g (start σ (direction s*b.val) (includeCore z))
        (start σ (direction s*(cis (t/p)*b.val))
          (includeCore (rotate (farShift q σ t) z)))) ∨
     ((∀ b, ∃ k, c b = some k ∧ ∀ z, At J H (δ k z).val (resize T s (far (extent s) σ b.val z))) ∧
      (∀ b, ∃ k, c' b = some k ∧ ∀ z, At J H (δ k z).val (resize T s (far (extent s) σ b.val z))))) →
    ∀ x, ∃ y, w (P.e x) = Q.e y ∧ Q.F y = P.F x
abbrev Over_Stmt : Prop :=
  ∀ {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set E}
    {A : Set X} {p q : ℕ} {s : ℂ} {u : Circle}
    {J : X → Y} {H : C(↥D,Y)} {δ : B → C(Circle,↥A)} {σ : Bool} {T : Chart}
    {a : B} {c : Roots p u → Option B} {P : Part δ},
    Describes P J H T s p q σ u a c → ∀ x : A, Over P x ↔
    (∃ y ∈ sheet (extent s) p q u, At J H x.val (resize T s y)) ∨
    ∃ (b : Roots p u) (z : Core), c b = none ∧
      At J H x.val (start σ (direction s*b.val) (includeCore z))

end Frontier.RudolphMarch10
end
