module

public import Frontier.RudolphPattern10C.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
  Frontier.RudolphTiles8 Frontier.RudolphTiles8Rims Frontier.RudolphBookAnnuli
  Frontier.RudolphBookCyclic Frontier.RudolphBookSatellite Frontier.RudolphWide9
open scoped Classical ComplexConjugate

namespace Frontier.RudolphPattern10D
open Frontier.RudolphPattern10A
open Frontier.RudolphPattern10B Frontier.RudolphBookBasis Frontier.RudolphSmooth
open Frontier.RudolphCaps5Glue
open Frontier.RudolphPattern10C Frontier.RudolphPanel9

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set E}
    {A : Set X} {p q : ℕ} {s : ℂ} {u : Circle}

def At (J : X → Y) (H : C(↥D,Y)) (x : X) (z : E) : Prop :=
  ∃ w, w.val = z ∧ J x = H w

def Appears (J : X → Y) (H : C(↥D,Y)) (A : Set X) (z : E) : Prop :=
  ∃ x : A, At J H x.val z

def PointAt (J : X → Y) (H : C(↥D,Y)) {δ : B → C(Circle,↥A)} (x : Space δ) (z : E) : Prop :=
  ∃ y : A, x = base δ y ∧ At J H y.val z

def Outer (J : X → Y) (H : C(↥D,Y)) (δ : B → C(Circle,↥A)) (T : Chart) (σ : Bool)
    (γ : Option (Roots p u) → C(Circle,↥(sheet (extent s) p q u))) (a : B)
    (e : C(Space γ,Space δ)) : Prop :=
  Function.Injective e ∧
  (∀ x, PointAt J H (e (base γ x)) (resize T s x.val)) ∧
  (∀ z, e (fill γ none z) = fill δ a z) ∧
  ∀ z, (γ none z).val = near p q σ u z

abbrev Later_Stmt : Prop :=
  ∀ {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set E}
    {A : Set X} {p q : ℕ} {s : ℂ} {u : Circle}
    {J : X → Y} {H : C(↥D,Y)} {δ : B → C(Circle,↥A)},
    IsEmbedding J → Function.Injective H →
    ∀ {T : Chart}, 4 * ‖s‖ ≤ 1/4 → Split T s p q → ∀ {σ : Bool}
    {γ : Option (Roots p u) → C(Circle,↥(sheet (extent s) p q u))},
    (∀ z, (γ none z).val = near p q σ u z) →
    (∀ b z, (γ (some b) z).val = far (extent s) σ b.val z) →
    (∀ x ∈ sheet (extent s) p q u, Appears J H A (resize T s x)) →
    ∀ {a : B} {c : Roots p u → B}, Function.Injective c → (∀ b, a ≠ c b) →
    (∀ z, At J H (δ a z).val (resize T s (near p q σ u z))) →
    (∀ b z, At J H (δ (c b) z).val
        (T (longitude σ z,(1/4:ℂ)*((direction s * b.val : Circle):ℂ)))) →
    ∃ e, Outer J H δ T σ γ a e ∧ ∀ b z, e (fill γ (some b) z) = fill δ (c b) z

abbrev First_Stmt : Prop :=
  ∀ {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set E}
    {A : Set X} {p q : ℕ} {s : ℂ} {u : Circle}
    {J : X → Y} {H : C(↥D,Y)} {δ : B → C(Circle,↥A)},
    IsEmbedding J → Function.Injective H →
    4 * ‖s‖ ≤ 1/4 → Split initial s p q → ∀ {σ : Bool}
    {γ : Option (Roots p u) → C(Circle,↥(sheet (extent s) p q u))},
    (∀ z, (γ none z).val = near p q σ u z) →
    (∀ b z, (γ (some b) z).val = far (extent s) σ b.val z) →
    (∀ x ∈ sheet (extent s) p q u, Appears J H A (resize initial s x)) →
    ∀ {a : B}, (∀ z, At J H (δ a z).val (resize initial s (near p q σ u z))) →
    (∀ (b : Roots p u) z, Appears J H A (start σ (direction s*b.val) z)) →
    ∃ e, Outer J H δ initial σ γ a e ∧
      ∀ b z, PointAt J H (e (fill γ (some b) z)) (start σ (direction s*b.val) z)

end Frontier.RudolphPattern10D
end
