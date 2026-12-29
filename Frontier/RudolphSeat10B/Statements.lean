module

public import Frontier.RudolphSphere10.Proofs
public import Frontier.RudolphCluster10.Proofs
public import Frontier.RudolphPattern10D.Proofs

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
namespace Frontier.RudolphSeat10
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set E}
    {A : Set X} {p q : ℕ} {s : ℂ} {u : Circle}
    {J : X → Y} {H : C(↥D,Y)} {δ : B → C(Circle,↥A)} {σ : Bool} {T : Chart}

def LastPoint (J : X → Y) (H : C(↥D,Y)) (δ : B → C(Circle,↥A)) (s : ℂ) (σ : Bool)
    (b : Circle) (key : Option B) (z : Core) (x : Space δ) :=
  match key with
  | none => PointAt J H x (start σ (direction s*b) (includeCore z))
  | some k => x = disk δ k z

def Signed (J : X → Y) (H : C(↥D,Y)) (δ : B → C(Circle,↥A)) (T : Chart)
    (s : ℂ) (p q : ℕ) (σ : Bool) (u : Circle) (a : B) (c : Roots p u → Option B)
    (x : Space δ) (v : R) :=
  (∃ y ∈ sheet (extent s) p q u, PointAt J H x (resize T s y) ∧
      v = ↑(view σ (proj p q y))) ∨
  (∃ z : Core, x = disk δ a z ∧ v = ↑(1 + small σ u * z.val^(p*q))) ∨
  ∃ b z, LastPoint J H δ s σ b.val (c b) z x ∧
      v = poleAt (big (extent s) p σ b.val * z.val^q)

def Describes (P : Part δ) (J : X → Y) (H : C(↥D,Y)) (T : Chart)
    (s : ℂ) (p q : ℕ) (σ : Bool) (u : Circle) (a : B) (c : Roots p u → Option B) :=
  Has P a ∧ (∀ b k, c b = some k → Has P k) ∧
  ∀ x v, Signed J H δ T s p q σ u a c x v ↔ ∃ z, P.e z = x ∧ P.F z = v

def EndData (J : X → Y) (H : C(↥D,Y)) (δ : B → C(Circle,↥A)) (T : Chart)
    (s : ℂ) (p : ℕ) (σ : Bool) (u : Circle) (a : B) (c : Roots p u → Option B) :=
  (T = initial ∧ (∀ b, c b = none) ∧
    ∀ (b : Roots p u) z, Appears J H A (start σ (direction s*b.val) z)) ∨
  ∃ d : Roots p u → B, (∀ b, c b = some (d b)) ∧ Function.Injective d ∧
    (∀ b, a ≠ d b) ∧ ∀ b z, At J H (δ (d b) z).val (resize T s (far (extent s) σ b.val z))

abbrev Seat_Stmt : Prop :=
  ∀ {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set E}
    {A : Set X} {p q : ℕ} {s : ℂ} {u : Circle}
    {J : X → Y} {H : C(↥D,Y)} {δ : B → C(Circle,↥A)} {σ : Bool} {T : Chart},
    IsEmbedding J → Function.Injective H → 0 < p → 0 < q → p.Coprime q →
    4 * ‖s‖ ≤ 1/4 → Split T s p q →
    (∀ x ∈ sheet (extent s) p q u, Appears J H A (resize T s x)) →
    ∀ (a : B) (c : Roots p u → Option B),
    (∀ z, At J H (δ a z).val (resize T s (near p q σ u z))) →
    EndData J H δ T s p σ u a c →
    ∃ P : Part δ, Describes P J H T s p q σ u a c

end Frontier.RudolphSeat10
end
