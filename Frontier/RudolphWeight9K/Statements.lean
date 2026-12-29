module

public import Frontier.RudolphWeight9E.Proofs
public import Frontier.RudolphLabels9D.Proofs
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9F
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphMeridianLog Frontier.RudolphSmall
  Frontier.RudolphSense8B
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


def read (φ : X → Circle) : C₁ X →+ ℝ := by
  classical
  exact lift fun e => if h : Continuous (φ ∘ e) then
    changeArg (of (⟨φ ∘ e,h⟩ : Edge Circle)) else 0

/-- An angular coordinate on the punctured source agrees with the specified
coordinate on a neighbourhood in the capped surface. Its value at the centre
itself is irrelevant. -/
def Local (x : Y) (U : Set Y) (θ : Y → Circle) (f : C(X,Y)) (φ : X → Circle) (c : C₂ X) :=
  ContinuousOn φ (f ⁻¹' ({x}ᶜ : Set Y)) ∧
  (∀ t, f t ∈ U → f t ≠ x → θ (f t) = φ t) ∧
  boundary2 c ∈ (push₁ (inc (f ⁻¹' ({x}ᶜ : Set Y)))).range ∧
  (∀ v : C₂ X, boundary2 v = 0 → ∃ b, boundary3 b = v)

abbrev Local_Stmt : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [T1Space Y] (x : Y) {U : Set Y}, IsOpen U → x ∈ U →
    ∀ (θ : Y → Circle), ContinuousOn θ (U \ {x}) →
    ∀ (f : C(X,Y)) (φ : X → Circle) (c : C₂ X), Local x U θ f φ c →
    ∀ (g : C(Z,Y)) (ψ : Z → Circle) (d : C₂ Z), Local x U θ g ψ d →
    ∀ r : C₂ Y, Off {x} r (push₂ f c) → Off {x} r (push₂ g d) →
      read φ (boundary2 c) = read ψ (boundary2 d)

end Frontier.RudolphWeight9F
end

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9G
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphWeight9F Frontier.RudolphMeridianLog
  Frontier.RudolphPatternFlow Frontier.RudolphSense8B
open Filter
variable {Y B : Type} [TopologicalSpace Y] {A : Set Y} {γ : B → C(Circle,↥A)}


def strict (t : Δ2) := 0 < (t.val.2:ℝ) ∧ (t.val.2:ℝ) < t.val.1 ∧ (t.val.1:ℝ) < 1

def index (K : C(Δ2,ℂ)) (t : Δ2) :=
  read (fun z => direction (K z - K t)) (boundary2 (of (ContinuousMap.id Δ2)))

abbrev Index_Stmt : Prop :=
  ∀ {K : C(Δ2,ℂ)}, Function.Injective K → ∀ {t u}, strict t → strict u →
    index K t = index K u

abbrev Disk_Stmt : Prop :=
  ∀ {Y B : Type} [TopologicalSpace Y] [Fintype B] {A : Set Y}
    {γ : B → C(Circle,↥A)} {r : C₂ (Space γ)} {m : B → ℤ}, Degrees γ r m →
    ∀ (b : B) (z : Core), ∃ c : C₂ Disc, Off {disk γ b z} r (push₂ (face γ b) c) ∧
      boundary2 c = push₁ perim (m b • loop)

def germ (a : Core) (q : C(Disc,ℂ)) (z : Disc) := direction ((z.val - a.val) * q z)

abbrev Increment_Stmt : Prop :=
  ∀ (a : Core) (q : C(Disc,ℂ)), (∀ z, q z ≠ 0) → ∀ m : ℤ,
    read (germ a q) (push₁ perim (m • loop)) = m * (2 * Real.pi)

end Frontier.RudolphWeight9G
end

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9H
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphWeight9F Frontier.RudolphWeight9G
  Frontier.RudolphPatternFlow Frontier.RudolphSense8B Frontier.RudolphTiles8Pair
  Frontier.RudolphTiles8Lift Frontier.RudolphFold8
open Filter
variable {Y B ι Z : Type} [TopologicalSpace Y] {A : Set Y} {γ : B → C(Circle,↥A)}
  [TopologicalSpace Z]


def Spot (F : C(Space γ,Z)) (d : Tri Z) (κ : Z → ℂ) (b : B) :=
  ∃ (t : Δ2) (a : Core) (q : C(Disc,ℂ)), strict t ∧ F (disk γ b a) = d t ∧
    (∀ z, q z ≠ 0) ∧ ∀ᶠ z in 𝓝 a,
      κ (F (disk γ b z)) - κ (d t) = (z.val - a.val) * q (includeCore z)

/-- One interior point over the same open face per disk suffices. No
transversality along the rest of the rim or tile is required. -/
abbrev Constant_Stmt : Prop :=
  ∀ {Y B ι Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    [Fintype B] [Fintype ι] {A : Set Y} {γ : B → C(Circle,↥A)} [T2Space (Space γ)],
    Collar A γ → ∀ {F : C(Space γ,Z)} {d e : Tri Z} {h : C(Z,Δ2)}
      {p n : ι → Tri (Space γ)}, Fold d e h → Faces F d p → Faces F e n →
      boundary2 (RudolphTile8.cycle p n) = 0 →
    ∀ κ : Z → ℂ, Continuous (κ ∘ d) → Function.Injective (κ ∘ d) →
    (∀ b, Spot F d κ b) →
    ∃ m : ℤ, Degrees γ (RudolphTile8.cycle p n) (fun _ => m)

end Frontier.RudolphWeight9H
end

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9I
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9G Frontier.RudolphFold8 Frontier.RudolphTiles8Sphere Filter
open scoped OnePoint


def lens (v : ℂ) (z : R) := z.elim 0 (fun w => (w-v)⁻¹)

/-- Puncture the other face. This gives one complex coordinate on the entire positive triangle. -/
abbrev Lens_Stmt : Prop :=
  ∀ {d e : Tri R} {h : C(R,Δ2)}, Fold d e h → h (∞ : R) = infV →
    ∃ v : ℂ, Continuous (lens v ∘ d) ∧ Function.Injective (lens v ∘ d) ∧
      ∀ t, d t ≠ (v : R)

/-- A nonzero complex derivative gives a nowhere-vanishing coefficient
on the whole disk agreeing with the local divided difference. -/
abbrev Slope_Stmt : Prop :=
  ∀ (a : Core) (f : ℂ → ℂ) (b : ℂ), HasDerivAt f b a.val → b ≠ 0 →
    (∀ᶠ z in 𝓝 a.val, DifferentiableAt ℂ f z) →
    ∃ q : C(Disc,ℂ), (∀ z, q z ≠ 0) ∧
      ∀ᶠ z in 𝓝 a, f z.val - f a.val = (z.val - a.val) * q (includeCore z)

abbrev Near_Stmt : Prop :=
  ∀ (t : Δ2) (U : Set Δ2), IsOpen U → t ∈ U → ∃ u ∈ U, strict u

end Frontier.RudolphWeight9I
end

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9J
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphWeight9G Frontier.RudolphWeight9H
  Frontier.RudolphWeight9I Frontier.RudolphLabels9 Frontier.RudolphTiles8Sphere
  Frontier.RudolphTiles8Pair Frontier.RudolphBridge8 Frontier.RudolphTiles8Lift
  Frontier.RudolphPatternFlow Filter
open scoped OnePoint


/-- The same actual positive and negative triangles have one common cap degree
on all disks with positive power germs. No connectedness assumptions. -/
abbrev Constant_Stmt : Prop :=
  ∀ {Y B : Type} [TopologicalSpace Y] [T2Space Y] [Fintype B] {U : Set Y}
    {γ : B → C(Circle,↥U)} [T2Space (Space γ)] {F : C(Space γ,R)}
    {w : Space γ ≃ₜ Space γ} {ι : Type} [Fintype ι] {A B' perm : Equiv.Perm ι}
    {pos neg : ι → Tri (Space γ)}, Collar U γ → Mosaic F w A B' perm pos neg →
    (∀ b, ∃ c, Germ F c (disk γ b)) →
    ∃ m : ℤ, Degrees γ (RudolphTile8.cycle pos neg) (fun _ => m)

end Frontier.RudolphWeight9J
end
