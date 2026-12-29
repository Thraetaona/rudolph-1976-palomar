module

public import Frontier.RudolphFlight.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphMonodromy
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphHeightBoundary
  Frontier.RudolphSingular Frontier.RudolphSpace
open scoped unitInterval
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {x : X} {A : Set X} {φ : C(↥A,Circle)} {F : Motion ↥A}

/-- The downstairs geometric input. The marked inverse meridian t is the
negative unit of flow. No statement about the cover occurs here. -/
def Based (t : Path x x) {A : Set X} (φ : C(↥A,Circle)) (F : Motion ↥A) : Prop :=
  Advances φ F ∧ ∃ hx : x ∈ A, φ ⟨x,hx⟩ = 1 ∧
    ∀ u : I, (F.go (-(u:ℝ),⟨x,hx⟩)).val = t u

variable {W : FiberBundleCore X X G} {h : W.TotalSpace → ℝ}

abbrev Slice (W : FiberBundleCore X X G) (A : Set X) (h : W.TotalSpace → ℝ) :=
  ↥(level W.proj A h)

/-- The whole page action. The element u is the image of the inverse meridian.
In particular its page action lies over the positive unit of motion. -/
structure Return (F : Motion ↥A) (W : FiberBundleCore X X G) (h : W.TotalSpace → ℝ)
    (l : G →+ ℤ) (u : G) (x : X) where
  lines : Lines F W.proj h
  compact : IsCompact (level W.proj A h)
  act : G → (Slice W A h ≃ₜ Slice W A h)
  split : ∀ g, Carries lines lines (deck W g) (l g : ℝ) (act g)
  mul : ∀ g g' y, act (g+g') y = act g (act g' y)
  above : ∀ g y, W.proj (act g y).val =
    (F.go ((l g : ℝ),⟨W.proj y.val,y.property.1⟩)).val
  positive : ∀ y, W.proj (act u y).val =
    (F.go (1,⟨W.proj y.val,y.property.1⟩)).val
  twisted : ∀ g y, act u (act g y) = act (u+g-u) (act u y)
  sheet : ∀ g : G, (⟨x,g⟩ : W.TotalSpace) ∈ level W.proj A h ↔ l g = 0
  marked : ∀ (g : G) (y : Slice W A h), y.val = ⟨x,g⟩ → (act u y).val = ⟨x,u+g-u⟩

abbrev Return_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {A : Set X} {φ : C(↥A,Circle)} {F : Motion ↥A} {t : Path x x},
    IsCompact A → Based t φ F →
    ∀ {ρ : Travel x →+ G} {W : FiberBundleCore X X G}, Regular ρ W →
    ∀ (l : G →+ ℤ), l (ρ (cls t)) = 1 → ∀ (h : W.TotalSpace → ℝ), Both W l h →
    h ⟨x,(0 : G)⟩ = 0 → (∀ y, ∀ hy : W.proj y ∈ A, cis (h y) = φ ⟨W.proj y,hy⟩) →
    Nonempty (Return F W h l (ρ (cls t)) x)

end
end Frontier.RudolphMonodromy
