module

public import Frontier.RudolphMeridianLog.Statements
public import Frontier.RudolphHeightBoundary.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPhase
open Frontier.RudolphMeridianLog Frontier.RudolphHeightBoundary Frontier.RudolphHeight
  Frontier.RudolphSingular Frontier.RudolphSpace
open scoped unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X}

def cis : C(ℝ,Circle) := ⟨fun v => Circle.exp (v * (2 * Real.pi)),by fun_prop⟩

/-- The entire real zero slice over A, with its subspace topology. -/
def level (p : Y → X) (A : Set X) (h : Y → ℝ) : Set Y := p ⁻¹' A ∩ h ⁻¹' {0}

def page {A : Set X} (φ : C(↥A,Circle)) : Set ↥A := φ ⁻¹' {1}

def Reads (x : X) {A : Set X} (φ : C(↥A,Circle)) (Z : FiberBundleCore X X ℤ)
    (h : Z.TotalSpace → ℝ) : Prop :=
  h ⟨x,(0 : ℤ)⟩ = 0 ∧ ∀ y, ∀ hy : Z.proj y ∈ A, cis (h y) = φ ⟨Z.proj y,hy⟩

/-- Positive phase runs backwards on t. Its lift is normalized at sheet zero
and can be chosen before the prime or any refinement. -/
abbrev Clock_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {x : X} (A : Set X), IsClosed A → ∀ (t : Path x x) (ht : ∀ u, t u ∈ A),
    Tests A t ht → ∀ φ : C(↥A,Circle), (∀ u, φ ⟨t u,ht u⟩ = cis (-(u:ℝ))) →
    ∀ {deg : Travel x →+ ℤ} {Z : FiberBundleCore X X ℤ}, Regular deg Z → deg (cls t) = 1 →
    ∃ h, Both Z (AddMonoidHom.id ℤ) h ∧ Prescribed Z A (-h) ∧ Reads x φ Z h

/-- The cyclic slice projects homeomorphically onto the actual fiber of φ.
No local triviality of φ is needed for this assertion. -/
abbrev Page_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X]
    {x : X} {A : Set X}, IsCompact A → ∀ (φ : C(↥A,Circle))
    {deg : Travel x →+ ℤ} {Z : FiberBundleCore X X ℤ}, Regular deg Z →
    ∀ h, Both Z (AddMonoidHom.id ℤ) h → Reads x φ Z h →
    IsCompact (level Z.proj A h) ∧
      ∃ p : ↥(level Z.proj A h) ≃ₜ ↥(page φ), ∀ y, (p y).val.val = Z.proj y.val

end
end Frontier.RudolphPhase
