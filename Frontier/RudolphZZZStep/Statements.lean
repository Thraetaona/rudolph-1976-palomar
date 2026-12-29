module

public import Frontier.RudolphZZZCochainCover.Statements
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphStep
open Frontier.RudolphSingular Frontier.RudolphCochainEnds Frontier.RudolphCochainCover
open scoped unitInterval

noncomputable section
variable {X k J : Type} [TopologicalSpace X] [TopologicalSpace J] [Field k] {A : Set X}

/-- Relative singular cochains with support in K, i.e. vanishing on every
simplex disjoint from K. No bound on the diameter of simplices. -/
def Near (K : Set X) (z : Cochains k (RudolphCochainCover.Rel A J)) : Prop :=
  ∀ f : C(J,X), (∀ t, f t ∉ K) → z (gen k A f) = 0

def step (k : Type) [Field k] (h : X → ℝ) (x : X) : k := if 0 ≤ h x then 1 else 0

def zeroSet (h : X → ℝ) : Set X := {x | h x = 0}

def cut (h : X → ℝ) (z : Cochains k (RudolphCochainCover.Rel A Δ2)) : Cochains k (RudolphCochainCover.Rel A Δ2) :=
  Finsupp.llift k k k _ fun a => step k h (a.val ⟨(0,0),le_rfl⟩) * val z a

/-- Alexander-Whitney products dρ ∪ g and dρ ∪ z on relative cochains. -/
def first (h : X → ℝ) (g : Cochains k (RudolphCochainCover.Rel A I)) : Cochains k (RudolphCochainCover.Rel A Δ2) :=
  Finsupp.llift k k k _ fun a =>
    (step k h (a.val ⟨(1,0),bot_le⟩) - step k h (a.val ⟨(0,0),le_rfl⟩)) *
    g (gen k A (e12 a.val))

def second (h : X → ℝ) (z : Cochains k (RudolphCochainCover.Rel A Δ2)) : Cochains k (RudolphCochainCover.Rel A Δ3) :=
  Finsupp.llift k k k _ fun a =>
    (step k h (a.val ⟨(1,0,0),le_rfl,bot_le⟩) -
     step k h (a.val ⟨(0,0,0),le_rfl,le_rfl⟩)) * z (gen k A (f0 a.val))

abbrev Product_Stmt : Prop :=
  ∀ (k X : Type) [Field k] [TopologicalSpace X] (A : Set X) (h : X → ℝ),
    Continuous h → (∀ g : Cochains k (RudolphCochainCover.Rel A I),
      Near (zeroSet h) (first h g) ∧ cob k A (first h g) = -second h (g.comp (rel2 k A))) ∧
    (∀ z : Cochains k (RudolphCochainCover.Rel A Δ2), Near (zeroSet h) (second h z) ∧
      (cob k A z = 0 → cob k A (cut h z) = second h z))

/-- The zero slice alone must be compact. The assertion uses the same
singular simplices for deck action, compact support and cup products. -/
abbrev Detect_Stmt : Prop :=
  ∀ (k X : Type) [Field k] [TopologicalSpace X] (A : Set X)
    [FiniteDimensional k (Homology (rel2 k A) (rel3 k A))] (d : X ≃ₜ X),
    (∀ x, d x ∈ A ↔ x ∈ A) → ∀ h : X → ℝ, Continuous h → IsCompact (zeroSet h) →
    (∀ x, h (d x) = h x - 1) → ∀ z : Cochains k (RudolphCochainCover.Rel A Δ2), cob k A z = 0 →
    ((∃ (K : Set X) (u : Cochains k (RudolphCochainCover.Rel A Δ2)), IsCompact K ∧ Near K u ∧
        cob k A u = second h z) ↔ ∃ g : Cochains k (RudolphCochainCover.Rel A I), z = g.comp (rel2 k A))

end
end Frontier.RudolphStep
