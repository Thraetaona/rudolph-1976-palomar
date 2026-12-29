module

public import Frontier.RudolphPower9.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
open scoped Classical

namespace Frontier.RudolphExtend9
open Frontier.RudolphPower9
variable {S T B C₀ : Type} [TopologicalSpace S] [TopologicalSpace T]
  {γ : B → C(Circle,S)} {δ : C₀ → C(Circle,T)} {p : ℕ}

/-- All disks over each rim are included, with the same degree. -/
structure Along (γ : B → C(Circle,S)) (δ : C₀ → C(Circle,T)) (p : ℕ)
    (i : C(S,T)) (j : B → C₀) : Prop where
  positive : 0 < p
  cov : IsCoveringMap i
  onto : Function.Surjective i
  joint : Function.Injective (fun x : B × Circle => γ x.1 x.2)
  boundary : ∀ b z, i (γ b z) = δ (j b) (z^p)
  all : ∀ x k z, i x = δ k z → ∃ b t, j b = k ∧ γ b t = x ∧ t^p = z

def Branch (δ : C₀ → C(Circle,T)) : Set (Space δ) := range (fun k => disk δ k zero)

structure Extends (γ : B → C(Circle,S)) (δ : C₀ → C(Circle,T)) (p : ℕ)
    (i : C(S,T)) (j : B → C₀) (f : C(Space γ, Space δ)) : Prop where
  stem : ∀ x, f (base γ x) = base δ (i x)
  caps : ∀ b z, f (fill γ b z) = fill δ (j b) (raise p z)

abbrev Open_Stmt : Prop :=
  ∀ {S T B C₀ : Type} [TopologicalSpace S] [TopologicalSpace T]
    {γ : B → C(Circle,S)} {δ : C₀ → C(Circle,T)} {p : ℕ}
    {i : C(S,T)} {j : B → C₀}, Along γ δ p i j →
      ∃ f : C(Space γ, Space δ), Extends γ δ p i j f ∧ Function.Surjective f ∧ IsOpenMap f


end Frontier.RudolphExtend9
end
