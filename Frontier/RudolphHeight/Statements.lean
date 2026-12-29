module

public import Frontier.RudolphZZTower.Statements
public import Frontier.RudolphZZZStep.Statements
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHeight
open Frontier.RudolphSingular Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTower
  Frontier.RudolphStep Frontier.RudolphCochainEnds Frontier.RudolphCochainCover
open scoped unitInterval
noncomputable section

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [TopologicalSpace G]

def Translates (act : G → Y → Y) (l : G →+ ℤ) (h : Y → ℝ) : Prop :=
  ∀ g y, h (act g y) = h y - (l g : ℝ)

/-- Compactness is local over the base. No compact exterior is inferred from the raw complement. -/
def Strips (p : Y → X) (h : Y → ℝ) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ a b : ℝ, IsCompact (p ⁻¹' K ∩ h ⁻¹' Set.Icc a b)

/-- The relative pair lives on the full inverse image of the chosen compact part K.
The hypothesis is finite dimension of its actual relative singular H₂. -/
def CutLaw (p : Y → X) (h : Y → ℝ) : Prop :=
  ∀ K : Set X, IsCompact K →
    let D := p ⁻¹' K
    let q : D → ℝ := fun y => h y.val
    IsCompact (zeroSet q) ∧
    ∀ (k : Type) [Field k] (S : Set X),
      let A : Set D := {y | p y.val ∈ S}
      ∀ [FiniteDimensional k (Homology (rel2 k A) (rel3 k A))],
        ∀ z : Cochains k (RudolphCochainCover.Rel A Δ2), cob k A z = 0 →
        ((∃ (L : Set D) (u : Cochains k (RudolphCochainCover.Rel A Δ2)), IsCompact L ∧
           Near L u ∧ cob k A u = second q z) ↔
          ∃ g : Cochains k (RudolphCochainCover.Rel A I), z = g.comp (rel2 k A))

def Good (W : FiberBundleCore X X G) (l : G →+ ℤ) (h : W.TotalSpace → ℝ) : Prop :=
  Continuous h ∧ Translates (RudolphSpace.deck W) l h ∧ Strips W.proj h ∧ CutLaw W.proj h

abbrev CyclicHeight_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {x : X} {deg : Travel x →+ ℤ} (Z : FiberBundleCore X X ℤ), Regular deg Z →
    ∃ h, Good Z (AddMonoidHom.id ℤ) h

/-- The very same height, pulled back without rescaling, works on every finite refinement. -/
abbrev Pullback_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {x : X} {deg : Travel x →+ ℤ} {t : Travel x} (_m : Meridian deg t)
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ}, Good Z (AddMonoidHom.id ℤ) h →
    ∀ {E V : Type} [AddCommGroup E] [AddCommGroup V] [Finite E] [Finite V]
      {R : Action (Travel x) E} {U : Action (Travel x) V} {a : Travel x → E} {B : E →+ E →+ V}
      (H : Refinement deg t Z R U a B),
      let _ := H.add
      let _ := H.top
      Good H.W H.l (h ∘ RudolphTower.forget Z H.W H.l)

end
end Frontier.RudolphHeight
