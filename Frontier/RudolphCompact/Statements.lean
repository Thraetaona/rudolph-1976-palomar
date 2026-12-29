module

public import Frontier.RudolphZZSpace.Statements
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.Finiteness

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCompact
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphSmooth Set
open scoped unitInterval
noncomputable section

/-- No base point is required to stay fixed. No retraction, compactness of
the base or smoothness of the terminal image is assumed. -/
def Compress (X : Type) [TopologicalSpace X] : Prop :=
  ∃ H : C(I × X,X), (∀ x, H (0,x) = x) ∧ ∃ K, IsCompact K ∧ ∀ x, H (1,x) ∈ K

/-- Finite displacement inside compact sets, on every cover of the indicated kind. -/
abbrev Proper_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [T2Space X] [AddGroup G] [TopologicalSpace G]
    [DiscreteTopology G] {x : X} {π : Travel x →+ G} {W : FiberBundleCore X X G},
    Regular π W → ∀ L : Set W.TotalSpace, IsCompact L →
      {g : G | ∃ y ∈ L, deck W g y ∈ L}.Finite

/-- The image at time one of the lifted deformation is connected and contains
the entire fiber at each of its points, even without a fixed basepoint. -/
abbrev Lift_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {π : Travel x →+ G} {W : FiberBundleCore X X G}, Regular π W →
    ∀ H : C(I × X,X), (∀ y, H (0,y) = y) →
    IsPathConnected (W.proj ⁻¹' range (fun y => H (1,y)))

abbrev Generate_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    [AddGroup G] [TopologicalSpace G] [DiscreteTopology G]
    {x : X} {π : Travel x →+ G} {W : FiberBundleCore X X G}, Regular π W →
    ∀ K : Set X, IsCompact K → ∀ A ⊆ K, IsConnected (W.proj ⁻¹' A) → AddGroup.FG G

abbrev Disk_Stmt : Prop :=
  ∀ k d, Disk k d → Compress ↥(complement d) → ∀ x : ↥(complement d), AddGroup.FG (Travel x)

end
end Frontier.RudolphCompact
