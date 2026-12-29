module

public import Frontier.RudolphCohom6Extend.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Radial

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]


def outer (γ : B → C(Circle,S)) : Set (Space γ) :=
  {x | Sum.elim (fun _ => True) (fun a => 1 / 2 < ‖a.2.val‖) x.val}

def inside (γ : B → C(Circle,S)) : Set (Space γ) :=
  ⋃ b, range (disk γ b)

def attach (γ : B → C(Circle,S)) : C(S,Space γ) := ⟨base γ,(closes γ).continuous⟩
def cap (γ : B → C(Circle,S)) (b : B) : C(Disc,Space γ) := ⟨fill γ b,cont _ _⟩
def perim : C(Circle,Disc) := ⟨edge,by unfold edge; fun_prop⟩

abbrev Collar_Stmt : Prop :=
  ∀ {S B : Type} [TopologicalSpace S] (γ : B → C(Circle,S)),
    IsOpen (outer γ) ∧ IsOpen (inside γ) ∧ outer γ ∪ inside γ = univ ∧
    ∃ (F : C(Space γ,Space γ)), (ContinuousMap.id _).Homotopic F ∧
      (∀ s, F (base γ s) = base γ s) ∧
      (∀ x ∈ outer γ, F x ∈ range (base γ)) ∧
      ∀ (e : Edge ↥(inside γ)), ∃ (b : B) (d : Edge Disc),
        F.comp ((inc (inside γ)).comp e) = (cap γ b).comp d ∧
        ∀ t, inc (inside γ) (e t) ∈ outer γ → ‖(d t).val‖ = 1

abbrev Disc_Stmt : Prop :=
  ∀ (z : closed ℝ Disc), ∃ g : Disc → ℝ, (∀ e, z.val e = g (e 1) - g (e 0)) ∧ g (edge 1) = 0

end Frontier.RudolphCohom6Radial
end
