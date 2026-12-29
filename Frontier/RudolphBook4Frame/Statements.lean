module

public import Frontier.RudolphBook4Shear.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
open Filter
namespace Frontier.RudolphBook4Frame

abbrev Local := OpenPartialHomeomorph E E
def Core : Set E := circle1 ×ˢ {0}

def Smooth (h : Local) := ∀ p ∈ h.source,
  ContDiffAt ℝ 1 (⇑h) p ∧ Function.Injective (fderiv ℝ (⇑h) p)

/-- An independent smooth chart agreeing only on the image of the core. -/
structure Frame (k : Loop) (h : Local) : Prop where
  defined : Core ⊆ h.source
  center : h '' Core = k '' circle1
  round : ∀ p ∈ h.source, p.1 ∈ circle1 → h p ∈ sphere3
  sphere : ∀ p ∈ h.source, h p ∈ sphere3 → p.1 ∈ circle1
  smooth : Smooth h

structure Change (f : Local) : Prop where
  defined : Core ⊆ f.source
  center : f '' Core = Core
  round : ∀ p ∈ f.source, (f p).1 ∈ circle1 ↔ p.1 ∈ circle1
  smooth : Smooth f

abbrev Frame_Stmt : Prop :=
  ∀ {k d e r}, Disk k d → RudolphTube.Tube d e r → Frame k e

abbrev Change_Stmt : Prop :=
  ∀ {k h g}, Frame k h → Frame k g → Change (h.trans g.symm)

/-- The input charts can disagree both longitudinally and transversely. -/
abbrev Diagonal_Stmt : Prop :=
  ∀ {f}, Change f → ∀ z ∈ circle1, ∀ x : ℂ,
    ((fderiv ℝ (⇑f) (z,0) (0,x)).2 = 0 → x = 0) ∧
    ((fderiv ℝ (⇑f) (z,0) (x,0)).1 = 0 → x = 0)

end Frontier.RudolphBook4Frame
end
