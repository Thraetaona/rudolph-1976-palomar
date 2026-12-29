module

public import Frontier.RudolphBook4Axes.Proofs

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
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphPatternChart
open Filter
namespace Frontier.RudolphBook4Graph

/-- Only smoothness at the core of the independent chart is used. The
tubular coordinates away from the core need only be topological. -/
def Independent (k : Loop) (T : Chart) :=
  ∃ h : Local, Frame k h ∧ ∀ᶠ c in 𝓝[>] (0:ℝ),
    ∀ z : Circle, ∀ y : ℂ, ‖y‖ ≤ c → T (z,y) = h (z,y)

def ray (T : Chart) (p : Torus) (t : ℝ) := T (p.1,t • (p.2:ℂ))

structure Graph (T : Chart) (R : ℝ) (e : Local) (a : ℝ)
    (g : C(Torus,ℝ)) (q : C(Torus,Circle)) : Prop where
  size : ∀ p, 0 < g p ∧ g p < R
  base : Fiberwise q ∧ Untwisted q
  sub : RudolphBookSatellite.outside T R ⊆ outer e a
  cut : ∀ p t, t ∈ Icc 0 R → (ray T p t ∈ outer e a ↔ g p ≤ t)
  edge : ∀ z w, ∃ v, ray T (q (w,z),v) (g (q (w,z),v)) = ringAt e a (z,w)

abbrev Root_Stmt : Prop :=
  ∀ (c a : ℝ), 0 < c → 0 < a → ∀ (h : Torus → ℝ → ℝ),
    ContinuousOn (fun x : Torus × ℝ => h x.1 x.2) (univ ×ˢ Icc 0 c) →
    (∀ p, h p 0 = 0 ∧ a < h p c ∧ StrictMonoOn (h p) (Icc 0 c)) →
    ∃ g : C(Torus,ℝ), ∀ p, g p ∈ Ioo 0 c ∧ h p (g p) = a

abbrev Graph_Stmt : Prop :=
  ∀ {k d e r}, Disk k d → RudolphTube.Tube d e r →
    ∀ {T R}, RudolphBookSatellite.Tube T R → Independent k T →
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ g q, Graph T R e a g q

end Frontier.RudolphBook4Graph
end
