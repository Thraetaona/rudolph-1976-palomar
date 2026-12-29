module

public import Frontier.RudolphClassical7Mirror.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Corner Frontier.RudolphClassical7Triple Frontier.RudolphClassical7Mirror
namespace Frontier.RudolphClassical7Dome

def roof (s : ℝ) := Real.sqrt (1 - s^2)
def top (s : ℝ) : ℂ := ⟨s,roof s⟩
def heightK (k : Loop) (s : ℝ) := (k (top s)).1.im / roof s
def raw (k : Loop) (z : ℂ) : E :=
   (⟨(k (top z.re)).1.re, z.im * heightK k z.re⟩,(k (top z.re)).2)
def spanDisk (k : Loop) (z : ℂ) : E :=
  if 0 < roof z.re then raw k z else standard z
def delta (p : E) := 1 - p.1.re^2 - normSq p.2
def project (p : E) : E := (⟨p.1.re,Real.sqrt (delta p)⟩,p.2)
def decode (r : E → ℂ) (p : E) : ℂ :=
  ⟨(r (project p)).re,p.1.im * (r (project p)).im / (project p).1.im⟩

abbrev Top_Stmt : Prop :=
  ∀ {k}, Upper k → ∀ z : ℂ, 0 < roof z.re →
    project (spanDisk k z) = k (top z.re) ∧ 0 < delta (spanDisk k z) ∧
    radiusSq (spanDisk k z) = 1 + (‖z‖^2 - 1) * (heightK k z.re)^2

abbrev Back_Stmt : Prop :=
  ∀ {k}, Upper k → ∀ {r : E → ℂ}, ContDiff ℝ ∞ r → (∀ z ∈ circle1, r (k z) = z) →
    ∀ z : ℂ, 0 < roof z.re →
      (∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ (spanDisk k) x ∧ decode r (spanDisk k x) = x) ∧
      ContDiffAt ℝ ∞ (decode r) (spanDisk k z)

abbrev End_Stmt : Prop :=
  ∀ {k}, Upper k → ∀ z : ℂ, roof z.re = 0 → spanDisk k =ᶠ[𝓝 z] standard

end Frontier.RudolphClassical7Dome
end

