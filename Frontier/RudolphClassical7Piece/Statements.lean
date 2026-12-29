module

public import Frontier.RudolphClassical7Fold.Proofs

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
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust Frontier.RudolphClassical7Dome Frontier.RudolphClassical7Vertical Frontier.RudolphClassical7Fold
namespace Frontier.RudolphClassical7Piece


def Ready (k d : Loop) := Slack k ∧ Disk k d ∧ EqOn d k circle1 ∧
    (∀ z ∈ circle1, z.im = 0 → d =ᶠ[𝓝 z] standard) ∧
    ∀ r : ℝ, 0 < roof r → ∀ᶠ w in 𝓝 (top r),
      d w = k (top w.re) + (w.im - roof w.re) • ((I,0) : E)

def piece (s : ℝ) (d : Loop) (z : ℂ) : E := fold s (d (takeIn s z))

def wall (k : Loop) (w : ℂ) : E := (⟨(k (top w.re)).1.re,w.im⟩,(k (top w.re)).2)

abbrev Piece_Stmt : Prop :=
  ∀ {k d}, Ready k d → ∀ {s : ℝ}, s^2 = 1 → InjOn (piece s d) (halfDisk s) ∧
    ∀ z ∈ halfDisk s, piece s d z ∈ ball4 ∧ 0 ≤ s*(piece s d z).1.im ∧
      ((piece s d z).1.im = 0 → z.im = 0) ∧
      (piece s d z ∈ sphere3 ↔ z ∈ circle1)

abbrev Rank_Stmt : Prop :=
  ∀ {k d}, Ready k d → ∀ {s : ℝ}, s^2 = 1 → ∀ z ∈ halfDisk s,
    (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (piece s d) w) ∧
    Function.Injective (fderiv ℝ (piece s d) z)

abbrev Seam_Stmt : Prop :=
  ∀ {k d}, Ready k d → ∀ {s : ℝ}, s^2 = 1 → ∀ z ∈ disk2, z.im = 0 →
    piece s d =ᶠ[𝓝 z] (fun w => if 0 < roof w.re then wall k w else standard w)

end Frontier.RudolphClassical7Piece
end

