module

public import Frontier.RudolphTiles8Pair.Proofs
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
open scoped Classical

open Frontier.RudolphSingular
open scoped unitInterval
open Frontier.RudolphTiles8Lift
open scoped OnePoint
namespace Frontier.RudolphTiles8Sphere

abbrev R := OnePoint ℂ
def ordinary : Set R := {x | x ≠ ((0:ℂ) : R) ∧ x ≠ ((1:ℂ) : R) ∧ x ≠ ∞}
def zeroV : Δ2 := ⟨(0,0),le_rfl⟩
def oneV : Δ2 := ⟨(1,0),bot_le⟩
def infV : Δ2 := ⟨(1,1),le_rfl⟩

def Sides (d e : Tri R) (h : C(R,Δ2)) :=
  (∀ t, h (d t) = t) ∧ (∀ t, h (e t) = t) ∧
  (∀ x, x = d (h x) ∨ x = e (h x)) ∧
  ∀ t, d t = e t → (t.val.2:ℝ) = 0 ∨ (t.val.1:ℝ) = 1 ∨ (t.val.1:ℝ) = t.val.2

abbrev Sphere_Stmt : Prop :=
  ∃ (d e : Tri R) (h : C(R,Δ2)), Sides d e h ∧
    e01 e = e01 d ∧ e12 e = e12 d ∧ e02 e = e02 d ∧
    (∀ t, regular t → d t ∈ ordinary) ∧ (∀ t, regular t → e t ∈ ordinary) ∧
    h ((0:ℂ):R) = zeroV ∧ h ((1:ℂ):R) = oneV ∧ h ∞ = infV ∧
    (∀ z : ℂ, 0 ≤ z.im → (z:R) = d (h z)) ∧
    (∀ z : ℂ, z.im ≤ 0 → (z:R) = e (h z))

end Frontier.RudolphTiles8Sphere
end
