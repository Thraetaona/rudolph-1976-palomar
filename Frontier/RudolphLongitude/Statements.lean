module

public import Frontier.RudolphCableDegree.Proofs

@[expose] public section



set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth
open Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Polynomial

open Frontier.RudolphContact Frontier.RudolphDisplacement Frontier.RudolphSheetProduct
open Frontier.RudolphCableDegree Frontier.RudolphSmoothBraids
namespace Frontier.RudolphLongitude

def chart (x w : ℂ) : E := (Real.sqrt (1 - normSq w) • x,w)

def core (m : ℕ) (a : ℕ → ℂ) (t : Stage) (r : ℝ) :=
  braid (m/t.before) (center a t) (r^t.before)

def satellite (m : ℕ) (a : ℕ → ℂ) (t : Stage) (r : ℝ) :=
  braid ((m/t.before)*t.p) (cable a t) (r^t.after)

def transverse (x w : ℂ) (s : ℝ) (z : ℂ) := chart x (w + s • z)

/-- A continuous complex defining function on the whole sphere,
with simple positive meridians and the stated evaluation on the native satellite. -/
structure Framing (m : ℕ) (a : ℕ → ℂ) (t : Stage) (r : ℝ) (F : C(E,ℂ)) : Prop where
  zeros : ∀ x ∈ sphere3, F x = 0 ↔ x ∈ core m a t r '' circle1
  meridian : ∀ z ∈ circle1, ∀ᶠ s in 𝓝[>] (0 : ℝ),
    let γ := transverse (z^(m/t.before)) (center a t (r^t.before • z)) s
    MapsTo γ circle1 sphere3 ∧ Winds (F ∘ γ) 1
  preferred : Winds (F ∘ satellite m a t r) t.q

abbrev Longitude_Stmt : Prop :=
  ∀ m a ts, 0 < m → (∀ n ≤ m, a n = 0) → Tower m a ts →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ ts, ∃ F : C(E,ℂ), Framing m a t r F

abbrev Realize_Stmt : Prop :=
  ∀ m a ts, 0 < m → (∀ n ≤ m, a n = 0) → Tower m a ts →
    ∀ t ∈ ts, ∀ r : ℝ, ∀ z : ℂ,
      core m a t r (z^t.before) = braid m (cut a t.β) r z ∧
      satellite m a t r (z^t.after) = braid m (cut a (t.β+1)) r z ∧
      (satellite m a t r (z^t.after)).2 =
        (core m a t r ((z^t.after)^t.p)).2 + a t.β * (r • z)^t.β

end Frontier.RudolphLongitude
end
