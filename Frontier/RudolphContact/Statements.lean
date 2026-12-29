module

public import Frontier.RudolphSmoothSigned.Proofs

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

namespace Frontier.RudolphContact

def roots (m : ℕ) : Finset ℂ := nthRootsFinset m 1

def First (a : ℕ → ℂ) (ζ : ℂ) (k : ℕ) :=
  (∀ i < k, a i * ζ^i = a i) ∧ a k * ζ^k ≠ a k

/-- The weights can be actual orders in extended naturals. For each
root only the first difference below the cutoff, or the contact order
on the stabilizer, matters. -/
structure Contact (m : ℕ) (a : ℕ → ℂ) (t : Stage) : Prop where
  before : 0 < t.before
  after : 0 < t.after
  nonzero : a t.β ≠ 0
  divides : t.before ∣ m
  length : t.after * t.p = t.before
  lower : ∀ i < t.β, a i ≠ 0 → t.before ∣ i
  different : ∀ ζ ∈ roots m, ζ ∉ roots t.before → ∃ k < t.β, First a ζ k
  total : ∀ w : ℂ → ℕ∞,
    (∀ ζ ∈ roots t.before, w ζ = t.β) →
    (∀ ζ ∈ roots m, ∀ k < t.β, First a ζ k → w ζ = k) →
    ∑ ζ ∈ roots m, w ζ = ↑(t.before * (t.after * t.q))

abbrev Contact_Stmt : Prop :=
  ∀ (m : ℕ) (a : ℕ → ℂ) (ts : List Stage), 0 < m → (∀ n ≤ m, a n = 0) →
    Tower m a ts → ∀ t ∈ ts, Contact m a t

end Frontier.RudolphContact
end
