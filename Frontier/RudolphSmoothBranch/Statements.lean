module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSmoothBranch
noncomputable section

/-- A parametrization after the analytic change of coordinates of
Appendix C. No characteristic exponents or cable data are supplied. -/
structure Normalized (m : ℕ) (a : ℕ → ℂ) (y : ℂ → ℂ) (r : ℝ) : Prop where
  positive : 0 < m
  radius : 0 < r
  order : ∀ n ≤ m, a n = 0
  series : ∀ u : ℂ, ‖u‖ < r → HasSum (fun n : ℕ => a n * u^n) (y u)
  embedded : ∀ u v : ℂ, ‖u‖ < r → ‖v‖ < r → u^m = v^m → y u = y v → u = v

def Primitive (m : ℕ) (a : ℕ → ℂ) :=
  ∀ e : ℕ, e ∣ m → 1 < e → ∃ k, a k ≠ 0 ∧ ¬ e ∣ k

structure Stage where
  before : ℕ
  after : ℕ
  β : ℕ
  p : ℕ
  q : ℕ

/-- Previous first-difference contributions in the linking number
calculation. The prior stages are ordered from the inside out. -/
def earlier (xs : List Stage) (e : ℕ) : ℕ :=
  (xs.map fun t => ((t.before - t.after) / e) * t.β).sum

structure Step (a : ℕ → ℂ) (xs : List Stage) (e last base : ℕ) (t : Stage) : Prop where
  input : t.before = e
  support : a t.β ≠ 0
  new : ¬ e ∣ t.β
  first : ∀ k < t.β, a k ≠ 0 → e ∣ k
  increasing : last < t.β
  next : t.after = e.gcd t.β
  lower : 0 < t.after
  drops : t.after < e
  slope : t.after * t.p = e
  linking : t.after * t.q = t.β + earlier xs e
  exact : ∀ z ∈ xs, e ∣ z.before - z.after
  primitive : t.p.Coprime t.q
  positive : 2 ≤ t.p ∧ t.p < t.q
  recurrence : t.after * t.q + last = e * base + t.β
  growth : t.p * base < t.q

/-- At the first step take last = m and base = 1. Subsequent growth
bounds use the product p q at the preceding step. -/
def Chain (a : ℕ → ℂ) (xs : List Stage) (e last base : ℕ) : List Stage → Prop
  | [] => e = 1
  | t :: ts => Step a xs e last base t ∧
    Chain a (xs ++ [t]) t.after t.β (t.p * t.q) ts

def Tower (m : ℕ) (a : ℕ → ℂ) (ts : List Stage) : Prop :=
  Chain a [] m m 1 ts ∧ (ts.map Stage.p).prod = m ∧ (ts = [] ↔ m = 1)

abbrev Support_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r → Primitive m a

abbrev Build_Stmt : Prop :=
  ∀ m a, 0 < m → (∀ n ≤ m, a n = 0) → Primitive m a → ∃ ts, Tower m a ts

abbrev Branch_Stmt : Prop :=
  ∀ m a y r, Normalized m a y r → ∃ ts, Tower m a ts

end
end Frontier.RudolphSmoothBranch
