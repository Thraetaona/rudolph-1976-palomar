module

public import Frontier.RudolphBookGlue.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue
namespace Frontier.RudolphPatternFlow

def direction (u : ℂ) : Circle :=
  if h : u = 0 then 1 else
    ⟨u/‖u‖,by
      change u/(‖u‖:ℂ) ∈ Metric.sphere (0:ℂ) 1
      rw [Metric.mem_sphere,dist_zero_right,norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]⟩

def body (p q : ℕ) := solid 4 ∩ {x | 1/2 ≤ ‖value p q x‖}
def shell (p q : ℕ) := solid 4 ∩ {x | 1/4 ≤ ‖value p q x‖}
def annulus := solid (1/2) ∩ {x | 1/4 ≤ ‖x.2‖}

/-- Interpolate between any prescribed velocity b at the inner rim
and the rigid value 1/(pq) at the boundary of the periodic region. -/
def speed (p q : ℕ) (b : ℝ) (w : ℂ) : ℝ :=
  (2 - 4 * ‖w‖) * b + (4 * ‖w‖ - 1) * (1/(p*q:ℝ))

structure Pattern (p q : ℕ) (b : ℝ) (A : Book ↥(shell p q)) : Prop where
  phase : ∀ x, A.phase x = direction (value p q x.val)
  rigid : ∀ x, 1/2 ≤ ‖value p q x.val‖ → ∀ t, (A.flow.go (t,x)).val = spin p q t x.val
  collar : ∀ x y, y ∈ annulus → x.val = normal p q y → ∀ t,
    (A.flow.go (t,x)).val = normal p q (roll (speed p q b y.2) t y)
  edge : ∀ x, ‖x.val.2‖ = 4 → A.phase x = direction x.val.2 ^ p ∧
    ∀ t, (A.flow.go (t,x)).val = roll (p / (q:ℝ)) (t/p) x.val

abbrev Flow_Stmt : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → p.Coprime q →
    IsCompact (shell p q) ∧ ∀ b : ℝ, ∃ A, Pattern p q b A

abbrev Return_Stmt : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ b : ℝ, ∀ A, Pattern p q b A →
    (∀ x, 1/2 ≤ ‖value p q x.val‖ → A.flow.go ((p*q:ℝ),x) = x) ∧
    ∀ x y, ‖y.2‖ = 1/4 → x.val = normal p q y → A.phase x = direction y.2 ∧
      ∀ t, (A.flow.go (t,x)).val = normal p q (roll b t y)

end Frontier.RudolphPatternFlow
end
