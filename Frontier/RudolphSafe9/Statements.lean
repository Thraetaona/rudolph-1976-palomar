module

public import Frontier.RudolphConnector9J.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Set Complex Frontier.RudolphConnector9 Frontier.RudolphSplice5Clip
namespace Frontier.RudolphSafe9

/-- Linear contraction and signed shift inside the inner disk, tapering to the identity. -/
def fade (t : ℝ) := min 1 (4*(1-t))
def scale (t : ℝ) := 1-(7/8)*fade t
def pole (s : ℝ) : ℂ := ⟨0,s/2⟩
def shift (s : ℝ) (z : ℂ) := fade ‖z‖ • pole s + scale ‖z‖ • z

abbrev Move_Stmt : Prop :=
  ∀ {s : ℝ}, s^2 = 1 → Continuous (shift s) ∧ Function.Injective (shift s) ∧
    (∀ z : ℂ, ‖shift s z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → ∃ x, ‖x‖ ≤ 1 ∧ shift s x = z) ∧
    (∀ z : ℂ, ‖z‖ = 1 → shift s z = z)

/-- The actual fork expression is affine on the indicated part of the old picture.
    The output is again in that part of the unit disk. -/
abbrev Guard_Stmt : Prop :=
  ∀ {s r : ℝ}, s^2 = 1 → 0 < r → r < 1/2 →
  ∀ {c : ℂ → ℂ}, Clips s (1/4) (1/4/2) (1-r^2) c →
  ∀ {P : Type} [TopologicalSpace P] {m : ℕ} {l : Fin m → C(Circle,P)}
    {b : C(Circle,P)} {f : Hull P m → ℂ}, Picture l b f →
    Picture l b (shift s ∘ f) ∧
    ∀ x, ‖f x‖ ≤ 3/4 →
      let R := Real.sqrt (1-r^2)
      let y := R⁻¹ • c (R • (shift s ∘ f) x)
      y = pole s + (1/8 : ℝ) • f x ∧ ‖y‖ ≤ 3/4

end Frontier.RudolphSafe9
end
