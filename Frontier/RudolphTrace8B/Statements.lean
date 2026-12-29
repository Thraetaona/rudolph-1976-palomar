module

public import Frontier.RudolphTrace8A.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3800000
noncomputable section
open Frontier.RudolphXHodge Frontier.RudolphHandles5Metric Module Function
open scoped Classical
namespace Frontier.RudolphTrace8B
open Frontier.RudolphTrace8A
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {ω : LinearMap.BilinForm ℝ E} {η : LinearMap.BilinForm ℝ F}
  {u : End ℝ E} {v : End ℝ F} {r s : ℝ}


def Coisotropic (ω : LinearMap.BilinForm ℝ E) (t : F →ₗ[ℝ] E) : Prop :=
  ∀ z, (∀ x, ω (t x) z = 0) → ∃ y, t y = z

abbrev Descent_Stmt : Prop :=
  ∀ {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {ω : LinearMap.BilinForm ℝ E} {η : LinearMap.BilinForm ℝ F}
    {u : End ℝ E} {v : End ℝ F} {r s : ℝ},
    Reads ω u r → Reads η v s → ∀ t : F →ₗ[ℝ] E,
      (∀ x, u (t x) = t (v x)) → (∀ x y, ω (t x) (t y) = η x y) →
      Coisotropic ω t → r = s

abbrev Unique_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {ω : LinearMap.BilinForm ℝ E}
    {u : End ℝ E} {r s : ℝ}, Reads ω u r → Reads ω u s → r = s

/-- Polarization of the nondegenerate quotient. -/
def character (ω : LinearMap.BilinForm ℝ E) (u : End ℝ E) : ℝ :=
  if h : ∃ r, Reads ω u r then h.choose else 0

abbrev Realization_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {ω : LinearMap.BilinForm ℝ E} {u : End ℝ E}, Action ω u → Reads ω u (character ω u)

end Frontier.RudolphTrace8B
end
