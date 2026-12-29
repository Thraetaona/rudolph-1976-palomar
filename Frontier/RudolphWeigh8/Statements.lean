module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphTrace8B.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphWeigh8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphTrace8A Frontier.RudolphTrace8B Frontier.RudolphXHodge
  Frontier.RudolphOriented Frontier.RudolphCircle
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

abbrev Pull_Stmt : Prop :=
  ∀ {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {ω : LinearMap.BilinForm ℝ F} {u : Module.End ℝ F} {r : ℝ}, Reads ω u r →
    ∀ (f : E →ₗ[ℝ] F) (v : Module.End ℝ E), Function.Surjective f →
      (∀ x, f (v x) = u (f x)) → Reads (ω.comp f f) v r

abbrev Scale_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {ω : LinearMap.BilinForm ℝ E}
    {u : Module.End ℝ E}, Reads ω u 0 → ∀ c : ℝ, c ≠ 0 → Reads (c • ω) u 0

/-- A single nonzero global degree, of either sign. -/
def Related (d a : C₂ X) :=
  ∃ m k : ℤ, m ≠ 0 ∧ k ≠ 0 ∧ ∃ w : C₃ X, m • d - k • a = boundary3 w

abbrev Chains_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d a : C₂ X} {ω : LinearMap.BilinForm ℝ (H1 ℝ X)}
    {v : C(X,X)}, reads d ω → Reads ω (pull ℝ v) 0 → Related d a →
    ∀ (η : LinearMap.BilinForm ℝ (closed ℝ X)), (∀ z w, η z w = cup z w a) →
      Reads η (pre ℝ v) 0

end Frontier.RudolphWeigh8
end
