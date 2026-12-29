module

public import Frontier.RudolphTrace8Corners.Proofs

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
namespace Frontier.RudolphTrace8D
open Frontier.RudolphTrace8A Frontier.RudolphTrace8B
variable {E : Type} [AddCommGroup E] [Module ℝ E]
open Frontier.RudolphTrace8Corners
variable {g : Ambient E} (A B C D : Face g)


abbrev Divide_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {g : Ambient E} (A B C D : Face g),
    square A B C D = index A B C + index A C D

abbrev Cycle_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {g : Ambient E} (A B C D : Face g),
    index A B C = index B C A ∧ square A B C D = square B C D A

abbrev Cocycle_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {g : Ambient E} (A B C D : Face g),
    index A B C + index A C D = index A B D + index B C D

end Frontier.RudolphTrace8D
end
