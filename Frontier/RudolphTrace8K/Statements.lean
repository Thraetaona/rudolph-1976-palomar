module

public import Frontier.RudolphTrace8F.Proofs
public import Frontier.RudolphTrace8J.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open Module
open scoped Classical
namespace Frontier.RudolphTrace8K
open Frontier.RudolphTrace8A Frontier.RudolphTrace8B
variable {E : Type} [AddCommGroup E] [Module ℝ E]
open Frontier.RudolphTrace8Corners Frontier.RudolphTrace8D
variable {G : Type} [Group G] {g : Ambient E}
open Frontier.RudolphTrace8E
open Frontier.RudolphTrace8F Frontier.RudolphTrace8I Frontier.RudolphTrace8J
variable {S : Motion G g}


def moment (S : Motion G g) (a : G) (n : ℕ) := LinearMap.trace ℝ E (fourierOp (S.P a) n * g.u)

abbrev Radical_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {ω : LinearMap.BilinForm ℝ E} {u : End ℝ E}, Action ω u →
    ∀ J : End ℝ E, (∀ x, u (J x) = J (u x)) →
    (∀ x y, ω x (J (J y)) = -ω x y) →
    (∀ x, (J x = 0 ∧ ∀ y, ω y x = 0) ∨ 0 < ω x (J x)) →
    character ω u = LinearMap.trace ℝ E (J * u)

abbrev Moment_Stmt : Prop :=
  ∀ {E G : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Group G]
    {g : Ambient E} (S : Motion G g), (∀ x, x ≠ 0 → 0 < g.b x x) →
    ∀ (a : G) (n : ℕ), 0 < n → a^n = 1 → localTerm S a n = moment S a n

abbrev Triangle_Stmt : Prop :=
  ∀ {E G : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Group G]
    [Finite G] {g : Ambient E} {S : Motion G g} (M : Graph S),
    (∀ x, x ≠ 0 → 0 < g.b x x) →
    ∀ (a b : G) (m n k : ℕ), 0 < m → 0 < n → 0 < k → a^m = 1 → b^n = 1 → (a*b)^k = 1 →
    Reads (area (M.R.face 1) (M.R.face a) (M.R.face (a*b)))
      (turn (M.R.face 1) (M.R.face a) (M.R.face (a*b)))
      (moment S a m + moment S b n - moment S (a*b) k)

end Frontier.RudolphTrace8K
end
