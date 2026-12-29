module

public import Frontier.RudolphTrace8E.Proofs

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
namespace Frontier.RudolphTrace8F
open Frontier.RudolphTrace8A Frontier.RudolphTrace8B
variable {E : Type} [AddCommGroup E] [Module ℝ E]
open Frontier.RudolphTrace8Corners Frontier.RudolphTrace8D
variable {G : Type} [Group G] {g : Ambient E}
open Frontier.RudolphTrace8E


structure Motion (G : Type) [Group G] (g : Ambient E) where
  P : G →* (E ≃ₗ[ℝ] E)
  keep : ∀ a x y, g.b (P a x) (P a y) = g.b x y
  comm : ∀ a x, g.u (P a x) = P a (g.u x)

structure Graph (S : Motion G g) where
  h : Ambient (E × E)
  pairing : ∀ x y, h.b x y = g.b x.1 y.1 - g.b x.2 y.2
  act : ∀ x, h.u x = (g.u x.1,g.u x.2)
  R : Orbit G h
  chart : ∀ a x, x ∈ (R.face a).L ↔ x.2 = S.P a x.1

abbrev Graph_Stmt : Prop :=
  ∀ {E G : Type} [AddCommGroup E] [Module ℝ E] [Group G]
    {g : Ambient E} (S : Motion G g), Nonempty (Graph S)

def series (S : Motion G g) (a : G) (j : ℕ) : End ℝ E :=
  ∑ k ∈ Finset.range (j+1), (S.P (a^k)).toLinearMap

def chord (S : Motion G g) (a : G) (j : ℕ) : LinearMap.BilinForm ℝ E :=
  g.b.comp (1 - (S.P (a^j)).toLinearMap) (series S a j)

def localTerm (S : Motion G g) (a : G) (n : ℕ) :=
  (∑ j ∈ Finset.range n, character (chord S a j) g.u) / n

abbrev Power_Stmt : Prop :=
  ∀ {E G : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Group G]
    {g : Ambient E} {S : Motion G g} (M : Graph S) (a : G) (j : ℕ),
    Action (chord S a j) g.u ∧ defect M.R a (a^j) = character (chord S a j) g.u

abbrev Local_Stmt : Prop :=
  ∀ {E G : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Group G]
    [Finite G] {g : Ambient E} {S : Motion G g} (M : Graph S) (a b : G) (m n k : ℕ),
    0 < m → 0 < n → 0 < k → a^m = 1 → b^n = 1 → (a*b)^k = 1 →
    defect M.R a b = localTerm S a m + localTerm S b n - localTerm S (a*b) k

end Frontier.RudolphTrace8F
end
