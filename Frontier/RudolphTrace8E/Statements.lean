module

public import Frontier.RudolphTrace8D.Proofs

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
namespace Frontier.RudolphTrace8E
open Frontier.RudolphTrace8A Frontier.RudolphTrace8B
variable {E : Type} [AddCommGroup E] [Module ℝ E]
open Frontier.RudolphTrace8Corners Frontier.RudolphTrace8D
variable {G : Type} [Group G] {g : Ambient E}


/-- An orbit of maximal isotropic subspaces under isometries commuting
with the trace operator. -/
structure Orbit (G : Type) [Group G] (g : Ambient E) where
  face : G → Face g
  move : G → E ≃ₗ[ℝ] E
  transport : ∀ a b x, move a x ∈ (face (a*b)).L ↔ x ∈ (face b).L
  iso : ∀ a x y, g.b (move a x) (move a y) = g.b x y
  comm : ∀ a x, g.u (move a x) = move a (g.u x)

def defect (R : Orbit G g) (a b : G) :=
  index (R.face 1) (R.face a) (R.face (a*b))

def mean (R : Orbit G g) (a : G) (n : ℕ) :=
  (∑ j ∈ Finset.range n, defect R a (a^j)) / n

abbrev Invariant_Stmt : Prop :=
  ∀ {E G : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Group G]
    {g : Ambient E} (R : Orbit G g) (a x y z : G),
    index (R.face (a*x)) (R.face (a*y)) (R.face (a*z)) =
      index (R.face x) (R.face y) (R.face z)

abbrev Average_Stmt : Prop :=
  ∀ {G : Type} [Group G] [Finite G] (d : G → G → ℝ),
    (∀ a b c, d a b + d (a*b) c = d a (b*c) + d b c) →
    ∃ f : G → ℝ, (∀ a b, d a b = f a + f b - f (a*b)) ∧
      ∀ a (n : ℕ), 0 < n → a^n = 1 → f a = (∑ j ∈ Finset.range n, d a (a^j)) / n

abbrev Powers_Stmt : Prop :=
  ∀ {E G : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Group G]
    [Finite G] {g : Ambient E} (R : Orbit G g) (a b : G) (m n k : ℕ),
    0 < m → 0 < n → 0 < k → a^m = 1 → b^n = 1 → (a*b)^k = 1 →
    defect R a b = mean R a m + mean R b n - mean R (a*b) k

end Frontier.RudolphTrace8E
end
