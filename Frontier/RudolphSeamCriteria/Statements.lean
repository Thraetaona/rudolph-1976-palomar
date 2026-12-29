module

public import Frontier.RudolphSeamReturn.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamCriteria
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphSeamLines Frontier.RudolphYLine Frontier.RudolphXTurn
variable {N p : ℕ} [Fact p.Prime] {D : Forest N}
  {k V C : Type} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup C] [Module (ZMod p) C] {f : (Fin N → k) →ₗ[k] V} {z : Fin N → C}

/-- Signed positive residue of the half-translation along a returning copy. -/
def residue (p : ℕ) (i j : Fin N) := if j = i then (p-1)/2 else p-(p-1)/2

/-- The two geometric stabilizer tests pick precisely the finset used
in the cotangent count, with the correct sign when taking the lift
of the other member of an opposite pair. -/
abbrev Criteria_Stmt : Prop :=
  ∀ {N p : ℕ} [Fact p.Prime] {D : Forest N}
    {k V C : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup C] [Module (ZMod p) C] {f : (Fin N → k) →ₗ[k] V} {z : Fin N → C},
    Classified p D f z → 3 < p → (∀ j, (D.copies j).Coprime p) →
    ∀ s r : ℕ, (s : ZMod p) ≠ 0 →
    ∀ i, least D f i → ∀ j,
      (j ∈ returning D f i ↔ D.copies j ∣ p^(2*r+1)*D.copies i ∧
        ∃ n : ℕ, (s*((p-1)/2)) • z i = n • z j) ∧
      (j ∈ returning D f i →
        0 < residue p i j ∧ residue p i j < p ∧
        ((p-1)/2) • z i = residue p i j • z j ∧
        displacement D f i j p = (residue p i j : ℝ) / p)

end
end Frontier.RudolphSeamCriteria
