module

public import Frontier.RudolphTrace8K.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical
namespace Frontier.RudolphTrace8Permutation
variable {ι : Type} [Fintype ι]

def perm (A : Equiv.Perm ι) (x : ι → ℝ) (i : ι) := x (A.symm i)

def value (A u : Equiv.Perm ι) : ℝ :=
  let n := orderOf A
  (n:ℝ)⁻¹ * ∑ r ∈ Finset.range n, RudolphTrace8G.kernel n r *
    ((∑ i : ι, if u i = i then (1:ℝ) else 0) -
      (∑ i : ι, if (A^r * u) i = i then (1:ℝ) else 0))

abbrev Calculate_Stmt : Prop :=
  ∀ {ι : Type} [Fintype ι] (A B u : Equiv.Perm ι), Commute A u → Commute B u →
    ∀ (T : Submodule ℝ ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)))
      (U : Module.End ℝ ↥T) (η : LinearMap.BilinForm ℝ ↥T),
    (∀ x y z, (x,y,z) ∈ T ↔ x+y+z = 0 ∧ x + perm A y + perm (A*B) z = 0) →
    (∀ t, (U t).val = (perm u t.val.1,perm u t.val.2.1,perm u t.val.2.2)) →
    (∀ t s, η t s = (∑ i, t.val.1 i * s.val.2.1 i) -
      (∑ i, t.val.1 i * perm A s.val.2.1 i)) →
    RudolphTrace8A.Reads η U (value A u + value B u - value (A*B) u)

end Frontier.RudolphTrace8Permutation
end
