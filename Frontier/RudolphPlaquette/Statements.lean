module

public import Frontier.RudolphOnSheets.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPlaquette
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

/-- Incidences of one oriented edge in the translates of its graph rectangle.
The two steps are n p and n q, with n the number of copies. -/
def corners (k : Type) [Field k] (a b j : ℕ) : k :=
  (if j = 0 then 1 else 0) - (if j = a then 1 else 0) -
    (if j = b then 1 else 0) + (if j = a+b then 1 else 0)

def coeff {k : Type} [Field k] (d : ℕ) (w : k) (v : ℕ → k) : k :=
  ∑ j ∈ Finset.range d, (w⁻¹)^j * v j

abbrev Forward_Stmt : Prop :=
  ∀ {k : Type} [Field k] (d : ℕ) (w : k) (v : ℕ → k),
    w ≠ 0 → w^d = 1 → v d = v 0 →
      coeff d w (fun j => v (j+1)) = w * coeff d w v

abbrev Corners_Stmt : Prop :=
  ∀ {k : Type} [Field k] {S n p q : ℕ} (z : k), orderOf z = S → S ≠ 0 →
    0 < n → 2 ≤ p → p < q → n * (p*q) ∣ S →
    ∀ a ∈ exps S n p q, let w := z^a
      w ≠ 0 ∧ w^(n*(p*q)) = 1 ∧
      coeff (n*(p*q)) w (corners k (n*p) (n*q)) ≠ 0

/-- Node-supported probes suffice even when distinct nodes have identical spectra. -/
abbrev Reach_Stmt : Prop :=
  ∀ {k : Type} [Field k] {ι J : Type} [Fintype ι]
    (node : ι → J) (lam : ι → k) (P : Submodule k (ι → k)),
    (∀ i j, node i = node j → lam i = lam j → i = j) →
    (∀ z ∈ P, (fun i => lam i * z i) ∈ P) →
    (∀ i, ∃ z ∈ P, z i ≠ 0 ∧ ∀ j, node i ≠ node j → z j = 0) →
    P = ⊤

end
end Frontier.RudolphPlaquette
