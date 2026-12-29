module

public import Frontier.RudolphReturn7G.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7H
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Frontier.RudolphReturn7F
open Frontier.RudolphCaps5Band

abbrev Widen_Stmt : Prop :=
  ∀ {T r}, Ready T r → ∀ {s : ℂ}, s ≠ 0 → 4 * ‖s‖ ≤ r →
    ∀ {p q : ℕ}, 0 < q → ∀ {A}, Marked T r (p/q:ℝ) A → Rotational A (faceSet T r) →
      ∃ B, Marked (resize T s) 4 (p/q:ℝ) B ∧ IncAt A B 1 ∧
        (∀ x, x.val ∉ outside T r → Turns B q x) ∧ Rotational B (faceSet (resize T s) 4)

abbrev Insert_Stmt : Prop :=
  ∀ {T}, Ready T 4 → ∀ {p q : ℕ}, 0 < p → 0 < q → p.Coprime q →
    ∀ {A}, Marked T 4 (p/q:ℝ) A → Rotational A (faceSet T 4) → ∀ b,
      ∃ D, Marked (cable T p q) (1/4) b D ∧ IncAt A D p ∧
        Rotational D (faceSet (cable T p q) (1/4)) ∧
        ∃ C e, Pattern p q b C ∧ Site C D 1 e ∧
          (∀ x, (e x).val = T x.val) ∧ Clear e (faceSet (cable T p q) (1/4))

end Frontier.RudolphReturn7H
end
