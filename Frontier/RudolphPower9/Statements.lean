module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphJoined8.Proofs
public import Frontier.RudolphLive8.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
open scoped Classical

namespace Frontier.RudolphPower9

def raise (n : ℕ) : C(Disc,Disc) :=
  ⟨fun x => ⟨x.val^n,by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) x.property⟩,
    by fun_prop⟩

def inside {n : ℕ} (h : 0 < n) (x : Core) : Core :=
  ⟨x.val^n,by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) x.property h.ne'⟩

abbrev Power_Stmt : Prop :=
  ∀ {n : ℕ} (hn : 0 < n), Function.Surjective (raise n) ∧ IsOpenMap (raise n) ∧
    (∀ y, (raise n ⁻¹' {y}).Finite) ∧
    (∀ x : Disc, x.val ≠ 0 → ∃ U : Set Disc, IsOpen U ∧ x ∈ U ∧ InjOn (raise n) U) ∧
    (∀ z, raise n (edge z) = edge (z^n)) ∧
    (∀ z, raise n (includeCore z) = includeCore (inside hn z)) ∧
    inside hn zero = zero

end Frontier.RudolphPower9
end
