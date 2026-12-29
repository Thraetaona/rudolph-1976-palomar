module

public import Frontier.RudolphZEnds.Statements
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCochainEnds
open Frontier.RudolphZEnds

noncomputable section
variable {k σ U W C Y : Type} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup W] [Module k W] [AddCommGroup C] [Module k C] [AddCommGroup Y] [Module k Y]

abbrev Chains (k σ : Type) [Field k] := σ →₀ k
abbrev Cochains (k σ : Type) [Field k] := Chains k σ →ₗ[k] k

def push (k : Type) [Field k] (e : σ ≃ σ) : Chains k σ ≃ₗ[k] Chains k σ :=
  Finsupp.domLCongr e

def pull (k : Type) [Field k] (e : σ ≃ σ) : Cochains k σ →ₗ[k] Cochains k σ where
  toFun z := z.comp (push k e).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def val (r : Cochains k σ) (i : σ) := r (Finsupp.single i 1)

/-- One-sided support, with the cochain allowed to choose its own lower bound. -/
def side (k : Type) [Field k] (h : σ → ℤ) : Submodule k (Cochains k σ) where
  carrier := {r | ∃ m : ℤ, ∀ i, h i < m → val r i = 0}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨min a b,fun i hi => ?_⟩
    change val x i + val y i = 0
    rw [ha i (lt_of_lt_of_le hi (min_le_left _ _)),hb i (lt_of_lt_of_le hi (min_le_right _ _)),
      zero_add]
  smul_mem' := by
    rintro c x ⟨a,ha⟩
    refine ⟨a,fun i hi => ?_⟩
    change c • val x i = 0
    rw [ha i hi,smul_zero]

/-- Relative two-cycles modulo boundaries in the relative chain complex. -/
abbrev denom (b : Chains k σ →ₗ[k] U) (p : W →ₗ[k] Chains k σ) :=
  (LinearMap.range p).comap (LinearMap.ker b).subtype

abbrev factor (M : Type) [AddCommGroup M] [Module k M] (s : Submodule k M) := M ⧸ s

abbrev Homology (b : Chains k σ →ₗ[k] U) (p : W →ₗ[k] Chains k σ) :=
  factor (k := k) (LinearMap.ker b) (denom b p)

/-- Given chain boundaries b and p, the two cochain identities only identify
closed and exact cochains. In particular there is no evaluation on a basis
in the assumptions, nor an injectivity assumption on deck transport of classes. -/
structure Complex (b : Chains k σ →ₗ[k] U) (p : W →ₗ[k] Chains k σ)
    (D : Cochains k σ →ₗ[k] C) (read : Cochains k σ →ₗ[k] Y) (e : σ ≃ σ) : Prop where
  chain : ∀ w, b (p w) = 0
  closed : ∀ z, D z = 0 ↔ ∀ w, z (p w) = 0
  exactAt : ∀ z, D z = 0 → (read z = 0 ↔ ∃ g : U →ₗ[k] k, z = g.comp b)
  cycles : ∀ c, b (push k e c) = 0 ↔ b c = 0
  boundaries : ∀ c, push k e c ∈ LinearMap.range p ↔ c ∈ LinearMap.range p

abbrev Escape_Stmt : Prop :=
  ∀ {k σ : Type} [Field k] (e : σ ≃ σ) (h : σ → ℤ), (∀ i, h (e i) = h i - 1) →
    ∀ z ∈ side k h, ∀ c : Chains k σ, ∃ m : ℕ, ∀ n ≥ m, (pull k e)^[n] z c = 0

abbrev Tests_Stmt : Prop :=
  ∀ {k σ U W C Y : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] [AddCommGroup C] [Module k C] [AddCommGroup Y] [Module k Y]
    (b : Chains k σ →ₗ[k] U) (p : W →ₗ[k] Chains k σ)
    (D : Cochains k σ →ₗ[k] C) (read : Cochains k σ →ₗ[k] Y)
    [FiniteDimensional k (Homology b p)] (e : σ ≃ σ) (h : σ → ℤ),
    Complex b p D read e → (∀ i, h (e i) = h i - 1) →
    let I := Fin (Module.finrank k (Homology b p))
    ∃ (a : EndTests I D read (side k h)) (d : EndTests I D read (side k (-h)))
      (cut : Cochains k σ →ₗ[k] Cochains k σ),
      a.T = pull k e ∧ d.T = pull k e.symm ∧ a.test = d.test ∧
      (∀ j, ∃ c : Chains k σ, b c = 0 ∧ ∀ z, a.test j z = z c) ∧
      (∀ z i, val (cut z) i = if 0 ≤ h i then val z i else 0) ∧
      (∀ z, cut z ∈ side k h) ∧ (∀ z, cut z - z ∈ side k (-h))

/-- A step on any lifted line normalizes each component separately.
The return stride m may be larger than one, and the step need not be monotone. -/
abbrev Line_Stmt : Prop :=
  ∀ {k : Type} [Field k] (ρ : ℤ → k) (lo hi : ℤ),
    (∀ v ≤ lo, ρ v = 0) → (∀ v ≥ hi, ρ v = 1) →
    ∀ (m : ℕ), 0 < m → ∀ (n : ℕ) (u : ℤ), u ≤ lo → hi ≤ u + n * (m:ℤ) →
      ∑ j ∈ Finset.range n, (ρ (u + (j+1:ℕ) * (m:ℤ)) - ρ (u + j * (m:ℤ))) = 1

end
end Frontier.RudolphCochainEnds
