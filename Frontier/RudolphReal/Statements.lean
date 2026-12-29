module

public import Frontier.RudolphRefined.Statements
public import Frontier.RudolphZZCochainLaurent.Statements
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphReal
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphCharacters
  Frontier.RudolphLift Frontier.RudolphTransport Frontier.RudolphTower Frontier.RudolphWedge
noncomputable section

/-- Lifting finiteness through a finite-by-cyclic quotient, without a chain model. -/
abbrev Kernel_Stmt : Prop :=
  ∀ {P G : Type} [AddGroup P] [AddGroup.FG P] [AddGroup G]
    (π : P →+ G) (l : G →+ ℤ) [Finite l.ker] (t : P), l (π t) = 1 →
    ∀ (p : ℕ) [Fact p.Prime] [Finite (π.ker →+ ZMod p)], Module.Finite ℝ (π.ker →+ ℝ)

def closed (Y : Type) [TopologicalSpace Y] :
    Submodule ℝ (Edge Y → ℝ) where
  carrier := {z | ∀ f : Tri Y, z (e01 f) + z (e12 f) = z (e02 f)}
  zero_mem' := fun _ => zero_add _
  add_mem' := fun {_ _} ha hb f => (add_add_add_comm _ _ _ _).trans
    (congrArg₂ (· + ·) (ha f) (hb f))
  smul_mem' := fun r _ ha f => (smul_add r _ _).symm.trans (congrArg (r • ·) (ha f))

def coboundary (Y : Type) [TopologicalSpace Y] :
    Submodule ℝ (closed Y) where
  carrier := {z | ∃ u : Y → ℝ, ∀ e, z.val e = u (e 1) - u (e 0)}
  zero_mem' := ⟨fun _ => 0,fun _ => (sub_self _).symm⟩
  add_mem' := by
    rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u + v,fun e => (congrArg₂ (· + ·) (hu e) (hv e)).trans (sub_add_sub_comm ..)⟩
  smul_mem' := by
    rintro r a ⟨u,hu⟩
    exact ⟨r • u,fun e => (congrArg (r • ·) (hu e)).trans (smul_sub ..)⟩

abbrev H1 (Y : Type) [TopologicalSpace Y] := (closed Y) ⧸ (coboundary Y)

abbrev Pairing_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {π : Travel x →+ G} {W : FiberBundleCore X X G} (R : Regular π W),
    ∃ e : H1 W.TotalSpace ≃ₗ[ℝ] (π.ker →+ ℝ),
      ∀ (z : closed W.TotalSpace) (q : Path (⟨x,(0 : G)⟩ : W.TotalSpace) ⟨x,(0 : G)⟩)
        (g : π.ker), g.val = cls (q.map R.cover.continuous) →
        e (Submodule.Quotient.mk z) g = z.val q.toContinuousMap

/-- No triangulation, duality, or characteristic-zero rank hypothesis.
The exponent identity occurs verbatim in the all-disks conclusion. -/
abbrev Real_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {x : X} [AddGroup.FG (Travel x)]
    {ρ : Travel x →+ ℤ} {t : Travel x} {Z : FiberBundleCore X X ℤ}
    (m : Meridian ρ t) (p : ℕ) [Fact p.Prime],
    let E := values ρ.ker p
    ∀ (T : E ≃ₗ[ZMod p] E) (M s : ℕ),
      let C := center T M s
      ∀ (U : C ≃ₗ[ZMod p] C) (B : E →+ E →+ C)
        (H : Refinement ρ t Z (action ρ T) (action ρ U) (abelian _ p ∘ strip m) B),
        let _ := H.add
        let _ := H.top
        (∀ g : H.l.ker, p • g = 0) →
        Module.Finite ℝ (H.π.ker →+ ℝ) ∧ Module.Finite ℝ (H1 H.W.TotalSpace)

end
end Frontier.RudolphReal
