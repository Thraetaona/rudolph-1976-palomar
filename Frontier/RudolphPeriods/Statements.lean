module

public import Frontier.RudolphZZZZZApply.Statements
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPeriods
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphCharacters
  Frontier.RudolphLift Frontier.RudolphTransport
noncomputable section


/-- The comparison is pinned to actual projected loops, including the order convention. -/
abbrev Loops_Stmt : Prop :=
  ∀ {Y A : Type} [TopologicalSpace Y] [AddGroup A] [TopologicalSpace A]
    {y : Y} {ρ : Travel y →+ A} {Z : FiberBundleCore Y Y A} (R : Regular ρ Z),
    ∃ i : Travel (⟨y,(0 : A)⟩ : Z.TotalSpace) ≃+ ρ.ker,
      ∀ q : Path (⟨y,(0 : A)⟩ : Z.TotalSpace) ⟨y,(0 : A)⟩,
        (i (cls q)).val = cls (q.map R.cover.continuous)

def closed (Y : Type) [TopologicalSpace Y] (p : ℕ) :
    Submodule (ZMod p) (Edge Y → ZMod p) where
  carrier := {z | ∀ f : Tri Y, z (e01 f) + z (e12 f) = z (e02 f)}
  zero_mem' := fun _ => zero_add _
  add_mem' := fun {_ _} ha hb f => (add_add_add_comm _ _ _ _).trans
    (congrArg₂ (· + ·) (ha f) (hb f))
  smul_mem' := fun r _ ha f => (smul_add r _ _).symm.trans (congrArg (r • ·) (ha f))

def coboundary (Y : Type) [TopologicalSpace Y] (p : ℕ) :
    Submodule (ZMod p) (closed Y p) where
  carrier := {z | ∃ u : Y → ZMod p, ∀ e, z.val e = u (e 1) - u (e 0)}
  zero_mem' := ⟨fun _ => 0,fun _ => (sub_self _).symm⟩
  add_mem' := by
    rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u + v,fun e => (congrArg₂ (· + ·) (hu e) (hv e)).trans (sub_add_sub_comm ..)⟩
  smul_mem' := by
    rintro r a ⟨u,hu⟩
    exact ⟨r • u,fun e => (congrArg (r • ·) (hu e)).trans (smul_sub ..)⟩

abbrev H1 (Y : Type) [TopologicalSpace Y] (p : ℕ) := (closed Y p) ⧸ (coboundary Y p)

def pull {Y : Type} [TopologicalSpace Y] {p : ℕ} (f : C(Y,Y)) (z : closed Y p) :
    closed Y p := ⟨fun e => z.val (f.comp e),fun d => z.property (f.comp d)⟩

/-- The duality in degree one is the ordinary quotient by vertex coboundaries.
The second identity fixes the generator of the translation on cochains. -/
abbrev Compare_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {y : Y} {ρ : Travel y →+ ℤ}
    {Z : FiberBundleCore Y Y ℤ} (R : Regular ρ Z) (p : ℕ),
    ∃ e : H1 Z.TotalSpace p ≃ₗ[ZMod p] Module.Dual (ZMod p) (values ρ.ker p),
      (∀ (z : closed Z.TotalSpace p) (q : Path (⟨y,(0 : ℤ)⟩ : Z.TotalSpace) ⟨y,(0 : ℤ)⟩)
        (g : ρ.ker), g.val = cls (q.map R.cover.continuous) →
        e (Submodule.Quotient.mk z) (abelian _ p g) = z.val q.toContinuousMap) ∧
      ∀ (t : Path y y), ρ (cls t) = 1 →
      ∀ T : values ρ.ker p ≃ₗ[ZMod p] values ρ.ker p,
        (∀ g, abelian _ p (rotate ρ (cls t) g) = T (abelian _ p g)) →
        ∀ z : closed Z.TotalSpace p,
          e (Submodule.Quotient.mk (pull ⟨deck Z 1,R.acts 1⟩ z)) = T.toLinearMap.dualMap (e (Submodule.Quotient.mk z))

abbrev Finite_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {y : Y} [AddGroup.FG (Travel y)]
    {ρ : Travel y →+ ℤ} {Z : FiberBundleCore Y Y ℤ} (_ : Regular ρ Z)
    (t : Travel y), Meridian ρ t → ∀ (p : ℕ) [Fact p.Prime],
    Finite (H1 Z.TotalSpace p) ∧ Module.Finite (ZMod p) (H1 Z.TotalSpace p)

end
end Frontier.RudolphPeriods
