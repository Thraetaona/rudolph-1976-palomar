module

public import Frontier.RudolphFieldShift.Proofs
public import Frontier.RudolphReal.Statements
public import Frontier.RudolphFilled.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCocycles
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphFilled
  Frontier.RudolphTube Frontier.RudolphCochainEnds Frontier.RudolphCochainCover
open scoped unitInterval
noncomputable section

variable (k : Type) [Field k] (Y : Type) [TopologicalSpace Y]

/-- Same cocycle convention as Periods and Real, over an arbitrary field. -/
def closed : Submodule k (Edge Y → k) where
  carrier := {z | ∀ f : Tri Y, z (e01 f) + z (e12 f) = z (e02 f)}
  zero_mem' := fun _ => zero_add _
  add_mem' := fun {_ _} ha hb f => (add_add_add_comm _ _ _ _).trans
    (congrArg₂ (· + ·) (ha f) (hb f))
  smul_mem' := fun r _ ha f => (smul_add r _ _).symm.trans (congrArg (r • ·) (ha f))

def coboundary : Submodule k (closed k Y) where
  carrier := {z | ∃ u : Y → k, ∀ e, z.val e = u (e 1) - u (e 0)}
  zero_mem' := ⟨fun _ => 0,fun _ => (sub_self _).symm⟩
  add_mem' := by
    rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u + v,fun e => (congrArg₂ (· + ·) (hu e) (hv e)).trans (sub_add_sub_comm ..)⟩
  smul_mem' := by
    rintro r a ⟨u,hu⟩
    exact ⟨r • u,fun e => (congrArg (r • ·) (hu e)).trans (smul_sub ..)⟩

abbrev H1 := (closed k Y) ⧸ (coboundary k Y)

variable {k Y} {X : Type} [TopologicalSpace X]

def pull (f : C(X,Y)) (z : closed k Y) : closed k X :=
  ⟨fun e => z.val (f.comp e),fun a => z.property (f.comp a)⟩

/-- H¹ via a particular homotopy equivalence. -/
def Compare (k : Type) [Field k] (i : C(X,Y)) (r : C(Y,X)) : Prop :=
  ∃ e : H1 k Y ≃ₗ[k] H1 k X,
    (∀ z : closed k Y, e ((coboundary k Y).mkQ z) = (coboundary k X).mkQ (pull i z)) ∧
    ∀ z : closed k X, e.symm ((coboundary k X).mkQ z) = (coboundary k Y).mkQ (pull r z)

/-- The zero slice and projection are used on every component. -/
abbrev Product_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (h : X × ℝ ≃ₜ Y)
    (k : Type) [Field k],
    Compare k (⟨fun x => h (x,0),by fun_prop⟩ : C(X,Y))
      (⟨fun y => (h.symm y).1,by fun_prop⟩ : C(Y,X))

/-- The lift is fixed on the whole compact exterior. -/
abbrev Lift_Stmt : Prop :=
  ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}, Tube d e r → 0 < a → a < r →
    ∀ {Y : Type} [TopologicalSpace Y] (p : Y → ↥(complement d)), IsCoveringMap p →
      let D := p ⁻¹' K d e a
      let i : C(↥D,Y) := ⟨Subtype.val,continuous_subtype_val⟩
      ∃ q : C(Y,↥D), (∀ y : ↥D, q y.val = y) ∧
        (ContinuousMap.id Y).Homotopic (i.comp q) ∧ ∀ (k : Type) [Field k], Compare k i q

end
end Frontier.RudolphCocycles
