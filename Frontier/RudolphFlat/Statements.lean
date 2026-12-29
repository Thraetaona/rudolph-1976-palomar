module

public import Frontier.RudolphCircle.Statements
public import Frontier.RudolphCompact.Statements
public import Frontier.RudolphSmoothBoundary.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFlat
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphSmoothBoundary
  Frontier.RudolphCompact Frontier.RudolphCircle
open scoped unitInterval
noncomputable section

abbrev X := ↥(complement standard)

/-- true selects the inverse meridian, with the normal coordinate the second ℂ. -/
def wind (b : Bool) (z : Circle) : Circle := if b then z⁻¹ else z

def normal (b : Bool) : C(Circle,X) where
  toFun z := ⟨(0,(wind b z : ℂ)),by
    refine ⟨by simp [ball4,radiusSq,Complex.normSq_eq_norm_sq],?_⟩
    rintro ⟨v,_,hv⟩
    exact Circle.coe_ne_zero _ (congrArg Prod.snd hv).symm⟩
  continuous_toFun := by
    cases b <;> simp only [wind, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

def meridian (b : Bool) := turn.map (normal b).continuous

abbrev Deform_Stmt : Prop :=
  ∀ b : Bool, ∃ r : C(X,Circle), (∀ z, r (normal b z) = z) ∧
    ∃ H : (normal b |>.comp r).Homotopy (ContinuousMap.id X),
      ∀ t z, H (t,normal b z) = normal b z

abbrev Base_Stmt : Prop :=
  Compress X ∧ (∀ x : X, AddGroup.FG (Travel x)) ∧
    ∀ b : Bool, normal b 1 ∈ rim standard ∧ ∀ t, meridian b t ∈ rim standard

end
end Frontier.RudolphFlat
