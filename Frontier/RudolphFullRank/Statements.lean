module

public import Frontier.RudolphCap.Statements
public import Frontier.RudolphCocycles.Proofs
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFullRank
open Frontier.RudolphSingular Frontier.RudolphCocycles Frontier.RudolphCap
  Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled
  Frontier.RudolphDiskExterior
noncomputable section

def old (d : Loop) (e : OpenPartialHomeomorph E E) (a : ℝ) : Set ↥(complement d) :=
  {x | x.val ∈ outer e a}

/-- The actual restriction map from the entire surgery boundary is
injective on first cohomology for every covering of the disk exterior. -/
abbrev Full_Stmt : Prop :=
  ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}, Tube d e r → 0 < a → a < r →
    ∀ {Y : Type} [TopologicalSpace Y] (p : Y → ↥(complement d)), IsCoveringMap p →
      ∃ i : C(↥(p ⁻¹' old d e a),↥(p ⁻¹' full d e a)), (∀ x, (i x).val = x.val) ∧
        ∀ (k : Type) [Field k], Function.Injective (induced k i) ∧
          (Module.Finite k (H1 k ↥(p ⁻¹' old d e a)) →
            Module.Finite k (H1 k ↥(p ⁻¹' full d e a)))

end
end Frontier.RudolphFullRank
