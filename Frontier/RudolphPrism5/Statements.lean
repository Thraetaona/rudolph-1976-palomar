module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphPrism5

def insert (X : Type) [TopologicalSpace X] : C(X,X × Circle) :=
  ⟨fun x => (x,1),by fun_prop⟩

def spin (X : Type) [TopologicalSpace X] : (insert X).Homotopy (insert X) where
  toFun v := (v.2,turn v.1)
  continuous_toFun := by fun_prop
  map_zero_left x := Prod.ext rfl turn.source
  map_one_left x := Prod.ext rfl turn.target

def project (X : Type) [TopologicalSpace X] : C(X × Circle,X) := ⟨Prod.fst,continuous_fst⟩

def slab (b : Tri (X × Circle) → k) (e : Edge X) := lift b (prism₁ (spin X) (of e))

abbrev Slant_Stmt : Prop :=
  ∀ {X k : Type} [TopologicalSpace X] [Field k] (b : Tri (X × Circle) → k),
    (∀ d, delta b d = 0) →
    ∃ w : closed k X, w.val = slab b ∧
      ∀ (z : closed k X) (c : C₂ X),
        lift (back b (pre k (project X) z).val) (prism₂ (spin X) c) = cup w z c

abbrev Detect_Stmt : Prop :=
  ∀ {X k : Type} [TopologicalSpace X] [Field k] (w z : closed k X),
    ∃ b : Tri (X × Circle) → k, (∀ d, delta b d = 0) ∧
      ∀ c : C₂ X, lift (back b (pre k (project X) z).val) (prism₂ (spin X) c) = cup w z c

end Frontier.RudolphPrism5
end
