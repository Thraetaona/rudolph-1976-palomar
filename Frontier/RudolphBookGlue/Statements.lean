module

public import Frontier.RudolphPatternChart.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart
namespace Frontier.RudolphBookGlue

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure Book (X : Type) [TopologicalSpace X] where
  phase : C(X,Circle)
  flow : Motion X
  advance : ∀ t x, phase (flow.go (t,x)) = cis t * phase x

def Scales (A : Book X) (p : ℕ) (B : Book X) : Prop :=
  (∀ x, B.phase x = A.phase x ^ p) ∧ ∀ t x, B.flow.go (t,x) = A.flow.go (t/p,x)

def Mirrors (A : Book X) (B : Book X) : Prop :=
  (∀ x, B.phase x = (A.phase x)⁻¹) ∧ ∀ t x, B.flow.go (t,x) = A.flow.go (-t,x)

/-- The field and phase agree at every time on the entire chart. -/
def Reads {S : Set Z} (A : Book X) (i : X → Z) (B : Book ↥S) : Prop :=
  ∀ x y, y.val = i x → B.phase y = A.phase x ∧
    ∀ t, (B.flow.go (t,y)).val = i (A.flow.go (t,x))

def Compatible (A : Book X) (i : X → Z) (B : Book Y) (j : Y → Z) : Prop :=
  ∀ x y, i x = j y → A.phase x = B.phase y ∧
    ∀ t, i (A.flow.go (t,x)) = j (B.flow.go (t,y))

abbrev Scale_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (A : Book X),
    (∃ B, Mirrors A B) ∧ ∀ p : ℕ, 0 < p → ∃ B, Scales A p B

/-- Glue along a compact cover. Membership in each piece is allowed to be
arbitrary on the joint torus, even for the translated points. -/
abbrev Glue_Stmt : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [T2Space Z]
    (A : Book X) (B : Book Y) (i : X → Z) (j : Y → Z),
    Continuous i → Continuous j → Function.Injective i → Function.Injective j →
    Compatible A i B j → ∀ S : Set Z, S = range i ∪ range j →
    IsCompact S ∧ ∃ D : Book ↥S, Reads A i D ∧ Reads B j D

end Frontier.RudolphBookGlue
end
