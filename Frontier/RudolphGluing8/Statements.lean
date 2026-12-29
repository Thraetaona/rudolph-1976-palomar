module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphGluing8


variable {X : Type} [TopologicalSpace X]

def InSet (U : Set X) (e : Edge X) := ∀ t, e t ∈ U
def Integral (U : Set X) (f : X → ℝ) (z : Edge X → ℝ) :=
  ∀ e, InSet U e → z e = f (e 1) - f (e 0)
def Agree (U V : Set X) (f g : X → ℝ) :=
  ∀ e : Edge X, InSet U e → InSet V e → f (e 1) - g (e 1) = f (e 0) - g (e 0)

abbrev Two_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {U V : Set X}, IsOpen U → IsOpen V →
    ∀ {g r : Edge X → ℝ}, Local U g → Local V r →
    (∀ e, InSet U e → InSet V e → g e = r e) →
    ∃ z : Edge X → ℝ, Local (U ∪ V) z ∧
      (∀ e, InSet U e → z e = g e) ∧ (∀ e, InSet V e → z e = r e)

abbrev Three_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {U V W : Set X}, IsOpen U → IsOpen V → IsOpen W →
    U ∪ V ∪ W = univ → ∀ {f g h : X → ℝ},
    Agree U V f g → Agree V W g h → Agree U W f h →
    ∃ z : closed ℝ X, Integral U f z.val ∧ Integral V g z.val ∧ Integral W h z.val

end Frontier.RudolphGluing8
end
