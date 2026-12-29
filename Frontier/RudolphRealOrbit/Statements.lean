module

public import Frontier.RudolphInteger.Statements
public import Frontier.RudolphReal.Statements
public import Frontier.RudolphOrbitSpan.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphRealOrbit
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphInteger
  Frontier.RudolphOrbitSpan Frontier.RudolphCircle Frontier.RudolphCyclicRank
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]

def SmallInt {Y : Type} [TopologicalSpace Y] (q : C(Y,X)) : Prop :=
  ∃ S : Set (Tri X), S.Finite ∧ ∀ c : C₂ Y, boundary2 c = 0 →
    ∃ w, c - boundary3 w ∈ AddSubgroup.closure
      (FreeAddCommGroup.of '' {u : Tri Y | q.comp u ∈ S})

/-- Integral generators up to any chosen degree-one translation. -/
abbrev Integer_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {π : Travel x →+ G} {W : FiberBundleCore X X G} (h : Regular π W)
    (l : G →+ ℤ) [Finite l.ker] (a : G), l a = 1 →
    SmallInt (⟨W.proj,W.continuous_proj⟩ : C(W.TotalSpace,X)) →
    ∃ R : ℤ → D W.TotalSpace →+ D W.TotalSpace, (∀ x, R 0 x = x) ∧
      (∀ n m x, R n (R m x) = R (n+m) x) ∧
      (∀ n (v : Z W.TotalSpace), ∃ w : Z W.TotalSpace,
        w.val = push₂ ⟨deck W (n • a),h.acts _⟩ v.val ∧ R n (cl _ v) = cl _ w) ∧
      ∃ S : Set (D W.TotalSpace), S.Finite ∧
        AddSubgroup.closure {x | ∃ s ∈ S, ∃ n : ℤ, x = R n s} = ⊤

abbrev Passage_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {π : Travel x →+ G} {W : FiberBundleCore X X G}, Regular π W →
    ∀ (l : G →+ ℤ) [Finite l.ker] (a : G), l a = 1 →
    SmallInt (⟨W.proj,W.continuous_proj⟩ : C(W.TotalSpace,X)) →
    ∀ (p : ℕ) [Fact p.Prime], Module.Finite (ZMod p) (H2 (ZMod p) W.TotalSpace) →
      Module.Finite ℝ (H2 ℝ W.TotalSpace)

end
end Frontier.RudolphRealOrbit
