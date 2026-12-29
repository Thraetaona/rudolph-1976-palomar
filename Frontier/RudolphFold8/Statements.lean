module

public import Frontier.RudolphColour8.Proofs
public import Frontier.RudolphTiles8Pair.Proofs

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
namespace Frontier.RudolphFold8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphStar8 Frontier.RudolphGluing8
variable {ι : Type}

open Frontier.RudolphTiles8Lift Frontier.RudolphTiles8Pair Frontier.RudolphColour8
variable {Y : Type} [TopologicalSpace Y] {f : C(X,Y)} {h : C(Y,Δ2)} {d e : Tri Y}
  {p n : ι → Tri X} {A B : Equiv.Perm ι}

def U (g : C(X,Δ2)) := {x | ((g x).val.1:ℝ) < 1}
def V (g : C(X,Δ2)) := {x | ((g x).val.2:ℝ) < (g x).val.1}
def W (g : C(X,Δ2)) := {x | 0 < ((g x).val.2:ℝ)}

def Fold (d e : Tri Y) (h : C(Y,Δ2)) :=
  (∀ t, h (d t) = t) ∧ (∀ t, h (e t) = t) ∧
  (∀ x, x = d (h x) ∨ x = e (h x)) ∧
  ∀ t, d t = e t → (t.val.2:ℝ) = 0 ∨ (t.val.1:ℝ) = 1 ∨ (t.val.1:ℝ) = t.val.2

abbrev Index_Stmt : Prop :=
  ∀ {X Y ι : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [Fintype ι] [Nonempty ι] {f : C(X,Y)} {d e : Tri Y} {h : C(Y,Δ2)} {p n : ι → Tri X},
    Fold d e h → Faces f d p → Faces f e n →
    ∀ (L R : Set X) (shift : Equiv.Perm ι),
      (∀ x ∈ L, x ∈ R → regular (h (f x))) →
      (∀ x ∈ L, x ∈ R → ∀ i, d (h (f x)) = e (h (f x)) →
        p i (h (f x)) = n (shift i) (h (f x))) →
      ∃ a : X → ι, Constant L R a ∧ ∀ x ∈ L, x ∈ R → ∀ i,
        p i (h (f x)) = x ∨ n (shift i) (h (f x)) = x → a x = i

abbrev Stars_Stmt : Prop :=
  ∀ {X Y ι : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [Fintype ι] [Nonempty ι] {f : C(X,Y)} {d e : Tri Y} {h : C(Y,Δ2)}
    {A B : Equiv.Perm ι} {p n : ι → Tri X},
    Fold d e h → Faces f d p → Faces f e n → Both A B p n → Nonempty (Stars A B p)

end Frontier.RudolphFold8
end
