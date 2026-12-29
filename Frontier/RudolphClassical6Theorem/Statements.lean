module

public import Frontier.RudolphClassical6Links.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
open Set Complex Filter Topology Polynomial
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothUnitary Frontier.RudolphSmoothArc

namespace Frontier.RudolphClassical6Theorem
open Frontier.RudolphClassical6Links Frontier.RudolphClassical6Shell
  Frontier.RudolphClassical6Values Frontier.RudolphAmbientOriented Frontier.RudolphImageScope

def Family {n : ℕ} (L : Curve → Loop) (F : Fin n → Curve) : Prop :=
  (∀ i, ¬ Ambient (L (F i)) standard) ∧
  ∀ i j, Ambient (L (F i)) (L (F j)) → i = j

/-- Regions of an arbitrary binary sum tree are still allowed to be empty. -/
def Annular (L : Curve → Loop) : Prop :=
  ∀ {n : ℕ} (F : Fin n → Curve), Family L F →
    ∀ {m : ℕ} (idx : Fin m → Fin n) (pos : Fin m → Bool) k,
      ImageSum (List.ofFn (occurrence (L ∘ F) idx pos)) k →
        ToUnknot k → ∀ i, count idx pos i = 0

def Free {G : Type} [AddCommGroup G] (L : Curve → Loop) (cl : Loop → G) : Prop :=
  ∀ {n : ℕ} (F : Fin n → Curve), Family L F → LinearIndependent ℤ (cl ∘ L ∘ F)

abbrev Annular_Stmt : Prop := ∀ {L}, Links L → (Rudolph ↔ Annular L)

/-- Any concordance group realization satisfying the four defining laws
reads the same zero class on all expansions with the same signed counts. -/
abbrev Read_Stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] {cl : Loop → G}, Classes cl →
    ∀ {n m : ℕ} (K : Fin n → Loop), (∀ i, Knot (K i)) →
    ∀ (idx : Fin m → Fin n) (pos : Fin m → Bool) k,
      ImageSum (List.ofFn (occurrence K idx pos)) k →
      (ToUnknot k ↔ ∑ i, count idx pos i • cl (K i) = 0)

abbrev Linear_Stmt : Prop :=
  ∀ {L}, Links L → ∀ {G : Type} [AddCommGroup G] {cl : Loop → G},
    Classes cl → (Rudolph ↔ Free L cl)

abbrev Bridge_Stmt : Prop :=
  ∃ L, Links L ∧ (Rudolph ↔ Annular L) ∧
    ∀ {G : Type} [AddCommGroup G] {cl : Loop → G}, Classes cl → (Rudolph ↔ Free L cl)

end Frontier.RudolphClassical6Theorem
end
