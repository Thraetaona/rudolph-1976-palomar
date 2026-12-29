module

public import Frontier.RudolphWeight9D.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9E
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphWeight9C Frontier.RudolphCaps5Arcs
  Frontier.RudolphCaps5Moves Frontier.RudolphTowers
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


/-- Replace any family of homologous parameter cycles without changing the total chain. -/
abbrev Adjust_Stmt : Prop :=
  ∀ {Y B : Type} [TopologicalSpace Y] [Fintype B] {U : Set Y}
    {γ : B → C(Circle,↥U)} {r : C₂ (Space γ)} {m : B → ℤ}, Degrees γ r m →
    ∀ q : B → C₁ Circle, (∀ b, ∃ w, boundary2 w = q b - m b • loop) →
    ∃ (u : C₂ ↥U) (v : B → C₂ Disc) (g : C₃ (Space γ)),
      r - capped γ u v = boundary3 g ∧
      (∀ b, boundary2 (v b) = push₁ perim (q b)) ∧
      boundary2 u = -(∑ b, push₁ (γ b) (q b))

def totalRims {n : ℕ} {D : Forest n} (a : Rims D X)
    (w : ∀ j, Fin (D.copies j) → C₁ Circle) :=
  ∑ j, ∑ c, (push₁ (a j c true) (w j c) - push₁ (a j c false) (w j c))

/-- It suffices to compare the local integral degrees among lifts of just one
pair of rims at a time. The transfer and boundary equations are exact. -/
abbrev Match_Stmt : Prop :=
  ∀ {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [Finite G]
    {i : C(Y,X)} {T : G → C(Y,Y)}, Principal i T →
    (∀ y, Function.Injective (fun g => T g y)) → ∀ L : Lifts i T,
    ∀ {n p : ℕ} {D : Forest n} (a : Rims D X) [Fintype (Keys i a)],
    (∀ j c s, Function.Injective (a j c s)) → 0 < p →
    ∀ {U : Set Y} {γ : Keys i a → C(Circle,↥U)},
    (∀ b : Keys i a, Param p b.2.2.1 b.2.2.2 ((inc U).comp (γ b))) →
    ∀ {r : C₂ (Space γ)} (m : ∀ j, Fin (D.copies j) → ℤ),
      Degrees γ r (fun b => m b.1 b.2.1) →
      ∃ (u : C₂ ↥U) (v : Keys i a → C₂ Disc) (g : C₃ (Space γ)),
        r - capped γ u v = boundary3 g ∧
        push₁ (inc U) (boundary2 u) = -L.edge (totalRims a (fun j c => m j c • loop))

end Frontier.RudolphWeight9E
end
