module

public import Frontier.RudolphHandleAverage.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamOrbit
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace
  Frontier.RudolphWedge Frontier.RudolphZHolonomy Frontier.RudolphTransport
  Frontier.RudolphHandleAverage
variable {N g p M s : ℕ} [Fact p.Prime] {D : Forest N}
  {X E C : Type} [TopologicalSpace X] [AddCommGroup E] [Module (ZMod p) E]
  [AddCommGroup C] [Module (ZMod p) C] {x : X}
  {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
  {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}

def records {Q : Type} (f : Fin g × Bool → Q) (L : List (Fin g)) : List (Q × Q) :=
  L.map fun i => (f (i,true), f (i,false))

/-- Downstairs data in the original exterior group. Orient each seam
as a child boundary, opposite to the handle commutator polygon. Moving
between copies gives free conjugacy. The d-fold return centralizes a
seam up to a choice of basing, where d is its number of copies. -/
structure Annuli {Q : Type} [AddGroup Q] (D : Forest N) (node : Fin g → Fin N)
    (deg : Q →+ ℤ) (walk : Fin g × Bool → Q) (i : Fin N) where
  seam : Fin (D.copies i) → Q
  pieces : Fin (D.copies i) → List (Fin g)
  partition : ∀ a, (∑ j, (pieces j).count a) = if D.Below i (node a) then 1 else 0
  polygon : ∀ j, word (records walk (pieces j)) = -seam j
  move : ∀ j l, ∃ q, q + seam j = seam l + q
  returnPath : ∀ j, ∃ q, deg q = (D.copies i : ℤ) ∧ AddCommute q (seam j)

abbrev Coprime_Stmt : Prop :=
  ∀ {G : Type} [AddGroup G] (l : G →+ ℤ) {n m : ℕ} {a b z : G},
    (∀ w, l w = 0 → AddCommute w z) →
    n.Coprime m → l a = (n:ℤ) → l b = (m:ℤ) → AddCommute a z → AddCommute b z →
    ∀ w, AddCommute w z

abbrev Fixed_Stmt : Prop :=
  ∀ {p M : ℕ} [Fact p.Prime]
    {X E C : Type} [TopologicalSpace X] [AddCommGroup E] [Module (ZMod p) E]
    [AddCommGroup C] [Module (ZMod p) C] {x : X}
    {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
    {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
    (H : Refinement deg t Z (action deg T) (action deg U) α B),
    let _ := H.add
    deg t = 1 → U^M = 1 →
    ∀ (d : ℕ), d.Coprime M → ∀ z : C, let y := (H.e.symm (0,z)).val
      (∃ q : Travel x, deg q = (d:ℤ) ∧ AddCommute (H.π q) y) →
      U z = z ∧ ∀ w, AddCommute w y

abbrev Orbit_Stmt : Prop :=
  ∀ {N g p M s : ℕ} [Fact p.Prime] {D : Forest N}
    {X E : Type} [TopologicalSpace X] [AddCommGroup E] [Module (ZMod p) E] {x : X}
    {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
    {T : E ≃ₗ[ZMod p] E} {α : Travel x → E},
    let C := center T M s
    ∀ {U : C ≃ₗ[ZMod p] C} {B : E →+ E →+ C}
      (H : Refinement deg t Z (action deg T) (action deg U) α B),
      let _ := H.add
      deg t = 1 → U^M = 1 →
      (∀ l, based deg l → ∃ e : deg (word l) = 0,
        let v := H.e ⟨H.π (word l),(H.over _).trans e⟩
        v.1 = 0 ∧ v.2.val = ((ab α l).map fun z => avg T M s z.1 z.2).sum) →
      ∀ {node : Fin g → Fin N} {walk : Fin g × Bool → Travel x} {i : Fin N}
        (L : Annuli D node deg walk i),
      (∀ j, deg (walk j) = 0) → 0 < D.copies i → (D.copies i).Coprime M →
      ∃ z : C, U z = z ∧
        (∀ w, AddCommute w (H.e.symm (0,z)).val) ∧
        (∀ j, H.π (L.seam j) = (H.e.symm (0,z)).val) ∧
        mass D node T M s (α ∘ walk) i = -((D.copies i) • z.val)

end
end Frontier.RudolphSeamOrbit
