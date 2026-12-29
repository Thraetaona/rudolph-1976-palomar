module

public import Frontier.RudolphSignedBook.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude

open Frontier.RudolphBookBasis Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothProfile Filter Topology

open Frontier.RudolphBookNest Frontier.RudolphContact

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour

open Frontier.RudolphNestedLink
open scoped ComplexConjugate

open Frontier.RudolphSignedBook Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing
open Frontier.RudolphCapPage
namespace Frontier.RudolphBookSum

variable {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}

def Rows (G : RudolphSmoothSigned.Diagram K idx pos) (ρ : ℝ) (W : Fin m → Chart) : Prop :=
  (∀ i, Realized (G.rep i) ρ) ∧ ∀ j,
    Realizes (occurrence K idx pos j) (W j) ∧
    let R := G.rep (idx j)
    ∃ h, Transports (model R.a ρ R.ts) (W j) (1/4) (pos j) h

abbrev Piece (W : Fin m → Chart) (j : Fin m) := ↥(outside (W j) (1/4))
abbrev PiecesOf (W : Fin m → Chart) := Σ j, Piece W j

def face (T : Chart) (z v : Circle) := T (z,(1/4:ℂ)*v)

/-- A topological decomposition of a compact knot exterior. The connector is
a product with the common meridian. No fibration, motion, or pages supplied. -/
structure Layout (W : Fin m → Chart) (e : OpenPartialHomeomorph E E) (a : ℝ)
    (side : Bool) (P : Type) [TopologicalSpace P] (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) :
    Prop where
  left : Function.Injective i
  right : Function.Injective j
  cover : outer e a = range i ∪ range j
  seam : ∀ (k : Fin m) (x : Piece W k) (u : P) (v : Circle),
    i ⟨k,x⟩ = j (u,v) → ∃ z : Circle, x.val = face (W k) z v ∧
      ∀ (w : Circle) (y : Piece W k), y.val = face (W k) z w → i ⟨k,y⟩ = j (u,w)
  rim : ∀ z ∈ circle1, ∃ u : P, ∀ w : Circle, j (u,w) = e (z,a • (orient side w : ℂ))

def Fits {W : Fin m → Chart} {e : OpenPartialHomeomorph E E} {a : ℝ}
    {P : Type} [TopologicalSpace P] (i : C(PiecesOf W,E)) (j : C(P × Circle,E))
    (A : ∀ k, Book (Piece W k)) (B : Book ↥(outer e a)) :=
  (∀ k, RudolphBookGlue.Reads (A k) (fun x => i ⟨k,x⟩) B) ∧
  ∀ y u w, y.val = j (u,w) → B.phase y = w ∧
    ∀ t, (B.flow.go (t,y)).val = j (u,cis t*w)

abbrev Rows_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : RudolphSmoothSigned.Diagram K idx pos),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ W, Rows G ρ W

abbrev Sum_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {e : OpenPartialHomeomorph E E} {a : ℝ}
    {side : Bool} {P : Type} [TopologicalSpace P] [CompactSpace P]
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Layout W e a side P i j →
    (∀ k, Ready (W k) (1/4)) → ∀ A : ∀ k, Book (Piece W k), (∀ k, Marked (W k) (1/4) 0 (A k)) →
    ∃ B : Book ↥(outer e a), Fits i j A B ∧ Matches side B.phase B.flow ∧
      ∃ C : Book ↥(outer e a), Mirrors B C ∧ Matches (!side) C.phase C.flow

end Frontier.RudolphBookSum
end
