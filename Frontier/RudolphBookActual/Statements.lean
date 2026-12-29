module

public import Frontier.RudolphBookTrace.Proofs
public import Frontier.RudolphBookSum.Proofs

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

open Frontier.RudolphBookScale Frontier.RudolphBookTrace Frontier.RudolphBookSum
open Frontier.RudolphFilled
namespace Frontier.RudolphBookActual

variable {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {W : Fin m → Chart} {e : OpenPartialHomeomorph E E} {a : ℝ}

/-- No sum-decomposition hypothesis in the existence of these very charts
and motions on all exact signed occurrences. -/
def Sources (G : RudolphSmoothSigned.Diagram K idx pos) (ρ : ℝ)
    (W : Fin m → Chart) (A : ∀ k, Book (Piece W k)) :=
  Rows G ρ W ∧ ∀ j, Marked (W j) (1/4) 0 (A j) ∧ Traces (A j) (G.rep (idx j)).ts 0

def History {X : Type} [TopologicalSpace X]
    (G : RudolphSmoothSigned.Diagram K idx pos) (D : Book X) : Prop :=
  ∀ j, Traces D (G.rep (idx j)).ts 0

/-- Any cap supplied by the preceding assembled theorem inherits the
exterior motion at every time, even away from the chosen page. -/
def Capping (D : Book ↥(outer e a)) {d : Loop} (H : Book ↥(full d e a)) : Prop :=
  ∀ x : ↥(page D.phase), ∃ y : ↥(page H.phase),
    ∀ t, (H.flow.go (t,y.val)).val.val = (D.flow.go (t,x.val)).val

abbrev Sources_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : RudolphSmoothSigned.Diagram K idx pos),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ W A, Sources G ρ W A

abbrev Capping_Stmt : Prop :=
  ∀ {e : OpenPartialHomeomorph E E} {a : ℝ} {d : Loop}
    {D : Book ↥(outer e a)} {H : Book ↥(full d e a)}, Capping D H →
      ∃ i : C(↥(outer e a),↥(full d e a)), Function.Injective i ∧
        (∀ x, (i x).val.val = x.val ∧ H.phase (i x) = D.phase x) ∧
        ∀ t x, H.flow.go (t,i x) = i (D.flow.go (t,x))

abbrev Actual_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : RudolphSmoothSigned.Diagram K idx pos} {ρ : ℝ} {W : Fin m → Chart}
    {A : ∀ k, Book (Piece W k)}, Sources G ρ W A →
    ∀ {e : OpenPartialHomeomorph E E} {a : ℝ} {side : Bool}
      {P : Type} [TopologicalSpace P] [CompactSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Layout W e a side P i j →
    ∃ D : Book ↥(outer e a), Fits i j A D ∧ Matches side D.phase D.flow ∧
      History G D ∧ ∀ {d : Loop} (H : Book ↥(full d e a)), Capping D H → History G H

end Frontier.RudolphBookActual
end
