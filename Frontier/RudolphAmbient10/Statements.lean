module

public import Frontier.RudolphTerminal10.Proofs
public import Frontier.RudolphAlign10.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
open Set Filter Topology
open scoped NNReal OnePoint
open Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8
  Frontier.RudolphCaps5Glue Frontier.RudolphLabels9
open Frontier.RudolphPlaced9 (Globe)
namespace Frontier.RudolphAmbient10
open Frontier.RudolphAction9 (Acts)
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphTowers Frontier.RudolphZRoots Frontier.RudolphBookAnnuli
  Frontier.RudolphBookCyclic Frontier.RudolphBookGlue Frontier.RudolphBookLoops
  Frontier.RudolphSmooth Frontier.RudolphSmoothSigned Frontier.RudolphSignedBook
  Frontier.RudolphCaps5Actual Frontier.RudolphDown9
open Frontier.RudolphConnector9 (Domain)
open Frontier.RudolphBookSatellite Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphFilled Frontier.RudolphDiskExterior Frontier.RudolphPatternChart
  Frontier.RudolphBookNest Frontier.RudolphSurface7RSites Frontier.RudolphSurface7QSigned
  Frontier.RudolphAlign10 Frontier.RudolphCapPage Frontier.RudolphForest8

/-- Coverage is for the full phase-one page, before trimming.
The solid in the intersection law is closed. -/
def Split {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : Diagram K idx pos) (ρ : ℝ) {Y X : Type} [TopologicalSpace X]
    (γ : Places G ρ X) (b : Y → X) (S : Set Y) :=
  (∀ y, y ∈ S ∨ ∃ k w, b y = γ k w) ∧
  (∀ k k' w w', γ k w = γ k' w' → k = k') ∧
  (∀ k, Function.Injective (γ k)) ∧
  (∀ y k w, b y = γ k w → (y ∈ S ↔
    w.val ∈ model (G.rep (idx k)).a ρ (G.rep (idx k)).ts '' solid (1/4)))

abbrev Split_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {ρ : ℝ} {W : Fin m → Chart} {A : ∀ k, Book (Piece W k)}
    {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ},
    RudolphTube.Tube d e r → 0 < a → a < r →
    ∀ {side : Bool} {P : Type} [TopologicalSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Layout W e a side P i j →
    ∀ {Q : Book ↥(outer e a)}, Fits i j A Q →
    ∀ {D : Book ↥(full d e a)}, Capping Q D →
    ∀ H : Quot (bindRim e a Q.phase) ≃ₜ ↥(page D.phase),
    (∀ (z : ↥(page Q.phase)) (t : ℝ),
      (D.flow.go (t,(H (Quot.mk _ (.inl z))).val)).val.val = (Q.flow.go (t,z.val)).val) →
    (∀ (z : ↥disk2) (t : ℝ),
      (D.flow.go (t,(H (Quot.mk _ (.inr z))).val)).val.val =
        e (z.val,(a:ℂ) * (RudolphCapPage.orient side (cis t) : ℂ))) →
    ∀ {l}, Roots W i j l → ∀ {γ}, OnLayout G ρ A i D γ →
    ∀ {Y : Type} [TopologicalSpace Y] (J : Y ≃ₜ ↥(page D.phase)),
      Split G ρ γ (fun y => (J y).val) (Domain j e a (fun y => (J y).val.val.val))

/-- Transport every integral return through the same occurrence book. -/
abbrev Return_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {U : Set X} {D : Book ↥U}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {w : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x} {J : Slice Z U h ≃ₜ ↥(page D.phase)},
    (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ {M : Type} [TopologicalSpace M] {C₀ : Book M} {p : C(M,↥U)},
      (∀ t z, D.flow.go (t,p z) = p (C₀.flow.go (t,z))) →
      ∀ y z, (J y).val = p z → ∀ n : ℤ, (J (w.act n y)).val = p (C₀.flow.go (n,z))

end Frontier.RudolphAmbient10
end
