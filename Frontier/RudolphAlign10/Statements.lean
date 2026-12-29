module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphJoined8.Proofs
public import Frontier.RudolphLive8.Proofs
public import Frontier.RudolphUnion9.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphAlign10


open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology



open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology


open Frontier.RudolphHandles5Cover

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink
open Frontier.RudolphHandles5Nest Frontier.RudolphDiskExterior Frontier.RudolphFilled

open Frontier.RudolphTrace Frontier.RudolphCapPage Frontier.RudolphBookAnnuli
  Frontier.RudolphBookSlots Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphCaps5Actual

open Frontier.RudolphXTurn

open Frontier.RudolphCaps5Site Frontier.RudolphRings

open Frontier.RudolphCaps5Cuts

open Frontier.RudolphCaps5Band
open Complex Frontier.RudolphSurface7LBand
open Frontier.RudolphSurface7MTower Frontier.RudolphSurface7OBelt
open Frontier.RudolphCaps5Sweep

open Frontier.RudolphSurface7PSweep Frontier.RudolphSurface7NLink

open Frontier.RudolphSurface7QSigned Frontier.RudolphCaps5Confine

open Frontier.RudolphSurface7RSites Frontier.RudolphSurface7IWall
  Frontier.RudolphSurface7NLink
variable {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}

open Frontier.RudolphCaps5Trim Frontier.RudolphCaps5Select Frontier.RudolphSurface7SIndex


open Frontier.RudolphSurface7TSelect Frontier.RudolphLine8 Frontier.RudolphRoot8
def AttachedAt (s : Bool) (a : ℕ → ℂ) (ρ : ℝ) (ts : List Stage) {U : Chart} (B : Book ↥(outside U (1/4)))
    (h : C(Model a ρ ts,↥(outside U (1/4)))) : Prop := Origin B h ∧
    (∀ x z w, x.val = face (model a ρ ts) z w → (h x).val = face U (longitude s z) w) ∧
    ∃ label : ↥(outside U (1/4)) → Row,
      (∀ s, Clock ts s → ∀ x ∈ (univ : Set ↥(outside U (1/4))), ¬ Turns B s x → label x ∈ spine ts) ∧
      ∀ (xs : List Stage) (t : Stage) (ys : List Stage), ts = xs ++ t::ys →
        ∃ C e, Pattern t.p t.q (velocity ys 0) C ∧ Site C B t.after e ∧ Clear e (faceSet U (1/4)) ∧
          (∀ y, Lands h (e y) (shellAt a ρ xs t y.val)) ∧
          (∀ y, label (e y) = row t ∧ e y ∈ univ) ∧
          ∀ s, Clock ts s → ∀ x ∈ univ, ¬ Turns B s x → label x = row t → x ∈ range e

abbrev Transfer_Stmt : Prop :=
  ∀ {a ρ ts U} {s : Bool} {h}, Transports (model a ρ ts) U (1/4) s h →
    ∀ {A B}, Preserves h A B → RudolphSurface7PSweep.Fixed a ρ ts A →
    AttachedAt s a ρ ts B ⟨h,h.continuous⟩

def AnchoredAt (G : Diagram K idx pos) (ρ : ℝ) (D : Book X) (l : Fin m → Circle → E) (f : X → E)
    (γ : Places G ρ X) : Prop := (∀ k, Origin D (γ k)) ∧
  Anchor G ρ D l f γ ∧
  ∃ tag : X → Option (Fin m × Row),
    (∀ x, ¬ Turns D G.S x → ∃ i, tag x = some (G.label.number i).val) ∧
    ∀ i : Fin G.N,
      ∃ b C e, Pattern (G.D.p i) (G.D.q i) b C ∧ Site C D (G.D.copies i) e ∧
        Clear e ∅ ∧ Coordinates (γ (G.label.number i).val.1) (G.D.copies i) (G.D.p i) (G.D.q i) e ∧ (∀ y, tag (e y) = some (G.label.number i).val) ∧
        oriented (G.D.positive (G.D.root i)) b = turns (G.D.incoming i) ∧
        ∀ x, ¬ Turns D G.S x → tag x = some (G.label.number i).val → x ∈ range e


def Issued (G : Diagram K idx pos) (ρ : ℝ)
    {W : Fin m → Chart} (A : ∀ k, Book (Piece W k)) : Prop :=
  ∀ k, let R := G.rep (idx k)
    ∃ h C, Transports (model R.a ρ R.ts) (W k) (1/4) (pos k) h ∧
      Preserves h C (A k) ∧ RudolphTower9.Complete R.m R.a ρ R.ts C ∧
      RudolphSurface7PSweep.Fixed R.a ρ R.ts C

def OnLayout (G : Diagram K idx pos) (ρ : ℝ)
    {W : Fin m → Chart} (A : ∀ k, Book (Piece W k)) (i : C(PiecesOf W,E))
    {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ} (B : Book ↥(full d e a))
    (γ : Places G ρ ↥(full d e a)) : Prop :=
  ∀ k, let R := G.rep (idx k)
    ∃ h C, Transports (model R.a ρ R.ts) (W k) (1/4) (pos k) h ∧
      Preserves h C (A k) ∧ RudolphTower9.Complete R.m R.a ρ R.ts C ∧
      (∀ x, (γ k x).val.val = i ⟨k,h x⟩) ∧
      (∀ x, B.phase (γ k x) = C.phase x) ∧
      ∀ t x, B.flow.go (t,γ k x) = γ k (C.flow.go (t,x))

def AtCuts (G : Diagram K idx pos) (ρ : ℝ)
    {U : Set X} {D : Book ↥U} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (J : Slice Z U h ≃ₜ ↥(page D.phase)) (V : ∀ i, Cut G.D i R) (γ : Places G ρ ↥U) :=
  ∀ l, Coordinates (γ (G.label.number l).val.1) (G.D.copies l) (G.D.p l) (G.D.q l)
    (V l).family.place ∧ ∀ u, (J ((V l).circles u)).val = (V l).family.chart u

def Tied (G : Diagram K idx pos) (ρ : ℝ)
    {W : Fin m → Chart} (A : ∀ k, Book (Piece W k)) (i : C(PiecesOf W,E))
    {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ} {B : Book ↥(full d e a)}
    {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ} {h : Z.TotalSpace → ℝ}
    {x : ↥(complement d)} {R : Return B.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (J : Slice Z (full d e a) h ≃ₜ ↥(page B.phase)) (V : ∀ i, Cut G.D i R) :=
  ∃ γ, OnLayout G ρ A i B γ ∧ AtCuts G ρ J V γ

abbrev Line_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {ρ : ℝ} {W : Fin m → Chart} {A : ∀ k, Book (Piece W k)},
    (∀ k, Ready (W k) (1/4)) → Issued G ρ A →
    ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ},
    RudolphTube.Tube d e r → 0 < a → a < r →
    ∀ {side : Bool} {P : Type} [TopologicalSpace P] [CompactSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Layout W e a side P i j →
    ∀ {Q : Book ↥(outer e a)}, Fits i j A Q →
    ∀ {D : Book ↥(full d e a)}, Capping Q D →
    ∀ P : Quot (bindRim e a Q.phase) ≃ₜ ↥(page D.phase),
    (∀ (z : ↥(page Q.phase)) (t : ℝ),
      (D.flow.go (t,(P (Quot.mk _ (.inl z))).val)).val.val = (Q.flow.go (t,z.val)).val) →
    (∀ z : ↥disk2, D.flow.go (1,(P (Quot.mk _ (.inr z))).val) = (P (Quot.mk _ (.inr z))).val) →
    ∀ {l}, RudolphForest8.Roots W i j l →
    ∃ γ, AnchoredAt G ρ D (fun k z => j (l k z,1)) (fun y => y.val.val) γ ∧ OnLayout G ρ A i D γ


abbrev Select_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos}, ∀ {ρ l f γ}, AnchoredAt G ρ D l f γ →
    ∀ (J : Slice Z A h ≃ₜ ↥(page D.phase)), (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x,
      ∃ V : ∀ i, Cut G.D i R, Captured G ρ J V ∧ Aligned G J V l f ∧ AtCuts G ρ J V γ



end Frontier.RudolphAlign10
end
