module

public import Frontier.RudolphSurface6IArc.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6JActual

open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}



/-- For either orientation, the homotopy stays in this copy's site.
At its far end the signed intervals run through the actual graph edges. -/
def Route (J : Slice Z A h ≃ₜ ↥(page D.phase)) (C : Cut B i R)
    (r : Radial) (c : Fin (B.copies i)) :=
  let p := B.p i
  let q := B.q i
  let s := B.positive (B.root i)
  ∃ (v : ℝ) (H : C(Circle × I,Slice Z A h)), cis v = C.family.slots.label c ∧
    (∀ z, H (z,0) = seam C r c z) ∧
    (∀ a, ∃ w, w.val = reach p q s (cis v) r a ∧ (J (H a)).val = C.family.place w) ∧
    ∀ (j : ℕ) (t : I), ∃ w, w.val = RudolphSurface6IArc.segment p q v j t ∧
      (J (H (longitude s (slot p q v j t),1))).val = C.family.place w

abbrev Route_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}, Stable G J V →
    ∀ i r c, Route J (V i) r c

abbrev Inside_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X}
    {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {N : ℕ} {B : Forest N} {i : Fin N}
    {C : Cut B i R} {r c}, 0 < B.p i → Route J C r c →
    ∃ L : C(Circle,Slice Z A h), ContinuousMap.Homotopic (seam C r c) L ∧
      ∀ z, (J (L z)).val ∈ range C.family.place ∧
      ∃ w, ‖value (B.p i) (B.q i) w.val‖ = 1 ∧ (J (L z)).val = C.family.place w

end Frontier.RudolphSurface6JActual
end

