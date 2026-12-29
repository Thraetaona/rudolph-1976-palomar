module

public import Frontier.RudolphSurface7EInk.Proofs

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
namespace Frontier.RudolphSurface7FProbe
open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Rim
  Frontier.RudolphHandle4Radial Frontier.RudolphCircle
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe
  Frontier.RudolphHandles5Layer Frontier.RudolphHandles5Rank Frontier.RudolphSurface7AGrid
  Frontier.RudolphSurface7BTree Frontier.RudolphSurface7CTour Frontier.RudolphSurface7DCollect
  Frontier.RudolphSurface7EInk
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


def level (p b : ℕ) : ℤ := (if b = p-1 then (p:ℤ) else 0) - 1

def axis (q : ℕ) (c : ℕ) : Edge Circle :=
  ⟨fun t => cis (((c:ℝ) + 1/2 + t)/q),by fun_prop⟩

abbrev Read_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (b c : ℕ) (t : I),
    value p q (point p q 0 b c t) = 1 ∧ ‖(point p q 0 b c t).2‖ ≤ 2 ∧
    ∀ v : ℝ, spin p q v (point p q 0 b c t) = point p q v b c t

abbrev Probe_Stmt : Prop :=
  ∀ {p q : ℕ}, 2 ≤ p → p < q → p.Coprime q →
    ∀ C : Fin (q-1),
    ∃ F : C(layer p q,Circle), (∀ x, rim p q x → F x = 1) ∧
      ∀ b c : ℕ, b < p → c+1 < q → ∃ u : Edge ℝ,
        u 1 - u 0 = (if c = C.val then (level p b : ℝ) else 0) ∧
        ∀ t, ∀ y : layer p q, y.val.val = point p q 0 b c t → F y = cis (u t)

end Frontier.RudolphSurface7FProbe
end

