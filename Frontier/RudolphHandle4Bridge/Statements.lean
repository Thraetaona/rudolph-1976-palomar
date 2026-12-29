module

public import Frontier.RudolphResolution.Proofs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Bridge

open Complex

/-- The principal root meets the axis whenever p*s is integral. The
entire path has value 1 and the positive return by p ends at its target. -/
def arc (p q : ℕ) (a : Circle) (s : I) : Point :=
  (cis ((p:ℝ)*s/q)*a, (1-(cis ((p:ℝ)*s) : ℂ))^((p:ℂ)⁻¹))

abbrev Arc_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∃ a : Circle,
    Continuous (arc p q a) ∧
    (∀ s, arc p q a s ∈ shell p q ∧ value p q (arc p q a s) = 1) ∧
    arc p q a 0 = (a,0) ∧ arc p q a 1 = spin p q p (a,0)

/-- One genuine bridge joining consecutive selected branch points on the
rigid shell of the cyclic page. Multiples of n*q fix each endpoint. -/
structure Bridge {Y : Type} [TopologicalSpace Y] (f : C(Y,Y)) (n p q : ℕ) where
  edge : Edge Y
  endPoint : edge 1 = f^[n*p] (edge 0)
  startFixed : f^[n*q] (edge 0) = edge 0
  rigid : ∀ s, f^[n*(p*q)] (edge s) = edge s

/-- The witness remembers its actual shell and the rotation used to put
the entire bridge in the chosen phase. -/
def Located {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x} {n p q : ℕ}
    (B : Bridge (forward R) n p q) : Prop :=
  ∃ (a : Circle) (b v : ℝ) (C : Book ↥(shell p q)) (e : C(↥(shell p q),↥A)),
    Pattern p q b C ∧ Function.Injective e ∧
    (∀ t y, D.flow.go (t,e y) = e (C.flow.go (t/n,y))) ∧
    ∀ s, ∃ y, y.val = spin p q v (arc p q a s) ∧ Z.proj (B.edge s).val = (e y).val

abbrev Actual_Stmt : Prop :=
  ∀ {u m : ℕ} {K : Fin u → Loop} {idx : Fin m → Fin u} {pos : Fin m → Bool}
    (G : Diagram K idx pos) {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A},
    History G D →
    ∀ {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
      (J : Slice Z A h ≃ₜ ↥(page D.phase)), (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x, ∀ i,
      ∃ B : Bridge (forward R) (G.D.copies i) (G.D.p i) (G.D.q i), Located (D := D) B

end Frontier.RudolphHandle4Bridge
end
