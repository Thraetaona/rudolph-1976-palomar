module

public import Frontier.RudolphSeamOrbit.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamPaths
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphHandleCharacters
  Frontier.RudolphSpace Frontier.RudolphLift Frontier.RudolphTransport
  Frontier.RudolphCharacters Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphPageDual Frontier.RudolphMeasured Frontier.RudolphSeamOrbit
  Frontier.RudolphZHolonomy
variable {N : ℕ} {D : Forest N} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {A : Set X} {F : Motion ↥A} {deg : Travel x →+ ℤ}
  {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ}

/-- Page-only data. Curves may use arbitrary paths from the common
basepoint, so the motion is specified by free homotopy. -/
structure Seams (P : Handles D Y) (f : C(Y,Y)) (i : Fin N) where
  loop : Fin (D.copies i) → Path P.home P.home
  pieces : Fin (D.copies i) → List (Fin P.g)
  partition : ∀ a, (∑ j, (pieces j).count a) = if D.Below i (P.node a) then 1 else 0
  polygon : ∀ j, word (records (fun a => cls (P.edge a)) (pieces j)) = -cls (loop j)
  next : Fin (D.copies i) → Fin (D.copies i)
  cycle : ∀ j, next^[D.copies i] j = j
  reaches : ∀ j l, ∃ d : ℕ, next^[d] j = l
  motion : ∀ j, ∃ a : Path P.home (f P.home),
    ((loop (next j)).trans a).Homotopic (a.trans ((loop j).map f.continuous))

def forward (R : Return F Z h (AddMonoidHom.id ℤ) 1 x) : C(Slice Z A h,Slice Z A h) :=
  ⟨R.act 1,(R.act 1).continuous⟩

/-- The conjugating element has degree +1 although the marked meridian
runs backwards in phase. -/
abbrev Move_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {x : X} {A : Set X} {F : Motion ↥A}
    {deg : Travel x →+ ℤ} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ}
    (reg : Regular deg Z) (R : Return F Z h (AddMonoidHom.id ℤ) 1 x) {y : Slice Z A h}
    (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) y.val) (p q : Path y y)
    (a : Path y (forward R y)),
    (q.trans a).Homotopic (a.trans (p.map (forward R).continuous)) →
    ∃ g : Travel x, deg g = 1 ∧ g + project reg base p = project reg base q + g

abbrev Annuli_Stmt : Prop :=
  ∀ {N : ℕ} {D : Forest N} {X : Type} [TopologicalSpace X] {x : X} {A : Set X}
    {F : Motion ↥A} {deg : Travel x →+ ℤ} {Z : FiberBundleCore X X ℤ}
    {h : Z.TotalSpace → ℝ} (reg : Regular deg Z)
    (R : Return F Z h (AddMonoidHom.id ℤ) 1 x) {P : Handles D (Slice Z A h)}
    (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) P.home.val)
    {i : Fin N} (L : Seams P (forward R) i),
    ∃ l : Annuli D P.node deg (fun a => project reg base (P.edge a)) i,
      l.pieces = L.pieces ∧ ∀ j, l.seam j = project reg base (L.loop j)

end
end Frontier.RudolphSeamPaths
