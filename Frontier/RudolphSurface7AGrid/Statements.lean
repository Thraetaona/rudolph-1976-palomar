module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs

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
namespace Frontier.RudolphSurface7AGrid
open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Rim
  Frontier.RudolphHandle4Radial Frontier.RudolphCircle
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


def point (p q : ℕ) (v : ℝ) (b c : ℕ) (t : I) : Point :=
  (cis ((v + c + 1/2 + t)/q),
    (cis ((v + b + 1)/p) : ℂ) * (1 - (cis t:ℂ))^((p:ℂ)⁻¹))

def verts (q : ℕ) (v : ℝ) (c : ℕ) : Point :=
  (cis ((v + c + 1/2)/q),0)

def Grid (p q : ℕ) (f : C(ℝ,Y)) (S : Set Y) (E : ℕ → ℕ → Edge Y) : Prop :=
  (∀ j, step f j = E (j%p) (j%q)) ∧
  (∀ b c t, E b c t ∈ S) ∧
  ∃ z : ℕ → Y, z q = z 0 ∧ ∀ b c, E b c 0 = z c ∧ E b c 1 = z (c+1)

def Rim (J : Slice Z A h ≃ₜ ↥(page D.phase)) (C : Cut B i R) (v : ℝ)
    (b : ℕ) (r : C(Circle,Slice Z A h)) :=
  ∀ u, ∃ w, w.val = spin (B.p i) (B.q i) (v + b + 1) (u,4) ∧
    (J (r u)).val = C.family.place w

abbrev Point_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (v : ℝ) (j : ℕ) (t : I),
    RudolphSurface6IArc.segment p q v j t = point p q v (j%p) (j%q) t

/-- Each ordered row gives exactly one positive outer longitude, taken at the
actual transverse phase of its sheet. All rows live on one cut. -/
abbrev Grid_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R},
    Stable G J V → (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ {i} {c : Fin (G.D.copies i)} {f}, Circuit J (V i) c f →
    ∀ {y : Slice Z A h} (a : ∀ z, Path y z),
      ∃ v E, cis v = (V i).family.slots.label c ∧
        Grid (G.D.p i) (G.D.q i) f {z | (J z).val ∈ range (V i).family.place} E ∧
        ∀ b : ℕ, ∃ (r : C(Circle,Slice Z A h)) (d : Path y (r 1)),
          Rim J (V i) v b r ∧ Null r ∧ Function.Injective r ∧
          cls ((d.trans (turn.map r.continuous)).trans d.symm) =
            ((List.range (G.D.q i)).map (fun j => label a (E b j))).sum

end Frontier.RudolphSurface7AGrid
end

