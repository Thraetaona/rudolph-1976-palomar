module

public import Frontier.RudolphHandle4Rim.Proofs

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

namespace Frontier.RudolphHandle4Wind

open Frontier.RudolphCapCycle Frontier.RudolphCircle Frontier.RudolphBookSatellite
  Frontier.RudolphHandle4Rim FreeAddCommGroup

abbrev Wind {X : Type} [TopologicalSpace X] (φ : C(X,Circle)) (v : Circle) :=
  {u : X × ℝ // φ u.1 = cis u.2 * v}

def down {X : Type} [TopologicalSpace X] (φ : C(X,Circle)) (v : Circle) :
    C(Wind φ v,X) := ⟨fun u => u.val.1,by fun_prop⟩

def plus {X : Type} [TopologicalSpace X] (φ : C(X,Circle)) (v : Circle) (n : ℤ) :
    C(Wind φ v,Wind φ v) :=
  ⟨fun u => ⟨(u.val.1,u.val.2+n),by rw [u.property,cis_add,cis_int,mul_one]⟩,by fun_prop⟩

abbrev Shift_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X], Vanish X → ∀ (φ : C(X,Circle)) (v : Circle)
    (z : C₁ (Wind φ v)) (b : C₂ (Wind φ v)),
      boundary2 b = push₁ (plus φ v 1) z - z → ∃ w, boundary2 w = z

abbrev Longitude_Stmt : Prop :=
  ∀ {T : Chart} {r : ℝ}, Tube T r → Vanish ↥(outside T r) →
    ∀ {b : ℝ} {D : Book ↥(outside T r)}, Marked T r b D →
    ∀ (v : Circle) (a : C(Circle,↥(D.phase ⁻¹' {v}))),
      (∀ z, (a z).val.val = T (z,(r:ℂ)*v)) → Null a

end Frontier.RudolphHandle4Wind
end
