module

public import Frontier.RudolphPatternFlow.Proofs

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
namespace Frontier.RudolphBookSatellite

abbrev Chart := Point → E
def outside (T : Chart) (r : ℝ) := sphere3 \ T '' {u | ‖u.2‖ < r}

structure Tube (T : Chart) (r : ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn T (solid r)
  inj : InjOn T (solid r)
  round : MapsTo T (solid r) sphere3
  compact : IsCompact (outside T r)

def Marked (T : Chart) (r b : ℝ) (B : Book ↥(outside T r)) : Prop :=
  ∀ x y, ‖y.2‖ = r → x.val = T y → B.phase x = direction y.2 ∧
    ∀ t, (B.flow.go (t,x)).val = T (roll b t y)

/-- An actual embedded solid torus in the round sphere. For every
longitudinal speed, produce a fibration on its entire closed exterior. -/
def Ready (T : Chart) (r : ℝ) : Prop :=
  Tube T r ∧ ∀ b, ∃ B, Marked T r b B

def cable (T : Chart) (p q : ℕ) := T ∘ normal p q

/-- Preserve the entire decomposition at every time, including both seams. -/
def Glued (T : Chart) (p q : ℕ) (b : ℝ) (D : Book ↥(outside (cable T p q) (1/4))) :=
  ∃ (A B : Book ↥(outside T 4)) (C : Book ↥(shell p q)),
    Marked T 4 (p/q:ℝ) A ∧ Scales A p B ∧ Pattern p q b C ∧
    RudolphBookGlue.Reads B Subtype.val D ∧ RudolphBookGlue.Reads C (fun x => T x.val) D

abbrev Cable_Stmt : Prop :=
  ∀ T, Ready T 4 → ∀ p q : ℕ, 0 < p → 0 < q → p.Coprime q →
    Ready (cable T p q) (1/4) ∧ ∀ b, ∃ D, Marked (cable T p q) (1/4) b D ∧ Glued T p q b D

def resize (T : Chart) (s : ℂ) (u : Point) : E := T (u.1,s*u.2)

abbrev Resize_Stmt : Prop :=
  ∀ T r, Ready T r → ∀ s : ℂ, s ≠ 0 → 4 * ‖s‖ ≤ r → Ready (resize T s) 4

end Frontier.RudolphBookSatellite
end
