module

public import Frontier.Review02Levine.Proofs
public import Frontier.RudolphZeroSurgery.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.Portfolio08Cayley

open Frontier.Review02Levine Frontier.RudolphSmooth Set Complex
open scoped ContDiff Topology

def north : E := (1,0)

def code (p : Ambient) : E :=
  (-(p.1:ℂ) - (p.2.1:ℂ)*I, (p.2.2.1:ℂ) + (p.2.2.2:ℂ)*I)

def decode (x : E) : Ambient := (-x.1.re,-x.1.im,x.2.re,x.2.im)

def turn (x : E) : E := north + (2 / radiusSq (x - north)) • (x - north)

def project (p : Ambient) : E := turn (code p)

def up (z : ℂ) : Plane :=
  (-((turn (standard z)).1.re), -((turn (standard z)).1.im))

def down (p : Plane) : ℂ := (project (standardPlane p)).1

def rim (k : ℝ → Space) (z : ℂ) : E :=
  if z = 1 then north else project ((up z).1,k (up z).2)

def disk (F : Plane → Ambient) (z : ℂ) : E :=
  if z = 1 then north else project (F (up z))

/-- A relative chart for the *doubled* parametrization around each disk point.
At infinity it is required to be the coordinate plane on an open neighborhood. -/
def ChartFlat (d : Loop) : Prop :=
  d =ᶠ[𝓝 (1:ℂ)] standard ∧
    ∀ z ∈ disk2, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∃ e : OpenPartialHomeomorph E Ambient, d z ∈ e.source ∧
        ∀ y ∈ e.source, y ∈ d '' U ↔ e y ∈ range standardPlane

def Proper (k d : Loop) : Prop :=
  ContinuousOn d disk2 ∧ InjOn d disk2 ∧ MapsTo d disk2 ball4 ∧
    (∀ z ∈ disk2, d z ∈ sphere3 ↔ z ∈ circle1) ∧ EqOn d k circle1

/-- The punctured parametrization, preserving the sign of the long knot. -/
abbrev Coordinates_Stmt : Prop :=
  (∀ z : ℂ, z ≠ 1 → down (up z) = z ∧
    (0 ≤ (up z).1 ↔ z ∈ disk2) ∧ ((up z).1 = 0 ↔ z ∈ circle1)) ∧
  (∀ (k : ℝ → Space) (s : ℝ), down (0,s) ∈ circle1 ∧ down (0,s) ≠ 1 ∧
    rim k (down (0,s)) = project (0,k s)) ∧
  (∀ z, rim line z = standard z) ∧ (∀ z, disk standardPlane z = standard z)

abbrev Smooth_Stmt : Prop :=
  ∀ k : ℝ → Space, Slice .smooth k →
    ∃ d, Disk (rim k) d ∧ Proper (rim k) d ∧ d =ᶠ[𝓝 (1:ℂ)] standard

abbrev Flat_Stmt : Prop :=
  ∀ k : ℝ → Space, Slice .locallyFlat k →
    ∃ d, Proper (rim k) d ∧ ChartFlat d

/-- Actual compact exterior, both quotient gluings, and the first two
integral homology calculations for each choice of meridian. -/
abbrev Surgery_Stmt : Prop :=
  ∀ k : ℝ → Space, Slice .smooth k →
  ∃ d e r, Disk (rim k) d ∧ RudolphTube.Tube d e r ∧ 0 < r ∧
    ∀ a, 0 < a → a < r →
      IsCompact (RudolphDiskExterior.exterior e a) ∧
      RudolphDiskExterior.exterior e a ⊆ complement d ∧
      (fun z : ↥circle1 => e (RudolphDiskGluing.coord a false (⟨0,by simp [disk2]⟩,z))) ''
        univ = rim k '' circle1 ∧
      RudolphDiskGluing.Gluing e a false ∧ RudolphDiskGluing.Gluing e a true ∧
      RudolphZeroSurgery.Slopes e a

end Frontier.Portfolio08Cayley
