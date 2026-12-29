module

public import Frontier.RudolphSplice5Half.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half
namespace Frontier.RudolphSplice5Strip

def Strip (η A : ℝ) := {u : ℂ | normSq u ≤ A ∧ -η ≤ u.im ∧ u.im ≤ η}

def middle (η A : ℝ) : C(↥(Strip η A) × Circle,E) :=
  ⟨fun x => leaf x.1.val x.2,by unfold leaf; fun_prop⟩

/-- Outside on each closed hemisphere is the corresponding parent's
outside. Each rim is either far on one side or in the common flat part. -/
structure Split (T U V : Chart) (r t A : ℝ) : Prop where
  up : ∀ x : E, 0 ≤ x.1.im → (x ∈ outside V r ↔ x ∈ outside T r)
  down : ∀ x : E, x.1.im ≤ 0 → (x ∈ outside V r ↔ x ∈ outside U r)
  edge : ∀ z,
    (∀ w, ray V (z,w) r = ray T (z,w) r ∧ t ≤ (ray T (z,w) r).1.im) ∨
    (∀ w, ray V (z,w) r = ray U (z,w) r ∧ (ray U (z,w) r).1.im ≤ -t) ∨
    ∃ u : ℂ, normSq u = A ∧ -t ≤ u.im ∧ u.im ≤ t ∧ ∀ w, ray V (z,w) r = leaf u w

abbrev Strip_Stmt : Prop :=
  ∀ {η A : ℝ}, A < 1 → CompactSpace ↥(Strip η A) ∧ Function.Injective (middle η A) ∧
    ∀ x : E, x ∈ range (middle η A) ↔ x ∈ sphere3 ∧ x.1 ∈ Strip η A

abbrev Place_Stmt : Prop :=
  ∀ {T U V r t A}, Tube T r → Tube U r → Flat 1 t A T r → Flat (-1) t A U r →
    Split T U V r t A → 0 < t → t^2 < A → A < 1 →
    ∃ f g, Placement T U V r r r f g (middle (t/2) A)

end Frontier.RudolphSplice5Strip
end
