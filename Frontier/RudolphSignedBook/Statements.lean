module

public import Frontier.RudolphNestedLink.Proofs
public import Frontier.RudolphAmbientTransport.Proofs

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

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude

open Frontier.RudolphBookBasis Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothProfile Filter Topology

open Frontier.RudolphBookNest Frontier.RudolphContact

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour

open Frontier.RudolphNestedLink
open scoped ComplexConjugate
namespace Frontier.RudolphSignedBook

def flip (s : Bool) (x : Point) : Point := (if s then x.1 else x.1⁻¹,x.2)
def oriented (s : Bool) (b : ℝ) := if s then b else -b
def reflect (s : Bool) (x : E) := if s then x else (x.1,conj x.2)
def sign (s : Bool) (k : Loop) := if s then k else inverse k

def Preserves {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (A : Book X) (B : Book Y) : Prop :=
  (∀ x, B.phase (h x) = A.phase x) ∧
  ∀ t x, B.flow.go (t,h x) = h (A.flow.go (t,x))

def Transports (T U : Chart) (r : ℝ) (s : Bool)
    (h : ↥(outside T r) ≃ₜ ↥(outside U r)) : Prop :=
  (∀ x y, ‖y.2‖ = r → (x.val = T y ↔ (h x).val = U (flip s y))) ∧
  ∀ b A, Marked T r b A → ∃ B, Marked U r (oriented s b) B ∧ Preserves h A B

def Realizes (k : Loop) (T : Chart) := Ready T (1/4) ∧ ∀ z : Circle, T (z,0) = k z

def Signed {k : Loop} (R : Representative k) (ρ : ℝ) (s : Bool) : Prop :=
  let T := model R.a ρ R.ts
  ∃ U, Realizes (sign s k) U ∧ ∃ h, Transports T U (1/4) s h

abbrev Move_Stmt : Prop :=
  ∀ (T : Chart) r, Ready T r → ∀ s : Bool, ∀ f : E → E,
    (∃ g : ↥sphere3 ≃ₜ ↥sphere3, ∀ x, (g x).val = f x.val) →
    let U := f ∘ T ∘ flip s
    Ready U r ∧ ∃ h, Transports T U r s h

abbrev Signed_Stmt : Prop :=
  ∀ k (R : Representative k), ∀ᶠ ρ in 𝓝[>] (0:ℝ), Realized R ρ ∧ ∀ s, Signed R ρ s

end Frontier.RudolphSignedBook
end
