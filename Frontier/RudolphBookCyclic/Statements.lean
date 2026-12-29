module

public import Frontier.RudolphBookNodes.Proofs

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

open Frontier.RudolphSignedBook Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing
open Frontier.RudolphCapPage

open Frontier.RudolphBookScale Frontier.RudolphBookTrace Frontier.RudolphBookSum
open Frontier.RudolphFilled

open Frontier.RudolphBookActual

open Frontier.RudolphBookAnnuli Frontier.RudolphTowers Frontier.RudolphSmoothSigned

open Frontier.RudolphBookNodes Frontier.RudolphMonodromy
namespace Frontier.RudolphBookCyclic

variable {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A}
  {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X} {N : ℕ}

def inner : Radial := ⟨1/4,by norm_num⟩
def outerRim : Radial := ⟨1/2,by norm_num⟩

structure Cut (F : Forest N) (i : Fin N) (R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x) where
  b : ℝ
  family : Annuli D (F.copies i) (F.p i) (F.q i) b (F.positive (F.root i))
  atStart : rate (F.p i) (F.q i) b (F.positive (F.root i)) inner = turns (F.incoming i)
  atEnd : rate (F.p i) (F.q i) b (F.positive (F.root i)) outerRim = turns (F.outgoing i)
  circles : C(Rings (F.copies i),Slice Z A h)
  injective : Function.Injective circles
  over : ∀ y, Z.proj (circles y).val = (family.chart y).val
  step : ∀ (k : ℕ) j z r,
    R.act k (circles (j,z,r)) = circles (family.slots.step^[k] j,
      cis ((k/(F.copies i:ℝ)) * rate (F.p i) (F.q i) b (F.positive (F.root i)) r) * z,r)
  before : ∀ j z, R.act (F.copies i) (circles (j,z,inner)) =
    circles (j,cis (turns (F.incoming i))*z,inner)
  after : ∀ j z, R.act (F.copies i) (circles (j,z,outerRim)) =
    circles (j,cis (turns (F.outgoing i))*z,outerRim)

abbrev Cyclic_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : Diagram K idx pos) {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A},
    History G D →
    ∀ {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
      (J : Slice Z A h ≃ₜ ↥(page D.phase)),
    (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x, ∀ i, Nonempty (Cut G.D i R)

end Frontier.RudolphBookCyclic
end
