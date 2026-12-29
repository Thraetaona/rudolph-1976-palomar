module

public import Frontier.RudolphCohom6Cup.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Parts

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphPair5
open Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Locus Frontier.RudolphCohom6Restrict
open Frontier.RudolphReduce5 Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Moves
  Frontier.RudolphTowers Frontier.RudolphPlaces Frontier.RudolphYLine Frontier.RudolphRimAction
  Frontier.RudolphZSurface
open Frontier.RudolphCohom6Collar
open Frontier.RudolphCohom6Disks
open Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Identify
open scoped Classical

def part (q : ZerothHomotopy X) : Set X := {x | ZerothHomotopy.mk x = q}

abbrev Coh (q : ZerothHomotopy X) := H1 ℝ ↥(part q)

def next (v : X ≃ₜ X) : ZerothHomotopy X ≃ ZerothHomotopy X where
  toFun := ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (v x))
    (fun _ _ p => ZerothHomotopy.sound (p.map v.continuous))
  invFun := ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (v.symm x))
    (fun _ _ p => ZerothHomotopy.sound (p.map v.symm.continuous))
  left_inv := by
    rintro x
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective x
    exact congrArg ZerothHomotopy.mk (v.symm_apply_apply y)
  right_inv := by
    rintro x
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective x
    exact congrArg ZerothHomotopy.mk (v.apply_symm_apply y)

def arrow (v : X ≃ₜ X) (q : ZerothHomotopy X) : C(↥(part q),↥(part (next v q))) :=
  ⟨fun x => ⟨v x.val,congrArg (next v) x.property⟩,
    (v.continuous.comp continuous_subtype_val).subtype_mk _⟩

abbrev Split_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X],
    ∃ e : H1 ℝ X ≃ₗ[ℝ] ((q : ZerothHomotopy X) → Coh q),
      (∀ x q, e x q = pull ℝ (inc (part q)) x) ∧
      ∀ (v : X ≃ₜ X) x q,
        e (pull ℝ (⟨v,v.continuous⟩ : C(X,X)) x) q = pull ℝ (arrow v q) (e x (next v q))

abbrev Sum_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (d : C₂ X), boundary2 d = 0 →
    ∃ (T : Finset (ZerothHomotopy X)) (c : ∀ q : ZerothHomotopy X, C₂ ↥(part q)),
      (∀ q, boundary2 (c q) = 0) ∧ (∀ q ∉ T, c q = 0) ∧
      d = ∑ q ∈ T, push₂ (inc (part q)) (c q)

end Frontier.RudolphCohom6Parts
end
