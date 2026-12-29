module

public import Frontier.RudolphCohom6Blocks.Statements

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
namespace Frontier.RudolphCohom6Blocks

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
open Frontier.RudolphCohom6Parts Frontier.RudolphCohom6Cup

theorem blocks : Blocks_Stmt := by
  intro X _ d b hd rd
  obtain ⟨T,c,cl,off,tot⟩ := RudolphCohom6Parts.sum d hd
  obtain ⟨e,re,ac⟩ := RudolphCohom6Parts.split (X := X)
  choose q hq using fun j => RudolphPageCups.form ℝ _ (c j) (cl j)
  refine ⟨⟨T,c,cl,off,tot,q,fun j => (hq j).1,e,re,ac,?_⟩⟩
  intro x y
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [rd,tot,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [RudolphCohom6Cup.natural,re,re]
  exact ((hq j).1 _ _).symm

variable {d : C₂ X} {b : LinearMap.BilinForm ℝ (H1 ℝ X)} (P : Blocks d b)

def focus (q : ZerothHomotopy X) (x : Coh q) : H1 ℝ X :=
  P.chart.symm (Pi.single q x)

theorem on (q : ZerothHomotopy X) (x : Coh q) : P.chart (focus P q x) q = x := by
  rw [focus,LinearEquiv.apply_symm_apply,Pi.single_eq_same]

theorem off {q j : ZerothHomotopy X} (x : Coh q) (h : j ≠ q) : P.chart (focus P q x) j = 0 := by
  rw [focus,LinearEquiv.apply_symm_apply,Pi.single_eq_of_ne h]

theorem absent (q) (hq : q ∉ P.finite) (x y : Coh q) : P.form q x y = 0 := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [P.paired,P.outside q hq,map_zero]

theorem first (q) (x : Coh q) (y : H1 ℝ X) :
    b (focus P q x) y = P.form q x (P.chart y q) := by
  rw [P.orthogonal,Finset.sum_eq_single q,on]
  · intro j _ h
    rw [off P _ h,map_zero,LinearMap.zero_apply]
  intro h
  exact absent P _ h _ _

theorem second (q) (x : H1 ℝ X) (y : Coh q) :
    b x (focus P q y) = P.form q (P.chart x q) y := by
  rw [P.orthogonal,Finset.sum_eq_single q,on]
  · intro j _ h
    rw [off P _ h,map_zero]
  intro h
  exact absent P _ h _ _

theorem detect : Detect_Stmt := by
  intro X _ d b nd P
  have sep (q) : (P.form q).Nondegenerate := by
    constructor
    · intro x hx
      have zero : focus P q x = 0 := nd.1 _ fun y => (first P _ _ y).trans (hx _)
      rw [← on P q x,zero,map_zero]
      rfl
    intro y hy
    have zero : focus P q y = 0 := nd.2 _ fun x => (second P _ x _).trans (hy _)
    rw [← on P q y,zero,map_zero]
    rfl
  refine ⟨sep,?_,?_⟩
  · intro q hq
    exact ⟨fun x y => ((sep q).1 x (absent P q hq x)).trans ((sep q).1 y (absent P q hq y)).symm⟩
  intro v hv q x y
  let T := pull ℝ (⟨v,v.continuous⟩ : C(X,X))
  have eq (a : Coh (next v q)) :
      T (focus P (next v q) a) = focus P q (pull ℝ (arrow v q) a) := by
    apply P.chart.injective
    funext j
    unfold T
    rw [P.action]
    by_cases h : j = q
    · subst j
      rw [on,on]
    rw [off P _ (fun e : next v j = next v q => h ((next v).injective e)),map_zero,off P _ h]
  have h := hv (focus P (next v q) x) (focus P (next v q) y)
  change b (T _) (T _) = b _ _ at h
  rw [eq,eq,first,on,first,on] at h
  exact h

end Frontier.RudolphCohom6Blocks
end
