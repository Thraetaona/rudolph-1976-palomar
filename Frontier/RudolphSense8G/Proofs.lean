module

public import Frontier.RudolphSense8G.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphSense8G

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


open Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Moves Frontier.RudolphPhase
  Frontier.RudolphTowers Frontier.RudolphHelix

variable {i : C(Y,X)} {a : C(Circle,X)}

private lemma chainComp {Z : Type} [TopologicalSpace Z]
    (j : C(Y,X)) (f : C(Z,Y)) (w : C₁ Z) :
    push₁ j (push₁ f w) = push₁ (j.comp f) w :=
  (map_comp_apply (f := fun q => f.comp q) (g := fun q => j.comp q) w).symm

theorem angles : Angles_Stmt := by
  intro X Y G _ _ _ _ i T pr L a inj p hp s f hf
  have pick (y : Y) (hy : i y = a 1) :
      ∃ (u : Part i a) (δ : ℝ),
        cis (winding p s * δ) = 1 ∧ f u (shifted p s δ 0) = y ∧
        ∀ t : ℝ, i (f u (shifted p s δ t)) = a (cis t) := by
    obtain ⟨u,hu⟩ := RudolphCohom6Actual.components pr.cover a y ⟨1,hy.symm⟩
    rw [← (hf u).2.1] at hu
    obtain ⟨z,hz⟩ := hu
    obtain ⟨δ,rfl⟩ := RudolphCaps5Arcs.onto z
    have co : cis (winding p s * δ) = 1 := by
      apply inj
      rw [← (hf u).2.2,hz,hy]
    refine ⟨u,δ,co,?_,?_⟩
    · simpa only [shifted,ContinuousMap.coe_mk,zero_div,add_zero] using hz
    intro t
    change i (f u (cis (δ + t / winding p s))) = _
    rw [(hf u).2.2,mul_add,mul_div_cancel₀ t (RudolphCaps5Arcs.neq hp s),cis_add,co,one_mul]
  obtain ⟨y,hy⟩ := pr.onto (a 1)
  obtain ⟨u₀,δ₀,_,start,above⟩ := pick y hy
  let φ := (f u₀).comp (shifted p s δ₀)
  choose u δ root first proj using fun g => pick (T g y) ((pr.above _ _).trans hy)
  have same (g : G) : (T g).comp φ = (f (u g)).comp (shifted p s (δ g)) := by
    apply ContinuousMap.ext
    intro t
    have e := pr.cover.eq_of_comp_eq ((T g).continuous.comp φ.continuous)
      ((f (u g)).continuous.comp (shifted p s (δ g)).continuous) (by
        funext v
        change i (T g (φ v)) = i (f (u g) (shifted p s (δ g) v))
        rw [pr.above,proj];exact above v) 0 (by
          change T g (f u₀ (shifted p s δ₀ 0)) = f (u g) (shifted p s (δ g) 0)
          rw [start,first])
    exact congrFun e t
  refine ⟨u,δ,root,?_,?_⟩
  · intro t z
    constructor
    · intro hz
      obtain ⟨g,he⟩ := pr.orbit (φ t) z ((above t).trans hz.symm)
      exact ⟨g,(DFunLike.congr_fun (same g).symm t).trans he⟩
    rintro ⟨g,rfl⟩
    exact proj g t
  intro w
  have eq : i.comp φ = a.comp cis := ContinuousMap.ext above
  rw [chainComp,← eq,← chainComp,L.e,RudolphLiftSum.total]
  apply Finset.sum_congr rfl
  intro g _
  change push₁ (T g) (push₁ φ w) = _
  rw [chainComp,chainComp,same]

end Frontier.RudolphSense8G
end
