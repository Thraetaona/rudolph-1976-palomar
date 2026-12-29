module

public import Frontier.RudolphSplice5Unary.Statements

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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip Frontier.RudolphSplice5Window
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Axes
open scoped ContDiff 
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift
namespace Frontier.RudolphSplice5Unary

theorem paired : Paired_Stmt := by
  intro p q A B x y z S a b
  obtain ⟨r,⟨hr,le⟩,⟨T,hT,wT,gT,lT⟩,⟨U,hU,wU,gU,lU⟩⟩ :=
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (1/2) from Ioo_mem_nhdsGT
      (by norm_num)).and (a.and b)).exists
  have sm : r < 1 := by linarith
  have ht : (0:ℝ) < 1/4 := by norm_num
  have ha : 1-r^2 < 1 := by nlinarith
  obtain ⟨hV,cut⟩ := spherical ht sm hT hU wT wU
  obtain ⟨f,g,placement⟩ := place hT hU (flat hr sm wT) (flat hr sm wU)
    cut ht (by nlinarith) ha
  exact ⟨T,U,joint T U,r,r,r,lT,lU,hV,independent S.result (join S gT gU),
    f,g,_,inferInstance,(strip ha).1,_,placement⟩

theorem binary : Binary_Stmt := by
  intro m W rev fit Y p q j ij
  dsimp only
  intro a b c _ _ S L R
  obtain ⟨x,y,z,l,r,e,u,v,sp⟩ := slack S
  have lfit := fit p (j ∘ Fin.castAdd q) (ij.comp (Fin.castAdd_injective _ _))
    1 (by norm_num) x u (RudolphBook4Atoms.move l L)
  have rfit := fit q (j ∘ Fin.natAdd p) (ij.comp (Fin.natAdd_injective _ _))
    (-1) (by norm_num) y v (RudolphBook4Atoms.move r R)
  exact RudolphBook4Atoms.move (Relation.EqvGen.symm _ _ e)
    (combine (W := W ∘ j) (p := p) (q := q) (fun k => rev (j k)) (paired sp lfit rfit))

theorem actual : Actual_Stmt := by
  intro n m K idx pos G
  filter_upwards [occurrences G] with ρ h
  intro W A src
  exact ⟨h W A src,fun u => binary (h W A src) u _⟩

end Frontier.RudolphSplice5Unary
end
