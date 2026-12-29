module

public import Frontier.RudolphMeasured.Statements
public import Frontier.RudolphPageDual.Proofs
public import Frontier.RudolphScalars.Proofs
public import Frontier.RudolphCoverRank.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphMeasured
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphStokes Frontier.RudolphPageCups
  Frontier.RudolphCoverRank Frontier.RudolphCrossing Frontier.RudolphCircle
  Frontier.RudolphPageH1 Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual
  Frontier.RudolphMonodromy Frontier.RudolphHeightBoundary
noncomputable section

variable {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
  {u : G} {h : W.TotalSpace → ℝ} {x : X}

theorem measure : Measure_Stmt := by
  intro k _ X G _ _ _ x ρ W reg K A le l pair
  refine ⟨pair,?_⟩
  intro h hh F u b R
  have det := pair.2.2.2.2 h hh.1.2.2.2
  have fin : Module.Finite k (H1 k ↥(W.proj ⁻¹' A)) := pair.2.2.1
  obtain ⟨e,_⟩ := RudolphPageH1.iso k R.lines
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,?_,det,?_⟩
  · intro g
    let d : C(↥(W.proj ⁻¹' K),↥(W.proj ⁻¹' K)) :=
      ⟨fun y => ⟨deck W g y.val,y.property⟩,((reg.acts g).comp continuous_subtype_val).subtype_mk _⟩
    exact (RudolphPageH1.image k R.lines (sub W.proj le) d
      ⟨R.act g,(R.act g).continuous⟩ (l g : ℝ) (fun y v => Subtype.ext (R.split g y v)) 0).2
  intro c hb
  obtain ⟨ω,read,skew,alt,result⟩ := page k le R.lines hh.1.1 c hb
  exact ⟨ω,read,skew,alt,fun D fill => ⟨(result D fill 0).1,(result D fill 0).2 det⟩⟩

open Frontier.RudolphFilled Set

theorem galois : Galois_Stmt := by
  intro p _ d e r a tube pos lt le x deg Z reg abs pair
  obtain ⟨_,hc,s,_,_,_⟩ := RudolphDiskExterior.boundary d e r tube a pos lt
  have hk : IsCompact (K d e a) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,K,image_preimage_eq_inter_range,
      Subtype.range_coe,inter_eq_left.mpr s]
    exact hc
  have h1 := RudolphScalars.quadratic p _ pair.2.2.1
  obtain ⟨c,upper⟩ := RudolphPairRank.compact tube pos lt Z.proj reg.cover _ abs
  have rel := upper h1
  apply measure _ reg
  exact ⟨abs,c,h1,rel,fun h law => ⟨(law _ hk).1,@(law _ hk).2 _ _ (full d e a) rel⟩⟩

end
end Frontier.RudolphMeasured
