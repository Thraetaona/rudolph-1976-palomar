module

public import Frontier.RudolphThick5.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphThick5

open Frontier.RudolphLocal5 Frontier.RudolphSpace Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphHeight
  Frontier.RudolphPhase Set Topology

lemma charts [T2Space Y] [CompactSpace Y] (m : Thick X)
    (h : ∀ y, ∃ e : OpenPartialHomeomorph Y X, y ∈ e.source) : Thick Y := by
  have bd : manifoldBoundary 3 Y = ∅ := by
    ext y
    obtain ⟨e,hy⟩ := h y
    rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff e hy,m.2]
    exact Iff.rfl
  have cc (y : Y) : ∃ f : OpenPartialHomeomorph Y (EuclideanHalfSpace 3), y ∈ f.source := by
    obtain ⟨e,hy⟩ := h y
    obtain ⟨g,hg⟩ := m.1.exists_chart (e y)
    exact ⟨e.trans g,hy,hg⟩
  choose f hf using cc
  let : ChartedSpace (EuclideanHalfSpace 3) Y := ⟨univ,f,hf,fun _ => trivial⟩
  have : SecondCountableTopology (EuclideanHalfSpace 3) := by unfold EuclideanHalfSpace; infer_instance
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace 3) Y
  exact ⟨isTopologicalManifoldWithBoundary_of_chartedSpace,bd⟩

theorem product : Product_Stmt := by
  intro X Y _ _ _ _ M p hp
  apply charts M
  rintro ⟨y,z⟩
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  obtain ⟨e,ht,eq⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph t
  obtain ⟨g,hg,_⟩ := hp (y,t)
  refine ⟨((OpenPartialHomeomorph.refl Y).prod e.symm).trans g,?_,?_⟩
  · exact ⟨trivial,by rw [eq];exact e.map_source ht⟩
  change (y,e.symm (Circle.exp t)) ∈ g.source
  rw [eq,e.left_inv ht]
  exact hg

lemma separated [T2Space X] {p : Y → X} (h : IsCoveringMap p) : T2Space Y := by
  constructor
  intro x y neq
  by_cases e : p x = p y
  · exact h.isSeparatedMap x y e neq
  obtain ⟨U,V,ou,ov,hx,hy,d⟩ := t2_separation e
  exact ⟨_,_,ou.preimage h.continuous,ov.preimage h.continuous,hx,hy,d.preimage p⟩

theorem slice : Slice_Stmt := by
  intro d e r a tube ha lt G _ _ x ρ W l h u F reg good D
  obtain ⟨M,eq,_⟩ := RudolphDomain.base tube ha lt
  let A := full d e a
  let S := K d e a
  have comp := RudolphDomain.compact tube ha lt
  have le : A ⊆ S := by
    have ext := RudolphDiskExterior.boundary d e r tube a ha lt
    exact preimage_mono (frontier_subset_iff_isClosed.mpr ext.2.1.isClosed)
  have ac : IsCompact A := comp.of_isClosed_subset (isClosed_frontier.preimage continuous_subtype_val) le
  have bd : Thick (↥(manifoldBoundary 4 (↥S))) :=
    ⟨M.isTopologicalManifoldWithBoundary_boundary,
      manifoldBoundary_eq_empty_iff.mpr M.manifoldInterior_boundary_eq_univ⟩
  rw [eq] at bd
  let i : ↥A ≃ₜ ↥(Subtype.val ⁻¹' A : Set ↥S) :=
    { toFun := fun y => ⟨⟨y.val,le y.property⟩,y.property⟩
      invFun := fun y => ⟨y.val.val,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let _ : T2Space W.TotalSpace := separated reg.cover
  let _ : CompactSpace (Slice W A h) := isCompact_iff_compactSpace.mp (by
    rw [level,← Icc_self];exact good.2.2.1 A ac 0 0)
  exact ⟨inferInstance,inferInstance,product bd _ (i.isLocalHomeomorph.comp
    ((reg.cover.restrictPreimage A).isLocalHomeomorph.comp D.lines.product.isLocalHomeomorph))⟩

theorem connected : Connected_Stmt := by
  rintro X _ A x t deg Z φ h F ha ⟨_,hx,_,line⟩ reg eq D
  have conn := cyclic A ha hx t (fun u => (line u) ▸ (F.go (-(u:ℝ),⟨x,hx⟩)).property) reg eq
  let _ := isPathConnected_iff_pathConnectedSpace.mp conn
  let _ := D.lines.product.symm.pathConnectedSpace
  exact (show Function.Surjective (Prod.fst : Slice Z A h × ℝ → Slice Z A h)
    from fun a => ⟨(a,0),rfl⟩).pathConnectedSpace continuous_fst

end Frontier.RudolphThick5
end
