module

public import Frontier.RudolphDomain.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDomain
open Canon Topology Set Frontier.RudolphSmooth Frontier.RudolphFilled Frontier.RudolphTube
  Frontier.RudolphDual4Orbit Frontier.RudolphDual4Pullback Frontier.RudolphSpace
  Frontier.RudolphSingular Frontier.RudolphHeightBoundary Frontier.RudolphPageDual
noncomputable section

theorem ambient : Ambient_Stmt := by
  intro X _ hm f hf
  by_cases h : Nonempty (↥(manifoldInterior 4 X))
  · let j := (isOpen_manifoldInterior (M := X) (n := 4)).isOpenEmbedding_subtypeVal
    let e := j.toOpenPartialHomeomorph _
    let u := hf.toOpenPartialHomeomorph f
    let g := e.symm.trans u
    refine ⟨hm,{g},?_,?_⟩
    · intro x hx
      refine ⟨g,rfl,?_⟩
      change x ∈ e.target ∩ e.symm ⁻¹' u.source
      simp [e,u,hx]
    rintro _ rfl _ rfl x hx
    apply HasLocalClass.congr (hasLocalClass_id _)
    exact (g.open_target.eventually_mem (g.map_source hx.1)).mono fun y hy => (g.right_inv hy).symm
  · exact ⟨hm,∅,fun x hx => (h ⟨⟨x,hx⟩⟩).elim,fun _ h => h.elim⟩

theorem compact {d e r a} (tube : Tube d e r) (ha : 0 < a) (lt : a < r) : IsCompact (K d e a) := by
  have b := RudolphDiskExterior.boundary d e r tube a ha lt
  rw [IsInducing.subtypeVal.isCompact_iff]
  unfold K
  rw [image_preimage_eq_inter_range,Subtype.range_val,inter_eq_self_of_subset_left b.2.2.1]
  exact b.2.1

theorem base : Base_Stmt := by
  intro d e r a tube ha lt
  obtain ⟨hm,bd⟩ := Portfolio08Charts.base d e r tube a ha lt
  refine ⟨hm,bd,?_⟩
  let X := ↥(K d e a)
  let U := manifoldInterior 4 X
  let S := RudolphDiskExterior.exterior e a
  let f : ↥U → E := fun y => y.val.val.val
  have rangef : Set.range f = interior S := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      by_contra hn
      have edge : y.val ∈ manifoldBoundary 4 X := by
        rw [bd]
        exact ⟨subset_closure y.val.property,hn⟩
      exact edge y.property
    intro hx
    have sub := (RudolphDiskExterior.boundary d e r tube a ha lt).2.2.1
    have xs : x ∈ S := interior_subset hx
    let y : X := ⟨⟨x,sub xs⟩,xs⟩
    have hy : y ∈ U := by
      by_contra hn
      have b : y ∈ manifoldBoundary 4 X := hn
      rw [bd] at b
      exact b.2 hx
    exact ⟨⟨y,hy⟩,rfl⟩
  have hf : IsOpenEmbedding f :=
    ⟨IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal),
      by rw [rangef]; exact isOpen_interior⟩
  let g : E ≃L[ℝ] Euclid := ContinuousLinearEquiv.ofFinrankEq
    (by simp [E,Euclid,Module.finrank_prod,Complex.finrank_real_complex])
  have orient := ambient hm _ (g.toHomeomorph.isOpenEmbedding.comp hf)
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp (compact tube ha lt)
  exact Canon.IsOrientableManifold.exists_fundamentalChain (m := 2) orient ℤ

theorem actual : Actual_Stmt := by
  intro d e r a tube ha lt G _ _ x ρ W l h u reg deg both
  obtain ⟨hm,bd,cl⟩ := base tube ha lt
  exact orbit reg deg both (compact tube ha lt) hm bd cl

end
end Frontier.RudolphDomain
