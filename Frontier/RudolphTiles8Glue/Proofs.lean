module

public import Frontier.RudolphTiles8Glue.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
open scoped Classical

open Frontier.RudolphSingular
open scoped unitInterval
open Frontier.RudolphCaps5Glue
namespace Frontier.RudolphTiles8Glue

theorem cap : Cap_Stmt := by
  intro S B Y _ _ _ γ w h k fh fk matchRim hb hd
  let F : Space γ → Y := fun x => Sum.elim h (fun q => k q.1 (includeCore q.2)) x.val
  have fe (b z) : F (fill γ b z) = k b z := by
    rw [RudolphCaps5Glue.fill]
    split
    · rfl
    next e => exact (matchRim b (polar z e)).symm
  have c : Continuous F := by
    rw [(quotient γ).continuous_iff,continuous_sum_dom]
    refine ⟨h.continuous,continuous_sigma_iff.mpr ?_⟩
    intro b
    change Continuous fun z => F (fill γ b z)
    simp only [fe]
    exact (k b).continuous
  refine ⟨⟨F,c⟩,fun _ => rfl,fe,?_,?_⟩
  · intro y
    have aux : (⋃ b ∈ (univ : Set B), fill γ b '' (k b ⁻¹' {y})).Finite :=
      Set.finite_univ.biUnion (fun b _ => (fk b y).image _)
    apply (((fh y).image (base γ)).union aux).subset
    rintro ⟨x|⟨b,z⟩⟩ e
    · exact Or.inl ⟨x,e,rfl⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨b,mem_univ _,includeCore z,e,fillCore _ _⟩)
  rintro ⟨x|⟨b,z⟩⟩
  · obtain ⟨u,hu,he⟩ := hb x
    exact (congrArg F hu).trans he
  obtain ⟨u,t,hu,he⟩ := hd b z
  exact (congrArg F hu).trans he

theorem patch : Patch_Stmt := by
  intro X Y ι _ _ _ _ _ _ f U P cls cover om cov
  have O : IsOpenMap f := by
    intro s hs
    have sClosed (i : ι) : IsClosed (P i ∩ (f '' s)ᶜ) := by
      have e : ((P i).restrictPreimage f) '' (Subtype.val ⁻¹' s) =
          (Subtype.val : ↥(P i) → Y) ⁻¹' (f '' s) := by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact ⟨x.val,hx,rfl⟩
        rintro ⟨x,hx,e⟩
        exact ⟨⟨x,show f x ∈ P i by rw [e];exact y.property⟩,hx,Subtype.ext e⟩
      have q := om i _ (hs.preimage continuous_subtype_val)
      rw [e] at q
      rw [← Subtype.image_preimage_val]
      exact (cls i).isClosedMap_subtype_val _ q.isClosed_compl
    have eq : (f '' s)ᶜ = ⋃ i, P i ∩ (f '' s)ᶜ := by
      ext y
      constructor
      · intro hy
        obtain ⟨i,hi⟩ := cover y
        exact mem_iUnion.mpr ⟨i,hi,hy⟩
      intro hy
      obtain ⟨_,_,hy⟩ := mem_iUnion.mp hy
      exact hy
    exact isClosed_compl_iff.mp (eq.symm ▸ isClosed_iUnion_of_finite sClosed)
  refine ⟨O,IsCoveringMapOn.of_isLocalHomeomorphOn f.continuous ?_⟩
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  have aux (i : ι) :
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ InjOn f (V ∩ (f ⁻¹' P i)) := by
    by_cases m : f x ∈ P i
    · obtain ⟨e,hx',he⟩ := (cov i).isLocalHomeomorphOn ⟨x,m⟩ hx
      obtain ⟨V,op,eq⟩ := isOpen_induced_iff.mp e.open_source
      refine ⟨V,op,?_,?_⟩
      · rw [← eq] at hx'
        exact hx'
      rintro y ⟨hy,my⟩ z ⟨hz,mz⟩ ev
      have iy : (⟨y,my⟩ : ↥(f ⁻¹' P i)) ∈ e.source := by rw [← eq];exact hy
      have iz : (⟨z,mz⟩ : ↥(f ⁻¹' P i)) ∈ e.source := by rw [← eq];exact hz
      exact congrArg Subtype.val (e.injOn iy iz (by rw [← he];exact Subtype.ext ev))
    exact ⟨(f ⁻¹' P i)ᶜ,((cls i).preimage f.continuous).isOpen_compl,m,
      fun _ h => (h.1 h.2).elim⟩
  choose V op mem inj using aux
  have o := isOpen_iInter_of_finite op
  refine ⟨⋂ i,V i,o.mem_nhds (mem_iInter.mpr mem),.of_continuous_injective_isOpenMap
    (f.continuous.comp continuous_subtype_val) ?_ (O.domRestrict o)⟩
  intro y z e
  have h : f y.val = f z.val := e
  obtain ⟨i,hi⟩ := cover (f y.val)
  exact Subtype.ext (inj i ⟨mem_iInter.mp y.property i,hi⟩
    ⟨mem_iInter.mp z.property i,show f z.val ∈ P i by rw [← h]; exact hi⟩ h)

end Frontier.RudolphTiles8Glue
end
