module

public import Frontier.RudolphDual4Pullback.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 130000
namespace Frontier.RudolphDual4Pullback
open Canon Set Topology Frontier.RudolphDual4Compact Frontier.RudolphDual4Gauge
noncomputable section

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] [T2Space Y] [T2Space M]
    {q : C(Y,M)} {A : Set M} {μ : TwistedChains M ℤ 4} {y : Y}

def proj (q : C(Y,M)) (U : Set Y) := q.comp (subtypeInclusion U)

/-- A local lifted fundamental class on a single open sheet. -/
def Good (q : C(Y,M)) (A : Set M) (μ : TwistedChains M ℤ 4) (y : Y)
    (z : TwistedChains Y ℤ 4) : Prop :=
  ∃ (U : Set Y) (hy : y ∈ U), IsOpen U ∧ IsOpenEmbedding (proj q U) ∧
    ∃ c : TwistedChains (↥U) ℤ 4, IsRelCycle (proj q U ⁻¹' A) {⟨y,hy⟩} c ∧
      IsRelNull A {q y} (μ - pushTwisted ℤ (proj q U) 4 c) ∧
      z = pushTwisted ℤ (subtypeInclusion U) 4 c

omit [T2Space Y] in
theorem onSheet (hμ : IsLocalGenerator A (q y) μ) {U : Set Y}
    (hy : y ∈ U) (hj : IsOpenEmbedding (proj q U)) :
    ∃ c : TwistedChains (↥U) ℤ 4, IsRelCycle (proj q U ⁻¹' A) {⟨y,hy⟩} c ∧
      IsRelNull A {q y} (μ - pushTwisted ℤ (proj q U) 4 c) := by
  have e : proj q U '' {⟨y,hy⟩} = {q y} := image_singleton
  obtain ⟨c,hc,he⟩ := exists_pushTwisted_isRelNull_sub _ hj (K := {⟨y,hy⟩}) (B := A)
    (by rw [e]; exact isClosed_singleton) (c := μ) (by rw [e]; exact hμ.isRelCycle)
  exact ⟨c,hc,by rwa [e] at he⟩

omit [T2Space Y] [T2Space M] in
theorem minus {Z : Type} [TopologicalSpace Z] {B K : Set Z} {a b : TwistedChains Z ℤ 4}
    (ha : IsRelCycle B K a) (hb : IsRelCycle B K b) : IsRelCycle B K (a - b) := by
  rw [IsRelCycle,map_sub]
  exact (awayChains ℤ B K 3).sub_mem ha hb

omit [T2Space Y] in
theorem refineSheet {U W : Set Y} (hy : y ∈ U) (hw : y ∈ W) (h : W ⊆ U)
    (hj : IsOpenEmbedding (proj q U)) {c : TwistedChains (↥U) ℤ 4}
    {d : TwistedChains (↥W) ℤ 4}
    (hc : IsRelCycle (proj q U ⁻¹' A) {⟨y,hy⟩} c)
    (hd : IsRelCycle (proj q W ⁻¹' A) {⟨y,hw⟩} d)
    (ec : IsRelNull A {q y} (μ - pushTwisted ℤ (proj q U) 4 c))
    (ed : IsRelNull A {q y} (μ - pushTwisted ℤ (proj q W) 4 d)) :
    IsRelNull (q ⁻¹' A) {y}
      (pushTwisted ℤ (subtypeInclusion U) 4 c - pushTwisted ℤ (subtypeInclusion W) 4 d) := by
  let i : C(↥W,↥U) := ⟨inclusion h, continuous_inclusion _⟩
  let d' := pushTwisted ℤ i 4 d
  have htest := @IsRelCycle.pushTwisted (↥W) (↥U) inferInstance inferInstance ℤ inferInstance (proj q W ⁻¹' A) {⟨y,hw⟩} 3 i (proj q U ⁻¹' A) {⟨y,hy⟩} (fun _ hx => hx) (by intro a ha he; apply ha; exact (inclusion_injective h (a₁ := a) (a₂ := ⟨y,hw⟩) he)) d
  have hd' := htest hd
  have e : proj q U '' {⟨y,hy⟩} = {q y} := image_singleton
  have ef : IsRelNull (proj q U ⁻¹' A) {⟨y,hy⟩} (c - d') := by
    apply isRelNull_of_pushTwisted (proj q U) hj (K := {⟨y,hy⟩}) (B := A) (by rw [e]; exact isClosed_singleton)
    · have aux := minus (b := d') hc
      exact aux hd'
    · unfold d'
      have uq : (proj q U).comp i = proj q W := ContinuousMap.ext (fun _ => rfl)
      rw [e,map_sub,pushTwisted_pushTwisted,uq]
      simpa only [sub_sub_sub_cancel_left] using ed.sub ec
  have step := @IsRelNull.pushTwisted (↥U) Y inferInstance inferInstance ℤ inferInstance
    (proj q U ⁻¹' A) {⟨y,hy⟩} 4 (subtypeInclusion U) (q ⁻¹' A) {y}
    (fun _ hx => hx) (fun _ hx h' => hx (Subtype.ext (a2 := ⟨y,hy⟩) h')) (c - d')
  have a := step ef
  unfold d' at a
  have ui : (subtypeInclusion U).comp i = subtypeInclusion W := ContinuousMap.ext (fun _ => rfl)
  rwa [map_sub,pushTwisted_pushTwisted,ui] at a

omit [T2Space Y] in
theorem agree (hμ : IsLocalGenerator A (q y) μ) {z w : TwistedChains Y ℤ 4}
    (hz : Good q A μ y z) (hw : Good q A μ y w) : IsRelNull (q ⁻¹' A) {y} (z - w) := by
  obtain ⟨U,hu,ou,ju,c,hc,ec,rfl⟩ := hz
  obtain ⟨V,hv,ov,jv,d,hd,ed,rfl⟩ := hw
  have ht : y ∈ U ∩ V := ⟨hu,hv⟩
  have jt : IsOpenEmbedding (proj q (U ∩ V)) :=
    ju.comp (IsOpenEmbedding.inclusion inter_subset_left
      ((ou.inter ov).preimage continuous_subtype_val))
  obtain ⟨e,he,ee⟩ := onSheet hμ ht jt
  have a := refineSheet hu ht inter_subset_left ju hc he ec ee
  have b := refineSheet hv ht inter_subset_right jv hd he ed ee
  simpa only [sub_sub_sub_cancel_right] using a.sub b

theorem near (h : IsLocalHomeomorph q) (hμ : IsLocalGenerator A (q y) μ) :
    ∃ N ∈ nhds y, ∃ z, IsRelCycle (q ⁻¹' A) N z ∧ IsLocalGenerator (q ⁻¹' A) y z ∧
      ∀ w ∈ N, Good q A μ w z := by
  obtain ⟨e,hy,he⟩ := h y
  let U := e.source
  let i := subtypeInclusion U
  let j := proj q U
  let x : ↥U := ⟨y,hy⟩
  have hi : IsOpenEmbedding i := e.open_source.isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding j := by
    change IsOpenEmbedding (q ∘ Subtype.val : ↥e.source → M)
    rw [he]
    exact e.isOpenEmbedding_restrict
  obtain ⟨c,hc,ec⟩ := onSheet hμ hy hj
  obtain ⟨O,ho,hyO,hO⟩ := hc.exists_isOpen
  obtain ⟨V,hv,hyV,hV⟩ := ec.exists_isOpen
  have gen : IsLocalGenerator (q ⁻¹' A) (i x) (pushTwisted ℤ i 4 c) :=
    (isLocalGenerator_pushTwisted_iff i hi (B := q ⁻¹' A) hc).mpr
      ((isLocalGenerator_pushTwisted_iff j hj hc).mp (hμ.of_isRelNull_sub ec))
  have mp : MapsTo i Oᶜ (i '' O)ᶜ := by
    rintro a ha ⟨b,hb,he'⟩
    exact ha ((hi.injective he') ▸ hb)
  have hw := @IsRelCycle.pushTwisted (↥U) Y inferInstance inferInstance ℤ inferInstance
    (proj q U ⁻¹' A) O 3 i (q ⁻¹' A) (i '' O) (fun _ hx => hx) mp c
  have hio := hw hO
  refine ⟨i '' O ∩ q ⁻¹' V,((hi.isOpenMap _ ho).inter (hv.preimage q.continuous)).mem_nhds
    ⟨⟨x,hyO rfl,rfl⟩,hyV rfl⟩,_,hio.mono inter_subset_left,gen,?_⟩
  rintro _ ⟨⟨z,hz,rfl⟩,hzV⟩
  exact ⟨U,z.property,e.open_source,hj,c,hO.mono (singleton_subset_iff.mpr hz),
    hV.mono (singleton_subset_iff.mpr (show q (i z) ∈ V from hzV)),rfl⟩

theorem lift : Lift_Stmt := by
  intro Y M _ _ _ _ q h hm cm
  have := hm.t2Space
  have bd : manifoldBoundary 4 Y = q ⁻¹' manifoldBoundary 4 M := by
    ext y
    obtain ⟨g,hy,he⟩ := h y
    rw [he]
    exact Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff g hy
  have cc (y : Y) : ∃ g : OpenPartialHomeomorph Y (EuclideanHalfSpace 4), y ∈ g.source := by
    obtain ⟨g,hy,-⟩ := h y
    obtain ⟨f,hf⟩ := hm.exists_chart (g y)
    exact ⟨g.trans f,hy,hf⟩
  choose c hc using cc
  let : ChartedSpace (EuclideanHalfSpace 4) Y := ⟨univ,c,hc,fun _ => trivial⟩
  have : SecondCountableTopology (EuclideanHalfSpace 4) := by unfold EuclideanHalfSpace; infer_instance
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace 4) Y
  have hy : IsTopologicalManifoldWithBoundary 4 Y := isTopologicalManifoldWithBoundary_of_chartedSpace
  refine ⟨hy,bd,?_⟩
  obtain ⟨μ,_,hμ⟩ := cm
  choose N hn z hz gen good using fun y => near h (hμ (q y))
  have ex := exists_isRelCycle_of_local isCompact_univ z
    (fun y _ => ⟨N y,hn y,z y,hz y,fun w hw _ =>
      agree (hμ (q w)) (good y w hw) (good w w (mem_of_mem_nhds (hn w)))⟩)
    (fun L hL _ => by rw [← bd]; exact hy.isRelAcyclicAbove_compact hL le_rfl)
  obtain ⟨ν,hν,eq⟩ := ex
  unfold Class
  rw [bd]
  exact ⟨ν,isRelCycle_univ_iff.mp hν,fun y =>
    (gen y).of_isRelNull_sub (by simpa using (eq y trivial).smul (-1))⟩

theorem quotient : Quotient_Stmt := by
  intro X Y M _ _ _ _ _ p q t cy h hm cm
  obtain ⟨hy,bd,cl⟩ := lift h hm cm
  exact ⟨Y,_,inferInstance,inferInstance,p,cy,hy,by rw [bd]; rfl,cl⟩

end
end Frontier.RudolphDual4Pullback
