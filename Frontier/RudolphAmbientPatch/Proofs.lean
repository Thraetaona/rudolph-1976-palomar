module

public import Frontier.RudolphAmbientPatch.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphAmbientPatch

open scoped Manifold

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem chart : Inverse_Stmt := by
  intro X Y _ _ _ _ _ _ eq K f cp hi hf
  let good := {x | ContDiffAt ℝ ∞ f x ∧ Function.Injective (fderiv ℝ f x)}
  have sub : K ⊆ interior good := by
    intro x hx
    obtain ⟨hs,hj⟩ := hf x hx
    exact mem_interior_iff_mem_nhds.mpr (hs.and ((hs.self_of_nhds.continuousAt_fderiv
      (by simp)).preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds hj)))
  have loc : IsLocalHomeomorphOn f (interior good) := by
    intro x hx
    have h : x ∈ good := interior_subset hx
    let A := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f x).toLinearMap h.2 eq).toContinuousLinearEquiv
    have hl : HasStrictFDerivAt f (A : X →L[ℝ] Y) x := h.1.hasStrictFDerivAt_fderiv (by simp)
    exact ⟨_,hl.mem_toOpenPartialHomeomorph_source,hl.toOpenPartialHomeomorph_coe.symm⟩
  obtain ⟨W,ho,hw,hf'⟩ := hi.exists_isOpen_superset cp (fun _ hp => loc.continuousAt (sub hp))
    (by
      intro p hp
      obtain ⟨e,he,ef⟩ := loc _ (sub hp)
      exact ⟨_,e.open_source.mem_nhds he,ef.symm ▸ e.injOn⟩)
  let U := W ∩ interior good
  have hu : IsOpen U := ho.inter isOpen_interior
  have l : IsLocalHomeomorphOn f U := loc.mono inter_subset_right
  have op : IsOpenMap (U.domRestrict f) := by
    apply IsOpenMap.of_nhds_le
    intro a
    change 𝓝 (f a.val) ≤ map (f ∘ (Subtype.val : U → X)) (𝓝 a)
    rw [← Filter.map_map,hu.isOpenEmbedding_subtypeVal.map_nhds_eq,l.map_nhds_eq a.property]
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((hf'.mono (show U ⊆ W from inter_subset_left)).toPartialEquiv f U) l.continuousOn op hu
  have ok : e.source ⊆ good := fun _ h => interior_subset h.2
  refine ⟨e,subset_inter hw sub,rfl,fun _ hx => (ok hx).1.contDiffWithinAt,?_⟩
  intro y hy
  have h := ok (e.symm.map_source hy)
  let A := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f (e.symm y)).toLinearMap h.2 eq).toContinuousLinearEquiv
  have hl : HasFDerivAt (⇑e) (A : X →L[ℝ] Y) (e.symm y) :=
    (h.1.differentiableAt (by simp)).hasFDerivAt
  exact (e.contDiffAt_symm hy hl h.1).contDiffWithinAt

omit [FiniteDimensional ℝ Y] in
private lemma glue (t : X → Set Y) (ht : ∀ x, Convex ℝ (t x))
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∃ f : X → Y, ContDiffOn ℝ ∞ f U ∧ ∀ y ∈ U, f y ∈ t y) :
    ∃ f : X → Y, ContDiff ℝ ∞ f ∧ ∀ x, f x ∈ t x := by
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,X) (n := ⊤) ht
    (fun x => by
      obtain ⟨U,hU,f,fs,ft⟩ := h x
      exact ⟨U,hU,f,contMDiffOn_iff_contDiffOn.mpr fs,ft⟩)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,hg⟩

end

theorem nsmooth : ContDiff ℝ ∞ normSq :=
  (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem rsmooth : ContDiff ℝ ∞ radiusSq :=
  (nsmooth.comp contDiff_fst).add (nsmooth.comp contDiff_snd)

private lemma compact : IsCompact circle1 := by
  simpa [circle1, Metric.sphere] using isCompact_sphere (0 : ℂ) 1

private lemma chart_inj {k : Loop} (hk : Knot k) {z : ℂ} (hz : z ∈ circle1)
    (L : E →L[ℝ] ℝ) (hl : L (tangent k z) ≠ 0) :
    Function.Injective (fderiv ℝ (fun w => (L (k w),normSq w)) z) := by
  obtain ⟨_,op,sub,sm⟩ := hk.smooth
  have hs := ((sm.contDiffAt (op.mem_nhds (sub hz))).differentiableAt (by simp)).hasFDerivAt
  have dr := Complex.reCLM.hasFDerivAt (x := z)
  have di := Complex.imCLM.hasFDerivAt (x := z)
  have dn := (dr.mul dr).add (di.mul di)
  have df := (L.hasFDerivAt.comp z hs).prodMk dn
  rw [show fderiv ℝ (fun w => (L (k w),normSq w)) z = _ from df.fderiv]
  intro a b hab
  have h₁ : L (fderiv ℝ k z (a-b)) = 0 := by
    rw [map_sub,map_sub,sub_eq_zero]
    exact congrArg Prod.fst hab
  have h₂ := congrArg Prod.snd hab
  simp only [ContinuousLinearMap.prod_apply,add_apply,
    smul_apply,Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul] at h₂
  have orth : z.re * (a-b).re + z.im * (a-b).im = 0 := by
    rw [sub_re,sub_im]; linarith
  have un : z.re*z.re + z.im*z.im = 1 := by
    rw [← normSq_apply,normSq_eq_norm_sq,show ‖z‖ = 1 from hz,one_pow]
  let c := z.re * (a-b).im - z.im * (a-b).re
  have eq : a - b = c • (I*z) := by
    apply Complex.ext
    · rw [smul_re,I_mul_re,smul_eq_mul]
      dsimp only [c]
      linear_combination z.re * orth - (a-b).re * un
    · rw [smul_im,I_mul_im,smul_eq_mul]
      dsimp only [c]
      linear_combination z.im * orth - (a-b).im * un
  rw [eq,map_smul,map_smul,smul_eq_mul] at h₁
  rw [(mul_eq_zero.mp h₁).resolve_right hl,zero_smul] at eq
  exact sub_eq_zero.mp eq

theorem read : Read_Stmt := by
  intro k hk
  obtain ⟨U,oU,kU,sm⟩ := hk.smooth
  have kc : ContinuousOn k circle1 := sm.continuousOn.mono kU
  let t := fun y : E => {w : ℂ | ∀ z ∈ circle1, k z = y → w = z}
  have cv (y) : Convex ℝ (t y) := by
    intro a ha b hb p q _ _ h z hz ez
    rw [ha z hz ez,hb z hz ez,← add_smul,h,one_smul]
  suffices ∀ x, ∃ V ∈ 𝓝 x, ∃ g : E → ℂ, ContDiffOn ℝ ∞ g V ∧ ∀ y ∈ V, g y ∈ t y by
    obtain ⟨g,s,h⟩ := glue t cv this
    exact ⟨g,s,fun z hz => h _ z hz rfl⟩
  intro x
  by_cases m : x ∈ k '' circle1
  · obtain ⟨z,hz,rfl⟩ := m
    have tn := norm_ne_zero_iff.mpr (hk.regular z hz)
    obtain ⟨L,_,hl⟩ := exists_dual_vector ℝ (tangent k z) tn
    let f := fun w => (L (k w),normSq w)
    have hg : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y := by
      filter_upwards [oU.mem_nhds (kU hz)] with y hy
      exact (L.contDiff.contDiffAt.comp y (sm.contDiffAt
        (oU.mem_nhds hy))).prodMk nsmooth.contDiffAt
    obtain ⟨e,sub,fe,_,es⟩ := chart (by simp [Module.finrank_prod])
      isCompact_singleton (injOn_singleton f z)
      (by rintro _ rfl; exact ⟨hg,chart_inj hk hz L (hl ▸ tn)⟩)
    have ze := sub (mem_singleton z)
    let g := fun y : E => (L y,(1:ℝ))
    have agree (w) (hw : w ∈ circle1) : g (k w) = e w := by
      rw [fe]
      simp [g,f,normSq_eq_norm_sq,show ‖w‖ = 1 from hw]
    have gs : ContDiff ℝ ∞ g := L.contDiff.prodMk contDiff_const
    have c := ((compact.diff e.open_source).image_of_continuousOn (kc.mono sdiff_subset)).isClosed
    have no : k z ∈ (k '' (circle1 \ e.source))ᶜ := by
      rintro ⟨w,hw,ew⟩
      exact hw.2 ((hk.injective hw.1 hz ew).symm ▸ ze)
    have mem : g (k z) ∈ e.target := by rw [agree z hz]; exact e.map_source ze
    refine ⟨(g ⁻¹' e.target) ∩ (k '' (circle1 \ e.source))ᶜ,
      inter_mem (gs.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds mem))
        (c.isOpen_compl.mem_nhds no),
      e.symm ∘ g,es.comp gs.contDiffOn (fun _ h => h.1),?_⟩
    rintro _ h w hw rfl
    have we : w ∈ e.source := by
      by_contra bad
      exact h.2 ⟨w,⟨hw,bad⟩,rfl⟩
    rw [Function.comp_apply,agree w hw,e.left_inv we]
  · exact ⟨_,(compact.image_of_continuousOn kc).isClosed.isOpen_compl.mem_nhds m,
      fun _ => 0,contDiffOn_const,fun _ h z hz ez => (h ⟨z,hz,ez⟩).elim⟩

theorem patch : Patch_Stmt := by
  intro k hk H s
  obtain ⟨g,gs,hg⟩ := read k hk
  obtain ⟨U,ho,hu,sm⟩ := s
  let K := Icc (0 : ℝ) 1 ×ˢ circle1
  have cl : IsClosed K := (isCompact_Icc.prod compact).isClosed
  let t := fun p : ℝ × ℂ => {v : E | p ∈ K → v = H p}
  have cv (p) : Convex ℝ (t p) := by
    intro a ha b hb m n _ _ eq k'
    rw [ha k',hb k',← add_smul,eq,one_smul]
  obtain ⟨G,sG,hG⟩ := glue t cv (by
    intro p
    by_cases hp : p ∈ K
    · exact ⟨U,ho.mem_nhds (hu hp),H,sm,fun _ _ _ => rfl⟩
    · exact ⟨Kᶜ,cl.isOpen_compl.mem_nhds hp,fun _ => 0,contDiffOn_const,
        fun _ hc h => (hc h).elim⟩)
  have os : IsOpen {x : E | 1/2 < radiusSq x} := isOpen_lt continuous_const rsmooth.continuous
  have cs : IsClosed sphere3 := isClosed_eq rsmooth.continuous continuous_const
  obtain ⟨β,sβ,_,sup,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) os cs
    (by intro x hx; change 1/2 < radiusSq x; rw [show radiusSq x = 1 from hx]; norm_num)
  refine ⟨fun p => β p.2 • G (p.1,g p.2),
    (sβ.comp contDiff_snd).smul (sG.comp (contDiff_fst.prodMk (gs.comp contDiff_snd))),?_,?_⟩
  · intro r hr z hz
    dsimp only
    rw [(one _).mp (hk.round hz),hg z hz,one_smul]
    exact hG (r,z) ⟨hr,hz⟩
  · intro r x hx
    have z : β x = 0 := by
      by_contra bad
      have m : x ∈ Function.support β := bad
      rw [sup] at m
      exact (not_lt.mpr hx) m
    dsimp only
    rw [z,zero_smul]

end Frontier.RudolphAmbientPatch
end
