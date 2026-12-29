module

public import Frontier.RudolphSmooth.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Complex
open scoped ContDiff ComplexConjugate
noncomputable section

namespace Frontier.RudolphSmooth

/-- All lines through x meeting the disk. The fourth real dimension in
the target allows us to avoid two such three-parameter families at once. -/
private def lines (d : Loop) (x : E) : Set E :=
  (fun p : ℂ × ℝ => x + p.2 • (d p.1 - x)) '' (disk2 ×ˢ univ)

private lemma lines_small (d : Loop) (hd : SmoothNear disk2 d) (x : E) :
    dimH (lines d x) < Module.finrank ℝ E := by
  obtain ⟨u, hu, hsub, hsm⟩ := hd
  have hdiff : DifferentiableOn ℝ (fun p : ℂ × ℝ => x + p.2 • (d p.1 - x))
      (disk2 ×ˢ univ) := by
    intro p hp
    have hd' := (hsm.contDiffAt (hu.mem_nhds (hsub hp.1))).differentiableAt (by simp)
    exact (differentiableAt_const x |>.add
      (differentiableAt_snd.smul ((hd'.comp p differentiableAt_fst).sub
        (differentiableAt_const x)))).differentiableWithinAt
  refine (hdiff.dimH_image_le.trans (dimH_mono (subset_univ _))).trans_lt ?_
  rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Module.finrank_prod,
    Complex.finrank_real_complex, Module.finrank_self]
  exact_mod_cast (show 2 + 1 < 2 + 2 from by decide)

private lemma misses (d : Loop) (U : Set E) (hU : Convex ℝ U) (x z : E)
    (hx : x ∈ U \ d '' disk2) (hz : z ∈ U) (hn : z ∉ lines d x) :
    segment ℝ x z ⊆ U \ d '' disk2 := by
  intro p hp
  refine ⟨hU.segment_subset hx.1 hz hp, ?_⟩
  obtain ⟨a,b,_,_,hab,habp⟩ := hp
  rintro ⟨w, hw, e⟩
  by_cases hb : b = 0
  · simp [hb] at hab
    simp [hb, hab] at habp
    exact hx.2 ⟨w, hw, e.trans habp.symm⟩
  · apply hn
    refine ⟨(w,b⁻¹), ⟨hw, mem_univ _⟩, ?_⟩
    change x + b⁻¹ • (d w - x) = z
    have h : d w - x = b • (z - x) := by
      rw [e, ← habp, show a = 1 - b by linarith]
      module
    rw [h, inv_smul_smul₀ hb]
    abel

theorem avoid : Avoid_Stmt := by
  intro d hd U hU hu x hx y hy
  have h : Dense (lines d x ∪ lines d y)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_union]
    exact max_lt (lines_small d hd x) (lines_small d hd y)
  obtain ⟨z, hz, hz'⟩ := h.inter_open_nonempty _ isOpen_interior hu
  exact ⟨z, hz, misses d U hU x z hx (interior_subset hz) (fun e => hz' (.inl e)),
    misses d U hU y z hy (interior_subset hz) (fun e => hz' (.inr e))⟩

private lemma convex_ball4 : Convex ℝ ball4 := by
  intro x hx y hy a b ha hb he
  change radiusSq x ≤ 1 at hx
  change radiusSq y ≤ 1 at hy
  change radiusSq (a • x + b • y) ≤ 1
  have he' : radiusSq (a • x + b • y) =
      a * radiusSq x + b * radiusSq y - a*b * radiusSq (x - y) := by
    rw [show a = 1 - b by linarith]
    simp only [radiusSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hn : 0 ≤ radiusSq (x-y) := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg ha hb) hn]

private lemma inside_ball4 : (interior ball4).Nonempty := by
  have c : Continuous radiusSq :=
    (Complex.continuous_normSq.comp continuous_fst).add
      (Complex.continuous_normSq.comp continuous_snd)
  refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
  have h0 : radiusSq 0 < 1 := by simp [radiusSq]
  exact Filter.mem_of_superset ((isOpen_lt c continuous_const).mem_nhds h0)
    (fun x (h : radiusSq x < 1) => (le_of_lt h : radiusSq x ≤ 1))

private lemma connected (d : Loop) (hd : SmoothNear disk2 d) :
    IsPathConnected (complement d) := by
  have dense := dense_compl_of_dimH_lt_finrank (lines_small d hd 0)
  obtain ⟨x,hx,h⟩ := dense.inter_open_nonempty _ isOpen_interior inside_ball4
  have hx' : x ∈ complement d := by
    refine ⟨interior_subset hx, ?_⟩
    rintro ⟨w, hw, he⟩
    apply h
    exact ⟨(w,1), ⟨hw, mem_univ _⟩, by simp [he]⟩
  refine ⟨x,hx',?_⟩
  intro y hy
  obtain ⟨z, _, ax, ay⟩ := avoid d hd ball4 convex_ball4 inside_ball4 x hx' y hy
  exact (JoinedIn.of_segment_subset ax).trans (JoinedIn.of_segment_subset ay).symm

theorem exterior : Exterior_Stmt := by
  intro k d h
  refine ⟨connected d h.smooth, ?_, ?_⟩
  · rw [← h.rim]
    ext x
    constructor
    · rintro ⟨hs, _, hn⟩
      refine ⟨hs, ?_⟩
      rintro ⟨z, hz, he⟩
      exact hn ⟨z, le_of_eq hz, he⟩
    · rintro ⟨hs, hn⟩
      refine ⟨hs, le_of_eq hs, ?_⟩
      rintro ⟨z, hz, he⟩
      exact hn ⟨z, (h.proper z hz).mp (he.symm ▸ hs), he⟩
  · have compact : IsCompact disk2 := by
      simpa [disk2, Metric.closedBall] using isCompact_closedBall (0 : ℂ) 1
    let : CompactSpace disk2 := isCompact_iff_compactSpace.mp compact
    obtain ⟨_,_,hs,hc⟩ := h.smooth
    exact (hc.continuousOn.mono hs).domRestrict.isClosedEmbedding fun a b e =>
      Subtype.ext (h.injective a.2 b.2 e)

private def mirror : E ≃L[ℝ] E :=
  (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE

private lemma reflect_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Set V) (g : V → E) (h : SmoothNear s g) (e : V ≃L[ℝ] V) (he : MapsTo e s s) :
    SmoothNear s (mirror ∘ g ∘ e) := by
  obtain ⟨u, ho, hs, hc⟩ := h
  refine ⟨e ⁻¹' u, ho.preimage e.continuous, fun _ hz => hs (he hz), ?_⟩
  exact mirror.contDiff.comp_contDiffOn (hc.comp e.contDiff.contDiffOn (fun _ hz => hz))

private lemma reflect_derivative (k : Loop) (z v : ℂ)
    (h : ContDiffAt ℝ ∞ k (conj z)) :
    fderiv ℝ (inverse k) z v = mirror (fderiv ℝ k (conj z) (conj v)) := by
  have hk : DifferentiableAt ℝ k (conjCLE z) := h.differentiableAt (by simp)
  have he := mirror.hasFDerivAt.comp z
    (hk.hasFDerivAt.comp z (conjCLE.hasFDerivAt (x := z)))
  exact DFunLike.congr_fun he.fderiv v

private lemma circle_conj : MapsTo conjCLE circle1 circle1 := by
  intro z hz
  simpa [circle1] using hz

private lemma disk_conj : MapsTo conjCLE disk2 disk2 := by
  intro z hz
  simpa [disk2] using hz

private lemma mirror_rad (k : Loop) (z : ℂ) :
    radiusSq (inverse k z) = radiusSq (k (conj z)) := by
  simp [radiusSq, inverse]

private lemma reflected_knot (k : Loop) (h : Knot k) : Knot (inverse k) := by
  refine ⟨reflect_smooth _ _ h.smooth conjCLE circle_conj, ?_, ?_, ?_⟩
  · intro z hz
    change radiusSq (inverse k z) = 1
    rw [mirror_rad]
    exact h.round (circle_conj hz)
  · intro z hz w hw e
    exact conjCLE.injective (h.injective (circle_conj hz) (circle_conj hw) (mirror.injective e))
  · intro z hz
    obtain ⟨_,ho,hs,hc⟩ := h.smooth
    have hc' := hc.contDiffAt (ho.mem_nhds (hs (circle_conj hz)))
    unfold tangent
    rw [reflect_derivative k z _ hc', map_mul, conj_I, neg_mul, map_neg, map_neg]
    exact neg_ne_zero.mpr ((map_ne_zero_iff mirror mirror.injective).mpr
      (h.regular _ (circle_conj hz)))

private lemma mirror_image (k : Loop) :
    inverse k '' circle1 = mirror '' (k '' circle1) := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨k (conj z), ⟨_, circle_conj hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z,hz,rfl⟩,rfl⟩
    refine ⟨conj z, circle_conj hz, ?_⟩
    change mirror (k (conj (conj z))) = mirror (k z)
    rw [starRingEnd_self_apply]

private lemma reflected_disk (k d : Loop) (h : Disk k d) : Disk (inverse k) (inverse d) := by
  refine ⟨reflect_smooth _ _ h.smooth conjCLE disk_conj, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw e
    exact conjCLE.injective (h.injective (disk_conj hz) (disk_conj hw) (mirror.injective e))
  · intro z hz u v e
    obtain ⟨_,ho,hs,hc⟩ := h.smooth
    have hc' := hc.contDiffAt (ho.mem_nhds (hs (disk_conj hz)))
    rw [reflect_derivative d z _ hc', reflect_derivative d z _ hc'] at e
    exact conjCLE.injective (h.immersion _ (disk_conj hz) (mirror.injective e))
  · intro z hz
    change radiusSq (inverse d z) ≤ 1
    rw [mirror_rad]
    exact h.inside (disk_conj hz)
  · intro z hz
    change radiusSq (inverse d z) = 1 ↔ z ∈ circle1
    rw [mirror_rad]
    simpa [sphere3, circle1] using h.proper _ (disk_conj hz)
  · rw [mirror_image, mirror_image, h.rim]

private lemma reflected_track (k l : Loop) (h : Track k l) : Track (inverse k) (inverse l) := by
  obtain ⟨H,hs,hk,h0,h1⟩ := h
  let e := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr conjCLE
  refine ⟨mirror ∘ H ∘ e, reflect_smooth _ _ hs e (fun _ hp => ⟨hp.1, circle_conj hp.2⟩),
    fun t ht => reflected_knot _ (hk t ht), ?_, ?_⟩
  · intro z hz
    exact congrArg mirror (h0 _ (circle_conj hz))
  · intro z hz
    exact congrArg mirror (h1 _ (circle_conj hz))

theorem inverse_laws : Inverse_Stmt := by
  refine ⟨?_, reflected_knot, reflected_disk, ?_⟩
  · intro k
    funext z
    simp [inverse]
  · intro k l h
    induction h with
    | rel a b e => exact .rel _ _ (reflected_track a b e)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Frontier.RudolphSmooth
end
