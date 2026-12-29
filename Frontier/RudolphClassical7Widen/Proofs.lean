module

public import Frontier.RudolphClassical7Widen.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust Frontier.RudolphClassical7Dome Frontier.RudolphClassical7Vertical Frontier.RudolphClassical7Fold Frontier.RudolphClassical7Piece
open Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid Frontier.RudolphClassical7Wide
open scoped NNReal
namespace Frontier.RudolphClassical7Widen


variable {k l a : Loop} {r t : ℝ}

theorem base (L : Knot l) (H : Band k l r a) {z : ℂ} (h : ‖z‖ = r) :
    radiusSq (a z) = r^2 := by
  have p := H.range.1
  have u : radiusSq (zoom r⁻¹ a (r⁻¹ • z)) = 1 :=
    (innerKnot L H).round (low p h)
  rw [zoom,inv_inv,smul_inv_smul₀ p.ne',scaleRad,inv_pow,← div_eq_inv_mul,div_eq_iff (by positivity),one_mul] at u
  exact u

private def total (a : Loop) (p : ℝ × ℂ) : ℝ × E := (p.1,adjust a p.1 p.2)

private lemma start (a : Loop) : adjust a 0 = a := by funext z; simp [adjust]

theorem pos (L : Knot l) (H : Band k l r a) {z} (h : z ∈ annulus r) :
    0 < radiusSq (a z) := by
  have p := sq_pos_of_pos H.range.1
  rcases lt_or_eq_of_le h.1 with e|e
  · exact p.trans (H.lower _ h e)
  rw [base L H e.symm]
  exact p

theorem rootpos {z : ℂ} (e : 0 < radiusSq (a z)) (u : t ∈ Ico (0:ℝ) 1) :
    0 < (1-t)+t*normSq z/radiusSq (a z) :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr u.2)
    (div_nonneg (mul_nonneg u.1 (normSq_nonneg _)) e.le)

theorem blend {z} (e : 0 < radiusSq (a z)) (u : t ∈ Ico (0:ℝ) 1) :
    radiusSq (adjust a t z) = (1-t)*radiusSq (a z)+t*normSq z := by
  rw [adjust,scaleRad,Real.sq_sqrt (rootpos e u).le,add_mul,div_mul_cancel₀ _ e.ne']

private lemma smooth_total {k l d : Loop} {r : ℝ} (L : Knot l) (h : Band k l r d)
    {z : ℂ} (hz : z ∈ annulus r) (t : ℝ) (p : t ∈ Ico (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (total d) (t,z) := by
  have s : ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => d w.2) (t,z) :=
    (localD h.smooth hz).self_of_nhds.comp (t,z) contDiffAt_snd
  have a : ContDiffAt ℝ ∞ (fun w : ℝ × ℂ =>
      (1-w.1)+w.1*normSq w.2/radiusSq (d w.2)) (t,z) :=
    (contDiffAt_const.sub contDiffAt_fst).add
      ((contDiffAt_fst.mul (nsmooth.contDiffAt.comp (t,z) contDiffAt_snd)).div
        (rsmooth.contDiffAt.comp (t,z) s) (pos L h hz).ne')
  exact contDiffAt_fst.prodMk ((a.sqrt (rootpos (pos L h hz) p).ne').smul s)

private lemma compact (r : ℝ) : IsCompact (annulus r) := by
  have d : IsCompact disk2 := by
    simpa [disk2,Metric.closedBall] using isCompact_closedBall (0:ℂ) 1
  exact d.inter_left (isClosed_le continuous_const continuous_norm)

/-- The differential on a time slice is the restriction to vertical vectors. -/
private lemma slice (d : Loop) (t : ℝ) (z v : ℂ)
    (hf : DifferentiableAt ℝ (total d) (t,z)) :
    fderiv ℝ (total d) (t,z) (0,v) = (0,fderiv ℝ (adjust d t) z v) := by
  have ie := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  have g := hf.hasFDerivAt.comp z ie
  have a : DifferentiableAt ℝ (adjust d t) z := g.snd.differentiableAt
  have g' := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk a.hasFDerivAt
  exact DFunLike.congr_fun (g.unique g') v

private lemma total_inj {k l d : Loop} {r : ℝ} (L : Knot l) (h : Band k l r d) {z : ℂ} (hz : z ∈ annulus r) :
    Function.Injective (fderiv ℝ (total d) (0,z)) := by
  have hf := (smooth_total L h hz 0 ⟨le_rfl,zero_lt_one⟩).differentiableAt (by simp)
  have fst := hf.hasFDerivAt.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0:ℝ),z)))
  intro x y e
  have ht : x.1 = y.1 := by
    have xt : (fderiv ℝ (total d) (0,z) x).1 = x.1 := DFunLike.congr_fun fst x
    have yt : (fderiv ℝ (total d) (0,z) y).1 = y.1 := DFunLike.congr_fun fst y
    rw [← xt, ← yt, e]
  have hsub : x - y = (0, x.2 - y.2) := Prod.ext (sub_eq_zero.mpr ht) rfl
  have ev : fderiv ℝ (total d) (0,z) (0,x.2-y.2) = 0 := by rw [← hsub,map_sub,e,sub_self]
  rw [slice d 0 z _ hf,start] at ev
  have he : fderiv ℝ d z (x.2 - y.2) = 0 := congrArg Prod.snd ev
  exact Prod.ext ht (sub_eq_zero.mp (h.immersion z hz (he.trans (map_zero _).symm)))

private lemma local_injection {f : ℝ × ℂ → ℝ × E} {x : ℝ × ℂ}
    (hs : ContDiffAt ℝ ∞ f x) (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ u ∈ 𝓝 x, InjOn f u := by
  let L := fderiv ℝ f x
  obtain ⟨K,hK,ha⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hi
  have inv : 0 < K⁻¹ := inv_pos.mpr hK
  obtain ⟨u,hu,h⟩ := (hs.hasStrictFDerivAt_fderiv (by simp)).approximates_deriv_on_nhds
    (c := K⁻¹ / 2) (Or.inr (half_pos inv))
  have hinj := ((ha.domRestrict u).add_lipschitzWith h.lipschitz_sub
    (NNReal.half_lt_self inv.ne')).injective
  refine ⟨u, hu, ?_⟩
  intro a ha' b hb' eq
  have e : (⟨a,ha'⟩ : u) = ⟨b,hb'⟩ := by
    apply hinj
    change L a + (f a - L a) = L b + (f b - L b)
    rw [eq]
    abel
  exact congrArg Subtype.val e

private lemma immersion {k l d : Loop} {r : ℝ} (L : Knot l) (h : Band k l r d) :
    ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ico (0:ℝ) 1 → ∀ z ∈ annulus r, Function.Injective (fderiv ℝ (adjust d t) z) := by
  have hi : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ annulus r, Function.Injective
      (fderiv ℝ (total d) (t,z)) := by
    apply (compact r).eventually_forall_of_forall_eventually
    intro z hz
    exact ((smooth_total L h hz 0 ⟨le_rfl,zero_lt_one⟩).continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds (total_inj L h hz))
  filter_upwards [hi] with t ht
  intro u z hz x y e
  have hf := (smooth_total L h hz t u).differentiableAt (by simp)
  have h' : (0,x) = ((0 : ℝ),y) := by
    apply ht z hz
    rw [slice d t z x hf, slice d t z y hf, e]
  exact congrArg Prod.snd h'

/-- Work on the compact set of pairs. Near the diagonal use the local
injectivity of the total map, elsewhere the two values already differ. -/
private lemma injective {k l d : Loop} {r : ℝ} (L : Knot l) (h : Band k l r d) :
    ∀ᶠ t : ℝ in 𝓝 0, InjOn (adjust d t) (annulus r) := by
  let a (p : ℝ × ℂ × ℂ) := (p.1, p.2.1)
  let b (p : ℝ × ℂ × ℂ) := (p.1, p.2.2)
  have ca : Continuous a := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have cb : Continuous b := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ annulus r ×ˢ annulus r,
      total d (t,p.1) = total d (t,p.2) → p.1 = p.2 := by
    apply ((compact r).prod (compact r)).eventually_forall_of_forall_eventually
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    by_cases e : z = w
    · subst w
      obtain ⟨u,hu,hinj⟩ := local_injection (smooth_total L h hz 0 ⟨le_rfl,zero_lt_one⟩) (total_inj L h hz)
      have l : ∀ᶠ p in 𝓝 ((0 : ℝ),z,z), a p ∈ u :=
        (ca.continuousAt (x := (0,z,z))).preimage_mem_nhds hu
      have r : ∀ᶠ p in 𝓝 ((0 : ℝ),z,z), b p ∈ u :=
        (cb.continuousAt (x := (0,z,z))).preimage_mem_nhds hu
      filter_upwards [l,r] with p hp hq
      intro eq
      exact congrArg Prod.snd (hinj hp hq eq)
    · have neq : total d (0,z) ≠ total d (0,w) := by
        intro bad
        have ew : adjust d 0 z = adjust d 0 w := congrArg Prod.snd bad
        rw [start] at ew
        exact e (h.inj hz hw ew)
      have line : ContinuousAt (fun p => total d (a p) - total d (b p)) ((0 : ℝ),z,w) :=
        ((smooth_total L h hz 0 ⟨le_rfl,zero_lt_one⟩).continuousAt.comp_of_eq (ca.continuousAt (x := (0,z,w))) rfl).sub
          ((smooth_total L h hw 0 ⟨le_rfl,zero_lt_one⟩).continuousAt.comp_of_eq (cb.continuousAt (x := (0,z,w))) rfl)
      filter_upwards [line.eventually_ne (sub_ne_zero.mpr neq)] with p hp
      intro eq
      exact (hp (sub_eq_zero.mpr eq)).elim
  filter_upwards [near] with t ht
  intro x hx y hy e
  exact ht (x,y) ⟨hx,hy⟩ (Prod.ext rfl e)

private lemma nslope (z : ℂ) : fderiv ℝ normSq z z = 2 * normSq z := by
  have r := Complex.reCLM.hasFDerivAt (x := z)
  have i := Complex.imCLM.hasFDerivAt (x := z)
  refine (DFunLike.congr_fun ((r.mul r).add (i.mul i)).fderiv z).trans ?_
  simp [normSq_apply, smul_eq_mul]
  ring


theorem bound (L : Knot l) (H : Band k l r a) (z) (h : z ∈ circle1) :
    0 ≤ outward (zoom r⁻¹ a) z := by
  have p := H.range.1
  have q := one_lt_inv₀ p |>.mpr H.range.2
  let A := {w : ℂ | r • w ∈ annulus r}
  have J := innerKnot L H
  have S : DifferentiableAt ℝ (radiusSq ∘ zoom r⁻¹ a) z :=
    (rsmooth.contDiffAt.comp z (localD J.smooth h).self_of_nhds).differentiableAt (by simp)
  have m : IsMinOn (radiusSq ∘ zoom r⁻¹ a) A z := by
    apply isMinOn_iff.mpr
    intro w hw
    change radiusSq (zoom r⁻¹ a z) ≤ radiusSq (zoom r⁻¹ a w)
    rw [show radiusSq (zoom r⁻¹ a z) = 1 from J.round h,zoom,inv_inv,
      scaleRad,inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity),one_mul]
    rcases lt_or_eq_of_le (show r • w ∈ annulus r from hw).1 with g|g
    · exact (H.lower _ hw g).le
    exact (base L H g.symm).ge
  have e : segment ℝ z (r⁻¹ • z) ⊆ A := by
    rintro _ ⟨u,v,i,j,b,rfl⟩
    have d : 1 ≤ u+v*r⁻¹ := by nlinarith
    have c : u+v*r⁻¹ ≤ r⁻¹ := by nlinarith
    change r • (u • z + v • r⁻¹ • z) ∈ annulus r
    rw [← mul_smul,← add_smul,annulus,mem_ofPred_eq,normS p,
      normS (show 0 < u+v*r⁻¹ from zero_lt_one.trans_le d),show ‖z‖ = 1 from h,mul_one]
    exact ⟨le_mul_of_one_le_right p.le d,(mul_le_mul_of_nonneg_left c p.le).trans_eq
      (mul_inv_cancel₀ p.ne')⟩
  have b := m.isLocalMinOn.hasFDerivWithinAt_nonneg S.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset e)
  rw [show r⁻¹ • z - z = (r⁻¹ - 1) • z by rw [sub_smul,one_smul],map_smul,smul_eq_mul] at b
  exact nonneg_of_mul_nonneg_right b (sub_pos.mpr q)

theorem gain (L : Knot l) (H : Band k l r a) (u : t ∈ Ioo (0:ℝ) 1)
    (z) (h : z ∈ circle1) : 0 < outward (zoom r⁻¹ (adjust a t)) z := by
  have Q := innerKnot L H
  have S := (rsmooth.contDiffAt.comp z (localD Q.smooth h).self_of_nhds).differentiableAt (by simp)
  have g : radiusSq ∘ zoom r⁻¹ (adjust a t) =ᶠ[𝓝 z]
      (fun w => (1-t)*radiusSq (zoom r⁻¹ a w)+t*normSq w) := by
    have C : Continuous (fun w : ℂ => r • w) := by fun_prop
    have m := rsmooth.continuous.continuousAt.comp
      ((localD H.smooth (up H.range h)).self_of_nhds.continuousAt.comp C.continuousAt)
    filter_upwards [m.eventually (lt_mem_nhds (pos L H (up H.range h)))] with w l
    change 0 < radiusSq (a (r • w)) at l
    simp only [Function.comp_apply,zoom,inv_inv,scaleRad,blend l (show t ∈ Ico (0:ℝ) 1 from ⟨u.1.le,u.2⟩),
      normSq_eq_norm_sq,normS H.range.1]
    have rp := H.range.1.ne'
    field_simp
  have f := (S.hasFDerivAt.const_mul (1-t)).add
    (((nsmooth.differentiable (by simp) z).hasFDerivAt).const_mul t)
  unfold outward
  rw [g.fderiv_eq]
  refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun f.fderiv z).symm
  have v : normSq z = 1 := by rw [normSq_eq_norm_sq,show ‖z‖ = 1 from h,one_pow]
  simp only [add_apply,smul_apply,smul_eq_mul,nslope,v]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr u.2.le) (bound L H z h)) (by linarith [u.1])

theorem unchanged {z} (h : 0 < radiusSq (a z)) (j : normSq z = radiusSq (a z)) :
    adjust a t z = a z := by
  rw [adjust,j,mul_div_cancel_right₀ _ h.ne',sub_add_cancel,Real.sqrt_one,one_smul]

theorem neaten : Neaten_Stmt := by
  intro k l r a K L H
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (injective L H),mem_nhdsWithin_of_mem_nhds (immersion L H)]
    with t j u i g
  change 0 < t at j
  change t < 1 at u
  have p : t ∈ Ico (0:ℝ) 1 := ⟨j.le,u⟩
  refine ⟨⟨H.range,ofLocal ?_,i,g p,?_,?_,?_,?_⟩,gain L H ⟨j,u⟩⟩
  · intro w hw
    have e := localD H.smooth hw
    filter_upwards [e,(rsmooth.continuous.continuousAt.comp e.self_of_nhds.continuousAt).eventually
      (lt_mem_nhds (pos L H hw))] with y hy l
    change 0 < radiusSq (a y) at l
    have b : ContDiffAt ℝ ∞ (fun x => (1-t) + t*normSq x/radiusSq (a x)) y :=
      contDiffAt_const.add ((contDiffAt_const.mul nsmooth.contDiffAt).div
        (rsmooth.contDiffAt.comp y hy) l.ne')
    exact (b.sqrt (rootpos l p).ne').smul hy
  · intro w hw q
    rw [blend (pos L H hw) p,normSq_eq_norm_sq]
    have d := H.range.1
    have b : r^2 < ‖w‖^2 := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr u) (sub_pos.mpr (H.lower w hw q)),
      mul_pos j (sub_pos.mpr b)]
  · intro w hw q
    rw [blend (pos L H hw) p,normSq_eq_norm_sq]
    have b : ‖w‖^2 < 1 := by nlinarith [norm_nonneg w]
    nlinarith [mul_pos (sub_pos.mpr u) (sub_pos.mpr (H.upper w hw q)),
      mul_pos j (sub_pos.mpr b)]
  · apply Eq.trans _ H.outer
    apply EqOn.image_eq
    intro z hz
    have s : a z ∈ k '' circle1 := by rw [← H.outer];exact mem_image_of_mem _ hz
    obtain ⟨y,v,e⟩ := s
    have w : radiusSq (a z) = 1 := by rw [← e]; exact K.round v
    exact unchanged (by rw [w];norm_num) (by rw [normSq_eq_norm_sq,show ‖z‖ = 1 from hz,w,one_pow])
  apply Eq.trans _ H.inner
  apply EqOn.image_eq
  intro z hz
  rw [zoom,zoom,inv_inv,unchanged (pos L H (up H.range hz)) (by
    rw [normSq_eq_norm_sq,base L H (show ‖r • z‖ = r by
      rw [normS H.range.1,show ‖z‖ = 1 from hz,mul_one]),normS H.range.1,show ‖z‖ = 1 from hz,mul_one])]

theorem transfer : Transfer_Stmt := by
  intro k l r a K L H
  obtain ⟨_,A,B⟩ := (neaten K L H).exists
  exact smoothWide K L A B

theorem free : Free_Stmt := by
  intro k K
  rw [classes.zero _ K]
  constructor
  · rintro ⟨a,r,H⟩
    refine ⟨r,a,H.range,H.smooth,H.inj,H.immersion,H.lower,H.upper,H.outer.image_eq,?_⟩
    obtain ⟨t,p,e⟩ := H.collar
    apply EqOn.image_eq
    intro z hz
    have b : ‖r • z‖ = r := by rw [normS H.range.1,show ‖z‖ = 1 from hz,mul_one]
    rw [zoom,inv_inv,e _ (up H.range hz) (b.trans_lt p.1)]
    apply Prod.ext
    · exact inv_smul_smul₀ H.range.1.ne' _
    exact smul_zero _
  rintro ⟨r,a,H⟩
  exact (criterion k K).mp (transfer K standard_knot H
    ((sliceLaw.1 standard_knot).mp sliceLaw.2))

theorem difference : Difference_Stmt := by
  intro a b A B
  have c {w} (P : Plus a (Frontier.RudolphSmooth.inverse b) w) :
      value a = value b ↔ ∃ r d, Band w standard r d := by
    have q := congrArg Frontier.RudolphClassical7Group.q (cls_add P)
    change value a + value (Frontier.RudolphSmooth.inverse b) = value w at q
    rw [← free P.2.2.1,← q,classes.negative _ B,← sub_eq_add_neg,sub_eq_zero]
  constructor
  · intro h
    obtain ⟨w,P⟩ := laws.1 A (inverse_laws.2.1 _ B)
    exact ⟨w,P,(c P).mp h⟩
  rintro ⟨w,P,j⟩
  exact (c P).mpr j

end Frontier.RudolphClassical7Widen
end

