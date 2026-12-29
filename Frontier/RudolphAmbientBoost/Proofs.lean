module

public import Frontier.RudolphAmbientBoost.Statements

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

namespace Frontier.RudolphAmbientBoost

variable {x : E} {z : ℂ} {t : ℝ}

private lemma pos (ht : |t| < 1) : 0 < 1 - t^2 := by
  nlinarith [sq_abs t,abs_nonneg t]

private lemma south (hx : x ∈ sphere3) : |x.1.im| ≤ 1 := by
  change normSq x.1 + normSq x.2 = 1 at hx
  rw [normSq_apply] at hx
  nlinarith [sq_abs x.1.im,sq_nonneg x.1.re,normSq_nonneg x.2]

private lemma good (ht : |t| < 1) (hx : |z.im| ≤ 1) : 0 < height t z := by
  have a := (mul_le_of_le_one_right (abs_nonneg t) hx).trans_lt ht
  rw [← abs_mul,abs_lt] at a
  unfold height
  linarith [a.1]

private lemma wid (ht : |t| < 1) : width t ^ 2 = 1-t^2 := Real.sq_sqrt (pos ht).le

private lemma standard_round (hz : z ∈ circle1) : standard z ∈ sphere3 := by
  simp [standard,sphere3,radiusSq,normSq_eq_norm_sq,show ‖z‖ = 1 from hz]

private lemma circle (hz : standard z ∈ sphere3) : z ∈ circle1 := by
  have q : ‖z‖^2 = 1 := by simpa [standard,sphere3,radiusSq,normSq_eq_norm_sq] using hz
  change ‖z‖ = 1
  nlinarith [norm_nonneg z]

private lemma std (t : ℝ) (z : ℂ) : boost t (standard z) = standard (param t z) := by
  simp [boost,standard]

private lemma pr (t : ℝ) (z : ℂ) : (param t z).re = (height t z)⁻¹*(width t*z.re) := by
  simp [param]

private lemma pi (t : ℝ) (z : ℂ) : (param t z).im = (height t z)⁻¹*(z.im+t) := by
  simp [param]

private lemma round (ht : |t| < 1) (h : x ∈ sphere3) : boost t x ∈ sphere3 := by
  change radiusSq (boost t x) = 1
  have hp := (good ht (south h)).ne'
  change x.1.re*x.1.re + x.1.im*x.1.im + (x.2.re*x.2.re + x.2.im*x.2.im) = 1 at h
  simp only [radiusSq,boost,normSq_apply,pr,pi,smul_re,smul_im,smul_eq_mul]
  field_simp
  unfold height
  linear_combination (width t)^2 * h + (1-x.1.im^2)*wid ht

private lemma back (ht : |t| < 1) (h : height t x.1 ≠ 0) : boost (-t) (boost t x) = x := by
  have w : width (-t) = width t := by simp [width]
  have q := (pos ht).ne'
  have a : height (-t) (param t x.1) = (1-t^2) / height t x.1 := by
    rw [height,pi]
    field_simp
    unfold height
    ring
  apply Prod.ext
  · change param (-t) (param t x.1) = x.1
    apply Complex.ext
    · rw [pr,a,pr,w]
      field_simp
      linear_combination x.1.re * wid ht
    · rw [pi,a,pi]
      field_simp
      unfold height
      ring
  · change ((height (-t) (param t x.1))⁻¹ * width (-t)) •
      (((height t x.1)⁻¹ * width t) • x.2) = x.2
    rw [a,w,smul_smul]
    have eq : ((1-t^2)/height t x.1)⁻¹ * width t * ((height t x.1)⁻¹*width t) = 1 := by
      field_simp
      linear_combination wid ht
    rw [eq,one_smul]

private lemma pm (ht : |t| < 1) (h : z ∈ circle1) : param t z ∈ circle1 := by
  apply circle
  rw [← std]
  exact round ht (standard_round h)

private lemma pb (ht : |t| < 1) (h : z ∈ circle1) : param (-t) (param t z) = z := by
  have a := back (x := standard z) ht (good ht (south (standard_round h))).ne'
  rw [std,std] at a
  exact congrArg Prod.fst a

private lemma scale (ht : |t| < 1) (h : z ∈ circle1) : 0 < (height t z)⁻¹ * width t :=
  mul_pos (inv_pos.mpr (good ht (south (standard_round h)))) (Real.sqrt_pos.mpr (pos ht))

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X}

private lemma sm {u : X → ℝ} {z : X → ℂ}
    (su : ContDiffAt ℝ ∞ u p) (sz : ContDiffAt ℝ ∞ z p) (hu : |u p| < 1)
    (h : height (u p) (z p) ≠ 0) :
    ContDiffAt ℝ ∞ (fun v => param (u v) (z v)) p ∧
      ContDiffAt ℝ ∞ (fun v => (height (u v) (z v))⁻¹ * width (u v)) p := by
  have sw : ContDiffAt ℝ ∞ (fun v => width (u v)) p :=
    (contDiffAt_const.sub (su.pow 2)).sqrt (pos hu).ne'
  have si := imCLM.contDiff.contDiffAt.comp p sz
  have sr := reCLM.contDiff.contDiffAt.comp p sz
  have sh : ContDiffAt ℝ ∞ (fun v => height (u v) (z v)) p :=
    contDiffAt_const.add (su.mul si)
  exact ⟨(sh.inv h).smul (((sw.mul sr).smul contDiffAt_const).add
    ((si.add su).smul contDiffAt_const)),(sh.inv h).mul sw⟩

private lemma bs {u : X → ℝ} {y : X → E}
    (su : ContDiffAt ℝ ∞ u p) (sy : ContDiffAt ℝ ∞ y p) (hu : |u p| < 1)
    (h : height (u p) (y p).1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun v => boost (u v) (y v)) p := by
  have a := sm su sy.fst hu h
  exact a.1.prodMk (a.2.smul sy.snd)

end

private lemma ps (ht : |t| < 1) (h : z ∈ circle1) : ContDiffAt ℝ ∞ (param t) z :=
  (sm (u := fun _ => t) (p := z) contDiffAt_const contDiffAt_id ht
    (good ht (south (standard_round h))).ne').1

private lemma bsm (ht : |t| < 1) (h : x ∈ sphere3) : ContDiffAt ℝ ∞ (boost t) x :=
  bs (u := fun _ => t) (p := x) contDiffAt_const contDiffAt_id ht (good ht (south h)).ne'

private lemma vel (ht : |t| < 1) (h : z ∈ circle1) :
    fderiv ℝ (param t) z (I*z) = ((height t z)⁻¹ * width t) • (I * param t z) := by
  let γ := fun s : ℝ => z + s • (I*z)
  have d : HasDerivAt γ (I*z) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (I*z)).const_add z
  have gz : γ 0 = z := by simp [γ]
  have c : ContDiffAt ℝ ∞ (param t) (γ 0) := by rw [gz]; exact ps ht h
  have d0 := (c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 d
  rw [gz] at d0
  have di := imCLM.hasFDerivAt.comp_hasDerivAt 0 d
  have dr := reCLM.hasFDerivAt.comp_hasDerivAt 0 d
  have hp := (good ht (south (standard_round h))).ne'
  have dh := ((di.const_mul t).const_add 1).inv (by rw [Function.comp_apply,gz]; exact hp)
  have dn := ((dr.const_mul (width t)).smul_const (1:ℂ)).add ((di.add_const t).smul_const I)
  have d1 := dh.smul dn
  have eq := d0.unique d1
  rw [eq]
  simp only [Function.comp_apply,gz,imCLM_apply,reCLM_apply,I_mul_im,I_mul_re,Pi.add_apply,
    Pi.inv_apply]
  have un : z.re*z.re + z.im*z.im = 1 := (normSq_apply _).symm.trans
    (by rw [normSq_eq_norm_sq,show ‖z‖ = 1 from h,one_pow])
  change 1 + t*z.im ≠ 0 at hp
  apply Complex.ext
  · simp only [add_re,smul_re,one_re,I_re,smul_eq_mul,I_mul_re,pi,height]
    field_simp
    linear_combination -(width t)*t * un
  · simp only [add_im,smul_im,one_im,I_im,smul_eq_mul,I_mul_im,pr,height]
    field_simp
    linear_combination -z.re * wid ht

private lemma imm (ht : |t| < 1) (h : x ∈ sphere3) :
    Function.Injective (fderiv ℝ (boost t) x) := by
  have r := ((bsm ht h).differentiableAt (by simp)).hasFDerivAt
  have s := ((bsm (t := -t) (by rwa [abs_neg]) (round ht h)).differentiableAt
    (by simp)).hasFDerivAt
  have eq : boost (-t) ∘ boost t =ᶠ[𝓝 x] id := by
    have c : ContinuousAt (fun y : E => height t y.1) x := by unfold height; fun_prop
    filter_upwards [c.eventually (lt_mem_nhds (good ht (south h)))] with y hy
    exact back ht hy.ne'
  have he := (s.comp x r).unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq eq)
  have left (a : E) :
      fderiv ℝ (boost (-t)) (boost t x) (fderiv ℝ (boost t) x a) = a :=
    DFunLike.congr_fun he a
  exact Function.LeftInverse.injective left

private lemma near {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Set V) (u : V → ℝ) (z : V → ℂ) (k : Loop) (hk : Knot k)
    (su : ContDiff ℝ ∞ u) (sz : ContDiff ℝ ∞ z)
    (hu : ∀ p ∈ s, |u p| < 1) (hz : MapsTo z s circle1) :
    SmoothNear s (fun p => push k (u p) (z p)) := by
  let f := fun p => push k (u p) (z p)
  let goodS := {p | ContDiffAt ℝ ∞ f p}
  refine ⟨interior goodS,isOpen_interior,?_,fun _ h =>
    (show ContDiffAt ℝ ∞ f _ from interior_subset h).contDiffWithinAt⟩
  obtain ⟨U,op,sub,dm⟩ := hk.smooth
  intro p hp
  have ht := hu p hp
  have ht' : |-u p| < 1 := by rwa [abs_neg]
  let g := fun v => param (-u v) (z v)
  have m : g p ∈ circle1 := pm ht' (hz hp)
  have r := hk.round m
  have c : ContinuousAt g p :=
    (sm su.neg.contDiffAt sz.contDiffAt ht' (good ht' (south (standard_round (hz hp)))).ne').1.continuousAt
  have kc := (dm.contDiffAt (op.mem_nhds (sub m))).continuousAt.comp c
  have c₁ : ContinuousAt (fun v => height (-u v) (z v)) p := by
    unfold height
    exact continuousAt_const.add (su.continuous.continuousAt.neg.mul
      (continuous_im.comp sz.continuous).continuousAt)
  have c₂ : ContinuousAt (fun v => height (u v) (k (g v)).1) p := by
    unfold height
    exact continuousAt_const.add (su.continuous.continuousAt.mul (continuous_im.continuousAt.comp kc.fst))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [c₁.eventually (lt_mem_nhds (good ht' (south (standard_round (hz hp))))),
    c₂.eventually (lt_mem_nhds (good ht (south r))), c.preimage_mem_nhds (op.mem_nhds (sub m)),
    su.continuous.abs.continuousAt.eventually (gt_mem_nhds ht)] with w q1 q2 gu h
  have h' : |-u w| < 1 := by rw [abs_neg]; exact h
  have d : ContDiffAt ℝ ∞ g w := (sm su.neg.contDiffAt sz.contDiffAt h' q1.ne').1
  exact bs su.contDiffAt ((dm.contDiffAt (op.mem_nhds gu)).comp w d) h q2.ne'

private lemma pushed (ht : |t| < 1) {k : Loop} (hk : Knot k) : Knot (push k t) := by
  have ht' : |-t| < 1 := by rwa [abs_neg]
  refine ⟨near circle1 (fun _ => t) id k hk contDiff_const contDiff_id (fun _ _ => ht)
    (mapsTo_id _),fun _ h => round ht (hk.round (pm ht' h)),?_,?_⟩
  · intro z hz w hw he
    have a := congrArg (boost (-t)) he
    change boost (-t) (boost t (k (param (-t) z))) = boost (-t) (boost t (k (param (-t) w))) at a
    rw [back ht (good ht (south (hk.round (pm ht' hz)))).ne',
      back ht (good ht (south (hk.round (pm ht' hw)))).ne'] at a
    have eq := congrArg (param (- -t)) (hk.injective (pm ht' hz) (pm ht' hw) a)
    rwa [pb ht' hz,pb ht' hw] at eq
  · intro z hz
    have m := pm ht' hz
    obtain ⟨_,op,sub,sm⟩ := hk.smooth
    have dp := (ps ht' hz).differentiableAt (by simp)
    have dk := (sm.contDiffAt (op.mem_nhds (sub m))).differentiableAt (by simp)
    have db := (bsm ht (hk.round m)).differentiableAt (by simp)
    unfold tangent push
    rw [fderiv_comp z db (dk.comp z dp),ContinuousLinearMap.comp_apply,
      fderiv_comp z dk dp,ContinuousLinearMap.comp_apply,vel ht' hz,map_smul]
    exact (map_ne_zero_iff _ (imm (x := k (param (-t) z)) ht (hk.round m))).mpr
      (smul_ne_zero (scale ht' hz).ne' (hk.regular _ m))

private lemma boost0 (x : E) : boost 0 x = x := by
  apply Prod.ext
  · apply Complex.ext <;> simp [boost,param,height,width]
  · simp [boost,height,width]

theorem motion : Boost_Stmt := by
  intro t ht
  refine ⟨fun x hx => ⟨round ht hx,back ht (good ht (south hx)).ne'⟩,
    fun z hz => ⟨pm ht hz,pb ht hz,scale ht hz,vel ht hz⟩,
    fun k hk => ⟨pushed ht hk,?_⟩⟩
  have bound (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : |u*t| < 1 := by
    rw [abs_mul,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt ht
  refine ⟨_,near (Icc (0 : ℝ) 1 ×ˢ circle1) (fun p => p.1*t) Prod.snd k hk
    (contDiff_fst.mul contDiff_const) contDiff_snd (fun _ h => bound _ h.1) (fun _ h => h.2),
    fun u hu => pushed (bound _ hu) hk,?_,?_⟩
  · intro z _
    have e : param 0 z = z := by apply Complex.ext <;> simp [param,height,width]
    simp [push,boost0,e]
  · intro z _
    simp

private lemma threshold {K : Set ℂ} (c : IsCompact K) {f : ℂ → ℝ} (cf : ContinuousOn f K)
    (a : ℝ) (h : ∀ z ∈ K, a < f z) : ∃ b, a < b ∧ ∀ z ∈ K, b ≤ f z := by
  by_cases ne : K.Nonempty
  · obtain ⟨z,hz,m⟩ := c.exists_isMinOn ne cf
    exact ⟨_,h z hz,fun _ hx => m hx⟩
  · exact ⟨a+1,by linarith,fun z hz => (ne ⟨z,hz⟩).elim⟩

private lemma bottom (h : x ∈ sphere3) (a : x ≠ standard (-I)) : -1 < x.1.im := by
  have le := (abs_le.mp (south h)).1
  apply lt_of_le_of_ne le
  intro he
  apply a
  change x.1.re*x.1.re + x.1.im*x.1.im + (x.2.re*x.2.re + x.2.im*x.2.im) = 1 at h
  rw [← he] at h
  apply Prod.ext
  · apply Complex.ext
    · simp only [standard,neg_re,I_re,neg_zero]
      nlinarith [sq_nonneg x.2.re,sq_nonneg x.2.im]
    · simpa [standard] using he.symm
  · apply Complex.ext
    · simp only [standard,zero_re]
      nlinarith [sq_nonneg x.1.re,sq_nonneg x.2.im]
    · simp only [standard,zero_im]
      nlinarith [sq_nonneg x.1.re,sq_nonneg x.2.re]

theorem upper : Upper_Stmt := by
  intro k hk
  obtain ⟨b,hb,ib,arc⟩ := RudolphAmbientFlat.flat k hk
  obtain ⟨U,sub,op,m⟩ := mem_nhds_iff.mp arc
  have cm : IsCompact circle1 := by simpa [circle1,Metric.sphere] using isCompact_sphere (0:ℂ) 1
  let K := circle1 \ U
  have c : IsCompact K := cm.diff op
  obtain ⟨_,_,bu,bs⟩ := hb.smooth
  have cc : ContinuousOn b K := bs.continuousOn.mono (sdiff_subset.trans bu)
  let f := fun z : ℂ => min z.im (b z).1.im
  have hmin (z) (hz : z ∈ K) : -1 < f z := by
    have ne : z ≠ -I := fun e => hz.2 (e.symm ▸ m)
    have sm : b (-I) = standard (-I) := sub m (by simp [circle1])
    exact lt_min (bottom (standard_round hz.1) (fun e => ne (congrArg Prod.fst e)))
      (bottom (hb.round hz.1) (fun e => ne (hb.injective hz.1 (by simp [circle1]) (e.trans sm.symm))))
  have cf : ContinuousOn f K := continuous_im.continuousOn.inf
    (continuous_im.comp_continuousOn cc.fst)
  obtain ⟨a,ha,ba⟩ := threshold c cf _ hmin
  obtain ⟨t,hp,ht⟩ := exists_between (max_lt (show (0:ℝ) < 1 by norm_num)
    (show -a < 1 by linarith))
  have tq : |t| < 1 := by rw [abs_of_pos (lt_of_le_of_lt (le_max_left _ _) hp)]; exact ht
  have tq' : |-t| < 1 := by rwa [abs_neg]
  have above (z) (hz : z ∈ K) :
      0 < (param t z).im ∧ 0 < (boost t (b z)).1.im := by
    have p := le_min_iff.mp (ba _ hz)
    have q := lt_of_le_of_lt (le_max_right _ _) hp
    change _ ∧ 0 < (param t (b z).1).im
    rw [pi,pi]
    exact ⟨mul_pos (inv_pos.mpr (good tq (south (standard_round hz.1)))) (by linarith [p.1]),
      mul_pos (inv_pos.mpr (good tq (south (hb.round hz.1)))) (by linarith [p.2])⟩
  have cont : ContinuousOn (fun z => (param t z).im) K := fun z hz =>
    (continuous_im.continuousAt.comp (ps tq hz.1).continuousAt).continuousWithinAt
  obtain ⟨ε,ep,em⟩ := threshold c cont 0 (fun z h => (above _ h).1)
  have eq (z) (hz : z ∈ circle1) (w : param (-t) z ∈ U) : push b t z = standard z := by
    change boost t (b (param (-t) z)) = _
    have e := pb tq' hz
    rw [neg_neg] at e
    rw [sub w (pm tq' hz),std,e]
  obtain ⟨j,q⟩ := (motion t tq).2.2 _ hb
  refine ⟨_,⟨j,?_,ε,ep,?_⟩,.trans _ _ _ ib (.rel _ _ q)⟩
  · intro z hz pos
    by_cases h : param (-t) z ∈ U
    · rw [eq z hz h]
      exact pos
    · exact (above _ ⟨pm tq' hz,h⟩).2
  · intro z hz le
    apply eq z hz
    by_contra bad
    have a := em _ ⟨pm tq' hz,bad⟩
    have e := pb tq' hz
    rw [neg_neg] at e
    rw [e] at a
    exact le.not_ge a

end Frontier.RudolphAmbientBoost
end
