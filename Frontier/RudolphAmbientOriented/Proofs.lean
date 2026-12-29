module

public import Frontier.RudolphAmbientOriented.Statements
public import Mathlib.Analysis.Calculus.Deriv.Linear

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

namespace Frontier.RudolphAmbientOriented

open Frontier.RudolphAmbient Frontier.RudolphAmbientMove Frontier.RudolphAmbientSum
  Frontier.RudolphSmoothReparam
open scoped ComplexConjugate
open Topology
-- The circle-cover lift, local inverse and interpolation follow the earlier
-- RudolphSmoothReparam construction. Positivity is supplied by the tangent ray.
private lemma unit_w (x : ℝ) : wheel x ∈ circle1 := Circle.norm_coe _

private lemma wheel_arg {z : ℂ} (hz : z ∈ circle1) : wheel z.arg = z := by
  have h := norm_mul_exp_arg_mul_I z
  rw [show ‖z‖ = 1 from hz,ofReal_one,one_mul] at h
  exact h

private lemma wheel_eq {x y : ℝ} :
    wheel x = wheel y ↔ ∃ n : ℤ, x = y + n * (2*Real.pi) := by
  rw [← Circle.exp_eq_exp]
  exact Subtype.ext_iff.symm

private lemma wheel_deriv (x : ℝ) : HasDerivAt wheel (I * wheel x) x := by
  have d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using! (ofRealCLM.hasDerivAt (x := x))
  change HasDerivAt (fun t : ℝ => Complex.exp (t * I)) (I * Complex.exp (x * I)) x
  simpa [mul_comm] using! (d.mul_const I).cexp

private lemma wheel_smooth : ContDiff ℝ ∞ wheel := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have ho : AnalyticAt ℝ (fun v : ℝ => (v : ℂ) * I) x :=
    (ofRealCLM.analyticAt x).mul analyticAt_const
  exact ((analyticAt_cexp (z := ↑x * I)).restrictScalars (𝕜 := ℝ) |>.comp_of_eq ho rfl).contDiffAt

private lemma smooth_k {k : Loop} (h : Knot k) {z : ℂ} (hz : z ∈ circle1) :
    ContDiffAt ℝ ∞ k z := by
  obtain ⟨_,ho,hs,hd⟩ := h.smooth
  exact hd.contDiffAt (ho.mem_nhds (hs hz))

private lemma lifted_continuous {k l : Loop} (hk : Knot k) (hl : Knot l)
    (e : ∀ z ∈ circle1, ∃ w ∈ circle1, k z = l w) :
    ∃ v : ℝ → ℝ, Continuous v ∧ ∀ x, k (wheel x) = l (wheel (v x)) := by
  have q : ∀ x, ∃ w : Circle, k (wheel x) = l w := by
    intro x
    obtain ⟨w,hw,he⟩ := e _ (unit_w x)
    exact ⟨⟨w,by simpa [Submonoid.unitSphere,Metric.mem_sphere] using (show ‖w‖ = 1 from hw)⟩,he⟩
  choose c he using q
  have emb : IsEmbedding (fun w : Circle => l w) := by
    have hc : Continuous (fun w : Circle => l w) := by
      apply continuous_iff_continuousAt.mpr
      intro w
      exact (smooth_k hl (Circle.norm_coe w)).continuousAt.comp continuous_subtype_val.continuousAt
    exact (hc.isClosedEmbedding (fun x y eq => Subtype.ext
      (hl.injective (Circle.norm_coe x) (Circle.norm_coe y) eq))).isEmbedding
  have cc : Continuous c := by
    apply emb.continuous_iff.mpr
    rw [show (fun w : Circle => l w) ∘ c = k ∘ wheel from funext fun x => (he x).symm]
    exact continuous_iff_continuousAt.mpr fun x =>
      (smooth_k hk (unit_w x)).continuousAt.comp wheel_smooth.continuous.continuousAt
  obtain ⟨u,hu⟩ := Circle.exp_surjective (c 0)
  obtain ⟨v,⟨_,hv⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨c,cc⟩ 0 u hu
  exact ⟨v,v.continuous,fun x => (he x).trans (congrArg (fun w : Circle => l w)
    (congrFun hv x).symm)⟩

private lemma local_smooth {F G v : ℝ → ℝ} {x : ℝ} (hv : Continuous v)
    (eq : ∀ y, G y = F (v y)) (sf : ContDiffAt ℝ ∞ F (v x)) (sg : ContDiffAt ℝ ∞ G x)
    {a b : ℝ} (fa : HasDerivAt F a (v x)) (gb : HasDerivAt G b x)
    (pa : 0 < a) (pb : 0 < b) : ContDiffAt ℝ ∞ v x ∧ 0 < deriv v x := by
  let f := fun y => a⁻¹ * F y
  let g := fun y => a⁻¹ * G y
  have h : ContDiffAt ℝ ∞ f (v x) := contDiffAt_const.mul sf
  have d : HasDerivAt f 1 (v x) := by
    simpa [f,pa.ne'] using fa.const_mul a⁻¹
  have df : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ)
      (v x) := by
    apply d.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro y
    simp
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let inv := h.localInverse df nz
  have ih : ContDiffAt ℝ ∞ inv (f (v x)) := h.to_localInverse df nz
  have left : ∀ᶠ y in 𝓝 (v x), inv (f y) = y :=
    (h.hasStrictFDerivAt' df nz).eventually_left_inverse
  have ve : v =ᶠ[𝓝 x] inv ∘ g := by
    filter_upwards [hv.continuousAt.tendsto.eventually left] with y hy
    simpa only [Function.comp_apply,g,eq,f] using hy.symm
  have gh : ContDiffAt ℝ ∞ g x := contDiffAt_const.mul sg
  have gg : g x = f (v x) := by simp only [g,f,eq]
  rw [← gg] at ih
  have vs := (ih.comp x gh).congr_of_eventuallyEq ve
  have vd := (vs.differentiableAt (by simp)).hasDerivAt
  have cmp : HasDerivAt G (a * deriv v x) x := by
    rw [show G = F ∘ v from funext eq]
    exact fa.comp x vd
  exact ⟨vs,pos_of_mul_pos_right ((cmp.unique gb).symm ▸ pb) pa.le⟩

private lemma dkw {k : Loop} (hk : Knot k) (x : ℝ) :
    HasDerivAt (k ∘ wheel) (tangent k (wheel x)) x :=
  ((smooth_k hk (unit_w x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    (wheel_deriv x)

private lemma skw {k : Loop} (hk : Knot k) (x : ℝ) :
    ContDiffAt ℝ ∞ (k ∘ wheel) x := (smooth_k hk (unit_w x)).comp _ wheel_smooth.contDiffAt

private lemma shift_one {k l : Loop} (hk : Knot k) (hl : Knot l)
    {v : ℝ → ℝ} (hv : Continuous v) (mono : StrictMono v)
    (eq : ∀ x, k (wheel x) = l (wheel (v x))) (x : ℝ) :
    v (x + 2*Real.pi) = v x + 2*Real.pi := by
  let p := 2*Real.pi
  have hp : 0 < p := Real.two_pi_pos
  have per (a : ℝ) : wheel (a+p) = wheel a := wheel_eq.mpr ⟨1,by simp [p]⟩
  have iff (a b : ℝ) : wheel (v a) = wheel (v b) ↔ wheel a = wheel b := by
    constructor
    · intro h
      exact hk.injective (unit_w _) (unit_w _) (by rw [eq,eq,h])
    · intro h
      exact hl.injective (unit_w _) (unit_w _) (by rw [← eq,← eq,h])
  have ge : ∀ a b : ℝ, a < b → wheel b = wheel a → a+p ≤ b := by
    intro a b lt he
    obtain ⟨j,hj⟩ := wheel_eq.mp he
    have hpos : 0 < (j : ℝ) * p := by change b = a + ↑j*p at hj; linarith
    have hjp : 0 < j := Int.cast_pos.mp (pos_of_mul_pos_left hpos hp.le)
    have jone : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    exact (add_le_add_right (le_mul_of_one_le_left hp.le jone) a).trans_eq hj.symm
  have bot := ge _ _ (mono (lt_add_of_pos_right x hp)) ((iff _ _).mpr (per x))
  obtain ⟨b,hb,hv'⟩ := intermediate_value_Icc (le_add_of_nonneg_right hp.le :
    x ≤ x+p) hv.continuousOn (show v x+p ∈ Icc (v x) (v (x+p)) from
      ⟨le_add_of_nonneg_right hp.le,bot⟩)
  have xb : x < b := mono.lt_iff_lt.mp (by rw [hv']; exact lt_add_of_pos_right _ hp)
  have eb := ge x b xb ((iff _ _).mp (by rw [hv']; exact per _))
  exact (congrArg v (le_antisymm eb hb.2)).trans hv'

private def blend (v : ℝ → ℝ) (t x : ℝ) := (1-t)*x + t*v x

private lemma blend_shift {k l : Loop} {v : ℝ → ℝ} (h : Lift k l v) (n : ℤ)
    (t x : ℝ) : blend v t (x + n * (2*Real.pi)) = blend v t x + n * (2*Real.pi) := by
  have p : Function.Periodic (fun y => v y - y) (2*Real.pi) := by
    intro y
    dsimp
    rw [h.shift]
    ring
  have r : v (x + n * (2*Real.pi)) - (x + n * (2*Real.pi)) = v x - x :=
    p.int_mul n x
  rw [blend,blend,show v (x + n * (2*Real.pi)) = v x + n * (2*Real.pi) by linarith]
  ring

private lemma blend_deriv {k l : Loop} {v : ℝ → ℝ} (h : Lift k l v)
    (t x : ℝ) : HasDerivAt (blend v t) ((1-t) + t * deriv v x) x := by
  have a := ((hasDerivAt_id' x).const_mul (1-t)).add
    (((h.smooth.differentiable (by simp)) x).hasDerivAt.const_mul t)
  simpa only [blend,Pi.add_apply,mul_one] using! a

private lemma blend_pos {k l : Loop} {v : ℝ → ℝ} (h : Lift k l v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : 0 < (1-t) + t * deriv v x := by
  rcases ht.1.eq_or_lt with e|e
  · rw [← e]; simp
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos e (h.positive x))

private lemma blend_eq {k l : Loop} {v : ℝ → ℝ} (h : Lift k l v)
    {x y : ℝ} (he : wheel x = wheel y) (t : ℝ) :
    wheel (blend v t x) = wheel (blend v t y) := by
  obtain ⟨n,rfl⟩ := wheel_eq.mp he
  exact wheel_eq.mpr ⟨n,blend_shift h n t y⟩

private lemma blend_inj {k l : Loop} {v : ℝ → ℝ} (h : Lift k l v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x y : ℝ}
    (e : wheel (blend v t x) = wheel (blend v t y)) : wheel x = wheel y := by
  have mono : StrictMono (blend v t) :=
    strictMono_of_deriv_pos fun u => (blend_deriv h t u).deriv.symm ▸ blend_pos h ht u
  obtain ⟨n,hn⟩ := wheel_eq.mp e
  exact wheel_eq.mpr ⟨n,mono.injective (hn.trans (blend_shift h n t y).symm)⟩

private lemma arg_smooth {z : ℂ} (hz : z ∈ slitPlane) : ContDiffAt ℝ ∞ arg z := by
  have h : ContDiffAt ℝ ∞ Complex.log z :=
    (analyticAt_clog hz).restrictScalars.contDiffAt
  rw [show arg = imCLM ∘ Complex.log from funext fun w => (Complex.log_im w).symm]
  exact imCLM.contDiff.contDiffAt.comp z h

private lemma alt (z : ℂ) (hz : z ≠ 0) : wheel (arg (-z) + Real.pi) = wheel z.arg := by
  have h1 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  apply mul_left_cancel₀ h1
  have hn := norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg] at hn
  simp only [wheel,Circle.coe_exp,ofReal_add,add_mul,Complex.exp_add,
    Complex.exp_pi_mul_I,mul_one,mul_neg,hn,neg_neg,norm_mul_exp_arg_mul_I]

private def path (v : ℝ → ℝ) (l : Loop) (p : ℝ × ℂ) :=
  l (wheel (blend v p.1 p.2.arg))

private lemma path_smooth {k l : Loop} {v : ℝ → ℝ} (h : Lift k l v) (hl : Knot l)
    (p : ℝ × ℂ) (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (path v l) p := by
  have comp (f : ℝ × ℂ → ℝ) (hf : ContDiffAt ℝ ∞ f p) :
      ContDiffAt ℝ ∞ (fun q => l (wheel (blend v q.1 (f q)))) p := by
    have b : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => blend v q.1 (f q)) p :=
      ((contDiffAt_const.sub contDiffAt_fst).mul hf).add
        (contDiffAt_fst.mul (h.smooth.contDiffAt.comp p hf))
    exact (skw hl _).comp p b
  rcases mem_slitPlane_or_neg_mem_slitPlane hp with a|a
  · exact comp (fun q => q.2.arg) ((arg_smooth a).comp p contDiffAt_snd)
  · have c := comp (fun q => (-q.2).arg + Real.pi)
      (((arg_smooth a).comp p contDiffAt_snd.neg).add contDiffAt_const)
    apply c.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually_ne hp] with q hq
    exact congrArg l (blend_eq h (alt _ hq).symm _)

private lemma path_wheel {k l : Loop} {v : ℝ → ℝ} (h : Lift k l v)
    (t x : ℝ) : path v l (t,wheel x) = l (wheel (blend v t x)) :=
  congrArg l (blend_eq h (wheel_arg (unit_w x)) _)

private lemma path_knot {k l : Loop} {v : ℝ → ℝ} (h : Lift k l v) (hl : Knot l)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Knot (fun z => path v l (t,z)) := by
  let K : Loop := fun z => path v l (t,z)
  have ks (z : ℂ) (hz : z ≠ 0) : ContDiffAt ℝ ∞ K z := by
    have H : ContDiffAt ℝ ∞ (fun z : ℂ => (t,z)) z := contDiffAt_const.prodMk contDiffAt_id
    exact (path_smooth h hl (t,z) hz).comp z H
  have nz (z : ℂ) (hz : z ∈ circle1) : z ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_eq (show ‖z‖ = 1 from hz).symm)
  refine ⟨?_,fun _ _ => hl.round (unit_w _),?_,?_⟩
  · have op : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne_fun continuous_id continuous_const
    exact ⟨_,op,fun z hz => nz z hz,op.contDiffOn_iff.mpr fun {z} hz => ks z hz⟩
  · intro z hz w hw eq
    have a : wheel (blend v t z.arg) = wheel (blend v t w.arg) :=
      hl.injective (unit_w _) (unit_w _) eq
    exact (wheel_arg hz).symm.trans ((blend_inj h ht a).trans (wheel_arg hw))
  · intro z hz
    let x := z.arg
    have ex : z = wheel x := (wheel_arg hz).symm
    have d1 : HasDerivAt (K ∘ wheel) (tangent K z) x := by
      have d := ((ks z (nz z hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        x (wheel_deriv x) ex
      rw [← ex] at d
      exact d
    have d2 := (dkw hl (blend v t x)).scomp x (blend_deriv h t x)
    have eq : K ∘ wheel = (l ∘ wheel) ∘ blend v t := funext (path_wheel h t)
    rw [eq] at d1
    change tangent K z ≠ 0
    rw [d1.unique d2]
    exact smul_ne_zero (blend_pos h ht x).ne' (hl.regular _ (unit_w _))


theorem orient : Orient_Stmt := by
  intro k l hk hl h
  have e : ∀ z ∈ circle1, ∃ w ∈ circle1, k z = l w := by
    intro z hz
    have m : k z ∈ l '' circle1 := h.1 ▸ mem_image_of_mem _ hz
    obtain ⟨w,hw,he⟩ := m
    exact ⟨w,hw,he.symm⟩
  obtain ⟨v,hv,eq⟩ := lifted_continuous hk hl e
  have regular (x : ℝ) : ContDiffAt ℝ ∞ v x ∧ 0 < deriv v x := by
    have n := norm_pos_iff.mpr (hl.regular _ (unit_w (v x)))
    obtain ⟨P,_,pe⟩ := exists_dual_vector ℝ (tangent l (wheel (v x))) n.ne'
    let A := P ∘ l ∘ wheel
    let B := P ∘ k ∘ wheel
    have eq' (y : ℝ) : B y = A (v y) := congrArg P (eq y)
    apply local_smooth hv eq' (P.contDiff.contDiffAt.comp _ (skw hl _))
      (P.contDiff.contDiffAt.comp _ (skw hk _))
      (P.hasFDerivAt.comp_hasDerivAt _ (dkw hl _))
      (P.hasFDerivAt.comp_hasDerivAt _ (dkw hk _))
    · rwa [pe]
    · obtain ⟨a,ha,ea⟩ := h.2 _ (unit_w _) _ (unit_w _) (eq x)
      rw [ea,map_smul,smul_eq_mul,pe]
      exact mul_pos ha n
  have pos : ∀ x, 0 < deriv v x := fun x => (regular x).2
  have lift : Lift k l v := ⟨contDiff_iff_contDiffAt.mpr (fun x => (regular x).1),pos,
    shift_one hk hl hv (strictMono_of_deriv_pos pos) eq,eq⟩
  refine ⟨⟨v,lift⟩,?_⟩
  have op : IsOpen {p : ℝ × ℂ | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  refine ⟨path v l,⟨_,op,?_,op.contDiffOn_iff.mpr (fun {p} hp => path_smooth lift hl p hp)⟩,
    path_knot lift hl,?_,?_⟩
  · intro p hp
    exact norm_pos_iff.mp (zero_lt_one.trans_eq (show ‖p.2‖ = 1 from hp.2).symm)
  · intro z hz
    simp [path,blend,wheel_arg hz]
  · intro z hz
    simp [path,blend,wheel_arg hz,← lift.equation]


private lemma family {F : Timed} {k : Loop} (hk : Knot k) (s : SmoothNear (J ×ˢ sphere3) F) :
    SmoothNear (J ×ˢ circle1) (fun p => F (p.1,k p.2)) := by
  obtain ⟨U,oU,sU,dU⟩ := hk.smooth
  obtain ⟨V,oV,sV,dV⟩ := s
  let f := fun p : ℝ × ℂ => (p.1,k p.2)
  let P := (Prod.snd : ℝ × ℂ → ℂ) ⁻¹' U
  have op : IsOpen P := oU.preimage continuous_snd
  have df : ContDiffOn ℝ ∞ f P :=
    contDiffOn_fst.prodMk (dU.comp contDiff_snd.contDiffOn (fun _ h => h))
  let Q := P ∩ f ⁻¹' V
  have oq : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact inter_mem (op.mem_nhds hp.1)
      ((df.contDiffAt (op.mem_nhds hp.1)).continuousAt.preimage_mem_nhds (oV.mem_nhds hp.2))
  exact ⟨Q,oq,fun _ h => ⟨sU h.2,sV ⟨h.1,hk.round h.2⟩⟩,
    dV.comp (df.mono inter_subset_left) (fun _ h => h.2)⟩

private lemma slice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Set V} {H : ℝ × V → E} (s : SmoothNear (J ×ˢ X) H) {t : ℝ} (ht : t ∈ J) :
    SmoothNear X (fun x => H (t,x)) := by
  obtain ⟨U,op,sub,d⟩ := s
  let q := fun x : V => (t,x)
  have sq : ContDiff ℝ ∞ q := contDiff_const.prodMk contDiff_id
  exact ⟨q ⁻¹' U,op.preimage sq.continuous,fun _ h => sub ⟨ht,h⟩,
    d.comp sq.contDiffOn (fun _ h => h)⟩

private lemma motion_knot {F G} (m : SphereMotion F G) {k} (hk : Knot k)
    {t} (ht : t ∈ J) : Knot (atTime F t ∘ k) := by
  let a := atTime F t ∘ k
  have hs : SmoothNear circle1 a := slice (family hk m.forward) ht
  have r := (m.sphere t ht).comp hk.round
  have back (z) (hz : z ∈ circle1) : atTime G t (a z) = k z := (m.inverse t ht).1 (hk.round hz)
  refine ⟨hs,r,?_,?_⟩
  · intro z hz w hw e
    exact hk.injective hz hw ((back z hz).symm.trans
      ((congrArg (atTime G t) e).trans (back w hw)))
  · intro z hz
    obtain ⟨_,op,sub,d⟩ := hs
    obtain ⟨_,ob,sb,db⟩ := slice m.backward ht
    have da := (d.contDiffAt (op.mem_nhds (sub hz))).differentiableAt (by simp)
    have dg : DifferentiableAt ℝ (atTime G t) (a z) :=
      (db.contDiffAt (ob.mem_nhds (sb (r hz)))).differentiableAt (by simp)
    have dk := (smooth_k hk hz).differentiableAt (by simp)
    have same := same_tangent _ _ _ hz (dg.comp z da) dk (Eventually.of_forall back)
    unfold tangent at same
    rw [fderiv_comp z dg da,ContinuousLinearMap.comp_apply] at same
    intro bad
    apply hk.regular z hz
    change fderiv ℝ a z (I*z) = 0 at bad
    rw [bad,map_zero] at same
    exact same.symm

theorem toSphere {F G} (m : Move F G) : SphereMotion F G := by
  have h : SmoothNear sphere3 id := ⟨univ,isOpen_univ,subset_univ _,contDiff_id.contDiffOn⟩
  have b : MapsTo id sphere3 ball4 := fun _ hx => le_of_eq hx
  exact ⟨smooth_family m.1 h b,smooth_family (reverse m).1 h b,fun _ h => m.2 _ (le_of_eq h),
    fun t _ _ h => sphere (m.1 t).1 h,fun t _ _ h => sphere (m.1 t).2 h,
    fun t _ => ⟨fun _ h => undo (m.1 t).1 (le_of_eq h),fun _ h => undo (m.1 t).2 (le_of_eq h)⟩⟩

theorem sphere_iff : Sphere_Stmt := by
  intro k l hk hl
  constructor
  · intro h
    obtain ⟨F,G,m,c⟩ := ambient _ _ h
    have a := knot m.1 1 hk
    have eq : EqOn (atTime F 1 ∘ k) l circle1 := fun _ hz => c _ hz
    refine ⟨F,G,toSphere m,eq.image_eq,?_⟩
    intro z hz w hw e
    have zw := hl.injective hz hw ((eq hz).symm.trans e)
    subst w
    refine ⟨1,zero_lt_one,?_⟩
    rw [one_smul]
    exact same_tangent _ _ _ hz ((smooth_k a hz).differentiableAt (by simp))
      ((smooth_k hl hz).differentiableAt (by simp)) (Eventually.of_forall (fun _ h => eq h))
  · rintro ⟨F,G,m,c⟩
    have tr : Track k (atTime F 1 ∘ k) :=
      ⟨_,family hk m.forward,fun _ ht => motion_knot m hk ht,
        fun _ h => m.start _ (hk.round h),fun _ _ => rfl⟩
    have h := (orient _ _ (motion_knot m hk (show 1 ∈ J from ⟨zero_le_one,le_rfl⟩)) hl c).2
    exact .trans _ _ _ (.rel _ _ tr) (.symm _ _ (.rel _ _ h))

theorem mirror : Mirror_Stmt := by
  refine ⟨?_,?_,?_⟩
  · rw [reflection,LinearMap.det_prodMap,LinearMap.det_id,Complex.det_conjAe,one_mul]
  · intro x
    change radiusSq (x.1,conj x.2) = _
    simp [radiusSq]
  · intro k hk z hz
    refine ⟨rfl,?_⟩
    let T := reflection.toContinuousLinearMap
    have q : conj z ∈ circle1 := by simpa [circle1] using hz
    have h := (smooth_k hk q).differentiableAt (by simp)
    have e := T.hasFDerivAt.comp z (h.hasFDerivAt.comp z (conjCLE.hasFDerivAt (x := z)))
    have dg : fderiv ℝ (inverse k) z (I*z) = T (fderiv ℝ k (conj z) (conj (I*z))) :=
      DFunLike.congr_fun e.fderiv _
    rw [map_mul (starRingEnd ℂ),conj_I,neg_mul,map_neg,map_neg] at dg
    exact dg

end Frontier.RudolphAmbientOriented
end
