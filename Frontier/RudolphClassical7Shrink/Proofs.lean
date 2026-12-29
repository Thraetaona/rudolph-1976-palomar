module

public import Frontier.RudolphClassical7Shrink.Statements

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
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join
namespace Frontier.RudolphClassical7Shrink

-- Generalized from the private regularity and displacement formulas in AmbientBoost and Splice5Shift.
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

private lemma standard_round (hz : z ∈ circle1) : standard z ∈ sphere3 := by
  simp [standard,sphere3,radiusSq,normSq_eq_norm_sq,show ‖z‖ = 1 from hz]

private lemma pi (t : ℝ) (z : ℂ) : (param t z).im = (height t z)⁻¹*(z.im+t) := by
  simp [param]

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
  have m : g p ∈ circle1 := ((motion _ ht').2.1 _ (hz hp)).1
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


private theorem translate {u : ℝ} (hu : |u| < 1) {z : ℂ} (hz : |z.im| ≤ 1) :
    (param u z).im - u = (1-u^2)/height u z * z.im := by
  have e := (good hu hz).ne'
  rw [pi]
  field_simp
  unfold height
  ring

private theorem slide {u : ℝ} (hu : |u| < 1) {z : ℂ} (hz : z ∈ circle1) :
    (param (-u) z ∈ circle1 ∧ boost u (standard (param (-u) z)) = standard z) ∧
      ((param (-u) z).im ≤ 0 ↔ z.im ≤ u) ∧ (0 ≤ (param (-u) z).im ↔ u ≤ z.im) := by
  have neg : |-u| < 1 := by rwa [abs_neg]
  obtain ⟨m,e,_⟩ := (motion _ neg).2.1 z hz
  rw [neg_neg] at e
  have p : 0 < (height (-u) z)⁻¹ := inv_pos.mpr (good neg (south (standard_round hz)))
  refine ⟨⟨m,by simp [boost,standard,e]⟩,?_⟩
  rw [pi]
  constructor <;> constructor <;> intro h <;> nlinarith

private theorem bounds {a b c : Loop} (S : Splice a b c) {u : ℝ} (hu : |u| < 1)
    {z : ℂ} (hz : z ∈ circle1) :
    (z.im ≤ u → push a u z = standard z) ∧
    (u < z.im → u < (push a u z).1.im) ∧
    (-u ≤ z.im → push b (-u) z = standard z) ∧
    (z.im < -u → (push b (-u) z).1.im < -u) := by
  have neg : |-u| < 1 := by rwa [abs_neg]
  obtain ⟨⟨p,e⟩,lo,_⟩ := slide hu hz
  obtain ⟨⟨q,f⟩,_,hi⟩ := slide neg hz
  refine ⟨fun le => ?_,fun lt => ?_,fun le => ?_,fun lt => ?_⟩
  · exact (congrArg (boost u) (S.lower _ p (lo.mpr le)).1).trans e
  · have ax := S.above _ p (lt_of_not_ge (mt lo.mp lt.not_ge))
    have h := south (S.left.round p)
    exact sub_pos.mp ((translate hu h).symm ▸ mul_pos (div_pos (pos hu) (good hu h)) ax)
  · exact (congrArg (boost (-u)) (S.upper _ q (hi.mpr le)).1).trans f
  have bx := S.below _ q (lt_of_not_ge (mt hi.mp lt.not_ge))
  have h := south (S.right.round q)
  exact sub_neg.mp ((translate neg h).symm ▸ mul_neg_of_pos_of_neg (div_pos (pos neg) (good neg h)) bx)

private theorem same {k l : Loop} (S : SmoothNear circle1 k) (K : Knot l) (e : EqOn k l circle1) :
    Knot k := by
  refine ⟨S,fun z hz => (e hz).symm ▸ K.round hz,
    fun _ h _ t eq => K.injective h t ((e h).symm.trans (eq.trans (e t))),?_⟩
  intro z hz
  obtain ⟨_,op,sub,d⟩ := S
  obtain ⟨_,op',sub',d'⟩ := K.smooth
  rw [same_tangent _ _ _ hz ((d.contDiffAt (op.mem_nhds (sub hz))).differentiableAt (by simp))
    ((d'.contDiffAt (op'.mem_nhds (sub' hz))).differentiableAt (by simp))
    (Eventually.of_forall fun _ p => e p)]
  exact K.regular _ hz

private theorem at_time {f : ℝ × ℂ → E} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : SmoothNear (Icc (0:ℝ) 1 ×ˢ circle1) f) :
    SmoothNear circle1 (fun z => f (t,z)) := by
  obtain ⟨U,op,sub,d⟩ := h
  let g : ℂ → ℝ × ℂ := fun z => (t,z)
  have ct : ContDiff ℝ ∞ g := contDiff_const.prodMk contDiff_id
  have e : MapsTo g (g ⁻¹' U) U := fun _ h => h
  exact ⟨g ⁻¹' U,op.preimage ct.continuous,fun _ p => sub ⟨ht,p⟩,d.comp ct.contDiffOn e⟩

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



theorem shrink : Shrink_Stmt := by
  intro a b c S U m
  obtain ⟨V,v,op,j⟩ := mem_nhds_iff.mp m
  have cp : IsCompact sphere3 := Frontier.RudolphAmbientMove.compact.of_isClosed_subset
    (isClosed_eq rsmooth.continuous continuous_const) (fun _ h => le_of_eq h)
  let K := sphere3 \ V
  have r : ∃ u : ℝ, -1 < u ∧ ∀ x ∈ K, u ≤ x.1.im := by
    by_cases ne : K.Nonempty
    · obtain ⟨x,hx,mn⟩ := (cp.diff op).exists_isMinOn ne
        (continuous_im.comp continuous_fst).continuousOn
      exact ⟨_,bottom hx.1 (fun e => hx.2 (e.symm ▸ j)),fun _ h => mn h⟩
    exact ⟨0,by norm_num,fun x hx => (ne ⟨x,hx⟩).elim⟩
  obtain ⟨u,q,r⟩ := r
  obtain ⟨t,p,l⟩ := exists_between (max_lt zero_lt_one (show -u < 1 by linarith))
  have bnd : ∀ x ∈ sphere3, x.1.im ≤ -t → x ∈ U := by
    intro x hx le
    apply v
    by_contra nh
    have lm := r x ⟨hx,nh⟩
    linarith [lt_of_le_of_lt (le_max_right _ _) p]
  have tp := lt_of_le_of_lt (le_max_left _ _) p
  have at' : |t| < 1 := by rwa [abs_of_pos tp]
  have low := (moving S t tp l).2.1
  refine ⟨t,tp,l,?_,low⟩
  intro z hz
  rcases le_or_gt z.im (-t) with le|gt
  · left
    refine ⟨bnd _ (low.1.round hz) ?_,bnd _ (standard_round hz) le⟩
    rcases le.eq_or_lt with eq|lt
    · rw [(bounds S at' hz).2.2.1 eq.ge]
      exact le
    exact ((bounds S at' hz).2.2.2 lt).le
  right
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds gt)] with y hy h
  exact (bounds S at' h).2.2.1 hy.le

theorem agreement {a b c : Loop} (S : Splice a b c) : EqOn (sumLoop a b) c circle1 := by
  intro z hz
  rcases le_total 0 z.im with p|p
  · rw [sumLoop,(S.upper _ hz p).1,(S.upper _ hz p).2,add_sub_cancel_right]
  rw [sumLoop,(S.lower _ hz p).1,(S.lower _ hz p).2,add_sub_cancel_left]

theorem pushed_zero (k : Loop) : push k 0 = k := by
  have m (x : E) : boost 0 x = x := by
    apply Prod.ext
    · apply Complex.ext <;> simp [boost,param,height,width]
    · simp [boost,height,width]
  funext z
  have e : param 0 z = z := by apply Complex.ext <;> simp [param,height,width]
  simp [push,e,m]

theorem slideRight : Slide_Stmt := by
  intro a b c S A t tp lt
  let H := fun p : ℝ × ℂ => sumLoop a (push b (-(t*p.1))) p.2
  have L (s : ℝ) (hs : s ∈ J) : t*s < 1 :=
    (mul_le_of_le_one_right tp.le hs.2).trans_lt lt
  have d : SmoothNear (J ×ˢ circle1) H := by
    obtain ⟨U,op,sub,m⟩ := near (J ×ˢ circle1) (fun p => -(t*p.1)) Prod.snd b S.right
      (contDiff_const.mul contDiff_fst).neg contDiff_snd (by
        intro p hp
        rw [abs_neg,abs_of_nonneg (mul_nonneg tp.le hp.1.1)]
        exact L _ hp.1) (fun _ h => h.2)
    obtain ⟨V,v,j,f⟩ := A.1.smooth
    let W := U ∩ Prod.snd ⁻¹' V
    have B : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => a p.2) W :=
      f.comp contDiff_snd.contDiffOn fun _ h => h.2
    exact ⟨W,op.inter (v.preimage continuous_snd),fun _ h => ⟨sub h,j h.2⟩,
      (B.add (m.mono inter_subset_left)).sub (contDiff_snd.prodMk contDiff_const).contDiffOn⟩
  have e : EqOn (fun z => H (0,z)) c circle1 := by simpa [H,pushed_zero] using agreement S
  refine ⟨H,d,?_,fun _ h => e h,fun z _ => by simp [H]⟩
  intro s hs
  have r := at_time hs d
  rcases hs.1.eq_or_lt with h|h
  · subst s; exact same r S.result e
  obtain ⟨_,sp⟩ := splice A (moving S _ (mul_pos tp h) (L _ hs)).2.1
  exact same r sp.result (agreement sp)

theorem left : Left_Stmt := by
  intro a a' b c c' S T A A' i
  have germ {k : Loop} (f : Upper k) : ∀ᶠ y in 𝓝 (-I), y ∈ circle1 → k y = standard y := by
    obtain ⟨r,rp,b⟩ := f.2.2
    have l : (-I).im < r := by simp; linarith
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds l)] with y hy j
    exact b y j hy
  obtain ⟨U,m,act⟩ := carry S.left i (germ A) (germ A')
  obtain ⟨t,tp,lt,n,k⟩ := shrink S U m
  exact .trans _ _ _ (.rel _ _ (slideRight S A t tp lt))
    (.trans _ _ _ (.rel _ _ (act _ k.1 n)) (.symm _ _ (.rel _ _ (slideRight T A' t tp lt))))

end Frontier.RudolphClassical7Shrink
end

