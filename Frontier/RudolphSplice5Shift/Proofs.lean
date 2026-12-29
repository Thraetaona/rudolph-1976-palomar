module

public import Frontier.RudolphSplice5Shift.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Germ Frontier.RudolphAmbientBoost Frontier.RudolphAmbientSum
open scoped ContDiff
namespace Frontier.RudolphSplice5Shift

-- Generalized here from the private regularity calculation in AmbientBoost.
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


private lemma bound (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : |u/2| < 1 := by
  rw [abs_of_nonneg (div_nonneg hu.1 (by norm_num))]
  linarith [hu.2]

theorem smooth : Smooth_Stmt := by
  intro a b A B
  let K := Icc (0:ℝ) 1 ×ˢ circle1
  let f := fun p : ℝ × ℂ => p.1/2
  have sf : ContDiff ℝ ∞ f := contDiff_fst.div_const _
  obtain ⟨U,u,s,d⟩ := near K f Prod.snd a A sf contDiff_snd
    (fun _ h => bound _ h.1) (fun _ h => h.2)
  obtain ⟨V,v,t,e⟩ := near K (fun p => -f p) Prod.snd b B sf.neg contDiff_snd
    (fun _ h => by rw [abs_neg]; exact bound _ h.1) (fun _ h => h.2)
  exact ⟨U ∩ V,u.inter v,subset_inter s t,
    ((d.mono inter_subset_left).add (e.mono inter_subset_right)).sub
      (contDiff_snd.prodMk contDiff_const).contDiffOn⟩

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

theorem moving : Moving_Stmt := by
  intro a b c S u p h
  have hu : |u| < 1 := by rwa [abs_of_pos p]
  have neg : |-u| < 1 := by rwa [abs_neg]
  refine ⟨⟨((motion _ hu).2.2 _ S.left).1,?_,u,p,?_⟩,
    ⟨((motion _ neg).2.2 _ S.right).1,?_,u,p,?_⟩,?_,?_⟩
  · intro z hz k
    rcases le_or_gt z.im u with l|l
    · rw [(bounds S hu hz).1 l]; exact k
    exact p.trans ((bounds S hu hz).2.1 l)
  · exact fun _ hz k => (bounds S hu hz).1 k.le
  · intro z hz k
    rcases le_or_gt (-u) z.im with l|l
    · rw [(bounds S hu hz).2.2.1 l]; exact k
    exact ((bounds S hu hz).2.2.2 l).trans (neg_neg_of_pos p)
  · exact fun _ hz k => (bounds S hu hz).2.2.1 k.le
  · intro z hz k
    unfold family
    rw [(bounds S hu hz).2.2.1 (by linarith),add_sub_cancel_right]
  intro z hz k
  unfold family
  rw [(bounds S hu hz).1 (by linarith),add_sub_cancel_left]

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

private theorem start {a b c : Loop} (S : Splice a b c) : EqOn (family a b 0) c circle1 := by
  have m (x : E) : boost 0 x = x := by
    apply Prod.ext
    · apply Complex.ext <;> simp [boost,param,height,width]
    · simp [boost,height,width]
  intro z hz
  have e : param 0 z = z := by apply Complex.ext <;> simp [param,height,width]
  simp only [family,push,Function.comp_apply,neg_zero,e,m]
  rcases le_total 0 z.im with l|l
  · rw [(S.upper _ hz l).1,(S.upper _ hz l).2,add_sub_cancel_right]
  rw [(S.lower _ hz l).1,(S.lower _ hz l).2,add_sub_cancel_left]

private theorem at_time {f : ℝ × ℂ → E} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : SmoothNear (Icc (0:ℝ) 1 ×ˢ circle1) f) :
    SmoothNear circle1 (fun z => f (t,z)) := by
  obtain ⟨U,op,sub,d⟩ := h
  let g : ℂ → ℝ × ℂ := fun z => (t,z)
  have ct : ContDiff ℝ ∞ g := contDiff_const.prodMk contDiff_id
  have e : MapsTo g (g ⁻¹' U) U := fun _ h => h
  exact ⟨g ⁻¹' U,op.preimage ct.continuous,fun _ p => sub ⟨ht,p⟩,d.comp ct.contDiffOn e⟩

set_option maxHeartbeats 400000 in
theorem slack : Slack_Stmt := by
  intro a b c S
  have h : |(1:ℝ)/2| < 1 := by norm_num
  obtain ⟨ka,ta⟩ := (motion _ h).2.2 _ S.left
  obtain ⟨kb,tb⟩ := (motion _ (by rw [abs_neg]; exact h : |-((1:ℝ)/2)| < 1)).2.2 _ S.right
  let x := push a (1/2)
  let y := push b (-(1/2))
  have sm := smooth S.left S.right
  have slices (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Knot (family a b (t/2)) := by
    have near' : SmoothNear circle1 (family a b (t/2)) := at_time ht sm
    rcases ht.1.eq_or_lt with e|p
    · subst t
      rw [zero_div] at near' ⊢
      exact same near' S.result (start S)
    obtain ⟨A,B,u,v⟩ := moving S _ (half_pos p) (by linarith [ht.2])
    obtain ⟨k,sp⟩ := splice A B
    apply same near' sp.result
    intro z hz
    rcases le_total 0 z.im with e|e
    · exact (u _ hz e).trans (sp.upper _ hz e).2.symm
    exact (v _ hz e).trans (sp.lower _ hz e).2.symm
  have tc : Track c (family a b (1/2)) :=
    ⟨fun p => family a b (p.1/2) p.2,sm,slices,fun _ e => by simpa only [zero_div] using start S e,
      fun _ _ => rfl⟩
  obtain ⟨A,B,u,v⟩ := moving S (1/2) (by norm_num) (by norm_num)
  refine ⟨x,y,_,.rel _ _ ta,.rel _ _ tb,.rel _ _ tc,⟨ka,?_⟩,⟨kb,?_⟩,
    ka,kb,slices _ (right_mem_Icc.mpr zero_le_one),?_,?_,A.2.1,B.2.1⟩
  · intro z hz
    simpa [x] using (show (z.im ≤ 1/2 → push a (1/2) z = standard z) ∧
      (1/2 < z.im → 1/2 < (push a (1/2) z).1.im) from
      ⟨(bounds S h hz).1,(bounds S h hz).2.1⟩)
  · intro z hz
    constructor
    · intro l; exact (bounds S h hz).2.2.1 (by linarith)
    intro l
    rw [neg_one_mul]
    exact lt_neg.mpr ((bounds S h hz).2.2.2 (by linarith))
  · intro z hz l; exact ⟨(bounds S h hz).2.2.1 (by linarith),u z hz l⟩
  intro z hz l; exact ⟨(bounds S h hz).1 (by linarith),v z hz l⟩

end Frontier.RudolphSplice5Shift
end
