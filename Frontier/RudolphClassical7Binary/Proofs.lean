module

public import Frontier.RudolphClassical7Binary.Statements
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Prod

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
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink
namespace Frontier.RudolphClassical7Binary

-- Circle rotations, adapted from the spin in AmbientSum.
private def wheel (x : ℝ) := (Circle.exp x : ℂ)

private lemma unit_w (x : ℝ) : wheel x ∈ circle1 := Circle.norm_coe _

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

private lemma turn {x z : ℂ} (hx : x ∈ circle1) (hz : z ∈ circle1) : x*z ∈ circle1 := by
  change ‖x*z‖ = 1
  rw [norm_mul,show ‖x‖ = 1 from hx,one_mul]
  exact hz

private lemma deriv {k : Loop} {z : ℂ} (h : Knot k) (hz : z ∈ circle1) :
    DifferentiableAt ℝ k z := by
  obtain ⟨_,op,sub,d⟩ := h.smooth
  exact (d.contDiffAt (op.mem_nhds (sub hz))).differentiableAt (by simp)

private lemma spun {k : Loop} (hk : Knot k) {x : ℂ} (hx : x ∈ circle1) :
    Knot (rot x k) := by
  have nx : ‖x‖ = 1 := hx
  have xn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [nx]; exact one_ne_zero)
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨U,op,sub,s⟩ := hk.smooth
    let f := fun z : ℂ => x*z
    have c : ContDiff ℝ ∞ f := contDiff_const.mul contDiff_id
    exact ⟨f ⁻¹' U,op.preimage c.continuous,fun _ m => sub (turn hx m),
      (show ContDiffOn ℝ ∞ (fun _ : ℂ => conj x) (f ⁻¹' U) from contDiffOn_const).smul (s.comp c.contDiffOn (fun _ h => h))⟩
  · intro z hz
    have r := hk.round (turn hx hz)
    simpa [rot,sphere3,radiusSq,normSq_eq_norm_sq,norm_mul,nx] using r
  · intro z hz w hw e
    exact mul_left_cancel₀ xn (hk.injective (turn hx hz) (turn hx hw)
      (smul_right_injective E (show conj x ≠ 0 by simpa using xn) e))
  · intro z hz
    have d := ((deriv hk (turn hx hz)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_mul x)).const_smul (conj x)
    unfold tangent
    rw [show fderiv ℝ (rot x k) z = _ from d.fderiv]
    change conj x • fderiv ℝ k (x*z) (x*(I*z)) ≠ 0
    rw [mul_left_comm]
    exact smul_ne_zero (show conj x ≠ 0 by simpa using xn) (hk.regular _ (turn hx hz))

theorem rotate : Rotate_Stmt := by
  intro x hx k hk
  let p : Circle := ⟨x,by change x ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right]; exact hx⟩
  obtain ⟨r,hr⟩ := Circle.exp_surjective p
  have wr : wheel r = x := congrArg Subtype.val hr
  refine ⟨spun hk hx,?_⟩
  let θ := fun t => wheel (r*t)
  have s : ContDiff ℝ ∞ θ := wheel_smooth.comp (contDiff_const.mul contDiff_id)
  have m (t) : θ t ∈ circle1 := unit_w _
  let g := fun p : ℝ × ℂ => θ p.1 * p.2
  have gs : ContDiff ℝ ∞ g := (s.comp contDiff_fst).mul contDiff_snd
  obtain ⟨U,op,sub,d⟩ := hk.smooth
  refine ⟨fun p => rot (θ p.1) k p.2,
    ⟨g ⁻¹' U,op.preimage gs.continuous,fun _ h => sub (turn (m _) h.2),
      (conjCLE.contDiff.comp (s.comp contDiff_fst)).contDiffOn.smul (d.comp gs.contDiffOn (fun _ h => h))⟩,
    fun t _ => spun hk (m t),?_,?_⟩
  · intro z _
    simp [rot,θ,wheel]
  · intro z _
    simp [θ,wr]

theorem standard_knot : Knot standard := by
  refine ⟨⟨univ,isOpen_univ,subset_univ _,(contDiff_id.prodMk contDiff_const).contDiffOn⟩,
    ?_,fun _ _ _ _ h => congrArg Prod.fst h,?_⟩
  · intro z hz
    simp [standard,sphere3,radiusSq,normSq_eq_norm_sq,show ‖z‖ = 1 from hz]
  · intro z hz
    have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖z‖ = 1 from hz]; exact one_ne_zero)
    have H := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z)
    unfold tangent
    rw [show fderiv ℝ standard z = _ from H.fderiv]
    exact fun h => (mul_ne_zero I_ne_zero nz) (congrArg Prod.fst h)


theorem turnStandard (z : ℂ) : rot (-1) standard z = standard z := by
  simp [rot,standard]

theorem flip {a b c} (S : Splice a b c) :
    Splice (rot (-1) b) (rot (-1) a) (rot (-1) c) := by
  have u : (-1:ℂ) ∈ circle1 := by simp [circle1]
  refine ⟨(rotate _ u S.right).1,(rotate _ u S.left).1,(rotate _ u S.result).1,?_,?_,?_,?_⟩
  · intro z hz p
    obtain ⟨x,y⟩ := S.lower _ (turn u hz) (by simp [p])
    simp only [rot,x,y]
    exact ⟨turnStandard z,trivial⟩
  · intro z hz p
    obtain ⟨x,y⟩ := S.upper _ (turn u hz) (by simp [p])
    simp only [rot,x,y]
    exact ⟨turnStandard z,trivial⟩
  · intro z hz p
    simpa [rot] using S.below _ (turn u hz) (by simp [p])
  intro z hz p
  simpa [rot] using S.above _ (turn u hz) (by simp [p])

theorem spinIso {a} (h : Knot a) : Isotopic a (rot (-1) a) :=
  .rel _ _ (rotate _ (by simp [circle1]) h).2

theorem up {a} (h : FreeSide 1 a) : Upper a := by
  refine ⟨h.1,?_,1/2,by norm_num,?_⟩
  · intro z hz p
    obtain ⟨x,y⟩ := h.2 _ hz
    rcases le_or_gt (1*z.im) (1/2) with e|e
    · rw [x e]; exact p
    linarith [y e]
  exact fun _ hz le => (h.2 _ hz).1 (by linarith)

theorem down {a} (h : FreeSide (-1) a) : Lower a := by
  refine ⟨h.1,?_,1/2,by norm_num,?_⟩
  · intro z hz p
    obtain ⟨x,y⟩ := h.2 _ hz
    rcases le_or_gt (-1*z.im) (1/2) with e|e
    · rw [x e]; exact p
    linarith [y e]
  exact fun _ hz le => (h.2 _ hz).1 (by linarith)

theorem flipUp {a} (h : Lower a) : Upper (rot (-1) a) := by
  have u : (-1:ℂ) ∈ circle1 := by simp [circle1]
  obtain ⟨k,l,r,p,e⟩ := h
  refine ⟨(rotate _ u k).1,?_,r,p,?_⟩
  · intro z hz q
    simpa [rot] using l _ (turn u hz) (by simp [q])
  intro z hz q
  rw [rot,e _ (turn u hz) (by simp; linarith)]
  exact turnStandard z

theorem right {a b b' c c'} (S : Splice a b c) (T : Splice a b' c') (B : Lower b)
    (B' : Lower b') (i : Isotopic b b') : Isotopic c c' := by
  have j : Isotopic (rot (-1) b) (rot (-1) b') :=
    .trans _ _ _ (.symm _ _ (spinIso S.right)) (.trans _ _ _ i (spinIso T.right))
  exact .trans _ _ _ (spinIso S.result)
    (.trans _ _ _ (Frontier.RudolphClassical7Shrink.left (flip S) (flip T) (flipUp B) (flipUp B') j)
      (.symm _ _ (spinIso T.result)))

theorem unique : Splice_Stmt := by
  intro a a' b b' c c' S T i j
  obtain ⟨x,y,z,ix,iy,iz,X,Y,s⟩ := slack S
  obtain ⟨p,q,r,ip,iq,ir,P,Q,t⟩ := slack T
  obtain ⟨_,f⟩ := splice (up P) (down Y)
  have g := Frontier.RudolphClassical7Shrink.left s f (up X) (up P)
    (.trans _ _ _ (.symm _ _ ix) (.trans _ _ _ i ip))
  have l := right f t (down Y) (down Q) (.trans _ _ _ (.symm _ _ iy) (.trans _ _ _ j iq))
  exact .trans _ _ _ iz (.trans _ _ _ g (.trans _ _ _ l (.symm _ _ ir)))

theorem actual {a b c} (s : Splice a b c) : Plus a b c :=
  ⟨s.left,s.right,s.result,a,b,c,.refl _,.refl _,s,.refl _⟩

theorem laws : Laws_Stmt := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b ha hb
    obtain ⟨x,y,k,_,_,ix,iy,S⟩ := position _ _ ha hb
    exact ⟨k,ha,hb,S.result,x,y,k,ix,iy,S,.refl _⟩
  · rintro a b c ⟨A,B,C,x,y,z,i,j,s,l⟩
    exact ⟨B,A,C,_,_,_,.trans _ _ _ j (spinIso s.right),.trans _ _ _ i (spinIso s.left),flip s,
      .trans _ _ _ (.symm _ _ (spinIso s.result)) l⟩
  · intro a ha
    obtain ⟨x,⟨X,u,r,rp,e⟩,ix⟩ := upper _ ha
    exact ⟨ha,standard_knot,ha,x,standard,x,ix,.refl _,
      ⟨X,standard_knot,X,fun _ _ _ => ⟨rfl,rfl⟩,
        fun _ hz l => ⟨e _ hz (l.trans_lt rp),e _ hz (l.trans_lt rp)⟩,u,fun _ _ l => l⟩,
      .symm _ _ ix⟩
  rintro a a' b b' c c' ⟨_,_,_,x,y,z,i,j,s,l⟩ ⟨_,_,_,p,q,r,m,n,t,o⟩ f g
  exact .trans _ _ _ (.symm _ _ l) (.trans _ _ _ (unique s t
    (.trans _ _ _ (.symm _ _ i) (.trans _ _ _ f m))
    (.trans _ _ _ (.symm _ _ j) (.trans _ _ _ g n))) o)

end Frontier.RudolphClassical7Binary
end

