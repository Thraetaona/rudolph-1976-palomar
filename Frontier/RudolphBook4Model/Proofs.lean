module

public import Frontier.RudolphBook4Model.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphPatternFlow Frontier.RudolphBook4Frame Frontier.RudolphBook4Graph
  Frontier.RudolphBook4Join Frontier.RudolphPatternChart Frontier.RudolphBookBasis
  Frontier.RudolphBookNest Frontier.RudolphSmoothBranch Frontier.RudolphNestedLink
  Frontier.RudolphSignedBook Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphBookTrace Frontier.RudolphBookScale Frontier.RudolphBook4Axes
open Filter Complex
open scoped ContDiff ComplexConjugate
namespace Frontier.RudolphBook4Model

theorem independent : Independent_Stmt := by
  rintro k T R ⟨h,H⟩
  have all (x : E) (hx : x ∈ Core) : h x = k x.1 ∧ Function.Injective (fderiv ℝ h x) ∧
      ∀ᶠ p in 𝓝 x, ContDiffAt ℝ ∞ h p ∧ (h p ∈ sphere3 ↔ p.1 ∈ circle1) := by
    obtain ⟨z,y⟩ := x
    obtain ⟨hz,hy⟩ := hx
    change y = 0 at hy
    subst y
    let u : Circle := ⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right]; exact hz⟩
    obtain ⟨a,b,c⟩ := H (u,0) (by simp [solid])
    exact ⟨a.trans (R.2 u),b,c⟩
  have inj : InjOn h Core := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨z,w⟩ ⟨hz,hw⟩ eq
    change y = 0 at hy
    change w = 0 at hw
    subst y w
    let a : Circle := ⟨x,by change x ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right]; exact hx⟩
    let b : Circle := ⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right]; exact hz⟩
    have p : T (a,0) = T (b,0) := (H (a,0) (by simp [solid])).1.symm.trans
      (eq.trans (H (b,0) (by simp [solid])).1)
    exact congrArg put (R.1.1.inj (by simp [solid]) (by simp [solid]) p)
  obtain ⟨e,sub,eh,_,_⟩ := RudolphAmbientPatch.chart rfl core_compact inj
    (fun x hx => ⟨(all x hx).2.2.mono fun _ h => h.1,(all x hx).2.1⟩)
  let U := {x : E | ContDiffAt ℝ 1 h x ∧ Function.Injective (fderiv ℝ h x) ∧
    (h x ∈ sphere3 ↔ x.1 ∈ circle1)}
  let f := e.restr U
  have defn : (⇑f) = h := eh
  have dom : Core ⊆ f.source := by
    intro x hx
    obtain ⟨_,i,s⟩ := all x hx
    refine ⟨sub hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [s,(s.self_of_nhds.1.continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds i)] with y sy iy
    exact ⟨sy.1.of_le (by simp),iy,sy.2⟩
  have facts (x) (hx : x ∈ f.source) : x ∈ U := interior_subset hx.2
  refine ⟨f,⟨dom,?_,?_,?_,?_⟩,?_⟩
  · rw [defn]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx.1,(all x hx).1.symm⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨(z,0),⟨hz,rfl⟩,(all (z,0) ⟨hz,rfl⟩).1⟩
  · intro x hx; rw [defn]; exact (facts _ hx).2.2.mpr
  · intro x hx; rw [defn]; exact (facts _ hx).2.2.mp
  · intro x hx; rw [defn]; exact ⟨(facts _ hx).1,(facts _ hx).2.1⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with c hc
  intro z y hy
  rw [defn]
  exact (H (z,y) (hy.trans hc.2.le)).1.symm

theorem left {a b : E → E} {x}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b (a x))
    (eq : b ∘ a =ᶠ[𝓝 x] id) : Function.Injective (fderiv ℝ a x) := by
  have k := (hb.differentiableAt (by simp)).hasFDerivAt.comp x (ha.differentiableAt (by simp)).hasFDerivAt
  have e := (k.congr_of_eventuallyEq eq.symm).unique (hasFDerivAt_id (𝕜 := ℝ) _)
  exact Function.Injective.of_comp (f := (fderiv ℝ b (a x)))
    (show Function.Injective ((fderiv ℝ b (a x)) ∘ (fderiv ℝ a x)) from
      by rw [show (fderiv ℝ b (a x)) ∘ fderiv ℝ a x = id from funext (DFunLike.congr_fun e)]
         exact Function.injective_id)

theorem base : Base_Stmt := by
  let a := fun p : E => (Real.sqrt (1 - normSq p.2) • p.1,p.2)
  let b := fun p : E => ((Real.sqrt (1 - normSq p.2))⁻¹ • p.1,p.2)
  have rad : ContDiff ℝ ∞ (fun p : E => 1 - normSq p.2) :=
    contDiff_const.sub (RudolphAmbientPatch.nsmooth.comp contDiff_snd)
  have h (p : E) (hp : 0 < 1 - normSq p.2) : ContDiffAt ℝ ∞ a p :=
    ((rad.contDiffAt.sqrt hp.ne').smul contDiffAt_fst).prodMk contDiffAt_snd
  refine ⟨a,?_⟩
  intro x hx
  have u : 0 < 1 - normSq (put x).2 := bound (lt_of_le_of_lt hx (by norm_num))
  have v := rad.continuous.continuousAt.eventually (lt_mem_nhds u)
  refine ⟨rfl,left (h _ u) (b := b) ?_ ?_,?_⟩
  · have q : 0 < 1 - normSq (a (put x)).2 := u
    exact (((rad.contDiffAt.sqrt q.ne').inv (Real.sqrt_pos.mpr q).ne').smul contDiffAt_fst).prodMk
      contDiffAt_snd
  · filter_upwards [v] with p hp
    exact Prod.ext (inv_smul_smul₀ (Real.sqrt_pos.mpr hp).ne' p.1) rfl
  filter_upwards [v] with p hp
  refine ⟨h p hp,?_⟩
  change normSq (Real.sqrt (1 - normSq p.2) • p.1) + normSq p.2 = 1 ↔ ‖p.1‖ = 1
  rw [normSq_eq_norm_sq,norm_smul_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hp.le]
  constructor
  · intro e
    have j : ‖p.1‖ ^ 2 = 1 := mul_left_cancel₀ hp.ne' (by rw [mul_one]; linarith)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 2 ≠ 0)).mp j
  intro e
  rw [e,one_pow,mul_one,sub_add_cancel]

theorem step : Step_Stmt := by
  rintro T ⟨h,H⟩ s ns small p hp q
  let B := fun x : E => 1 + x.2 / x.1^(p*q)
  let F := fun x : E => (x.1^p,s * (x.1^q * exp (log (B x) / p)))
  let U := fun x : E => (x.1,(x.2/s)^p-x.1^q)
  have pp : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have reg (x : E) (nz : x.1 ≠ 0) (slit : B x ∈ slitPlane) :
      ContDiffAt ℝ ∞ F x ∧ U (F x) = (x.1^p,x.2) := by
    have t : ContDiffAt ℝ ∞ B x := by
      have pow : ContDiffAt ℝ ∞ (fun u : E => u.1^(p*q)) x := contDiffAt_fst.pow _
      simp only [B,div_eq_mul_inv]
      exact contDiffAt_const.add (contDiffAt_snd.mul (pow.inv (pow_ne_zero _ nz)))
    have m : ContDiffAt ℝ ∞ (fun y => log (B y)) x :=
      ((analyticAt_clog slit).restrictScalars (𝕜 := ℝ)).contDiffAt.comp x t
    refine ⟨(contDiffAt_fst.pow _).prodMk
      (contDiffAt_const.mul ((contDiffAt_fst.pow _).mul (m.div_const _).cexp)),Prod.ext rfl ?_⟩
    change (s * (x.1^q * exp (log (B x) / p))/s)^p - (x.1^p)^q = x.2
    rw [mul_div_cancel_left₀ _ ns,mul_pow,← exp_nat_mul,mul_div_cancel₀ _ pp,
      exp_log (slitPlane_ne_zero slit),← pow_mul,← pow_mul,mul_comm q]
    dsimp [B]
    rw [mul_add,mul_one,mul_div_cancel₀ _ (pow_ne_zero _ nz),add_sub_cancel_left]
  have su (x : E) : ContDiffAt ℝ ∞ U x :=
    contDiffAt_fst.prodMk (((contDiffAt_snd.div_const _).pow _).sub (contDiffAt_fst.pow _))
  refine ⟨h ∘ F,?_⟩
  intro x hx
  let y := normal p q x
  let z : Point := (y.1,s*y.2)
  have zy : z ∈ solid (1/4) := by
    change ‖s*y.2‖ ≤ 1/4
    have l := (normal_value hp q (x := x) (le_trans (show ‖x.2‖ ≤ 1/4 from hx) (by norm_num : (1:ℝ)/4 ≤ 1/2))).2
    rw [norm_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right ((show ‖y.2‖ < 2 from l).le.trans
      (by norm_num : (2:ℝ) ≤ 4)) (norm_nonneg _)).trans small.le
  have e : F (put x) = put z := Prod.ext (Circle.coe_pow _ _).symm rfl
  obtain ⟨he,hi,hs⟩ := H _ zy
  have nz : (put x).1 ≠ 0 := Circle.coe_ne_zero _
  have slit : B (put x) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    have l := (abs_le.mp (abs_re_le_norm (x.2 / (x.1:ℂ)^(p*q)))).1
    rw [norm_div,norm_pow,Circle.norm_coe,one_pow,div_one] at l
    unfold B put
    rw [add_re,one_re]
    change ‖x.2‖ ≤ 1/4 at hx
    linarith
  have m : ContinuousAt B (put x) := continuousAt_const.add
    (continuousAt_snd.div (continuousAt_fst.pow _) (pow_ne_zero _ nz))
  have good : ∀ᶠ u in 𝓝 (put x), ContDiffAt ℝ ∞ F u ∧ U (F u) = (u.1^p,u.2) := by
    filter_upwards [continuousAt_fst.eventually_ne nz,m.eventually (isOpen_slitPlane.eventually_mem slit)]
      with x nx sx
    exact reg _ nx sx
  have sf := good.self_of_nhds.1
  have sh : ContDiffAt ℝ ∞ h (F (put x)) := e.symm ▸ hs.self_of_nhds.1
  refine ⟨(congrArg h e).trans he,?_,?_⟩
  · have df := (sf.differentiableAt (by simp)).hasFDerivAt
    have d := (su (F (put x))).differentiableAt (by simp)
    have e₁ := (d.hasFDerivAt.comp (put x) df).congr_of_eventuallyEq
      (show (fun u : E => (u.1^p,u.2)) =ᶠ[𝓝 (put x)] U ∘ F from good.mono fun _ a => a.2.symm)
    have e₂ := e₁.unique ((hasFDerivAt_fst.pow _).prodMk hasFDerivAt_snd)
    rw [fderiv_comp _ (sh.differentiableAt (by simp)) df.differentiableAt]
    change Function.Injective (fderiv ℝ h (F (put x)) ∘ fderiv ℝ F (put x))
    apply Function.Injective.comp (show Function.Injective (fderiv ℝ h (F (put x))) from e.symm ▸ hi)
    intro a b eq
    have r := congrArg (fderiv ℝ U (F (put x))) eq
    change (fderiv ℝ U (F (put x)) ∘L fderiv ℝ F (put x)) a =
      (fderiv ℝ U (F (put x)) ∘L fderiv ℝ F (put x)) b at r
    rw [e₂] at r
    obtain ⟨r1,r2⟩ := Prod.mk.inj r
    have ng : p • (put x).1^(p-1) ≠ 0 := by rw [nsmul_eq_mul]; exact mul_ne_zero pp (pow_ne_zero _ nz)
    exact Prod.ext (mul_left_cancel₀ ng r1) r2
  filter_upwards [good,sf.continuousAt.eventually (e.symm ▸ hs :
      ∀ᶠ u in 𝓝 (F (put x)), ContDiffAt ℝ ∞ h u ∧ (h u ∈ sphere3 ↔ u.1 ∈ circle1))]
      with u su hu
  refine ⟨hu.1.comp _ su.1,hu.2.trans ?_⟩
  change ‖u.1^p‖ = 1 ↔ ‖u.1‖ = 1
  rw [norm_pow,pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne']

private theorem prep {a : ℕ → ℂ} {xs ts : List Stage} {e l b j : ℕ} {d : ℂ}
    (ch : Chain a xs e l b ts) (lt : j ≤ l) (nd : d ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ T, SmoothChart T → SmoothChart (nest a ρ j d ts T) := by
  induction ts generalizing xs e l b j d with
  | nil => exact Eventually.of_forall fun _ _ h => h
  | cons t ts ih =>
    obtain ⟨st,more⟩ := ch
    have rest := ih more le_rfl (gain_ne st)
    have pos := Nat.sub_pos_of_lt (lt.trans_lt st.increasing)
    have tiny : ∀ᶠ (ρ : ℝ) in 𝓝 (0:ℝ), 4 * ‖ratio a d t * (ρ:ℂ)^(t.β-j)‖ < 1/4 := by
      have cont : Continuous (fun ρ : ℝ => 4 * ‖ratio a d t * (ρ:ℂ)^(t.β-j)‖) := by fun_prop
      have z : 4 * ‖ratio a d t * ((0:ℝ):ℂ)^(t.β-j)‖ < 1/4 := by
        rw [ofReal_zero,zero_pow pos.ne',mul_zero,norm_zero,mul_zero]
        norm_num
      exact (cont.continuousAt (x := (0:ℝ))).eventually (gt_mem_nhds z)
    filter_upwards [rest,tiny.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))),self_mem_nhdsWithin]
      with ρ next hrho hρ
    intro T ready
    have nz : ratio a d t * (ρ:ℂ)^(t.β-j) ≠ 0 :=
      mul_ne_zero (div_ne_zero st.support nd)
        (pow_ne_zero _ (ofReal_ne_zero.mpr (show 0 < ρ from hρ).ne'))
    have hp : 0 < t.p := by have := st.positive.1; omega
    exact next _ (step ready nz hrho hp _)

theorem model_smooth : Model_Stmt := by
  intro m a ts ht
  exact (prep ht.1 (Nat.zero_le _) (one_ne_zero : (1:ℂ) ≠ 0)).mono fun _ h => h _ base

end Frontier.RudolphBook4Model
end
