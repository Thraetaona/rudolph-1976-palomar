module

public import Frontier.RudolphTower8.Statements

@[expose] public section


set_option maxHeartbeats 2000000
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
open Frontier.RudolphBook4Model
open Frontier.RudolphJacobi8 Frontier.RudolphCone8
namespace Frontier.RudolphTower8

theorem start : Initial_Stmt := by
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
  have inj (p : E) (hp : 0 < 1 - normSq p.2) : Function.Injective (fderiv ℝ a p) := by
    refine left (h p hp) (b := b) ?_ ?_
    · have q : 0 < 1 - normSq (a p).2 := hp
      exact (((rad.contDiffAt.sqrt q.ne').inv (Real.sqrt_pos.mpr q).ne').smul contDiffAt_fst).prodMk
        contDiffAt_snd
    filter_upwards [rad.continuous.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact Prod.ext (inv_smul_smul₀ (Real.sqrt_pos.mpr hy).ne' y.1) rfl
  refine ⟨rfl,inj _ u,?_,?_,?_⟩
  case refine_2 =>
    let A := fun t : ℝ => fderiv ℝ a (t • put x)
    have inb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < 1 - normSq (t • put x).2 := by
      change 0 < 1 - normSq (t • (put x).2)
      rw [normSq_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← normSq_eq_norm_sq]
      have sm : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
      linarith [mul_le_mul_of_nonneg_right sm (normSq_nonneg (put x).2)]
    have ca : ContinuousOn A (Icc 0 1) := by
      intro t ht
      have ct : ContinuousAt (fun u : ℝ => u • put x) t := by fun_prop
      exact (((h _ (inb t ht)).continuousAt_fderiv (by simp)).comp (f := fun u : ℝ => u • put x) ct).continuousWithinAt
    have za : A 0 = .id ℝ E := by
      have dd : DifferentiableAt ℝ (fun p : E => Real.sqrt (1 - normSq p.2)) 0 :=
        (rad.contDiffAt.sqrt (by simp)).differentiableAt (by simp)
      have d := (dd.hasFDerivAt.smul hasFDerivAt_fst).prodMk hasFDerivAt_snd
      unfold A a
      rw [zero_smul]
      refine d.fderiv.trans ?_
      ext y <;> simp
    have st := steady A ca (fun t ht => inj _ (inb _ ht)) za
    simpa only [Positive,A,one_smul] using st
  case refine_3 =>
    refine ⟨fun p => 1 - normSq p.2,rad.differentiable (by simp) _,u,?_⟩
    filter_upwards [v] with p hp
    change normSq (Real.sqrt (1 - normSq p.2) • p.1) + normSq p.2 - 1 = _
    rw [normSq_eq_norm_sq,norm_smul_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hp.le,
      ← normSq_eq_norm_sq]
    ring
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

theorem grow : Next_Stmt := by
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
  obtain ⟨he,hi,hs,pos,nm⟩ := H _ zy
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
  have fi : Function.Injective (fderiv ℝ F (put x)) := by
    have df := (sf.differentiableAt (by simp)).hasFDerivAt
    have d := (su (F (put x))).differentiableAt (by simp)
    have e₁ := (d.hasFDerivAt.comp (put x) df).congr_of_eventuallyEq
      (show (fun u : E => (u.1^p,u.2)) =ᶠ[𝓝 (put x)] U ∘ F from good.mono fun _ a => a.2.symm)
    have e₂ := e₁.unique ((hasFDerivAt_fst.pow _).prodMk hasFDerivAt_snd)
    intro a b eq
    have r := congrArg (fderiv ℝ U (F (put x))) eq
    change (fderiv ℝ U (F (put x)) ∘L fderiv ℝ F (put x)) a =
      (fderiv ℝ U (F (put x)) ∘L fderiv ℝ F (put x)) b at r
    rw [e₂] at r
    obtain ⟨r1,r2⟩ := Prod.mk.inj r
    have ng : p • (put x).1^(p-1) ≠ 0 := by rw [nsmul_eq_mul]; exact mul_ne_zero pp (pow_ne_zero _ nz)
    exact Prod.ext (mul_left_cancel₀ ng r1) r2
  have rf := sf.differentiableAt (by simp)
  have rh := sh.differentiableAt (by simp)
  rw [← e] at hi pos nm
  refine ⟨(congrArg h e).trans he,?_,?_,?_,?_⟩
  · rw [fderiv_comp _ rh rf]
    exact hi.comp fi
  case refine_3 =>
    have cf : DifferentiableAt ℂ F (put x) := by
      have po : DifferentiableAt ℂ (fun u : E => u.1^(p*q)) (put x) := differentiableAt_fst.pow _
      have bb : DifferentiableAt ℂ B (put x) := by
        simp only [B,div_eq_mul_inv]
        exact (differentiableAt_const _).add (differentiableAt_snd.mul (po.inv (by exact pow_ne_zero (p*q) nz)))
      have bb' := (analyticAt_clog slit).differentiableAt.comp _ bb
      exact (differentiableAt_fst.pow _).prodMk ((differentiableAt_const _).mul
        ((differentiableAt_fst.pow _).mul ((show DifferentiableAt ℂ (fun u => log (B u) / p) (put x) by simp only [div_eq_mul_inv]; exact bb'.mul (differentiableAt_const _)).cexp)))
    unfold Positive
    rw [fderiv_comp _ rh rf]
    change 0 < LinearMap.det ((fderiv ℝ h (F (put x))).toLinearMap.comp (fderiv ℝ F (put x)).toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos pos (RudolphJacobi8.analytic _ _ cf fi)
  case refine_4 =>
    exact RudolphCone8.cover rf nm (Circle.norm_coe _) p hp (fun _ => rfl)
  filter_upwards [good,sf.continuousAt.eventually (e.symm ▸ hs :
      ∀ᶠ u in 𝓝 (F (put x)), ContDiffAt ℝ ∞ h u ∧ (h u ∈ sphere3 ↔ u.1 ∈ circle1))]
      with u su hu
  refine ⟨hu.1.comp _ su.1,hu.2.trans ?_⟩
  change ‖u.1^p‖ = 1 ↔ ‖u.1‖ = 1
  rw [norm_pow,pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne']

private theorem prep {a : ℕ → ℂ} {xs ts : List Stage} {e l b j : ℕ} {d : ℂ}
    (ch : Chain a xs e l b ts) (lt : j ≤ l) (nd : d ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ T, Round T → Round (nest a ρ j d ts T) := by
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
    exact next _ (grow ready nz hrho hp _)

theorem models : Tower_Stmt := by
  intro m a ts ht
  exact (prep ht.1 (Nat.zero_le _) (one_ne_zero : (1:ℂ) ≠ 0)).mono fun _ h => h _ start


end Frontier.RudolphTower8
end
