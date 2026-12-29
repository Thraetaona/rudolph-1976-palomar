module

public import Frontier.RudolphSmoothPositive.Statements
public import Mathlib.Analysis.Calculus.Deriv.Linear

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology FormalMultilinearSeries Polynomial
open scoped ContDiff Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets

open Frontier.RudolphSmoothDetour
open Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothPolar Frontier.RudolphSmoothIdentify
open Frontier.RudolphSmoothRound
namespace Frontier.RudolphSmoothPositive

private lemma nsmooth : ContDiff ℝ ∞ normSq :=
  (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

private lemma rsmooth : ContDiff ℝ ∞ radiusSq :=
  (nsmooth.comp contDiff_fst).add (nsmooth.comp contDiff_snd)

private lemma radial_formula (m : ℕ) {y g : ℂ → ℂ} (eq : ∀ u, y u = u^(m+1) * g u)
    (u : ℂ) (ha : AnalyticAt ℂ g u) :
    let H := fun z => (1 : ℝ) + normSq (z * g z)
    HasDerivAt (fun t : ℝ => (radiusSq ∘ branchMap m y) (t • u))
      (‖u‖^(m*2) * ((↑(m*2) : ℝ) * H u + fderiv ℝ H u u)) 1 := by
  let H := fun z => (1 : ℝ) + normSq (z * g z)
  have hc : ContDiffAt ℝ ∞ H u := contDiffAt_const.add
    (nsmooth.contDiffAt.comp u (contDiffAt_id.mul (ha.restrictScalars (𝕜 := ℝ)).contDiffAt))
  have du : HasDerivAt (fun t : ℝ => t • u) u 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const u
  have dd := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 1 du
    (by simp)
  have p := ((hasDerivAt_pow (m*2) (1 : ℝ)).mul dd).const_mul (‖u‖^(m*2))
  have H1 : HasDerivAt (fun t : ℝ => ‖u‖^(m*2) * (t^(m*2) * H (t • u)))
      (‖u‖^(m*2) * ((↑(m*2) : ℝ) * H u + fderiv ℝ H u u)) 1 := by
    simpa only [Function.comp_apply, one_smul, one_pow, mul_one, one_mul,Pi.mul_apply] using! p
  apply H1.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
  simp only [Function.comp_apply,radiusSq,branchMap,H,eq,normSq_eq_norm_sq,
    norm_mul,norm_pow,norm_smul,Real.norm_of_nonneg ht.le,pow_succ,pow_mul,mul_pow]
  ring

theorem radial : Radial_Stmt := by
  intro m a y r h
  obtain ⟨g,hg,_,eq⟩ := tail m a y r h
  let H := fun z => (1 : ℝ) + normSq (z * g z)
  have hc : ContDiffAt ℝ ∞ H 0 := contDiffAt_const.add
    (nsmooth.contDiffAt.comp _ (contDiffAt_id.mul (hg.restrictScalars (𝕜 := ℝ)).contDiffAt))
  have hh : ContinuousAt (fun u => (↑(m*2) : ℝ) * H u + fderiv ℝ H u u) 0 :=
    (continuousAt_const.mul hc.continuousAt).add
      ((hc.continuousAt_fderiv (by simp)).clm_apply continuousAt_id)
  have hp : 0 < (↑(m*2) : ℝ) * H 0 + fderiv ℝ H 0 0 := by
    have hm := h.positive
    simp [H,hm]
  filter_upwards [hg.eventually_analyticAt,(analytic m a y r h).1.eventually_analyticAt,
    continuousAt_const.eventually_lt hh hp] with u hu hy pos
  intro nz
  have db : DifferentiableAt ℝ (branchMap m y) u :=
    (differentiableAt_id.pow m).prodMk (hy.restrictScalars (𝕜 := ℝ)).differentiableAt
  have dr := (rsmooth.differentiable (by simp) _).comp u db
  have du : HasDerivAt (fun t : ℝ => t • u) u 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const u
  have dd := dr.hasFDerivAt.comp_hasDerivAt_of_eq 1 du (by simp)
  rw [dd.unique (radial_formula m eq u hu)]
  exact mul_pos (pow_pos (norm_pos_iff.mpr nz) _) pos

private lemma tangent_unique {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : ℂ → W} (e : EqOn f g circle1) {z : ℂ} (hz : z ∈ circle1)
    {L M : ℂ →L[ℝ] W} (hf : HasFDerivAt f L z) (hg : HasFDerivAt g M z) :
    L (I*z) = M (I*z) := by
  let c : ℝ → ℂ := fun t => Complex.exp (t*I) * z
  have c0 : z = c 0 := by simp [c]
  have dc : HasDerivAt c (I*z) 0 := by
    have d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      simpa using! (ofRealCLM.hasDerivAt (x := 0))
    simpa [c] using ((d.mul_const I).cexp.mul_const z)
  have df := hf.comp_hasDerivAt_of_eq 0 dc c0
  have dg := hg.comp_hasDerivAt_of_eq 0 dc c0
  apply df.unique
  apply dg.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => e (show c t ∈ circle1 from by
    change ‖Complex.exp (t*I) * z‖ = 1
    rw [norm_mul,norm_exp_ofReal_mul_I,one_mul]
    exact hz)

private lemma positive_linear (u : ℂ) (d : ℝ) (D : ℂ →L[ℂ] E) (P : E →L[ℝ] ℝ)
    (hp : 0 < P (D u)) (he : P (D (I*u + d • u)) = 0) :
    0 < P ((-I) • D (I*u + d • u)) := by
  have h : (-I) * (I*u + d • u) = u - d • (I*u) := by
    rw [mul_add,← mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul,mul_smul_comm,neg_mul,
      smul_neg,sub_eq_add_neg]
  rw [← D.map_smul,smul_eq_mul,h,map_sub,D.map_smul_of_tower,map_sub,map_smul,
    smul_eq_mul]
  rw [map_add,D.map_smul_of_tower,map_add,map_smul,smul_eq_mul] at he
  rw [show P (D (I*u)) = -(d * P (D u)) by linarith]
  nlinarith [mul_nonneg (sq_nonneg d) hp.le]

private lemma on_ray {q : ℝ} (hq : 0 < q) {k B : Loop} (hk : Knot k)
    {s : ℂ → ℝ} {z : ℂ} (hz : z ∈ circle1) (hs : 0 < s z)
    (ds : DifferentiableAt ℝ s z) (db : DifferentiableAt ℂ B (s z • z))
    (e : ∀ w ∈ circle1, q • k w = B (s w • w))
    (sphere : ∀ w ∈ circle1, radiusSq (B (s w • w)) = q^2)
    (rad : 0 < fderiv ℝ (radiusSq ∘ B) (s z • z) (s z • z)) :
    0 < fderiv ℝ radiusSq (q • k z) ((-I) • tangent k z) := by
  let u := s z • z
  let d := fderiv ℝ s z (I*z) / s z
  let D := fderiv ℂ B u
  let P := fderiv ℝ radiusSq (B u)
  let U : ℂ → ℂ := fun w => s w • w
  have du := ds.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) z)
  have du' : DifferentiableAt ℝ U z := du.differentiableAt
  have speed : fderiv ℝ U z (I*z) = I*u + d • u := by
    rw [show fderiv ℝ U z = _ from du.fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,id_eq,u,d,smul_smul,div_mul_cancel₀ _ hs.ne',
      mul_smul_comm]
  have dB : HasFDerivAt B (D.restrictScalars ℝ) u := db.hasFDerivAt.restrictScalars ℝ
  have dP : HasFDerivAt radiusSq P (B u) :=
    (rsmooth.differentiable (by simp) _).hasFDerivAt
  have dS := dP.comp u dB
  have hp : 0 < P (D u) := by
    change 0 < fderiv ℝ (radiusSq ∘ B) u u at rad
    rwa [dS.fderiv] at rad
  have he : P (D (I*u + d • u)) = 0 := by
    rw [← speed]
    have c := tangent_unique (f := (radiusSq ∘ B) ∘ U) (g := fun _ => q^2)
      (fun _ hw => sphere _ hw) hz ((show HasFDerivAt (radiusSq ∘ B) _ (U z) from dS).comp z du'.hasFDerivAt)
      (hasFDerivAt_const (𝕜 := ℝ) (q^2) z)
    exact c
  obtain ⟨_,ho,hsub,hd⟩ := hk.smooth
  have dk := ((hd.contDiffAt (ho.mem_nhds (hsub hz))).differentiableAt (by simp)).hasFDerivAt
  have vel : q • tangent k z = D (I*u + d • u) := by
    rw [← speed]
    exact tangent_unique (f := fun w => q • k w) (g := B ∘ U)
      (fun _ hw => e _ hw) hz (dk.const_smul q) ((show HasFDerivAt B _ (U z) from dB).comp z du'.hasFDerivAt)
  have hp' := positive_linear u d D P hp he
  rw [← vel,smul_comm,map_smul,smul_eq_mul] at hp'
  rw [e z hz]
  exact pos_of_mul_pos_right hp' hq.le

theorem oriented : Oriented_Stmt := by
  intro m a y r h
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (radial m a y r h)
  filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with ρ hρ
  intro R L z hz
  let s : ℂ → ℝ := fun w => R (1,w)
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hs : 0 < s z := L.positive _ one _ hz
  have d : AnalyticAt ℝ s z := (L.analytic 1 one z hz).comp₂ analyticAt_const analyticAt_id
  have hu : ‖s z • z‖ = s z := by
    rw [norm_smul,Real.norm_of_nonneg hs.le,show ‖z‖ = 1 from hz,mul_one]
  have le : ‖s z • z‖ ≤ ρ := hu.trans_le (L.upper _ one _ hz)
  have db : DifferentiableAt ℂ (branchMap m y) (s z • z) :=
    (differentiableAt_id.pow m).prodMk (L.good.2.2 _ le).1.differentiableAt
  obtain ⟨k,_,eq⟩ := round_sweep m a y r h ρ R L
  apply on_ray (s := s) (pow_pos L.good.1 m) k hz hs d.differentiableAt db eq
  · intro w hw
    have H := section_image m a y r h ρ R L
    have mem : (ρ^m) • round m y ρ R w ∈ sectionSet m y r ρ := H ▸ mem_image_of_mem _ hw
    rw [eq w hw] at mem
    exact mem.1
  · exact hd (by rw [dist_zero_right]; exact le.trans_lt hρ)
      (norm_pos_iff.mp (hu.trans_gt hs))

theorem links : Links_Stmt := by
  intro m a y r h f ε hε zeros
  obtain ⟨ts,ht,hm⟩ := realized m a y r h
  have both := (polar m a y r h).and (oriented m a y r h)
  obtain ⟨γ,hγ,hg⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp both)
  refine ⟨ts,ht,hm,min ε (γ^m),lt_min hε (pow_pos hγ _),?_⟩
  intro s hs
  let ρ := s ^ (↑m : ℝ)⁻¹
  have p := hs.1
  have hρ : 0 < ρ := Real.rpow_pos_of_pos p _
  have eq : ρ^m = s := Real.rpow_inv_natCast_pow p.le h.positive.ne'
  have lt : ρ < γ := lt_of_pow_lt_pow_left₀ m hγ.le (eq.trans_lt (lt_min_iff.mp hs.2).2)
  obtain ⟨⟨R,L⟩,ho⟩ := hg (y := ρ) (by
    rw [dist_zero_right,Real.norm_of_nonneg hρ.le]
    exact lt) hρ
  obtain ⟨k,hi,_⟩ := round_sweep m a y r h ρ R L
  have le : ρ^m < ε := eq.trans_lt (lt_min_iff.mp hs.2).1
  rw [← eq]
  refine ⟨_,⟨k,?_,ho R L⟩,⟨m,a,y,r,ts,ρ,h,ht,rfl,L.good,hi⟩⟩
  rw [section_image m a y r h ρ R L]
  ext x
  change (radiusSq x = (ρ^m)^2 ∧ _) ↔ (radiusSq x = (ρ^m)^2 ∧ _)
  apply and_congr_right
  intro hx
  exact (zeros x (hx.trans_lt (pow_lt_pow_left₀ le (pow_pos hρ _).le (by decide)))).symm

theorem algebraic : Algebraic_Stmt := by
  intro m a y r h f ε he hz f0 d0 reg ρ hρ
  obtain ⟨ts,ht,_,δ,hd,link⟩ := links m a y r h f ε he hz
  refine ⟨(radius m a y r h).2.1 ρ hρ,f,min ε δ,lt_min he hd,f0,d0,?_,?_⟩
  · intro x hx
    exact reg x (hx.trans_le (pow_le_pow_left₀ (lt_min he hd).le (min_le_left _ _) 2))
  · intro s hs
    obtain ⟨l,hl,n,b,w,u,us,σ,hw,hu,eq,hσ,hi⟩ := link s
      ⟨hs.1,(lt_min_iff.mp hs.2).2⟩
    exact ⟨l,hl,.trans _ _ _ hi (RudolphSmoothBraids.equal n m b a w y u r us ts
      hw h hu ht eq σ ρ hσ hρ)⟩

end Frontier.RudolphSmoothPositive
end
