module

public import Frontier.RudolphSplice5Coordinates.Statements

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
open Frontier.RudolphSplice5Refit Frontier.RudolphSplice5Shift Frontier.RudolphBook4Frame
  Frontier.RudolphAmbientPatch Frontier.RudolphAmbientSum
open scoped ContDiff
open Frontier.RudolphSplice5Body
open Frontier.RudolphSplice5Choice
namespace Frontier.RudolphSplice5Coordinates

theorem dc {z} (hz : z ∈ circle1) : dir z = z := by
  simp [dir,show ‖z‖ = 1 from hz]

theorem cnz {z} (hz : z ∈ circle1) : z ≠ 0 := by
  intro e
  have hn : ‖z‖ = 1 := hz
  simp [e] at hn

theorem dmem {z : ℂ} (h : z ≠ 0) : dir z ∈ circle1 := by
  change ‖‖z‖⁻¹ • z‖ = 1
  rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem dsm {p : E} (h : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : E => dir x.1) p := by
  have c : ContDiffAt ℝ ∞ (fun x : E => x.1) p := by fun_prop
  exact ((c.norm ℂ h).inv (norm_ne_zero_iff.mpr h)).smul c

private theorem pieces {k w} (h : Knot k) (p : E) (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : E => k (dir x.1)) p ∧
    ContDiffAt ℝ ∞ (fun x : E => alpha k w (dir x.1) x.2) p ∧
    ContDiffAt ℝ ∞ (fun x : E => beta k w (dir x.1) x.2) p := by
  have c := dsm hp
  obtain ⟨us,vs,_⟩ := coords h _ (dmem hp)
  have U := us.comp p c
  have V := vs.comp p c
  have X : ContDiffAt ℝ ∞ (fun x : E => argX w (dir x.1) x.2) p :=
    (c.mul contDiffAt_snd).div_const w
  have A : ContDiffAt ℝ ∞ (fun x : E => alpha k w (dir x.1) x.2) p :=
    (contDiffAt_const.sub U).mul (reCLM.contDiff.contDiffAt.comp p X)
  have D : ContDiffAt ℝ ∞ (fun x : E => drift k w (dir x.1)) p :=
    V.sub (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp p U))
  exact ⟨(ksmooth h (dmem hp)).comp p c,A,
    (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp p A)).sub (D.mul X)⟩

theorem ssm {k} (h : Knot k) (w : ℂ) {p : E} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (size k w) p := by
  obtain ⟨_,A,B⟩ := pieces (w := w) h p hp
  exact (A.pow 2).add (nsmooth.contDiffAt.comp p B)

private theorem lsm {k w} (h : Knot k) {p : E} (hp : p.1 ≠ 0) (hm : size k w p < 1) :
    ContDiffAt ℝ ∞ (liftK k w) p := by
  obtain ⟨K,A,B⟩ := pieces (w := w) h p hp
  have c : ContDiffAt ℝ ∞ (fun x : E => x.1) p := by fun_prop
  have m : ContDiffAt ℝ ∞ (fun x => 1 - size k w x) p := contDiffAt_const.sub (ssm h w hp)
  have R := (m.sqrt (sub_pos.mpr hm).ne').mul (c.norm ℂ hp)
  have P : ContDiffAt ℝ ∞ (fun x : E =>
      (↑(Real.sqrt (1-size k w x) * ‖x.1‖) : ℂ) + (alpha k w (dir x.1) x.2 : ℂ)*I) p :=
    (ofRealCLM.contDiff.contDiffAt.comp p R).add
      ((ofRealCLM.contDiff.contDiffAt.comp p A).mul contDiffAt_const)
  exact ((K.fst.mul P).sub ((conjCLE.contDiff.contDiffAt.comp p K.snd).mul B)).prodMk
    ((K.snd.mul P).add ((conjCLE.contDiff.contDiffAt.comp p K.fst).mul B))

private theorem radius {k w} (h : Knot k) {p : E} (hp : p.1 ≠ 0) (hm : size k w p < 1) :
    liftK k w p ∈ sphere3 ↔ p.1 ∈ circle1 := by
  change radiusSq (liftK k w p) = 1 ↔ ‖p.1‖ = 1
  unfold liftK
  rw [((emissions _ (h.round (dmem hp))).2 _ _).2.2]
  have sumsq (a b : ℝ) : normSq ((a:ℂ) + b*I) = a^2 + b^2 := by
    simp [normSq_apply,pow_two]
  rw [sumsq,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hm.le),add_assoc]
  change (1-size k w p) * ‖p.1‖^2 + size k w p = 1 ↔ _
  constructor
  · intro e
    have du : (1-size k w p)*(‖p.1‖^2 - 1) = 0 := by linarith
    have h1 := (mul_eq_zero.mp du).resolve_left (sub_pos.mpr hm).ne'
    nlinarith [norm_nonneg p.1]
  · intro e
    rw [e]
    ring

theorem core_val (k : Loop) (w z : ℂ) (hz : z ∈ circle1) : liftK k w (z,0) = k z := by
  apply Prod.ext <;>
    simp [liftK,emit,size,mass,beta,alpha,argX,dir,show ‖z‖ = 1 from hz]

theorem ambient : Ambient_Stmt := by
  intro k w h _ p hp
  have n := cnz hp.1
  have hn : ∀ᶠ x : E in 𝓝 p, x.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually_ne n
  have hm : size k w p < 1 := by
    simp [size,mass,beta,alpha,argX,show p.2 = 0 from hp.2]
  refine ⟨?_,?_⟩
  · change liftK k w (p.1,p.2) = k p.1
    rw [show p.2 = 0 from hp.2]
    exact core_val k w _ hp.1
  filter_upwards [hn,(ssm h w n).continuousAt.eventually (gt_mem_nhds hm)] with x e l
  exact ⟨lsm h e l,radius h e l⟩

private theorem idle_coords {s k} (f : FreeSide s k) {z} (hz : z ∈ circle1)
    (l : s*z.im < 1/2) : u k z = 1 ∧ v k z = 0 := by
  have c : ContinuousAt (fun x : ℂ => s*x.im) z := by fun_prop
  have ds : HasFDerivAt standard ((ContinuousLinearMap.id ℝ ℂ).prod
      (0 : ℂ →L[ℝ] ℂ)) z := (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have T : tangent k z = (I*z,0) := by
    rw [same_tangent k standard z hz ((ksmooth f.1 hz).differentiableAt (by simp))
      ds.differentiableAt]
    · unfold tangent
      rw [ds.fderiv]
      rfl
    filter_upwards [c.eventually (gt_mem_nhds l)] with y hy
    exact fun e => (f.2 y e).1 (le_of_lt hy)
  have unitZ : z * conj z = 1 := by rw [mul_conj,normSq_eq_norm_sq,show ‖z‖ = 1 from hz]; norm_num
  simp [u,v,along,across,T,(f.2 z hz).1 l.le,standard,mul_assoc,unitZ]

private theorem idle_value {s k w} (f : FreeSide s k) (g : Good k w) {x : E}
    (h : x.1 ≠ 0) (l : s*(dir x.1).im < 1/2) :
    liftK k w x = RudolphSplice5Germ.base x := by
  let z := dir x.1
  have hz := dmem h
  obtain ⟨u1,v0⟩ := idle_coords f hz l
  have hc := (f.2 _ hz).1 l.le
  have a : alpha k w z x.2 = 0 := by simp [alpha,z,u1]
  have b : beta k w z x.2 = z * x.2 := by
    rw [beta,a,drift,show u k z = 1 from u1,show v k z = 0 from v0,argX]
    simp [mul_div_cancel₀ _ g.1]
  have nz : normSq z = 1 := by rw [normSq_eq_norm_sq,show ‖z‖ = 1 from hz,one_pow]
  have m : size k w x = normSq x.2 := by
    change alpha k w z x.2 ^ 2 + normSq (beta k w z x.2) = _
    rw [a,b,map_mul,nz]
    ring
  have r : ‖x.1‖ • z = x.1 := smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
  have q : conj z * z = 1 := by rw [mul_comm,mul_conj,nz,ofReal_one]
  change emit (k z) ((↑(Real.sqrt (1-size k w x) * ‖x.1‖) : ℂ) +
      (alpha k w z x.2 : ℂ)*I) (beta k w z x.2) = _
  rw [show k z = standard z from hc,a,b,m]
  apply Prod.ext
  · simp only [emit,standard,RudolphSplice5Germ.base,ofReal_zero,zero_mul,add_zero,map_zero,sub_zero]
    rw [mul_comm,← real_smul,mul_smul,r]
  · simp [emit,standard,RudolphSplice5Germ.base,← mul_assoc,q]

theorem idle : Idle_Stmt := by
  intro s k w f g p hp l
  have n := cnz hp.1
  have m : s*(dir p.1).im < 1/2 := by rw [dc hp.1]; linarith
  have c : ContinuousAt (fun x : E => s*(dir x.1).im) p :=
    continuousAt_const.mul (continuous_im.continuousAt.comp (dsm n).continuousAt)
  filter_upwards [continuous_fst.continuousAt.eventually_ne n,c.eventually (gt_mem_nhds m)]
    with x hx b
  exact idle_value f g hx b

end Frontier.RudolphSplice5Coordinates
end
