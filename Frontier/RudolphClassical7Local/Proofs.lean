module

public import Frontier.RudolphClassical7Local.Statements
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

namespace Frontier.RudolphClassical7Local

-- Pointwise forms of the slope and framed-coordinate proofs of Splice5.
private theorem sides (x y p : E) (a b : ℝ) :
    along x (a • x + b • y + p) =
      (a:ℂ)*along x x + b*along x y + along x p ∧
    across x (a • x + b • y + p) =
      (b:ℂ)*across x y + across x p := by
  simp only [along,across,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,real_smul]
  constructor <;> ring

private theorem spanAt {k w z} (h : Knot k) (g : At k w z) (hz : z ∈ circle1)
    (a b : ℝ) (d : ℂ) (eq : a • k z + b • tangent k z + RudolphSplice5Body.normal k w z d = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  obtain ⟨e,f⟩ := sides (k z) (tangent k z) (RudolphSplice5Body.normal k w z d) a b
  obtain ⟨j,l,_⟩ := (emissions _ (h.round hz)).2 ((alpha k w z d:ℂ)*I) (beta k w z d)
  rw [eq,RudolphSplice5Body.normal,j,show along (k z) (k z) = 1 from unit (h.round hz),mul_one] at e
  rw [eq,RudolphSplice5Body.normal,l] at f
  have im : b * u k z + alpha k w z d = 0 := by
    simpa [u,along,mul_im] using congrArg Complex.im e.symm
  have cr : (b:ℂ) * v k z + beta k w z d = 0 := by
    simpa [across,v] using f.symm
  have im' := congrArg Complex.ofReal im
  simp only [ofReal_add,ofReal_mul,ofReal_zero] at im'
  have diff : drift k w z * ((b:ℂ) - argX w z d) = 0 := by
    unfold beta drift at cr
    unfold drift
    linear_combination cr - w*im'
  have bx := (sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left g.2)).symm
  unfold alpha at im
  rw [bx,ofReal_re] at im
  have hb : b = 0 := by linarith
  have hd : d = 0 := by
    rw [hb,ofReal_zero,argX] at bx
    have hn : z ≠ 0 := by
      intro h0
      have : ‖z‖ = 1 := hz
      simp [h0] at this
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp bx).resolve_right g.1)).resolve_left hn
  rw [hb,hd] at e
  have ha : a = 0 := by
    simpa [along,alpha,argX] using congrArg Complex.re e.symm
  exact ⟨ha,hb,hd⟩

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

theorem radius {k w} (h : Knot k) {p : E} (hp : p.1 ≠ 0) (hm : size k w p < 1) :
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

theorem chart_near : Chart_Stmt := by
  intro k h w z hz
  let p : E := (z,0)
  have n : p.1 ≠ 0 := cnz hz
  have hn : ∀ᶠ x : E in 𝓝 p, x.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually_ne n
  have hm : size k w p < 1 := by simp [p,size,mass,beta,alpha,argX]
  filter_upwards [hn,(ssm h w n).continuousAt.eventually (gt_mem_nhds hm)] with x e l
  exact ⟨lsm h e l,radius h e l⟩

theorem standard_at : Standard_Stmt := by
  intro k w hk nw z hz h d
  let x : E := (z,d)
  have ds : HasFDerivAt standard ((ContinuousLinearMap.id ℝ ℂ).prod
      (0 : ℂ →L[ℝ] ℂ)) z := (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have T : tangent k z = (I*z,0) := by
    rw [same_tangent k standard z hz ((ksmooth hk hz).differentiableAt (by simp))
      ds.differentiableAt]
    · unfold tangent
      rw [ds.fderiv]
      rfl
    exact h
  have hc := h.self_of_nhds hz
  have unitZ : z * conj z = 1 := by rw [mul_conj,normSq_eq_norm_sq,show ‖z‖ = 1 from hz]; norm_num
  have u1 : u k z = 1 := by simp [u,along,T,hc,standard,mul_assoc,unitZ]
  have v0 : v k z = 0 := by simp [v,across,T,hc,standard]
  have a : alpha k w z x.2 = 0 := by simp [alpha,u1]
  have b : beta k w z x.2 = z * x.2 := by
    rw [beta,a,drift,show u k z = 1 from u1,show v k z = 0 from v0,argX]
    simp [mul_div_cancel₀ _ nw]
  have nz : normSq z = 1 := by rw [normSq_eq_norm_sq,show ‖z‖ = 1 from hz,one_pow]
  have m : size k w x = normSq x.2 := by
    unfold size
    rw [show dir x.1 = z from dc hz]
    change alpha k w z x.2 ^ 2 + normSq (beta k w z x.2) = _
    rw [a,b,map_mul,nz]
    ring
  have r : ‖x.1‖ • z = x.1 := by simp [x,show ‖z‖ = 1 from hz]
  have q : conj z * z = 1 := by rw [mul_comm,mul_conj,nz,ofReal_one]
  unfold liftK
  rw [dc hz]
  change emit (k z) ((↑(Real.sqrt (1-size k w x) * ‖x.1‖) : ℂ) +
      (alpha k w z x.2 : ℂ)*I) (beta k w z x.2) = _
  rw [show k z = standard z from hc,a,b,m]
  apply Prod.ext
  · simp only [emit,standard,RudolphSplice5Germ.base,ofReal_zero,zero_mul,add_zero,map_zero,sub_zero]
    rw [mul_comm,← real_smul,mul_smul,r]
  · simp [emit,standard,RudolphSplice5Germ.base,← mul_assoc,q] ; rfl

private theorem alpha_scale (k : Loop) (w z d : ℂ) (t : ℝ) :
    alpha k w z (t • d) = t * alpha k w z d := by
  have a : argX w z (t • d) = (t:ℂ) * argX w z d := by
    unfold argX
    rw [real_smul]
    ring
  simp only [alpha,a,mul_re,ofReal_re,ofReal_im]
  ring

private theorem beta_scale (k : Loop) (w z d : ℂ) (t : ℝ) :
    beta k w z (t • d) = (t:ℂ) * beta k w z d := by
  have a : argX w z (t • d) = (t:ℂ) * argX w z d := by
    unfold argX
    rw [real_smul]
    ring
  simp only [beta,a,alpha_scale,ofReal_mul]
  ring

private theorem mass_scale (k : Loop) (w z d : ℂ) (t : ℝ) :
    mass k w z (t • d) = t ^ 2 * mass k w z d := by
  simp only [mass,alpha_scale,beta_scale,map_mul,normSq_ofReal]
  ring

private theorem perp (k : Loop) (w : ℂ) {z} (hz : z ∈ circle1) (d : ℂ) (t : ℝ) :
    liftK k w (z,t • d) = Real.sqrt (1-t^2*mass k w z d) • k z +
      t • RudolphSplice5Body.normal k w z d := by
  simp only [liftK,size,dc hz,show ‖z‖ = 1 from hz,mul_one,mass_scale,beta_scale,alpha_scale,
    RudolphSplice5Body.normal]
  apply Prod.ext <;>
    simp only [emit,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,real_smul,ofReal_mul] <;>
    ring

private theorem radial (k : Loop) (w : ℂ) {z} (hz : z ∈ circle1)
    {t : ℝ} (ht : 0 < t) : liftK k w (t • z,0) = t • k z := by
  have n : ‖t • z‖ = t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    show ‖z‖ = 1 from hz,mul_one]
  have d : dir (t • z) = z := by rw [dir,n,inv_smul_smul₀ ht.ne']
  simp only [liftK,size,d,n]
  apply Prod.ext <;> simp [emit,mass,beta,alpha,argX,real_smul,mul_comm]

private theorem direction {k w} (h : Knot k) {z} (hz : z ∈ circle1)
    {a : ℝ → E} {x y : E} {t : ℝ} (e : a t = (z,0)) (da : HasDerivAt a x t)
    (du : HasDerivAt (liftK k w ∘ a) y t) : frame k w z x = y := by
  have sm := (chart_near h w z hz).self_of_nhds.1
  rw [← e] at sm
  have l := (((sm.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t da).unique du
  rw [e] at l
  exact l

private theorem formulaAt {k w z} (h : Knot k) (hz : z ∈ circle1) :
    frame k w z (z,0) = k z ∧ frame k w z (I*z,0) = tangent k z ∧
    ∀ d, frame k w z (0,d) = RudolphSplice5Body.normal k w z d := by
  refine ⟨?_,?_,?_⟩
  · let a : ℝ → E := fun t => (t • z,0)
    have da : HasDerivAt a (z,0) 1 := by
      simpa using! ((hasDerivAt_id' (1:ℝ)).smul_const z).prodMk (hasDerivAt_const _ (0:ℂ))
    apply direction h hz (show a 1 = (z,0) by simp [a]) da
    have d : HasDerivAt (fun t : ℝ => t • k z) (k z) 1 := by
      simpa using! (hasDerivAt_id' (1:ℝ)).smul_const (k z)
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    exact radial k w hz ht
  · let a : ℝ → E := fun t => (wheel t*z,0)
    have da : HasDerivAt a (I*z,0) 0 := by
      simpa [wheel] using! ((wheel_deriv 0).mul_const z).prodMk (hasDerivAt_const _ (0:ℂ))
    apply direction h hz (show a 0 = (z,0) by simp [a,wheel]) da
    exact (spin_deriv h hz).congr_of_eventuallyEq
      (Eventually.of_forall fun t => core_val k w _ (spin hz t))
  intro d
  let a : ℝ → E := fun t => (z,t • d)
  have da : HasDerivAt a (0,d) 0 := by
    simpa using! (hasDerivAt_const (0:ℝ) z).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const d)
  apply direction h hz (show a 0 = (z,0) by simp [a]) da
  have b : HasDerivAt (fun t : ℝ => 1 - t^2*mass k w z d) 0 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (mass k w z d)).const_sub 1
  have c : HasDerivAt (fun t : ℝ => Real.sqrt (1-t^2*mass k w z d)) 0 0 := by
    simpa using! b.sqrt (by simp)
  have dn := (c.smul_const (k z)).add
    ((hasDerivAt_id' (0:ℝ)).smul_const (RudolphSplice5Body.normal k w z d))
  rw [zero_smul,zero_add,one_smul] at dn
  exact dn.congr_of_eventuallyEq (Eventually.of_forall fun t => perp k w hz d t)

private theorem split {z} (hz : z ∈ circle1) (p : E) :
    ∃ a b : ℝ, p = a • (z,0) + b • (I*z,0) + (0,p.2) := by
  let x := p.1/z
  refine ⟨x.re,x.im,?_⟩
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,real_smul,add_zero,← mul_assoc,← add_mul,
      Complex.re_add_im]
    exact (div_mul_cancel₀ p.1 (cnz hz)).symm
  · simp

theorem localFrame : Local_Stmt := by
  intro k w z h hz g
  obtain ⟨A,B,C⟩ := formulaAt (w := w) h hz
  have kernel (p : E) (e : frame k w z p = 0) : p = 0 := by
    obtain ⟨a,b,r⟩ := split hz p
    rw [r,map_add,map_add,map_smul,map_smul,A,B,C] at e
    obtain ⟨da,db,dp⟩ := spanAt h g hz a b p.2 e
    rw [r,da,db,dp]
    simp
  intro p q e
  exact sub_eq_zero.mp (kernel (p-q) (by rw [map_sub,e,sub_self]))


end Frontier.RudolphClassical7Local
end

