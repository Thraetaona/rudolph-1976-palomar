module

public import Frontier.RudolphClassical7Track.Statements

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
open Frontier.RudolphClassical7Local
namespace Frontier.RudolphClassical7Track

variable {H : Family}

theorem hs {p : ℝ × ℂ} (h : Run H) (hp : p ∈ J ×ˢ circle1) :
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ H x := by
  obtain ⟨_,op,sub,d⟩ := h.1
  filter_upwards [op.mem_nhds (sub hp)] with q hq
  exact d.contDiffAt (op.mem_nhds hq)

theorem uv {p : ℝ × ℂ} (h : ContDiffAt ℝ ∞ H p) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => u (fiber H y.1) y.2) p ∧
    ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => v (fiber H y.1) y.2) p := by
  have T : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => tangent (fiber H y.1) y.2) p := by
    have d := (h.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_snd) :
        ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => ((0:ℝ),I*y.2)) p)
    apply d.congr_of_eventuallyEq
    filter_upwards [(h.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with y hy
    have c := ((hy.differentiableAt (by simp)).hasFDerivAt).comp y.2
      ((hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) y.2))
    exact DFunLike.congr_fun c.fderiv (I*y.2)
  exact ⟨imCLM.contDiff.contDiffAt.comp p
      ((T.fst.mul (conjCLE.contDiff.contDiffAt.comp p h.fst)).add
       (T.snd.mul (conjCLE.contDiff.contDiffAt.comp p h.snd))),
    (h.fst.mul T.snd).sub (h.snd.mul T.fst)⟩

theorem slope : Slope_Stmt := by
  intro H h z hz
  let D := {t | t ∈ J ∧ u (fiber H t) z ≠ 0}
  let f := fun t => v (fiber H t) z / (u (fiber H t) z : ℂ)
  have d : DifferentiableOn ℝ f D := by
    intro t ht
    obtain ⟨a,b⟩ := uv (hs (p := (t,z)) h ⟨ht.1,hz⟩).self_of_nhds
    have dt : ContDiffAt ℝ ∞ (fun s : ℝ => (s,z)) t := contDiffAt_id.prodMk contDiffAt_const
    have du : DifferentiableAt ℝ (fun s => u (fiber H s) z) t :=
      (a.comp_of_eq t dt (mapsTo_univ _ _) rfl).contDiffAt (by simp) |>.differentiableAt (by simp)
    have dv : DifferentiableAt ℝ (fun s => v (fiber H s) z) t :=
      (b.comp_of_eq t dt (mapsTo_univ _ _) rfl).contDiffAt (by simp) |>.differentiableAt (by simp)
    exact (dv.div (ofRealCLM.differentiableAt.comp t du)
      (show (u (fiber H t) z : ℂ) ≠ 0 from ofReal_ne_zero.mpr ht.2)).differentiableWithinAt
  have small : dimH (f '' D) ≤ 1 := by
    refine d.dimH_image_le.trans ((dimH_mono (subset_univ D)).trans ?_)
    simp [Real.dimH_univ_eq_finrank]
  obtain ⟨w,hw⟩ : ∃ w, w ∉ f '' D ∪ {0} := by
    by_contra! q
    have t : dimH (univ : Set ℂ) ≤ 1 := by
      rw [← eq_univ_of_forall q,dimH_union,dimH_singleton]
      exact max_le small (by simp)
    rw [Real.dimH_univ_eq_finrank,Complex.finrank_real_complex] at t
    norm_num at t
  refine ⟨w,fun t ht => ⟨fun h0 => hw (Or.inr h0),?_⟩⟩
  intro h0
  have e := sub_eq_zero.mp h0
  have n : u (fiber H t) z ≠ 0 := by
    intro hu
    have hv : v (fiber H t) z = 0 := by simpa [hu] using e
    exact ((coords (h.2 t ht) z hz).2.2.resolve_left (not_not.mpr hu)) hv
  exact hw (.inl ⟨t,⟨ht,n⟩,(div_eq_iff (ofReal_ne_zero.mpr n)).mpr e⟩)

theorem inverseBase {x : E} (hx : normSq x.2 < 1) :
    Frontier.RudolphSplice5Germ.base (uncurl x) = x := by
  exact Prod.ext (smul_inv_smul₀ (Real.sqrt_pos.mpr (sub_pos.mpr hx)).ne' x.1) rfl

theorem core {z} (_hz : z ∈ circle1) :
    ∀ᶠ x in 𝓝 (standard z), ContDiffAt ℝ ∞ uncurl x ∧
      normSq x.2 < 1 ∧ (x ∈ sphere3 → (uncurl x).1 ∈ circle1) := by
  have c := nsmooth.comp (contDiff_snd (E := ℂ))
  filter_upwards [c.continuous.continuousAt.eventually (gt_mem_nhds
    (show normSq (standard z).2 < 1 by simp [standard]))] with x hx
  change normSq x.2 < 1 at hx
  have h := sub_pos.mpr hx
  refine ⟨(((contDiffAt_const.sub c.contDiffAt).sqrt h.ne').inv
    (Real.sqrt_pos.mpr h).ne').smul contDiffAt_fst |>.prodMk contDiffAt_snd,hx,?_⟩
  intro r
  change normSq x.1 + normSq x.2 = 1 at r
  have a : Real.sqrt (1-normSq x.2) = ‖x.1‖ := by
    rw [← eq_sub_of_add_eq r,normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  change ‖(Real.sqrt (1-normSq x.2))⁻¹ • x.1‖ = 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr h)),← a]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne'

theorem coreUncurl (z : ℂ) : uncurl (standard z) = standard z := by simp [uncurl,standard]

def loose (H : Family) (w : ℂ) (p : ℝ × E) := liftK (fiber H p.1) w p.2

theorem loose_near (h : Run H) (w : ℂ) {t} (ht : t ∈ J) {z} (hz : z ∈ circle1) :
    ∀ᶠ p in 𝓝 (t,standard z), ContDiffAt ℝ ∞ (loose H w) p ∧
      (p.1 ∈ J → p.2.1 ∈ circle1 → loose H w p ∈ sphere3) := by
  let g := fun x : ℝ × E => (x.1,dir x.2.1)
  let s := fun x : ℝ × E => size (fiber H x.1) w x.2
  have nz : (standard z).1 ≠ 0 := cnz hz
  have c : ContinuousAt g (t,standard z) :=
    continuousAt_fst.prodMk ((dsm nz).continuousAt.comp_of_eq continuousAt_snd rfl)
  have eq : g (t,standard z) = (t,z) := Prod.ext rfl (dc hz)
  have e := hs (p := (t,z)) h ⟨ht,hz⟩
  rw [← eq] at e
  have sm : ∀ᶠ p in 𝓝 (t,standard z),
      ContDiffAt ℝ ∞ (H ∘ g) p ∧
      ContDiffAt ℝ ∞ (fun x : ℝ × E => alpha (fiber H x.1) w (dir x.2.1) x.2.2) p ∧
      ContDiffAt ℝ ∞ (fun x : ℝ × E => beta (fiber H x.1) w (dir x.2.1) x.2.2) p ∧
      ContDiffAt ℝ ∞ s p ∧ p.2.1 ≠ 0 := by
    filter_upwards [c.eventually e,continuousAt_snd.fst.eventually_ne nz] with p hp hn
    have C : ContDiffAt ℝ ∞ (fun x : ℝ × E => dir x.2.1) p :=
      (dsm hn).comp_of_eq p contDiffAt_snd (mapsTo_univ _ _) rfl
    have S : ContDiffAt ℝ ∞ g p := contDiffAt_fst.prodMk C
    obtain ⟨us,vs⟩ := uv hp
    have U := us.comp p S
    have V := vs.comp p S
    have X : ContDiffAt ℝ ∞ (fun x : ℝ × E => argX w (dir x.2.1) x.2.2) p :=
      (C.mul contDiffAt_snd.snd).div_const w
    have A : ContDiffAt ℝ ∞ (fun x : ℝ × E => alpha (fiber H x.1) w (dir x.2.1) x.2.2) p :=
      (contDiffAt_const.sub U).mul (reCLM.contDiff.contDiffAt.comp p X)
    have D : ContDiffAt ℝ ∞ (fun x : ℝ × E => drift (fiber H x.1) w (dir x.2.1)) p :=
      V.sub (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp p U))
    have B : ContDiffAt ℝ ∞ (fun x : ℝ × E => beta (fiber H x.1) w (dir x.2.1) x.2.2) p :=
      (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp p A)).sub (D.mul X)
    exact ⟨hp.comp p S,A,B,(A.pow 2).add (nsmooth.contDiffAt.comp p B),hn⟩
  have l : s (t,standard z) < 1 := by simp [s,size,mass,beta,alpha,argX,standard]
  filter_upwards [sm,sm.self_of_nhds.2.2.2.1.continuousAt.eventually (gt_mem_nhds l)] with p hp hm
  obtain ⟨K,A,B,M,N⟩ := hp
  refine ⟨?_,fun jt jz => (Frontier.RudolphClassical7Local.radius (w := w) (h.2 p.1 jt) N hm).mpr jz⟩
  have C : ContDiffAt ℝ ∞ (fun x : ℝ × E => x.2.1) p := contDiffAt_snd.fst
  have m : ContDiffAt ℝ ∞ (fun x => 1 - s x) p := contDiffAt_const.sub M
  have R := (m.sqrt (sub_pos.mpr hm).ne').mul (C.norm ℂ N)
  have P : ContDiffAt ℝ ∞ (fun x : ℝ × E =>
      (↑(Real.sqrt (1-s x) * ‖x.2.1‖) : ℂ) + (alpha (fiber H x.1) w (dir x.2.1) x.2.2 : ℂ)*I) p :=
    (ofRealCLM.contDiff.contDiffAt.comp p R).add
      ((ofRealCLM.contDiff.contDiffAt.comp p A).mul contDiffAt_const)
  exact ((K.fst.mul P).sub ((conjCLE.contDiff.contDiffAt.comp p K.snd).mul B)).prodMk
    ((K.snd.mul P).add ((conjCLE.contDiff.contDiffAt.comp p K.fst).mul B))

theorem tube_near (h : Run H) (w : ℂ) {t} (ht : t ∈ J) {z} (hz : z ∈ circle1) :
    ∀ᶠ p in 𝓝 (t,standard z), ContDiffAt ℝ ∞ (tube H w) p ∧
      (p.1 ∈ J → p.2 ∈ sphere3 → tube H w p ∈ sphere3) := by
  let f := fun x : ℝ × E => (x.1,uncurl x.2)
  have e : f (t,standard z) = (t,standard z) := Prod.ext rfl (coreUncurl z)
  have c : ContinuousAt f (t,standard z) := continuousAt_fst.prodMk
    ((core hz).self_of_nhds.1.continuousAt.comp_of_eq continuousAt_snd rfl)
  have m := loose_near h w ht hz
  rw [← e] at m
  filter_upwards [c.eventually m,continuousAt_snd.eventually (core hz)] with x hu hv
  exact ⟨hu.1.comp x (contDiffAt_fst.prodMk (hv.1.comp x contDiffAt_snd)),
    fun j r => hu.2 j (hv.2.2 r)⟩

theorem central (H : Family) (w : ℂ) (t : ℝ) {z} (hz : z ∈ circle1) :
    tube H w (t,standard z) = H (t,z) := by
  unfold tube
  rw [coreUncurl]
  exact core_val _ _ _ hz

theorem tubular : Tube_Stmt := by
  intro H h w t ht z hz
  have l := tube_near h w ht hz
  refine ⟨central H w t hz,l.mono fun _ a => a.1,?_,?_⟩
  · have c : ContinuousAt (fun x : E => (t,x)) (standard z) := continuousAt_const.prodMk continuousAt_id
    filter_upwards [c.eventually l] with x hx
    exact hx.2 ht
  intro A
  have du := ((core hz).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have db : ContDiffAt ℝ ∞ Frontier.RudolphSplice5Germ.base (uncurl (standard z)) := by
    rw [coreUncurl]
    exact (((contDiffAt_const.sub ((nsmooth.comp contDiff_snd).contDiffAt)).sqrt
      (by simp [standard])).smul contDiffAt_fst).prodMk contDiffAt_snd
  have eq : Frontier.RudolphSplice5Germ.base ∘ uncurl =ᶠ[𝓝 (standard z)] id :=
    (core hz).mono (fun _ p => inverseBase p.2.1)
  have inj : Function.Injective (fderiv ℝ uncurl (standard z)) := by
    have q := (((db.differentiableAt (by simp)).hasFDerivAt).comp _ du).unique
      ((hasFDerivAt_id (𝕜 := ℝ) _).congr_of_eventuallyEq eq)
    exact Function.LeftInverse.injective (g := fderiv ℝ Frontier.RudolphSplice5Germ.base
      (uncurl (standard z))) (fun x => DFunLike.congr_fun q x)
  have k := h.2 t ht
  have dl : DifferentiableAt ℝ (liftK (fiber H t) w) (uncurl (standard z)) := by
    rw [coreUncurl]
    exact (chart_near k w z hz).self_of_nhds.1.differentiableAt (by simp)
  change Function.Injective (fderiv ℝ (liftK (fiber H t) w ∘ uncurl) (standard z))
  rw [fderiv_comp _ dl du.differentiableAt,coreUncurl]
  exact (localFrame k hz A).comp inj

theorem idle : Idle_Stmt := by
  intro H h w nw t ht z hz e
  have C := (core hz).self_of_nhds.1.continuousAt.fst
  have j := eventually_eventually_nhds.mpr e
  rw [← show (uncurl (standard z)).1 = z by rw [coreUncurl]; rfl] at j
  filter_upwards [C.eventually j,core hz] with x q hx
  intro r
  exact (standard_at (h.2 t ht) nw _ (hx.2.2 r) q (uncurl x).2).trans (inverseBase hx.2.1)

end Frontier.RudolphClassical7Track
end

