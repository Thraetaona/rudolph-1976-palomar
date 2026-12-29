module

public import Frontier.RudolphClassical7Piece.Statements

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
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust Frontier.RudolphClassical7Dome Frontier.RudolphClassical7Vertical Frontier.RudolphClassical7Fold
namespace Frontier.RudolphClassical7Piece


variable {k d : Loop} {s : ℝ} {z : ℂ}

theorem takeC (s : ℝ) : Continuous (takeIn s) := by
  have e : takeIn s = fun y : ℂ => (y.re:ℂ) + (roof y.re-2*s*y.im)*I := by
    funext y; apply Complex.ext <;> simp [takeIn]
  rw [e]
  have r := roofC
  fun_prop

theorem sign (D : Ready k d) (w) (p : w ∈ circle1) :
    (0 ≤ (d w).1.im ↔ 0 ≤ w.im) ∧ ((d w).1.im ≤ 0 ↔ w.im ≤ 0) := by
  rw [D.2.2.1 p]
  obtain ⟨a,b,c⟩ := D.1.2 w p
  rcases lt_trichotomy w.im 0 with h|h|h
  · exact ⟨iff_of_false (c h).not_ge h.not_ge,iff_of_true (c h).le h.le⟩
  · rw [a (by simp [h])]
    exact ⟨Iff.rfl,Iff.rfl⟩
  exact ⟨iff_of_true (b h).le h.le,iff_of_false (b h).not_ge h.not_ge⟩

theorem shape : Piece_Stmt := by
  intro k d D s hs
  have J := Frontier.RudolphClassical7Fold.inverse hs
  constructor
  · intro w a y b h
    have e := D.2.1.injective (halves hs _ a).1 (halves hs _ b).1 (J.1.injective h)
    have q := J.2 w
    rw [e,J.2] at q
    exact congrArg Prod.fst q.symm
  intro z hz
  obtain ⟨u,a,b⟩ := halves hs _ hz
  obtain ⟨m,n,v,f⟩ := folded hs _ (D.2.1.inside u)
  have p : 0 ≤ roof z.re := Real.sqrt_nonneg _
  refine ⟨m,n,?_,?_⟩
  · intro h
    obtain ⟨e,r⟩ := v.mp h
    have t := (D.2.1.proper _ u).mp e
    have l := (sign D _ t).1.mp r
    rcases a.mp t with g|g
    · exact g
    rw [b g] at l
    have q := physical g
    exact abs_eq_zero.mp (by linarith)
  rw [piece,f,D.2.1.proper _ u]
  constructor
  · rintro ⟨t,l⟩
    have e := (sign D _ t).2.mp l
    rcases a.mp t with g|g
    · change roof z.re-2*s*z.im ≤ 0 at e
      rw [g] at e
      exact (ranges hz.1).2.mpr (by rw [g,abs_zero];linarith)
    exact g
  intro r
  have t := a.mpr (.inr r)
  exact ⟨t,(sign D _ t).2.mpr (by rw [b r];linarith)⟩

theorem positive (D : Ready k d) (hs : s^2 = 1) (hz : z ∈ halfDisk s)
    (p : 0 < roof z.re) : 0 < delta (d (takeIn s z)) := by
  obtain ⟨u,a,b⟩ := halves hs _ hz
  obtain ⟨i,j,r⟩ := roofBound (D.2.1.inside u)
  by_contra! h
  have e : roofE (d (takeIn s z)) = 0 := Real.sqrt_eq_zero_of_nonpos h
  have l := le_antisymm j (by rw [e];exact abs_nonneg _)
  have x := (D.2.1.proper _ u).mp (r.mpr l)
  have z0 := abs_eq_zero.mp (l.trans e)
  have q := sign D _ x
  have g := le_antisymm (q.2.mp z0.le) (q.1.mp z0.ge)
  have y : roof z.re = |(takeIn s z).im| := physical x
  rw [g,abs_zero] at y
  exact p.ne' y

theorem corner (D : Ready k d) (hs : s^2 = 1) (hz : z ∈ disk2)
    (p : ¬ 0 < roof z.re) : piece s d =ᶠ[𝓝 z] standard := by
  have x := le_antisymm (le_of_not_gt p) (show 0 ≤ roof z.re from Real.sqrt_nonneg _)
  have g := ranges hz
  have e := le_antisymm g.1 (by rw [x];exact abs_nonneg _)
  have r := abs_eq_zero.mp (e.trans x)
  have l : takeIn s z = z := by apply Complex.ext <;> simp [takeIn,x,r]
  have a := D.2.2.2.1 z (g.2.mpr e) r
  have t : Tendsto (takeIn s) (𝓝 z) (𝓝 z) := by
    simpa only [l] using (show Tendsto (takeIn s) (𝓝 z) (𝓝 (takeIn s z)) from (takeC s).continuousAt)
  filter_upwards [t.eventually a] with y hy
  exact (congrArg (fold s) hy).trans ((Frontier.RudolphClassical7Fold.inverse hs).2 y)

theorem takeD (p : 0 < roof z.re) (s) : ContDiffAt ℝ ∞ (takeIn s) z := by
  have a : ContDiffAt ℝ ∞ (fun w : ℂ => roof w.re) z :=
    (contDiffAt_const.sub (reCLM.contDiff.contDiffAt.pow 2)).sqrt (roof_pos p).ne'
  exact mkSmooth reCLM.contDiff.contDiffAt (a.sub (contDiffAt_const.mul imCLM.contDiff.contDiffAt))

theorem dDelta (x) : ContDiffAt ℝ ∞ delta x :=
  (contDiffAt_const.sub ((reCLM.contDiff.contDiffAt.comp x contDiffAt_fst).pow 2)).sub
    (nsmooth.contDiffAt.comp x contDiffAt_snd)

theorem foldD {x} (p : 0 < delta x) (s) :
    ContDiffAt ℝ ∞ (fold s) x ∧ ContDiffAt ℝ ∞ (backE s) (fold s x) := by
  have t : ContDiffAt ℝ ∞ roofE x := (dDelta x).sqrt p.ne'
  have u : ContDiffAt ℝ ∞ roofE (fold s x) := (dDelta _).sqrt p.ne'
  constructor
  · exact (mkSmooth (reCLM.contDiff.contDiffAt.comp x contDiffAt_fst)
      ((contDiffAt_const.mul (t.sub (imCLM.contDiff.contDiffAt.comp x contDiffAt_fst))).div_const 2)).prodMk contDiffAt_snd
  exact (mkSmooth (reCLM.contDiff.contDiffAt.comp _ contDiffAt_fst)
    (u.sub (contDiffAt_const.mul (imCLM.contDiff.contDiffAt.comp _ contDiffAt_fst)))).prodMk contDiffAt_snd

theorem rank : Rank_Stmt := by
  intro k d D s hs z hz
  by_cases p : 0 < roof z.re
  · have a := positive D hs hz p
    have e : ∀ᶠ y in 𝓝 (takeIn s z), ContDiffAt ℝ ∞ d y := by
      obtain ⟨U,o,j,g⟩ := D.2.1.smooth
      filter_upwards [o.mem_nhds (j (halves hs _ hz).1)] with y t
      exact g.contDiffAt (o.mem_nhds t)
    have c := (takeD p s).continuousAt
    have f := (dDelta _).continuousAt.comp (e.self_of_nhds.continuousAt.comp c)
    have J := (Frontier.RudolphClassical7Fold.inverse hs).1
    constructor
    · filter_upwards [c.eventually e, f.eventually (lt_mem_nhds a),
        (roofC.comp continuous_re).continuousAt.eventually (lt_mem_nhds p)] with w H q r
      exact (foldD q s).1.comp w (H.comp w (takeD r s))
    have A := ((takeD p s).differentiableAt (by simp)).hasFDerivAt
    have B := (e.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have C := ((foldD a s).1.differentiableAt (by simp)).hasFDerivAt
    have G := ((foldD a s).2.differentiableAt (by simp)).hasFDerivAt
    have r : backE s ∘ fold s = id := funext J
    have R := G.comp _ C
    rw [r] at R
    have F := R.unique (hasFDerivAt_id _)
    have j : Function.Injective (fderiv ℝ (fold s) (d (takeIn s z))) :=
      Function.LeftInverse.injective (g := fderiv ℝ (backE s) (fold s (d (takeIn s z))))
        (fun v => DFunLike.congr_fun F v)
    have V : Function.Injective (fderiv ℝ (takeIn s) z) := by
      let t := fun w : ℂ => (fold s (standard w)).1
      have l' : ContDiffAt ℝ ∞ t (takeIn s z) := by
        have a' : 0 < delta (standard (takeIn s z)) := by
          simp [delta,standard,takeIn,roof_pos p]
        exact ((foldD a' s).1.comp _ (contDiffAt_id.prodMk contDiffAt_const)).fst
      have R' := (l'.differentiableAt (by simp)).hasFDerivAt.comp z A
      have r' : t ∘ takeIn s = id := funext fun w =>
        congrArg Prod.fst ((Frontier.RudolphClassical7Fold.inverse hs).2 w)
      rw [r'] at R'
      have F' := R'.unique (hasFDerivAt_id _)
      exact Function.LeftInverse.injective (g := fderiv ℝ t (takeIn s z))
        (fun v => DFunLike.congr_fun F' v)
    have m := (C.comp z (B.comp z A)).fderiv
    change Function.Injective (fderiv ℝ (fold s ∘ d ∘ takeIn s) z)
    rw [m]
    exact j.comp ((D.2.1.immersion _ (halves hs _ hz).1).comp V)
  have q := corner D hs hz.1 p
  refine ⟨(eventually_eventually_nhds.mpr q).mono fun _ r =>
    (contDiffAt_id.prodMk contDiffAt_const).congr_of_eventuallyEq r,?_⟩
  have g := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0:ℂ) z)
  rw [q.fderiv_eq,show fderiv ℝ standard z = _ from g.fderiv]
  intro a b e
  exact congrArg Prod.fst e

theorem matchWall : Seam_Stmt := by
  intro k d D s hs z hz p
  by_cases b : 0 < roof z.re
  · have q : takeIn s z = top z.re := by apply Complex.ext <;> simp [takeIn,top,p]
    have f := D.2.2.2.2 _ b
    rw [← q] at f
    filter_upwards [(takeC s).continuousAt.eventually f,
      (roofC.comp continuous_re).continuousAt.eventually (lt_mem_nhds b)] with w e l
    change 0 < roof w.re at l
    have Y := topcircle l
    have j := (D.1.2 _ Y).2.1 l
    have t := D.1.1.round Y
    have t' := (roofBound (show k (top w.re) ∈ ball4 from le_of_eq t)).2.2.mp t
    rw [abs_of_pos j] at t'
    rw [ite_eq_left l,piece,e]
    change fold s (k (top w.re) + (roof w.re - 2*s*w.im - roof w.re) • ((I,0):E)) = wall k w
    have h (x : E) (a : ℝ) : roofE (x + a • ((I,0):E)) = roofE x := by
      simp [roofE,delta]
    apply Prod.ext
    · apply Complex.ext
      · simp [fold,wall]
      simp only [fold,h,← t',wall]
      simp
      linear_combination w.im*hs
    simp [fold,wall]
  have j : roof z.re < 1/2 := by linarith [le_of_not_gt b]
  filter_upwards [corner D hs hz b,
    (roofC.comp continuous_re).continuousAt.eventually (gt_mem_nhds j)] with w e l
  rw [e]
  split
  · next a =>
    change roof w.re < 1/2 at l
    have f := (D.1.2 _ (topcircle a)).1 (by simpa only [top,abs_of_pos a] using l.le)
    rw [wall,f]
    rfl
  rfl

end Frontier.RudolphClassical7Piece
end

