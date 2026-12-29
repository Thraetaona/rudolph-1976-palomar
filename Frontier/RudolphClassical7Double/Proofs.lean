module

public import Frontier.RudolphClassical7Double.Statements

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
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Corner Frontier.RudolphClassical7Triple Frontier.RudolphClassical7Mirror Frontier.RudolphClassical7Dome Frontier.RudolphClassical6Shell
namespace Frontier.RudolphClassical7Double

variable {k : Loop}

theorem bound {z : ℂ} (h : z ∈ disk2) : z.re^2 + z.im^2 ≤ 1 := by
  have p : ‖z‖ ≤ 1 := h
  rw [pow_two,pow_two,← normSq_apply,normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

theorem equator {z : ℂ} (h : z ∈ disk2) (e : ¬ 0 < roof z.re) :
    z.im = 0 ∧ normSq z = 1 ∧ roof z.re = 0 := by
  have q : 1-z.re^2 ≤ 0 := le_of_not_gt fun l => e (Real.sqrt_pos.mpr l)
  rw [normSq_apply]
  exact ⟨by nlinarith [bound h],by nlinarith [bound h,sq_nonneg z.im],
    le_antisymm (le_of_not_gt e) (Real.sqrt_nonneg _)⟩

theorem proper (h : Upper k) {z} (d : z ∈ disk2) :
    spanDisk k z ∈ ball4 ∧ (spanDisk k z ∈ sphere3 ↔ z ∈ circle1) := by
  have a : ‖z‖ ≤ 1 := d
  change radiusSq (spanDisk k z) ≤ 1 ∧ (radiusSq (spanDisk k z) = 1 ↔ ‖z‖ = 1)
  by_cases p : 0 < roof z.re
  · rw [(projection h z p).2.2]
    have b : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
    have l := sq_pos_of_pos (speed h p)
    refine ⟨add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b) l.le),?_⟩
    constructor
    · intro r
      have e := (mul_eq_zero.mp (add_eq_left.mp r)).resolve_right l.ne'
      nlinarith [norm_nonneg z]
    intro r
    simp [r]
  obtain ⟨_,u,_⟩ := equator d p
  have r : ‖z‖ = 1 := by rw [normSq_eq_norm_sq] at u; nlinarith [norm_nonneg z]
  simp [spanDisk,p,radiusSq,standard,u,r]

theorem embed (h : Upper k) : InjOn (spanDisk k) disk2 := by
  obtain ⟨r,s,f⟩ := read _ h.1
  have sep {z} (hz : z ∈ disk2) (p : ¬ 0 < roof z.re) :
      delta (spanDisk k z) = 0 := by
    obtain ⟨e,u,_⟩ := equator hz p
    simp [delta,spanDisk,p,standard]
    rw [normSq_apply,e] at u
    nlinarith
  intro z hz y hy e
  rcases lt_or_ge 0 (roof z.re) with a|a <;> rcases lt_or_ge 0 (roof y.re) with b|b
  · have c := (back h s f z a).1.self_of_nhds.2
    rw [e,(back h s f y b).1.self_of_nhds.2] at c
    exact c.symm
  · have c := (projection h z a).2.1
    rw [e,sep hy b.not_gt] at c
    exact (lt_irrefl _ c).elim
  · have c := (projection h y b).2.1
    rw [← e,sep hz a.not_gt] at c
    exact (lt_irrefl _ c).elim
  simp only [spanDisk,ite_eq_right a.not_gt,ite_eq_right b.not_gt] at e
  exact congrArg Prod.fst e

theorem rank (h : Upper k) (z : ℂ) :
    (∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (spanDisk k) y) ∧
    Function.Injective (fderiv ℝ (spanDisk k) z) := by
  by_cases p : 0 < roof z.re
  · obtain ⟨r,s,f⟩ := read _ h.1
    obtain ⟨e,d⟩ := back h s f z p
    have a := (d.differentiableAt (by simp)).hasFDerivAt.comp z
      (e.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have eq : decode r ∘ spanDisk k =ᶠ[𝓝 z] id := e.mono fun _ b => b.2
    have g := a.unique ((hasFDerivAt_id z).congr_of_eventuallyEq eq)
    exact ⟨e.mono fun _ b => b.1,Function.LeftInverse.injective
      (g := fderiv ℝ (decode r) (spanDisk k z)) (fun v => DFunLike.congr_fun g v)⟩
  have q := ends h z (le_antisymm (le_of_not_gt p) (Real.sqrt_nonneg _))
  refine ⟨(eventually_eventually_nhds.mpr q).mono fun _ r =>
    (contDiffAt_id.prodMk contDiffAt_const).congr_of_eventuallyEq r,?_⟩
  have g := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0:ℂ) z)
  rw [q.fderiv_eq,show fderiv ℝ standard z = _ from g.fderiv]
  intro a b e
  have l := congrArg Prod.fst e
  exact l

theorem rim (h : Upper k) : EqOn (spanDisk k) (doubled k) circle1 := by
  intro z hz
  have q : normSq z = 1 := by rw [normSq_eq_norm_sq,show ‖z‖ = 1 from hz,one_pow]
  have b : roof z.re = |z.im| := by
    rw [normSq_apply] at q
    rw [roof,show 1-z.re^2 = z.im^2 by nlinarith,Real.sqrt_sq_eq_abs]
  have f := (half h).2
  change spanDisk k z = sumLoop k (echo k) z
  rcases lt_trichotomy z.im 0 with l|e|l
  · rw [(f.lower z hz l.le).2,spanDisk,ite_eq_left (by rw [b]; exact abs_pos.mpr l.ne)]
    rw [abs_of_neg l] at b
    have t : top z.re = conj z := by apply Complex.ext <;> simp [top,b]
    have n := l.ne
    rw [raw,heightK,t,b,echo]
    apply Prod.ext
    · apply Complex.ext
      · simp
      change z.im * ((k (conj z)).1.im / -z.im) = -(k (conj z)).1.im
      field_simp
    rfl
  · rw [(f.lower z hz e.le).2,(f.upper z hz e.ge).1,spanDisk,b,e,abs_zero]
    simp
  rw [(f.upper z hz l.le).2,spanDisk,ite_eq_left (by rw [b]; exact abs_pos.mpr l.ne')]
  rw [abs_of_pos l] at b
  have t : top z.re = z := by apply Complex.ext <;> simp [top,b]
  rw [raw,heightK,t,b,mul_div_cancel₀ _ l.ne']

theorem disk : Disk_Stmt := by
  intro k h
  refine ⟨⟨univ,isOpen_univ,subset_univ _,fun x _ => (rank h x).1.self_of_nhds.contDiffWithinAt⟩,
    embed h,fun z _ => (rank h z).2,fun _ hz => (proper h hz).1,fun _ hz => (proper h hz).2,
    EqOn.image_eq (rim h)⟩

theorem doubled_slice : Double_Stmt := by
  intro a b c S i
  obtain ⟨x,X,j⟩ := upper a S.1
  have A := actual (half X).2
  have t : Isotopic b (echo x) :=
    .trans _ _ _ (.symm _ _ i) (.trans _ _ _ (inverse_laws.2.2.2 _ _ j)
      (.rel _ _ (rotateBoth X.1).2))
  have E := laws.2.2.2 S A j t
  have u := Frontier.RudolphClassical6Shell.transport _ _ S.2.2.1 A.2.2.1
    ((Frontier.RudolphAmbientOriented.sphere_iff _ _ S.2.2.1 A.2.2.1).mp E)
  have f := u.mpr ((criterion _ A.2.2.1).mp ⟨_,disk X⟩)
  exact ⟨(criterion _ S.2.2.1).mpr f,f⟩

theorem zeroSum : Sum_Stmt := by
  intro k h
  obtain ⟨c,S⟩ := laws.1 h (inverse_laws.2.1 _ h)
  exact ⟨c,S,(doubled_slice S (.refl _)).2⟩

end Frontier.RudolphClassical7Double
end

