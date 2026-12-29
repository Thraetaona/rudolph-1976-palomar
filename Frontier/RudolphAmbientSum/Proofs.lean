module

public import Frontier.RudolphAmbientSum.Statements
public import Mathlib.Analysis.Calculus.Deriv.Linear

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphAmbientSum

open Frontier.RudolphAmbientBoost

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

theorem same_tangent : Tangent_Stmt := by
  intro a b z hz ha hb eq
  let f := fun t : ℝ => wheel t*z
  have e : f 0 = z := by simp [f,wheel]
  have d : HasDerivAt f (I*z) 0 := by
    simpa [wheel] using! (wheel_deriv 0).mul_const z
  have da := ((show DifferentiableAt ℝ a (f 0) from e.symm ▸ ha).hasFDerivAt).comp_hasDerivAt 0 d
  have db := ((show DifferentiableAt ℝ b (f 0) from e.symm ▸ hb).hasFDerivAt).comp_hasDerivAt 0 d
  have q : a ∘ f =ᶠ[𝓝 0] b ∘ f := by
    rw [← e] at eq
    filter_upwards [d.continuousAt.eventually eq] with t ht
    exact ht (turn (unit_w t) hz)
  have r := da.unique (db.congr_of_eventuallyEq q)
  rw [e] at r
  exact r

private lemma deriv {k : Loop} {z : ℂ} (h : Knot k) (hz : z ∈ circle1) :
    DifferentiableAt ℝ k z := by
  obtain ⟨_,op,sub,d⟩ := h.smooth
  exact (d.contDiffAt (op.mem_nhds (sub hz))).differentiableAt (by simp)

private def spin (k : Loop) (x : ℂ) (z : ℂ) := x • k (x*z)

private lemma spun {k : Loop} (hk : Knot k) {x : ℂ} (hx : x ∈ circle1) :
    Knot (spin k x) := by
  have nx : ‖x‖ = 1 := hx
  have xn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [nx]; exact one_ne_zero)
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨U,op,sub,s⟩ := hk.smooth
    let f := fun z : ℂ => x*z
    have c : ContDiff ℝ ∞ f := contDiff_const.mul contDiff_id
    exact ⟨f ⁻¹' U,op.preimage c.continuous,fun _ m => sub (turn hx m),
      (show ContDiffOn ℝ ∞ (fun _ : ℂ => x) (f ⁻¹' U) from contDiffOn_const).smul (s.comp c.contDiffOn (fun _ h => h))⟩
  · intro z hz
    have r := hk.round (turn hx hz)
    simpa [spin,sphere3,radiusSq,normSq_eq_norm_sq,norm_mul,nx] using r
  · intro z hz w hw e
    exact mul_left_cancel₀ xn (hk.injective (turn hx hz) (turn hx hw)
      (smul_right_injective E xn e))
  · intro z hz
    have d := ((deriv hk (turn hx hz)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_mul x)).const_smul x
    unfold tangent
    rw [show fderiv ℝ (spin k x) z = _ from d.fderiv]
    change x • fderiv ℝ k (x*z) (x*(I*z)) ≠ 0
    rw [mul_left_comm]
    exact smul_ne_zero xn (hk.regular _ (turn hx hz))

private lemma rotate {k : Loop} (hk : Knot k) : Track k (spin k (-1)) := by
  let θ := fun t => wheel (Real.pi*t)
  have s : ContDiff ℝ ∞ θ := wheel_smooth.comp (contDiff_const.mul contDiff_id)
  have m (t) : θ t ∈ circle1 := unit_w _
  let g := fun p : ℝ × ℂ => θ p.1 * p.2
  have gs : ContDiff ℝ ∞ g := (s.comp contDiff_fst).mul contDiff_snd
  obtain ⟨U,op,sub,d⟩ := hk.smooth
  refine ⟨fun p => spin k (θ p.1) p.2,
    ⟨g ⁻¹' U,op.preimage gs.continuous,fun _ h => sub (turn (m _) h.2),
      (s.comp contDiff_fst).contDiffOn.smul (d.comp gs.contDiffOn (fun _ h => h))⟩,
    fun t _ => spun hk (m t),?_,?_⟩
  · intro z _
    simp [spin,θ,wheel]
  · intro z _
    simp [θ,wheel,Circle.coe_exp,Complex.exp_pi_mul_I]

theorem lower (k : Loop) (hk : Knot k) : ∃ b, Lower b ∧ Isotopic k b := by
  obtain ⟨a,⟨ha,ab,r,rp,ap⟩,i⟩ := upper k hk
  have q := rotate ha
  have c : (-1:ℂ) ∈ circle1 := by simp [circle1]
  refine ⟨spin a (-1),⟨spun ha c,?_,r,rp,?_⟩,.trans _ _ _ i (.rel _ _ q)⟩
  · intro z hz neg
    have p := ab _ (turn c hz) (by simp [neg])
    simpa [spin] using p
  · intro z hz neg
    have p := ap _ (turn c hz) (by simp; linarith)
    unfold spin
    rw [p]
    simp [standard]

theorem splice {a b : Loop} (ha : Upper a) (hb : Lower b) : ∃ k, Splice a b k := by
  obtain ⟨ka,aa,r,rp,au⟩ := ha
  obtain ⟨kb,bb,s,sp,bl⟩ := hb
  obtain ⟨β,bs,_,sup,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_Ioi (a := (0:ℝ))) (isClosed_Ici (a := r)) (Ici_subset_Ioi.mpr rp)
  let c := fun z : ℂ => β z.im • a z + (1-β z.im) • b z
  have low (z) (h : z.im ≤ 0) : c z = b z := by
    have z0 : β z.im = 0 := by
      by_contra bad
      have u : z.im ∈ Function.support β := bad
      rw [sup] at u
      exact h.not_gt u
    simp [c,z0]
  have up (z) (hz : z ∈ circle1) (h : 0 ≤ z.im) : c z = a z := by
    rcases lt_or_ge z.im r with u|u
    · have e := (bl _ hz (by linarith)).trans (au _ hz u).symm
      unfold c
      rw [e,← add_smul,add_sub_cancel,one_smul]
    · simp [c,(one _).mp u]
  have smooth : SmoothNear circle1 c := by
    obtain ⟨U,uo,us,um⟩ := ka.smooth
    obtain ⟨V,vo,vs,vm⟩ := kb.smooth
    have s := (bs.comp imCLM.contDiff).contDiffOn (s := U ∩ V)
    exact ⟨U ∩ V,uo.inter vo,subset_inter us vs,
      (s.smul (um.mono inter_subset_left)).add
        ((contDiffOn_const.sub s).smul (vm.mono inter_subset_right))⟩
  have cross (z) (hz : z ∈ circle1) (hp : 0 < z.im) (w) (hw : w ∈ circle1) (hn : w.im ≤ 0) :
      c z ≠ c w := by
    rw [up _ hz hp.le,low _ hn]
    intro eq
    have pos := aa _ hz hp
    rw [eq] at pos
    rcases hn.eq_or_lt with e|e
    · rw [bl _ hw (by linarith)] at pos
      exact hn.not_gt pos
    · exact (bb _ hw e).not_gt pos
  have regular (z) (hz : z ∈ circle1) : tangent c z ≠ 0 := by
    obtain ⟨_,op,sub,d⟩ := smooth
    have dc := (d.contDiffAt (op.mem_nhds (sub hz))).differentiableAt (by simp)
    by_cases p : 0 < z.im
    · have q : ∀ᶠ w in 𝓝 z, w ∈ circle1 → c w = a w := by
        filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds p)] with w e h
        exact up _ h e.le
      rw [same_tangent _ _ _ hz dc (deriv ka hz) q]
      exact ka.regular _ hz
    · have bound : z.im < r := lt_of_le_of_lt (le_of_not_gt p) rp
      have q : ∀ᶠ w in 𝓝 z, w ∈ circle1 → c w = b w := by
        filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds bound)] with w e h
        rcases le_total w.im 0 with neg|pos
        · exact low _ neg
        · rw [up _ h pos,au _ h e,bl _ h (by linarith)]
      rw [same_tangent _ _ _ hz dc (deriv kb hz) q]
      exact kb.regular _ hz
  refine ⟨c,ka,kb,⟨smooth,?_,?_,regular⟩,fun _ hz hp => ⟨bl _ hz (by linarith),up _ hz hp⟩,
    fun _ hz hn => ⟨au _ hz (by linarith),low _ hn⟩,aa,bb⟩
  · intro z hz
    rcases le_total z.im 0 with hn|hp
    · rw [low _ hn]; exact kb.round hz
    · rw [up _ hz hp]; exact ka.round hz
  · intro z hz w hw q
    rcases lt_or_ge 0 z.im with p|p <;> rcases lt_or_ge 0 w.im with r|r
    · rw [up _ hz p.le,up _ hw r.le] at q
      exact ka.injective hz hw q
    · exact (cross _ hz p _ hw r q).elim
    · exact (cross _ hw r _ hz p q.symm).elim
    · rw [low _ p,low _ r] at q
      exact kb.injective hz hw q

theorem position : Position_Stmt := by
  intro a b ha hb
  obtain ⟨x,hx,ix⟩ := upper a ha
  obtain ⟨y,hy,iy⟩ := lower b hb
  obtain ⟨k,s⟩ := splice hx hy
  exact ⟨x,y,k,hx,hy,ix,iy,s⟩

private lemma standard_knot : Knot standard := by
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

theorem result {T : Tree} {k} (h : Realized T k) : Knot k := by
  cases T with
  | nil => exact h.1
  | leaf => exact h.2.1
  | join => obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := h; exact r

theorem change {T : Tree} {k l} (h : Realized T k) (hl : Knot l) (e : Isotopic k l) :
    Realized T l := by
  cases T with
  | nil => exact ⟨hl,.trans _ _ _ h.2 e⟩
  | leaf => exact ⟨h.1,hl,.trans _ _ _ h.2.2 e⟩
  | join =>
    obtain ⟨a,b,c,i,j,x,y,g,_,u⟩ := h
    exact ⟨a,b,c,i,j,x,y,g,hl,.trans _ _ _ u e⟩

theorem hasSum {T : Tree} {k} (h : Realized T k) : HasSum (leaves T) k := by
  induction T generalizing k with
  | nil => exact .nil _ h.1 h.2
  | leaf => exact .one _ _ h.1 h.2.1 h.2.2
  | join _ _ a b =>
    obtain ⟨x,y,c,i,j,_,_,g,m,e⟩ := h
    exact .join (a i) (b j) g m e

theorem trees : Trees_Stmt := by
  intro T all
  suffices ∃ k, Realized T k by
    obtain ⟨k,r⟩ := this
    exact ⟨k,r,hasSum r⟩
  induction T with
  | nil => exact ⟨standard,standard_knot,.refl _⟩
  | leaf k =>
    have a := all k (by simp [leaves])
    exact ⟨k,a,a,.refl _⟩
  | join l r i j =>
    obtain ⟨a,u⟩ := i (fun _ h => all _ (List.mem_append_left _ h))
    obtain ⟨b,v⟩ := j (fun _ h => all _ (List.mem_append_right _ h))
    obtain ⟨x,y,k,p,q,c,d,e⟩ := position _ _ (result u) (result v)
    exact ⟨k,x,y,k,change u p.1 c,change v q.1 d,p,q,e,e.result,.refl _⟩

theorem sums (l : List Loop) (all : ∀ k ∈ l, Knot k) : ∃ k, HasSum l k := by
  have ex (xs : List Loop) : ∃ T, leaves T = xs := by
    induction xs with
    | nil => exact ⟨.nil,rfl⟩
    | cons x _ ih =>
      obtain ⟨T,rfl⟩ := ih
      exact ⟨.join (.leaf x) T,rfl⟩
  obtain ⟨T,rfl⟩ := ex l
  obtain ⟨k,_,r⟩ := trees T all
  exact ⟨k,r⟩

theorem signed : Signed_Stmt := by
  intro n m K hk idx pos
  apply sums
  intro k h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
  unfold occurrence
  split
  · exact hk _
  · exact inverse_laws.2.1 _ (hk _)

end Frontier.RudolphAmbientSum
end
