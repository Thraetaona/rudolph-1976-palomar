module

public import Frontier.RudolphDiskFrame.Statements
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDiskFrame
open Frontier.RudolphSmooth Set Filter Complex
open scoped Topology ContDiff Manifold
noncomputable section

private lemma compact : IsCompact disk2 := by
  simpa [disk2, Metric.closedBall] using isCompact_closedBall (0 : ℂ) 1

private lemma smooth {k d : Loop} (h : Disk k d) {z : ℂ} (hz : z ∈ disk2) :
    ContDiffAt ℝ ∞ (fderiv ℝ d) z := by
  obtain ⟨u,ho,hs,hd⟩ := h.smooth
  exact (hd.contDiffAt (ho.mem_nhds (hs hz))).fderiv_right (by simp)

private lemma left0 {A : ℂ →L[ℝ] E} (hi : Function.Injective A) :
    ∃ B : E →L[ℝ] ℂ, ∀ v, B (A v) = v := by
  obtain ⟨B,hB⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨B.toContinuousLinearMap,fun v => DFunLike.congr_fun hB v⟩

private lemma inv {A : ℂ →L[ℝ] ℂ} (hi : Function.Injective A) : A.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hi rfl).toContinuousLinearEquiv,rfl⟩

theorem left : Left_Stmt := by
  intro k d h
  let D := fderiv ℝ d
  let t := fun z : ℂ => {L : E →L[ℝ] ℂ | z ∈ disk2 → ∀ v, L (D z v) = v}
  have cv : ∀ z, Convex ℝ (t z) := by
    intro z A ha B hb a b _ _ hs hz v
    simp only [add_apply,smul_apply,
      ha hz v,hb hz v,← add_smul,hs,one_smul]
  suffices ∃ L : C^∞⟮𝓘(ℝ,ℂ),ℂ;𝓘(ℝ,E →L[ℝ] ℂ),E →L[ℝ] ℂ⟯, ∀ z, L z ∈ t z by
    obtain ⟨L,hL⟩ := this
    exact ⟨L,contMDiff_iff_contDiff.mp L.contMDiff,fun z hz => hL z hz⟩
  apply exists_contMDiffMap_forall_mem_convex_of_local _ cv
  intro z
  by_cases hz : z ∈ disk2
  · obtain ⟨B,hB⟩ := left0 (h.immersion z hz)
    let A := fun y => B.comp (D y)
    have i : Function.Injective (A z) := by
      intro x y e
      exact (hB x).symm.trans (e.trans (hB y))
    have nh : ∀ᶠ y in 𝓝 z, Function.Injective (A y) :=
      (continuousAt_const.clm_comp (smooth h hz).continuousAt).preimage_mem_nhds
        (ContinuousLinearMap.isOpen_injective.mem_nhds i)
    obtain ⟨u,ho,hs,hd⟩ := h.smooth
    refine ⟨u ∩ {y | Function.Injective (A y)},inter_mem (ho.mem_nhds (hs hz)) nh,
      fun y => (A y).inverse.comp B,contMDiffOn_iff_contDiffOn.mpr ?_,?_⟩
    · intro y hy
      have sd : ContDiffAt ℝ ∞ D y :=
        (hd.contDiffAt (ho.mem_nhds hy.1)).fderiv_right (by simp)
      exact (((inv hy.2).contDiffAt_map_inverse.comp y
        (contDiffAt_const.clm_comp sd)).clm_comp contDiffAt_const).contDiffWithinAt
    · intro y hy _ v
      exact (inv hy.2).inverse_apply_eq.mpr rfl
  · exact ⟨disk2ᶜ,compact.isClosed.isOpen_compl.mem_nhds hz,fun _ => 0,
      contMDiffOn_const,fun _ hy hn => (hy hn).elim⟩
private lemma lin {L : ℂ →L[ℝ] E} (hi : Function.Injective L) :
    ∃ B : ℂ →L[ℝ] E, Function.Injective (fun p : E => L p.1 + B p.2) := by
  let A := L.toLinearMap
  obtain ⟨V,hV⟩ := A.range.exists_isCompl
  let J := A.range.prodEquivOfIsCompl V hV
  let M := LinearEquiv.ofInjective A hi
  have eq := J.finrank_eq
  rw [Module.finrank_prod, ← M.finrank_eq, Module.finrank_prod (M := ℂ) (M' := ℂ)] at eq
  let N := LinearEquiv.ofFinrankEq ℂ V (Nat.add_left_cancel eq.symm)
  let B := V.subtype.comp N.toLinearMap
  refine ⟨B.toContinuousLinearMap, ?_⟩
  exact ((M.prodCongr N).trans J).injective

private def transverse (D B : ℂ →L[ℝ] E) : Prop :=
  Function.Injective (fun p : E => D p.1 + B p.2)

private def project (D : ℂ →L[ℝ] E) (L : E →L[ℝ] ℂ) (B : ℂ →L[ℝ] E) : ℂ →L[ℝ] E :=
  B - D.comp (L.comp B)

private lemma proj_good {D B : ℂ →L[ℝ] E} {L : E →L[ℝ] ℂ}
    (hl : ∀ v, L (D v) = v) (h : transverse D B) :
    transverse D (project D L B) ∧ ∀ v, L (project D L B v) = 0 := by
  constructor
  · intro x y e
    change D x.1 + (B x.2 - D (L (B x.2))) = D y.1 + (B y.2 - D (L (B y.2))) at e
    have he : (x.1 - L (B x.2),x.2) = (y.1 - L (B y.2),y.2) := by
      apply h
      dsimp only
      rw [map_sub,map_sub]
      abel_nf at e ⊢
      exact e
    have e₂ : x.2 = y.2 := by have q := congrArg Prod.snd he; exact q
    have e₁ : x.1 - L (B x.2) = y.1 - L (B y.2) := congrArg Prod.fst he
    rw [e₂] at e₁
    exact Prod.ext (sub_left_inj.mp e₁) e₂
  · intro v
    change L (B v - D (L (B v))) = 0
    rw [map_sub,hl,sub_self]

private lemma step {D D' B : ℂ →L[ℝ] E} {L : E →L[ℝ] ℂ}
    (ht : transverse D B) (zero : ∀ v, L (B v) = 0)
    (hi : Function.Injective (L.comp D')) : transverse D' B := by
  intro x y e
  change D' x.1 + B x.2 = D' y.1 + B y.2 at e
  have e₁ : x.1 = y.1 := by
    apply hi
    have e' := congrArg L e
    rwa [map_add,map_add,zero,zero,add_zero,add_zero] at e'
  apply ht
  dsimp only
  rw [e₁] at e ⊢
  rw [add_left_cancel e]

private lemma inside {z : ℂ} (hz : z ∈ disk2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t • z ∈ disk2 := by
  change ‖t • z‖ ≤ 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right ht.1 hz).trans ht.2

/-- Compact uniformity along all radial segments. -/
private lemma uniform {k d : Loop} (h : Disk k d)
    {L : ℂ → E →L[ℝ] ℂ} (ls : ContDiff ℝ ∞ L)
    (hl : ∀ z ∈ disk2, ∀ v, L z (fderiv ℝ d z v) = v) :
    ∃ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ disk2, Function.Injective
      ((L (t • z)).comp (fderiv ℝ d ((t + 1/(n+1:ℝ)) • z))) := by
  have hh : ∀ᶠ a : ℝ in 𝓝 0, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ disk2,
      Function.Injective ((L (p.1 • p.2)).comp (fderiv ℝ d ((p.1+a) • p.2))) := by
    apply (isCompact_Icc.prod compact).eventually_forall_of_forall_eventually
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have h0 := inside hz ht
    have a : Continuous (fun q : ℝ × ℝ × ℂ => q.2.1 • q.2.2) := by fun_prop
    have b : Continuous (fun q : ℝ × ℝ × ℂ => (q.2.1+q.1) • q.2.2) := by fun_prop
    have c := (ls.continuous.comp a).continuousAt.clm_comp
      ((smooth h h0).continuousAt.comp_of_eq (b.continuousAt (x := (0,t,z))) (by simp))
    refine c.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    change Function.Injective ((L (t • z)).comp (fderiv ℝ d ((t+0) • z)))
    rw [add_zero]
    intro u v e
    exact (hl _ h0 u).symm.trans (e.trans (hl _ h0 v))
  obtain ⟨δ,δp,δh⟩ := Metric.eventually_nhds_iff.mp hh
  obtain ⟨n,nn⟩ := exists_nat_one_div_lt δp
  have near : dist (1/(n+1:ℝ)) 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    exact nn
  exact ⟨n,fun t ht z hz => δh near (t,z) ⟨ht,hz⟩⟩

theorem frame : Frame_Stmt := by
  intro k d h
  obtain ⟨L,ls,hl⟩ := left k d h
  obtain ⟨n,hn⟩ := uniform h ls hl
  let D := fderiv ℝ d
  let t := fun i : ℕ => (i:ℝ) / (n+1:ℝ)
  have bound (i : ℕ) (hi : i ≤ n+1) : t i ∈ Icc (0:ℝ) 1 := by
    refine ⟨by dsimp only [t]; positivity,(div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast hi
  have walk (i : ℕ) (hi : i ≤ n+1) :
      ∃ B : ℂ → ℂ →L[ℝ] E, ∀ z ∈ disk2, ContDiffAt ℝ ∞ B z ∧
      transverse (D (t i • z)) (B z) ∧ ∀ v, L (t i • z) (B z v) = 0 := by
    induction i with
    | zero =>
      have zero : (0:ℂ) ∈ disk2 := by simp [disk2]
      obtain ⟨B,hB⟩ := lin (h.immersion _ zero)
      refine ⟨fun _ => project (D 0) (L 0) B,fun z _ => ⟨contDiffAt_const,?_⟩⟩
      rw [show t 0 = 0 by simp [t],zero_smul]
      exact proj_good (hl _ zero) hB
    | succ i ih =>
      obtain ⟨B,hB⟩ := ih ((Nat.le_succ i).trans hi)
      let f := fun z : ℂ => t (i+1) • z
      refine ⟨fun z => project (D (f z)) (L (f z)) (B z),?_⟩
      intro z hz
      obtain ⟨bs,bt,bz⟩ := hB z hz
      have fv := inside hz (bound _ hi)
      have fs : ContDiffAt ℝ ∞ f z := by unfold f; fun_prop
      constructor
      · exact bs.sub (((smooth h fv).comp z fs).clm_comp
          ((ls.contDiffAt.comp z fs).clm_comp bs))
      · have eq : t i + 1/(n+1:ℝ) = t (i+1) := by simp [t,add_div]
        have hi' := hn (t i) (bound i ((Nat.le_succ i).trans hi)) z hz
        rw [eq] at hi'
        exact proj_good (hl _ fv) (step bt bz hi')
  obtain ⟨B,hB⟩ := walk (n+1) le_rfl
  have eq : t (n+1) = 1 := by
    dsimp only [t]
    rw [Nat.cast_add,Nat.cast_one,div_self (by positivity)]
  refine ⟨B,fun z hz => ⟨(hB z hz).1,?_⟩⟩
  have out := (hB z hz).2.1
  rw [eq,one_smul] at out
  exact out

end
end Frontier.RudolphDiskFrame
