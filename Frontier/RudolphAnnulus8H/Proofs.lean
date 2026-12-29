module

public import Frontier.RudolphAnnulus8H.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion
  Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust
  Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid
  Frontier.RudolphClassical7Wide Frontier.RudolphClassical7Widen
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F Frontier.RudolphAnnulus8G
namespace Frontier.RudolphAnnulus8H

variable {a k l : Loop} {r t : ℝ} {w : ℂ}

theorem scaled (z : ℂ) (t : ℝ) : t • standard z = standard (t • z) :=
  Prod.ext rfl (smul_zero _)

theorem radiusStd (z : ℂ) : radiusSq (standard z) = ‖z‖^2 := by
  simp [standard,radiusSq,normSq_eq_norm_sq]

theorem compactArc (r : ℝ) : IsCompact (arc r) :=
  isCompact_Icc.image (by unfold standard ray;fun_prop)

theorem compactRing (r : ℝ) : IsCompact (annulus r) := by
  have d : IsCompact disk2 := by
    simpa [disk2,Metric.closedBall] using isCompact_closedBall (0:ℂ) 1
  exact d.inter_left (isClosed_le continuous_const continuous_norm)

theorem arcInjective (H : Direct k l r a) (w : ℂ) : InjOn (tunnel a w) (arc r) := by
  rintro _ ⟨s,h,rfl⟩ _ ⟨t,j,rfl⟩ e
  rw [central,central] at e
  exact congrArg standard (H.1.inj (rayMem H.1.range.1 h) (rayMem H.1.range.1 j) e)

theorem germ (p : 0 < t) (K : Upper k) (g : Straight a k t) :
    a =ᶠ[𝓝 (ray t)] standard := by
  obtain ⟨e,j,h⟩ := K.2.2
  have n : ray t ≠ 0 := norm_pos_iff.mp (by rw [rayNorm p];exact p)
  have u : (dir (ray t)).im < e := by
    rw [ray,dirScale p,dc (show -I ∈ circle1 by simp [circle1])]
    simp;linarith
  filter_upwards [g _ (rayNorm p),
    ((continuous_im.continuousAt.comp (ddir n).continuousAt).eventually (gt_mem_nhds u)),eventually_ne_nhds n] with y q v m
  rw [q,cone,h _ (dmem m) v]
  exact coneStd _ m

def good (a : Loop) (r : ℝ) (F : E → E) (x : E) :=
  (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y) ∧ Function.Injective (fderiv ℝ F x) ∧ Pass F r x ∧
    (∀ z ∈ annulus r, F x = a z → x = standard z) ∧
    (radiusSq x = r^2 ∨ radiusSq x = 1 → F x = x)

theorem keep (K : Upper k) (L : Upper l) (H : Both k l r a) (n : w ≠ 0)
    (j : t ∈ Icc r 1) (s : ContDiffAt ℝ ∞ (tunnel a w) (standard (ray t))) :
    ∀ᶠ y in 𝓝 (standard (ray t)), Pass (tunnel a w) r y ∧
      (radiusSq y = r^2 ∨ radiusSq y = 1 → tunnel a w y = y) := by
  have p := H.1.1.range.1
  rcases lt_or_eq_of_le j.1 with u|u
  · rcases lt_or_eq_of_le j.2 with v|v
    · have m := rayMem p j
      have h := rayNorm (p.trans u)
      have l₁ : r^2 < radiusSq (tunnel a w (standard (ray t))) := by
        rw [central];exact H.1.1.lower _ m (u.trans_eq h.symm)
      have l₂ : radiusSq (tunnel a w (standard (ray t))) < 1 := by
        rw [central];exact H.1.1.upper _ m (h.trans_lt v)
      have e : radiusSq (standard (ray t)) = t^2 := by rw [radiusStd,h]
      have c := rsmooth.continuous.continuousAt.comp s.continuousAt
      filter_upwards [c.eventually (lt_mem_nhds l₁),c.eventually (gt_mem_nhds l₂),
        rsmooth.continuous.continuousAt.eventually_ne
          (show radiusSq (standard (ray t)) ≠ r^2 by nlinarith),
        rsmooth.continuous.continuousAt.eventually_ne
          (show radiusSq (standard (ray t)) ≠ 1 by nlinarith)] with y d b g f
      exact ⟨.inr ⟨d,b⟩,fun h' => (h'.elim g f).elim⟩
    subst t
    exact (Frontier.RudolphAnnulus8G.idle n (germ zero_lt_one K H.2.1)).mono fun _ e =>
      ⟨.inl e,fun _ => e⟩
  subst t
  exact (Frontier.RudolphAnnulus8G.idle n (germ p L H.2.2)).mono fun _ e =>
    ⟨.inl e,fun _ => e⟩

theorem room : Room_Stmt := by
  intro k l r a K L H
  obtain ⟨w,n,T⟩ := framed H.1
  let F := tunnel a w
  obtain ⟨e,d,h,_,_⟩ := chart rfl (compactArc r) (arcInjective H.1 w) T
  have inj : InjOn F e.source := by rw [← show (⇑e) = F from h]; exact e.injOn
  have N {x} (hx : x ∈ arc r) :
      ∀ᶠ y in 𝓝 x, ∀ z ∈ annulus r, F y = a z → y = standard z := by
    apply (compactRing r).eventually_forall_of_forall_eventually
    intro z hz
    by_cases b : F x = a z
    · have eq : x = standard z := by
        obtain ⟨t,j,rfl⟩ := hx
        change tunnel a w _ = _ at b
        rw [central] at b
        exact congrArg standard (H.1.1.inj (rayMem H.1.1.range.1 j) hz b)
      have u : standard z ∈ e.source := eq ▸ d hx
      have c : ContinuousAt (fun p : E × ℂ => standard p.2) (x,z) := by unfold standard;fun_prop
      filter_upwards [continuousAt_fst.eventually (e.open_source.mem_nhds (d hx)),
        c.eventually (e.open_source.mem_nhds u)] with y i j
      exact fun q => inj i j (q.trans (central a w _).symm)
    have l₁ : ContinuousAt (fun p : E × ℂ => F p.1) (x,z) :=
      ((T x hx).1.self_of_nhds.continuousAt.comp_of_eq continuousAt_fst rfl)
    have l₂ : ContinuousAt (fun p : E × ℂ => a p.2) (x,z) :=
      ((localD H.1.1.smooth hz).self_of_nhds.continuousAt.comp_of_eq continuousAt_snd rfl)
    filter_upwards [(l₁.sub l₂).eventually_ne (sub_ne_zero.mpr b)] with p u
    exact fun b' => (u (sub_eq_zero.mpr b')).elim
  refine ⟨F,e.source ∩ interior {x | good a r F x},e.open_source.inter isOpen_interior,
    ?_,central a w,inj.mono inter_subset_left,fun x q => (show x ∈ {y | good a r F y} from interior_subset q.2)⟩
  intro x hx
  refine ⟨d hx,mem_interior_iff_mem_nhds.mpr ?_⟩
  obtain ⟨s,i⟩ := T x hx
  have j := N hx
  obtain ⟨t,ht,rfl⟩ := hx
  filter_upwards [eventually_eventually_nhds.mpr s,
    ((s.self_of_nhds.continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds i)),j,keep K L H n ht s.self_of_nhds]
    with y o m v b
  exact ⟨o,m,b.1,v,b.2⟩

theorem uniform : Uniform_Stmt := by
  intro r U op sub
  have e : ∀ᶠ x in 𝓝 (standard (-I)), ∀ t ∈ Icc r 1, t • x ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t h
    have c : Continuous (fun p : E × ℝ => p.2 • p.1) := by fun_prop
    exact c.continuousAt.eventually (op.mem_nhds (sub ⟨t,h,(scaled _ _).symm⟩))
  exact ⟨_,e,fun _ h => h⟩

end Frontier.RudolphAnnulus8H
end
