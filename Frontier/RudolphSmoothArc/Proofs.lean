module

public import Frontier.RudolphSmoothArc.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Frontier.RudolphSmoothDetour Frontier.RudolphSmoothIdentify Frontier.RudolphSmoothUnitary
namespace Frontier.RudolphSmoothArc

private lemma antipodes (g : Circle → ℝ) (c : Continuous g) : ∃ z, g (-z) = g z := by
  let b := fun z => g (-z) - g z
  have bc : Continuous b := (c.comp continuous_neg).sub c
  have v : b (-1) = -b 1 := by simp [b]
  have mem : (0:ℝ) ∈ b '' univ := by
    rcases le_total 0 (b 1) with h|h
    · exact isPreconnected_univ.intermediate_value (mem_univ (-1)) (mem_univ 1) bc.continuousOn
        ⟨by rw [v]; exact neg_nonpos.mpr h,h⟩
    · exact isPreconnected_univ.intermediate_value (mem_univ 1) (mem_univ (-1)) bc.continuousOn
        ⟨h,by rw [v]; exact neg_nonneg.mpr h⟩
  obtain ⟨z,_,eq⟩ := mem
  exact ⟨z,sub_eq_zero.mp eq⟩

private lemma onto_circle (c : Circle → Circle) (h : Continuous c) (hi : Function.Injective c) :
    Function.Surjective c := by
  intro w
  by_contra bad
  let g := fun z => -(c z / w)
  have gc : Continuous g := by unfold g; fun_prop
  have arg' (z) : (g z : ℂ) ∈ slitPlane := by
    refine mem_slitPlane_iff_arg.mpr ⟨fun eq => ?_,Circle.coe_ne_zero _⟩
    have e : g z = -1 := Circle.arg_eq_arg.mp (by rw [eq]; simp)
    exact bad ⟨z,div_eq_one.mp (neg_injective e)⟩
  have ac : Continuous (fun z => arg (g z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (continuousAt_arg (arg' z)).comp_of_eq (continuous_subtype_val.comp gc).continuousAt rfl
  obtain ⟨x,hx⟩ := antipodes _ ac
  have e : g (-x) = g x := Circle.arg_eq_arg.mp hx
  exact Circle.neg_ne_self x (hi (div_left_inj.mp (neg_injective e)))

private lemma knot_cont {k : Loop} (hk : Knot k) : Continuous (fun z : Circle => k z) := by
  obtain ⟨_,o,s,c⟩ := hk.smooth
  exact continuous_iff_continuousAt.mpr fun z =>
    (c.continuousOn.continuousAt (o.mem_nhds (s (Circle.norm_coe z)))).comp
      continuous_subtype_val.continuousAt

theorem nested : Nested_Stmt := by
  intro k l hk hl sub
  have each : ∀ z : Circle, ∃ w : Circle, k z = l w := by
    intro z
    obtain ⟨w,hw,e⟩ := sub (mem_image_of_mem k (show (z:ℂ) ∈ circle1 from Circle.norm_coe _))
    exact ⟨⟨w,by simpa [Submonoid.unitSphere,Metric.mem_sphere] using (show ‖w‖ = 1 from hw)⟩,
      e.symm⟩
  choose c eq using each
  have li : IsEmbedding (fun w : Circle => l w) :=
    ((knot_cont hl).isClosedEmbedding (fun x y e => Subtype.ext
      (hl.injective (Circle.norm_coe x) (Circle.norm_coe y) e))).isEmbedding
  have cc : Continuous c := by
    rw [li.continuous_iff]
    rw [show (fun w : Circle => l w) ∘ c = (fun z : Circle => k z) from
      funext fun z => (eq z).symm]
    exact knot_cont hk
  have ci : Function.Injective c := fun x y ex => Subtype.ext
    (hk.injective (Circle.norm_coe x) (Circle.norm_coe y)
      ((eq x).trans (by rw [ex,← eq])))
  refine Set.Subset.antisymm sub ?_
  rintro _ ⟨w,hw,rfl⟩
  let u : Circle := ⟨w,by simpa [Submonoid.unitSphere,Metric.mem_sphere] using
    (show ‖w‖ = 1 from hw)⟩
  obtain ⟨z,ez⟩ := onto_circle c cc ci u
  exact ⟨z,Circle.norm_coe z,(eq z).trans (congrArg (fun y : Circle => l y) ez)⟩

/-- Cut out the arc by the exact zero test for its compact local
image. Only the original curve is required to be analytic. -/
private lemma cut {f : E → ℂ} {P : Loop} (h : Arc f P) :
    ∃ g : E → ℂ, Parametrizes g P ∧ ∀ x, g x = 0 → f x = 0 := by
  obtain ⟨W,hw,inj⟩ := h.injective
  have m : ∀ᶠ u in 𝓝 (0:ℂ), u ∈ W ∧ AnalyticAt ℂ P u ∧ f (P u) = 0 :=
    (show ∀ᶠ u in 𝓝 (0:ℂ), u ∈ W from hw).and (h.analytic.eventually_analyticAt.and h.inside)
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp m
  let K := Metric.closedBall (0:ℂ) r
  let g := fun x => if x ∈ P '' K then (0:ℂ) else 1
  have test (x) : g x = 0 ↔ x ∈ P '' K := by simp [g]
  refine ⟨g,⟨h.analytic,h.center,h.injective,?_,?_⟩,?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) pos] with u hu
    exact (test _).mpr (mem_image_of_mem _ hu)
  · intro V hv
    have cl : IsClosed (P '' (K \ interior V)) :=
      ((isCompact_closedBall _ _).diff isOpen_interior).image_of_continuousOn
        (fun _ hy => (sub hy.1).2.1.continuousAt.continuousWithinAt) |>.isClosed
    have no : (0:E) ∈ (P '' (K \ interior V))ᶜ := by
      rintro ⟨u,hu,eq⟩
      have e := inj (sub hu.1).1 (mem_of_mem_nhds hw) (eq.trans h.center.symm)
      exact hu.2 (e.symm ▸ mem_interior_iff_mem_nhds.mpr hv)
    obtain ⟨δ,p,small⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds no)
    refine ⟨δ,p,?_⟩
    intro x hx hg
    have ox : x ∉ P '' (K \ interior V) := by
      apply small
      rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
      change normSq x.1 + normSq x.2 < δ^2 at hx
      rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at hx
      exact max_lt (by nlinarith [sq_nonneg ‖x.2‖]) (by nlinarith [sq_nonneg ‖x.1‖])
    obtain ⟨u,hu,eq⟩ := (test x).mp hg
    exact ⟨u,interior_subset (by by_contra bad; exact ox ⟨u,⟨hu,bad⟩,eq⟩),eq.symm⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := (test x).mp hx
    exact (sub hu).2.2

private lemma levels {g : E → ℂ} {P : Loop} (h : Parametrizes g P) :
    ∃ δ > (0:ℝ), ∀ s ∈ Ioo (0:ℝ) δ, ∃ k, PositiveLink g s k := by
  obtain ⟨U,m,b,c,rot,G,_⟩ := align g P h
  obtain ⟨a,y,r,ε,n,hε,hz⟩ := RudolphSmoothGerm.normalize _ _ _ _ G
  obtain ⟨_,_,_,δ,p,links⟩ := RudolphSmoothPositive.links m a y r n _ ε hε hz
  refine ⟨δ,p,?_⟩
  intro s hs
  obtain ⟨l,hl,_⟩ := links s hs
  have back : ∀ x, radiusSq (U.symm x) = radiusSq x := fun x =>
    (rot.1 (U.symm x)).symm.trans (congrArg radiusSq (U.apply_symm_apply x))
  have H := _root_.Frontier.RudolphSmoothUnitary.preserve U.symm back _ s l hl
  have e : (g ∘ U.symm) ∘ U.symm.symm = g := by funext x; simp
  rw [e] at H
  exact ⟨_,H⟩

private lemma same {f g : E → ℂ} {s : ℝ} (hs : 0 < s)
    {k l : Loop} (hk : PositiveLink g s k) (hl : PositiveLink f s l)
    (sub : ∀ x, g x = 0 → f x = 0) (x : E) (hx : radiusSq x = s^2) (fx : f x = 0) :
    g x = 0 := by
  have inc : k '' circle1 ⊆ l '' circle1 := by
    rintro _ ⟨z,hz,rfl⟩
    have y : s • k z ∈ {w | radiusSq w = s^2 ∧ g w = 0} :=
      hk.2.1 ▸ mem_image_of_mem _ hz
    have w : s • k z ∈ (fun u => s • l u) '' circle1 :=
      hl.2.1.symm ▸ (show s • k z ∈ {v | radiusSq v = s^2 ∧ f v = 0} from
        ⟨y.1,sub _ y.2⟩)
    obtain ⟨u,hu,eq⟩ := w
    exact ⟨u,hu,smul_right_injective E hs.ne' eq⟩
  have w : x ∈ (fun u => s • l u) '' circle1 := by rw [hl.2.1]; exact ⟨hx,fx⟩
  obtain ⟨u,hu,rfl⟩ := w
  have mem : l u ∈ k '' circle1 := by
    rw [nested _ _ hk.1 hl.1 inc]
    exact mem_image_of_mem _ hu
  obtain ⟨z,hz,e⟩ := mem
  change g (s • l u) = 0
  rw [← e]
  exact (show s • k z ∈ {v | radiusSq v = s^2 ∧ g v = 0} from
    hk.2.1 ▸ mem_image_of_mem _ hz).2

theorem exhaust : Exhaust_Stmt := by
  intro f P h ε ep links
  obtain ⟨g,q,sub⟩ := cut h
  obtain ⟨δ,dp,L⟩ := levels q
  refine ⟨h.analytic,h.center,h.injective,h.inside,?_⟩
  intro V hv
  obtain ⟨b,bp,onto⟩ := q.onto V hv
  refine ⟨min (min ε δ) b,lt_min (lt_min ep dp) bp,?_⟩
  intro x hx fx
  by_cases zero : x = 0
  · exact ⟨0,mem_of_mem_nhds hv,zero.trans h.center.symm⟩
  have p : 0 < radiusSq x := by
    by_cases a : x.1 = 0
    · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.mpr
        (fun e => zero (Prod.ext a e)))
    exact add_pos_of_pos_of_nonneg (normSq_pos.mpr a) (normSq_nonneg _)
  let s := Real.sqrt (radiusSq x)
  have sp : 0 < s := Real.sqrt_pos.mpr p
  have e : radiusSq x = s^2 := (Real.sq_sqrt p.le).symm
  have lt : s < min (min ε δ) b :=
    lt_of_pow_lt_pow_left₀ 2 (lt_min (lt_min ep dp) bp).le (e.symm.trans_lt hx)
  obtain ⟨⟨a,c⟩,d⟩ := (show (s < ε ∧ s < δ) ∧ s < b by simpa only [lt_min_iff] using lt)
  obtain ⟨k,hk⟩ := L s ⟨sp,c⟩
  obtain ⟨l,hl⟩ := links s ⟨sp,a⟩
  exact onto x (e.trans_lt (pow_lt_pow_left₀ d sp.le (by decide))) (same sp hk hl sub x e fx)

theorem recognize : Recognize_Stmt := by
  intro k f ε ep links P h
  apply RudolphSmoothUnitary.recognize k f ε ep links P
  exact exhaust _ _ h ε ep (fun s hs => by
    obtain ⟨l,hl,_⟩ := links s hs
    exact ⟨l,hl⟩)

end Frontier.RudolphSmoothArc
end
