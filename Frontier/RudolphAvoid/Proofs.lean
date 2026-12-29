module

public import Frontier.RudolphAvoid.Statements
import all Mathlib.Data.Set.Defs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1200000

namespace Frontier.RudolphAvoid
open Canon Frontier.RudolphConvert Frontier.RudolphSmooth Frontier.RudolphCapCycle Set Topology
noncomputable section

theorem remove : Remove_Stmt := by
  intro X _ _ _ K S hk hs z hz x _ hn joins
  have away : IsCycleAway K z := by
    apply isCycleAway_succ.mpr
    refine chainsWithin_mono (show S ⊆ Kᶜ from ?_) hz
    intro a ha he
    obtain ⟨g,hg⟩ := joins a he
    exact (show a ∈ Sᶜ from g.target ▸ hg 1) ha
  have localEq (a : X) (ha : a ∈ Sᶜ) :
      ∀ᶠ b in 𝓝 a, IsNullAway {a} z ↔ IsNullAway {b} z := by
    let φ := chartAt (EuclideanSpace ℝ (Fin 3)) a
    obtain ⟨r,hr,lo,nn⟩ := exists_closedBall_subset_target φ (mem_chart_source _ a)
      (hs.isOpen_compl.mem_nhds ha)
    have co := convex_closedBall (φ a) r
    have ca := isCompact_closedBall (φ a) r
    have cl : IsCycleAway (φ.symm '' Metric.closedBall (φ a) r) z :=
      isCycleAway_succ.mpr (chainsWithin_mono (fun b hb => Set.mem_compl_iff _ _ |>.mpr fun t => lo t hb) hz)
    have ia := mem_of_mem_nhds nn
    filter_upwards [nn] with b ib
    exact ⟨fun h => (isNullAway_symm_image_of_singleton φ co ca hr cl ia h).mono
      (singleton_subset_iff.mpr ib),fun h =>
        (isNullAway_symm_image_of_singleton φ co ca hr cl ib h).mono (singleton_subset_iff.mpr ia)⟩
  have each (y) (hy : y ∈ K) : IsNullAway {y} z := by
    obtain ⟨g,hg⟩ := joins y hy
    have sub : range g ⊆ Sᶜ := range_subset_iff.mpr hg
    have rel := (isPreconnected_range g.continuous).induction₂
      (fun u v => IsNullAway {u} z ↔ IsNullAway {v} z)
      (fun a ha => (localEq a (sub ha)).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ ab bc => ab.trans bc) (fun _ _ _ _ ab => ab.symm)
      (show x ∈ range g from ⟨0,g.source⟩) (show y ∈ range g from ⟨1,g.target⟩)
    exact rel.mp hn
  obtain ⟨v,hv⟩ := isTopExact_of_isCompact_manifold (n := 3) (by decide) hk 3 z
    le_rfl away (fun _ => each)
  exact ⟨_,hv,by rw [map_sub,singularBoundary_boundary,sub_zero]⟩

abbrev Round := Metric.sphere (0 : WithLp 2 E) 1

def model : ↥Round ≃ₜ ↥sphere3 := by
  refine (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).toHomeomorph.subtype ?_
  intro x
  change x ∈ Metric.sphere (0 : WithLp 2 E) 1 ↔ Complex.normSq x.fst + Complex.normSq x.snd = 1
  rw [Metric.mem_sphere,dist_zero_right,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    ← WithLp.prod_norm_sq_eq_of_L2]
  constructor
  · intro h; rw [h,one_pow]
  intro h
  nlinarith [norm_nonneg x]

theorem puncture (x : ↥sphere3) : ContractibleSpace ↥({x}ᶜ : Set ↥sphere3) := by
  let e : ↥({x}ᶜ : Set ↥sphere3) ≃ₜ ↥({model.symm x}ᶜ : Set ↥Round) :=
    model.symm.subtype fun y => by simp
  have hv : ‖(model.symm x).val‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using (model.symm x).property
  let _ : ContractibleSpace ↥({model.symm x}ᶜ : Set ↥Round) := contractibleSpace_sphere_compl hv
  exact e.contractibleSpace

theorem escape : Escape_Stmt := by
  intro Y _ _ i U ho m r fix x hx reach
  let _ : Fact (Module.finrank ℝ (WithLp 2 E) = 3 + 1) := ⟨by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).toLinearEquiv.finrank_eq,
      Module.finrank_prod,Complex.finrank_real_complex]⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥sphere3 := model.chartedSpace
  let _ : CompactSpace ↥sphere3 := model.compactSpace
  let _ := puncture x
  let L := ({x}ᶜ : Set ↥sphere3)
  let f : C(Y,↥L) := ⟨fun y => ⟨i y,show i y ≠ x from fun h => hx ⟨y,h⟩⟩,by fun_prop⟩
  let j : C(Y,↥U) := ⟨fun y => ⟨i y,m y⟩,by fun_prop⟩
  apply (RudolphConvert.compare Y).mpr
  intro c hc
  let _ : Subsingleton (ReducedHomology ↥L 2) := subsingleton_reducedHomology_of_contractible
  obtain ⟨v,hv⟩ := reducedClass_eq_zero.mp (Subsingleton.elim
    (reducedClass (⟨pushChain f 2 c,show singularBoundary ↥L 1 (pushChain f 2 c) = 0 from
      by rw [← pushChain_singularBoundary,hc,map_zero]⟩ : reducedCycles ↥L 2)) 0)
  let z := pushChain (subtypeInclusion L) 3 v
  have eq : singularBoundary ↥sphere3 2 z = pushChain i 2 c := by
    change singularBoundary _ 2 (pushChain _ _ v) = _
    rw [← pushChain_singularBoundary,hv]
    exact (pushChain_comp (subtypeInclusion L) f c).symm
  have mem : singularBoundary ↥sphere3 2 z ∈ chainsWithin (range i) 2 := by
    rw [eq]; exact pushChain_mem i (fun y => mem_range_self y) c
  obtain ⟨w,hw,he⟩ := remove ↥sphere3 Uᶜ (range i) ho.isClosed_compl.isCompact
    (isCompact_range i.continuous).isClosed z mem x hx
    (isNullAway_of_mem (pushChain_mem (subtypeInclusion L) (fun y => y.property) v)) reach
  rw [compl_compl] at hw
  have hh : singularBoundary ↥U 2 (chainRestriction U 3 w) = pushChain j 2 c := by
    apply (singularBoundary_pushChain_eq_iff _ _).mp
    rw [pushChain_chainRestriction hw,he,eq,← pushChain_comp]
    rfl
  refine ⟨pushChain r 3 (chainRestriction U 3 w),?_⟩
  rw [← pushChain_singularBoundary,hh,← pushChain_comp,
    show r.comp j = ContinuousMap.id _ from ContinuousMap.ext fix,pushChain_id]

end
end Frontier.RudolphAvoid
