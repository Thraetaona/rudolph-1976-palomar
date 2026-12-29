module

public import Frontier.RudolphReturn7M.Statements
import all Mathlib.Data.Set.Defs
import all Mathlib.Order.Filter.Defs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7M
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology Filter
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6

open Frontier.RudolphSplit6 Frontier.RudolphList6 Frontier.RudolphReturn7J
open Frontier.RudolphReturn7L

theorem lift : RudolphReturn7M.Lift_Stmt := by
  intro X Y _ _ A v g i cv cov sc pol x hx fix
  obtain ⟨U,op,mem,ij⟩ := cov.isLocalHomeomorph.isLocallyInjective x
  rcases pol _ hx ((sc x).symm.trans (congrArg i fix)) with reg|⟨u,q,S,cu,z,nq,m,j,d⟩
  · left
    have enter : v x ∈ U := fix.symm ▸ mem
    filter_upwards [i.continuous.continuousAt.tendsto.eventually reg,
      op.mem_nhds mem,cv.continuousAt (op.mem_nhds enter)] with y hy base dest h
    exact ij dest base ((sc _).trans (hy h))
  right
  refine ⟨u ∘ i,q,U ∩ i ⁻¹' S,cu.comp i.continuous.continuousAt,z,nq,
    inter_mem (op.mem_nhds mem) (i.continuous.continuousAt m),?_,?_⟩
  · exact fun a ha b hb e => ij ha.1 hb.1 (j ha.2 hb.2 e)
  filter_upwards [i.continuous.continuousAt.tendsto.eventually d] with y hy
  exact (congrArg u (sc _)).trans hy

private theorem away {S B : Type} [TopologicalSpace S] [T2Space S] [Finite B]
    {γ : B → C(Circle,S)} (x : S) (avoid : ∀ k z, γ k z ≠ x) :
    range (base γ) ∈ 𝓝 (base γ x) := by
  let U := (⋃ k, range (γ k))ᶜ
  have op : IsOpen U := (isClosed_iUnion_of_finite fun k => isCompact_range (γ k).continuous |>.isClosed).isOpen_compl
  have mem : x ∈ U := by
    intro h
    obtain ⟨k,z,e⟩ := mem_iUnion.mp h
    exact avoid _ _ e
  have h : IsOpen (base γ '' U) := by
    apply isOpen_coinduced.mpr
    refine isOpen_sum_iff.mpr ⟨?_,isOpen_sigma_iff.mpr ?_⟩
    · change IsOpen (base γ ⁻¹' (base γ '' U))
      rwa [preimage_image_eq _ (closes γ).injective]
    intro k
    change IsOpen (fill γ k ⁻¹' (base γ '' U))
    rw [seam]
    have em : γ k ⁻¹' U = ∅ := by
      ext z
      exact iff_of_false (fun hz => hz (mem_iUnion.mpr ⟨k,z,rfl⟩)) (notMem_empty _)
    rw [em,image_empty]
    exact isOpen_empty
  exact mem_of_superset (h.mem_nhds (mem_image_of_mem _ mem)) (image_subset_range _ _)

private theorem full {Z : Type} [TopologicalSpace Z] {w : Z ≃ₜ Z} {x : Z}
    (hx : x ∈ exceptional w) (y : Z) (j : Joined x y)
    (fix : w^[minimalPeriod w x] y = y) : y ∈ exceptional w := by
  refine ⟨around hx.1 j,fun reg => hx.2 ?_⟩
  intro t xt z jz
  have hz := reg _ fix z (j.symm.trans jz)
  obtain ⟨a,rfl⟩ := (show IsPeriodicPt w t x from xt).minimalPeriod_dvd
  rw [iterate_mul]
  exact iterate_fixed hz _

private theorem circleLarge : Infinite Circle := by
  constructor
  intro fin
  let _ := (Set.finite_univ (α := Circle)).isDiscrete.to_subtype
  let _ : PathConnectedSpace ↥(Set.univ : Set Circle) :=
    isPathConnected_iff_pathConnectedSpace.mp (pathConnectedSpace_iff_univ.mp inferInstance)
  have sub := (isPreconnected_univ (α := ↥(Set.univ : Set Circle))).subsingleton
  have bad : (1 : Circle) = -1 := congrArg Subtype.val (sub
    (show (⟨1,trivial⟩ : ↥(Set.univ : Set Circle)) ∈ Set.univ from trivial)
    (show (⟨-1,trivial⟩ : ↥(Set.univ : Set Circle)) ∈ Set.univ from trivial))
  have h := congrArg (fun z : Circle => (z:ℂ)) bad
  norm_num at h

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y}


theorem travel (D : Capped i a v A P) (t : ℕ) (x : A) :
    ∃ y : A, D.w^[t] (base D.γ x) = base D.γ y ∧ y.val = v^[t] x.val := by
  induction t with
  | zero => exact ⟨x,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨y,he,hy⟩ := ih
    rw [iterate_succ_apply',iterate_succ_apply',he,← hy]
    exact D.onBase y

theorem off : Off_Stmt := by
  intro X Y E Q _ _ _ _ p s r n hp _ T K M _ _ _ L f l i a v P A g _ D cov sc pol joint fin x hx cap
  let _ := D.finite
  let _ := sep D.γ
  let _ := circleLarge
  rcases x with ⟨x|⟨k,z⟩⟩
  case inr =>
    let b := disk D.γ k z
    let d := minimalPeriod D.w b
    have nz : z.val ≠ 0 := fun e => cap k (congrArg (disk D.γ k) (show z = zero from Subtype.ext e))
    obtain ⟨q,rot,_⟩ := simultaneous D d k
    obtain ⟨hk,eq⟩ := inject ((rot z).symm.trans (isPeriodicPt_minimalPeriod D.w b))
    have one : q = 1 := Circle.coe_injective (mul_right_cancel₀ nz
      ((congrArg Subtype.val eq).trans (by simp)))
    let h := fun c : Circle => disk D.γ k (rotate c z)
    have ih : Injective h := fun a b e => Circle.coe_injective
      (mul_right_cancel₀ nz (congrArg Subtype.val (inject e).2))
    exfalso
    apply infinite_range_of_injective ih
    apply fin.subset
    rintro _ ⟨c,rfl⟩
    apply full hx
    · have conv : Convex ℝ {z : ℂ | ‖z‖ < 1} := by
        simpa only [Metric.ball,dist_zero_right] using convex_ball (0:ℂ) 1
      have pc := conv.isPathConnected ⟨zero.val,zero.property⟩
      exact (show Joined z (rotate c z) from (pc.joinedIn _ z.property _ (rotate c z).property).joined_subtype).map
        (chart D.γ k).continuous
    change D.w^[d] (disk D.γ k (rotate c z)) = _
    rw [rot,hk,one]
    simp [h,RudolphCaps5Glue.rotate]
  change ∃ q : Circle, q ≠ 1 ∧ TurnsAt D.w (base D.γ x) q
  change base D.γ x ∈ exceptional D.w at hx
  let b := base D.γ x
  let d := minimalPeriod D.w b
  have f0 : D.w^[d] b = b := isPeriodicPt_minimalPeriod _ _
  have fixed := (atBase D d x).mp f0
  have avoid (k) (z) : D.γ k z ≠ x := by
    intro ex
    obtain ⟨q,_,rim⟩ := simultaneous D d k
    have eq : (D.frames.next^[d] k,q*z) = (k,z) :=
      joint (Subtype.ext ((rim z).symm.trans (by change v^[d] (D.γ k z).val = (D.γ k z).val; rw [ex];exact fixed)))
    obtain ⟨hk,hq⟩ := Prod.mk.inj eq
    have one : q = 1 := mul_right_cancel (hq.trans (one_mul _).symm)
    let h := base D.γ ∘ D.γ k
    have hi : Injective h := (closes D.γ).injective.comp (fun c e eq =>
      congrArg Prod.snd (show (k,c) = (k,e) from joint eq))
    apply infinite_range_of_injective hi
    apply fin.subset
    rintro _ ⟨c,rfl⟩
    apply full hx
    · have j := (PathConnectedSpace.joined z c).map ((closes D.γ).continuous.comp (D.γ k).continuous)
      change Joined b (h c)
      exact (show h z = b from congrArg (base D.γ) ex) ▸ (show Joined (h z) (h c) from j)
    exact (atBase D d _).mpr (by rw [rim,hk,one,one_mul])
  have nh := away x avoid
  have tr := (closes D.γ).isInducing.map_nhds_of_mem x nh
  have toX : Tendsto (Subtype.val : ↥(i ⁻¹' A) → Y) (𝓝 x) (𝓝 x.val) := continuous_subtype_val.continuousAt
  rcases lift (v.continuous.iterate d) cov (sc.iterate_right d) (pol d) x.val x.property fixed with
    reg|⟨u,q,S,cu,z,nq,m,j,rot⟩
  · have loc : ∀ᶠ y in 𝓝 b, D.w^[d] y = y := by
      rw [show 𝓝 b = _ from tr.symm,eventually_map]
      filter_upwards [toX.eventually reg] with y hy
      exact (atBase D d _).mpr (hy y.property)
    obtain ⟨y,⟨join,r⟩,fy⟩ := ((dense fin hx).and_eventually loc).exists
    exact ((full hx y join fy).2 r).elim
  let U := fun z : Space D.γ => Sum.elim (fun y => u y.val) (fun _ => 0) z.val
  have idU (y) : U (base D.γ y) = u y.val := rfl
  refine ⟨q,nq,U,base D.γ '' (Subtype.val ⁻¹' S),?_,z,?_,?_,?_⟩
  · unfold ContinuousAt
    rw [← tr,tendsto_map'_iff]
    exact cu.tendsto.comp toX
  · rw [← tr]
    exact mem_map.mpr (mem_of_superset (toX m) (subset_preimage_image _ _))
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩ eq
    exact congrArg (base D.γ) (Subtype.ext (j ha hc eq))
  rw [← tr,eventually_map]
  filter_upwards [toX.eventually rot] with y hy
  obtain ⟨w,ew,vw⟩ := travel D d y
  change U (D.w^[d] (base D.γ y)) = _
  rw [ew,idU,vw,hy]
  rfl

end Frontier.RudolphReturn7M
end
