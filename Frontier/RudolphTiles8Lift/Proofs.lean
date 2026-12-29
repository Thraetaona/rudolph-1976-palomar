module

public import Frontier.RudolphTiles8Lift.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
open scoped Classical

open Frontier.RudolphSingular
open scoped unitInterval
namespace Frontier.RudolphTiles8Lift

open Metric

theorem convexLift : Convex_Stmt := by
  intro X Y E _ _ _ _ _ _ _ f U fin cov s t cv h den d ho a x ex
  have dense : IsDenseInducing (inclusion h) :=
    ⟨(IsEmbedding.inclusion h).isInducing,(denseRange_inclusion_iff h).mpr den⟩
  let _ := cv.contractibleSpace (Set.nonempty_of_mem a.property)
  let _ := cv.locallyPathConnectedSpace E
  let j : C(↥s,↥t) := ⟨inclusion h,continuous_inclusion h⟩
  obtain ⟨g,⟨ga,gp⟩,uniq⟩ := cov.existsUnique_continuousMap_lifts (d.comp j)
    (a₀ := a) (e₀ := x) ex ho
  have ext : Continuous (dense.extend g) := by
    apply dense.continuous_extend
    intro b
    let L := comap (inclusion h) (𝓝 b)
    let _ : L.NeBot := dense.comap_nhds_neBot b
    obtain ⟨z,cl⟩ := exists_clusterPt_of_compactSpace (map g L)
    refine ⟨z,?_⟩
    have down : Tendsto (f ∘ g) L (𝓝 (d b)) := by
      rw [gp]
      exact d.continuous.continuousAt.tendsto.comp tendsto_comap
    rw [tendsto_def]
    intro V hv
    obtain ⟨V₀,sub,opV,hz⟩ := mem_nhds_iff.mp hv
    obtain ⟨A,B,oA,oB,left,right,dis⟩ := normal_separation (isClosed_singleton (x := z))
      ((fin (d b)).sdiff (t := {z})).isClosed
      (by rw [Set.disjoint_left];exact fun w hw hw' => hw'.2 hw)
    let K := (A ∩ V₀ ∪ B)ᶜ
    have nk : d b ∈ (f '' K)ᶜ := by
      rintro ⟨w,hw,e⟩
      apply hw
      by_cases e' : w = z
      · subst w; exact Or.inl ⟨left rfl,hz⟩
      exact Or.inr (right ⟨e,e'⟩)
    have op : IsOpen (f '' K)ᶜ :=
      (f.continuous.isClosedMap _ ((oA.inter opV).union oB).isClosed_compl).isOpen_compl
    have mem : g ⁻¹' (A ∩ V₀ ∪ B) ∈ L := by
      apply Filter.mem_of_superset (show (f ∘ g) ⁻¹' (f '' K)ᶜ ∈ L from down (op.mem_nhds nk))
      intro w hw
      by_contra n
      exact hw ⟨g w,n,rfl⟩
    have basis := (Metric.nhds_basis_ball (x := b)).comap (inclusion h)
    obtain ⟨r,hr,rsub⟩ := basis.mem_iff.mp mem
    let C := (inclusion h) ⁻¹' ball b r
    have pre : IsPreconnected C := by
      have eq : C = (Subtype.val : ↥s → E) ⁻¹' ball b.val r := by
        ext w
        change dist (inclusion h w) b < r ↔ dist w.val b.val < r
        rfl
      rw [eq,← IsInducing.subtypeVal.isPreconnected_image,Subtype.image_preimage_val]
      exact (cv.inter (convex_ball _ _)).isPreconnected
    have hit : (g '' C ∩ (A ∩ V₀)).Nonempty := by
      have c : MapClusterPt z L g := cl
      have often : ∃ᶠ w in L, g w ∈ A ∩ V₀ :=
        c.frequently (p := fun v => v ∈ A ∩ V₀) ((oA.inter opV).mem_nhds ⟨left rfl,hz⟩)
      have near : ∀ᶠ w in L, w ∈ C := basis.mem_of_mem hr
      obtain ⟨w,hw,hc⟩ := (often.and_eventually near).exists
      exact ⟨_,⟨w,hc,rfl⟩,hw⟩
    have inside := (pre.image g g.continuous.continuousOn).subset_left_of_subset_union
      (oA.inter opV) oB (dis.mono_left inter_subset_left) (image_subset_iff.mpr rsub) hit
    exact Filter.mem_of_superset (basis.mem_of_mem hr)
      fun w hw => sub (inside (mem_image_of_mem _ hw)).2
  let G : C(↥t,X) := ⟨dense.extend g,ext⟩
  have agree (w : ↥s) : G (inclusion h w) = g w := dense.extend_eq g.continuous w
  refine ⟨G,⟨(agree a).trans ga,?_⟩,?_⟩
  · have e : f ∘ G = d :=
      dense.dense.equalizer (f.continuous.comp G.continuous) d.continuous
        (funext fun w => (congrArg f (agree w)).trans (congrFun gp w))
    exact congrFun e
  intro H hH
  have e : H.comp j = g := uniq _ ⟨hH.1,funext fun w => hH.2 _⟩
  exact ContinuousMap.ext (congrFun (dense.dense.equalizer H.continuous G.continuous
    (funext fun w => (ContinuousMap.congr_fun e w).trans (agree w).symm)))

theorem edgeLift : Edge_Stmt := by
  intro X Y _ _ _ _ _ f U fin cov d ho a ha hb x e
  exact convexLift (f := f) fin cov (convex_Ioo 0 1) Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)])
    d (fun y => ho _ y.property.1 y.property.2) ⟨a.val,ha,hb⟩ x e


def T : Set (ℝ × ℝ) := {w | 0 ≤ w.2 ∧ w.2 ≤ w.1 ∧ w.1 ≤ 1}
def S : Set (ℝ × ℝ) := {w | w ∈ T ∧ 0 < w.1 ∧ w.2 < 1 ∧ w.1 < w.2 + 1}

theorem shape : Convex ℝ S ∧ T ⊆ closure S := by
  have c : Convex ℝ T := by
    rintro x ⟨x₀,x₁,x₂⟩ y ⟨y₀,y₁,y₂⟩ a b ha hb e
    simp only [T,mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
    exact ⟨by positivity,add_le_add (mul_le_mul_of_nonneg_left x₁ ha)
      (mul_le_mul_of_nonneg_left y₁ hb),by nlinarith⟩
  constructor
  · rintro x ⟨hx,x₀,x₁,x₂⟩ y ⟨hy,y₀,y₁,y₂⟩ a b ha hb e
    refine ⟨c hx hy ha hb e,?_⟩
    simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
    rcases ha.eq_or_lt with rfl|ha
    · have he : b = 1 := by linarith
      simp [he,y₀,y₁,y₂]
    exact ⟨by positivity,by nlinarith,by nlinarith⟩
  intro x hx
  let m : ℝ × ℝ := (2/3,1/3)
  have hm : m ∈ T := by norm_num [m,T]
  have sub : openSegment ℝ m x ⊆ S := by
    rintro _ ⟨a,b,ha,hb,e,rfl⟩
    refine ⟨c hm hx ha.le hb.le e,?_⟩
    obtain ⟨x₀,x₁,x₂⟩ := hx
    simp only [m,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
  apply closure_mono sub
  rw [closure_openSegment]
  exact right_mem_segment ℝ _ _

def tri : Δ2 ≃ₜ ↥T where
  toFun a := ⟨((a.val.1:ℝ),(a.val.2:ℝ)),a.val.2.property.1,a.property,a.val.1.property.2⟩
  invFun b :=
    ⟨(⟨b.val.1,le_trans b.property.1 b.property.2.1,b.property.2.2⟩,
      ⟨b.val.2,b.property.1,le_trans b.property.2.1 b.property.2.2⟩),b.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem triangleLift : Triangle_Stmt := by
  intro X Y _ _ _ _ _ f U fin cov d ho a ha x ex
  have h : S ⊆ T := fun _ hw => hw.1
  let i : C(↥T,Δ2) := ⟨tri.symm,tri.symm.continuous⟩
  let j : C(Δ2,↥T) := ⟨tri,tri.continuous⟩
  let b : ↥S := ⟨(tri a).val,(tri a).property,ha⟩
  obtain ⟨g,⟨gb,pg⟩,uniq⟩ := convexLift (f := f) fin cov shape.1 h shape.2
    (d.comp i) (fun z => ho _ z.property.2) b x ex
  refine ⟨g.comp j,⟨gb,fun y => pg (j y)⟩,?_⟩
  intro G hG
  have e : G.comp i = g := uniq _ ⟨hG.1,fun y => hG.2 _⟩
  exact ContinuousMap.ext fun y => ContinuousMap.congr_fun e (j y)

end Frontier.RudolphTiles8Lift
end
