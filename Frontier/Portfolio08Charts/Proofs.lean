module

public import Frontier.Portfolio08Charts.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
namespace Frontier.Portfolio08Charts
open Canon Set Complex Filter Frontier.RudolphSmooth Frontier.RudolphTube Frontier.Portfolio08Exterior
open Frontier.Portfolio08Double Frontier.Portfolio08Kernel Frontier.Portfolio08Cayley
open scoped Topology
variable {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}

private def pack : E ≃ₜ V where
  toFun x := ![-x.1.re,x.2.re,x.1.im,x.2.im]
  invFun t := (-((t 0):ℂ)+(t 2:ℂ)*I,(t 1:ℂ)+(t 3:ℂ)*I)
  left_inv x := by ext <;> simp
  right_inv x := by funext i; fin_cases i <;> simp
  continuous_toFun := by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    fun_prop

/-- An ambient piecewise linear homeomorphism carrying a quadrant to a half-space. -/
private def corner : V ≃ₜ V where
  toFun t := ![min (t 0) (t 1), t 1 - t 0,t 2,t 3]
  invFun t := ![t 0 - min 0 (t 1), t 0 + t 1 - min 0 (t 1),t 2,t 3]
  left_inv x := by funext i; fin_cases i <;> simp <;> grind
  right_inv x := by funext i; fin_cases i <;> simp; grind
  continuous_toFun := by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop

private lemma positive {x : E} (hx : x ≠ north) : 0 < radiusSq (x-north) := by
  unfold radiusSq
  have h := sub_ne_zero.mpr hx
  by_cases ha : (x - north).1 = 0
  · have hb : (x-north).2 ≠ 0 := fun hb => h (Prod.ext ha hb)
    exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.mpr hb)
  exact add_pos_of_pos_of_nonneg (normSq_pos.mpr ha) (normSq_nonneg _)

private lemma cont {x : E} (h : x ≠ north) : ContinuousAt turn x := by
  have hr : Continuous radiusSq := by unfold radiusSq; fun_prop
  exact continuousAt_const.add ((continuousAt_const.div
    (hr.continuousAt.comp (continuousAt_id.sub continuousAt_const)) (positive h).ne').smul
       (continuousAt_id.sub continuousAt_const))

private lemma sign {x : E} (h : x ≠ north) :
    (radiusSq x ≤ 1 ↔ (turn x).1.re ≤ 0) ∧ (1 ≤ radiusSq x ↔ 0 ≤ (turn x).1.re) := by
  have eq : (turn x).1.re = (radiusSq x - 1) / radiusSq (x-north) := by
    have he : (turn x).1.re = 1 + 2 / radiusSq (x-north) * (x.1.re-1) := by simp [turn,north]
    rw [he]
    have := positive h
    field_simp
    simp [radiusSq,north,normSq_apply]
    ring
  rw [eq,div_le_iff₀ (positive h),le_div_iff₀ (positive h)]
  simp

private def inv4 : OpenPartialHomeomorph E E where
  toFun := turn
  invFun := turn
  source := {north}ᶜ
  target := {north}ᶜ
  map_source' _ h := turn_ne h
  map_target' _ h := turn_ne h
  left_inv' y _ := twice y
  right_inv' y _ := twice y
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun _ hy := (cont hy).continuousWithinAt
  continuousOn_invFun _ hy := (cont hy).continuousWithinAt

private def flip (z : ℂ) := (turn (standard z)).1

private lemma ax (z : ℂ) : standard (flip z) = turn (standard z) := by
  apply Prod.ext
  · rfl
  · simp [turn,standard,north]

private lemma ne {z : ℂ} (hz : z ≠ 1) : standard z ≠ north := fun h => hz (congrArg Prod.fst h)

private lemma fne {z : ℂ} (h : z ≠ 1) : flip z ≠ 1 :=
  fun eq => turn_ne (ne h) ((ax z).symm.trans (congrArg standard eq))

private lemma fc {z : ℂ} (h : z ≠ 1) : ContinuousAt flip z :=
  ((cont (ne h)).comp (show ContinuousAt standard z by unfold standard; fun_prop)).fst

private lemma fi (z : ℂ) : flip (flip z) = z := by
  change (turn (standard (flip z))).1 = z
  rw [ax,twice]; rfl

private def inv2 : OpenPartialHomeomorph ℂ ℂ where
  toFun := flip
  invFun := flip
  source := {1}ᶜ
  target := {1}ᶜ
  map_source' _ h := fne h
  map_target' _ h := fne h
  left_inv' z _ := fi z
  right_inv' z _ := fi z
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun _ hy := (fc hy).continuousWithinAt
  continuousOn_invFun _ hy := (fc hy).continuousWithinAt

private lemma sign2 {z : ℂ} (h : z ≠ 1) :
    (‖z‖ ≤ 1 ↔ (flip z).re ≤ 0) ∧ (1 ≤ ‖z‖ ↔ 0 ≤ (flip z).re) := by
  have he : radiusSq (standard z) = ‖z‖^2 := by simp [radiusSq,standard,normSq_eq_norm_sq]
  have u := sign (ne h)
  rw [he] at u
  exact ⟨(show ‖z‖ ≤ 1 ↔ ‖z‖^2 ≤ 1 by constructor <;> intro h' <;> nlinarith [norm_nonneg z]).trans u.1,
    (show 1 ≤ ‖z‖ ↔ 1 ≤ ‖z‖^2 by constructor <;> intro h' <;> nlinarith [norm_nonneg z]).trans u.2⟩

private lemma pole (x : E) : ∃ g : E ≃ₜ E, g x ≠ north ∧ ∀ z, radiusSq (g z) = radiusSq z := by
  by_cases h : x = north
  · refine ⟨Homeomorph.neg _,?_,fun z => by simp [radiusSq]⟩
    intro e
    have v := congrArg (fun t : E => t.1.re) e
    norm_num [h,north] at v
  exact ⟨Homeomorph.refl _,h,fun _ => rfl⟩

private lemma circle (z : ℂ) : ∃ f : OpenPartialHomeomorph ℂ ℂ, z ∈ f.source ∧
    ∀ w ∈ f.source, (‖w‖ ≤ 1 ↔ (f w).re ≤ 0) ∧ (1 ≤ ‖w‖ ↔ 0 ≤ (f w).re) := by
  have hh : ∃ g : ℂ ≃ₜ ℂ, g z ≠ 1 ∧ ∀ w, ‖g w‖ = ‖w‖ := by
    by_cases h : z = 1
    · exact ⟨Homeomorph.neg _,by norm_num [h],fun _ => norm_neg _⟩
    exact ⟨Homeomorph.refl _,h,fun _ => rfl⟩
  obtain ⟨g,hg,he⟩ := hh
  refine ⟨g.toOpenPartialHomeomorph.trans inv2,⟨trivial,hg⟩,fun w hw => ?_⟩
  have u := sign2 (z := g w) hw.2
  rw [he] at u
  exact u

private lemma outside (z : ℂ) (ha : 0 < a) : ∃ f : OpenPartialHomeomorph ℂ ℂ,
    z ∈ f.source ∧ ∀ w ∈ f.source, a ≤ ‖w‖ ↔ 0 ≤ (f w).re := by
  let g := Homeomorph.mulLeft₀ (a:ℂ)⁻¹ (by exact inv_ne_zero (ofReal_ne_zero.mpr ha.ne'))
  obtain ⟨f,hf,hf'⟩ := circle (g z)
  refine ⟨g.toOpenPartialHomeomorph.trans f,⟨trivial,hf⟩,fun w hw => ?_⟩
  apply Iff.trans _ (hf' (g w) hw.2).2
  change a ≤ ‖w‖ ↔ 1 ≤ ‖(a:ℂ)⁻¹ * w‖
  rw [norm_mul,norm_inv,norm_real,Real.norm_of_nonneg ha.le,inv_mul_eq_div,le_div_iff₀ ha,one_mul]

private lemma inside {x : E} (h : Tube d e r) (ha : 0 < a) (hx : x ∈ e.target) :
    ∃ f : OpenPartialHomeomorph E V, x ∈ f.source ∧
      ∀ z ∈ f.source, z ∈ RudolphDiskExterior.exterior e a ↔ 0 ≤ f z 0 := by
  obtain ⟨u,hu,hu'⟩ := circle (e.symm x).1
  obtain ⟨v,hv,hv'⟩ := outside (e.symm x).2 ha
  let g := (pack.trans corner).toOpenPartialHomeomorph
  refine ⟨e.symm.trans ((u.prod v).trans g),⟨hx,⟨hu,hv⟩,trivial⟩,?_⟩
  intro z hz
  let w := e.symm z
  have hw : w ∈ e.source := e.map_target hz.1
  have he : e w = z := e.right_inv hz.1
  have hollow : z ∈ RudolphDiskExterior.hollow e a ↔ ‖w.2‖ < a := by
    constructor
    · rintro ⟨y,⟨hy,hly⟩,eq⟩
      exact (e.injOn hy hw (eq.trans he.symm)) ▸ hly
    exact fun hl => ⟨w,⟨hw,hl⟩,he⟩
  have ball : z ∈ ball4 ↔ ‖w.1‖ ≤ 1 := he ▸ h.ball w hw
  change z ∈ ball4 ∧ z ∉ RudolphDiskExterior.hollow e a ↔ 0 ≤ min (-(u w.1).re) (v w.2).re
  rw [ball,hollow,not_lt,le_min_iff,neg_nonneg,(hu' w.1 hz.2.1.1).1,hv' w.2 hz.2.1.2]

theorem charts : Charts_Stmt := by
  intro d e r T a ha lt x _
  by_cases hx : x ∈ e.target
  · exact inside T ha hx
  let A := e '' (disk2 ×ˢ Metric.closedBall (0 : ℂ) a)
  have sub : disk2 ×ˢ Metric.closedBall (0 : ℂ) a ⊆ e.source :=
    fun _ hy => T.band ⟨hy.1,Metric.closedBall_subset_closedBall lt.le hy.2⟩
  have hA : IsClosed A := by
    have hd : IsCompact disk2 := by
      simpa [disk2,Metric.closedBall] using isCompact_closedBall (0:ℂ) 1
    exact ((hd.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (e.continuousOn.mono sub)).isClosed
  have hAx : x ∉ A := by rintro ⟨p,hp,rfl⟩; exact hx (e.map_source (sub hp))
  obtain ⟨g,hg,he⟩ := pole x
  let f := (g.toOpenPartialHomeomorph.trans inv4).trans pack.toOpenPartialHomeomorph
  refine ⟨f.restrOpen Aᶜ hA.isOpen_compl,⟨⟨⟨trivial,hg⟩,trivial⟩,hAx⟩,?_⟩
  intro z hz
  have hz' : z ∉ A := hz.2
  have away (h : z ∈ ball4) : z ∉ RudolphDiskExterior.hollow e a := by
    rintro ⟨p,⟨hp,hl⟩,eq⟩
    apply hz'
    refine ⟨p,⟨(T.ball _ hp).mp (eq.symm ▸ h),?_⟩,eq⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_lt hl
  have u := (sign (x := g z) hz.1.1.2).1
  rw [he] at u
  change z ∈ ball4 ∧ z ∉ RudolphDiskExterior.hollow e a ↔ 0 ≤ -(turn (g z)).1.re
  rw [neg_nonneg,← u]
  exact ⟨And.left,fun h => ⟨h,away h⟩⟩

private lemma wall {S : Set E} (f : OpenPartialHomeomorph E V) {x : ↥S} (hx : x.val ∈ f.source)
    (h : ∀ z ∈ f.source, z ∈ S ↔ 0 ≤ f z 0) :
    x.val ∈ frontier S ↔ f x.val 0 = 0 := by
  let g : V → ℝ := Function.eval 0
  have hi : interior (g ⁻¹' Ici 0) = g ⁻¹' Ioi 0 := by
    rw [← (isOpenMap_eval (0 : Fin 4)).preimage_interior_eq_interior_preimage
      (continuous_apply _),interior_Ici]
  have hu : x.val ∈ interior S ↔ f x.val ∈ interior (g ⁻¹' Ici 0) := by
    rw [mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds,← f.map_nhds_eq hx,mem_map]
    exact Filter.eventually_congr (eventually_mem_set.mpr (f.open_source.mem_nhds hx) |>.mono
      (fun z hz => h z hz))
  rw [hi] at hu
  change x.val ∈ interior S ↔ 0 < f x.val 0 at hu
  change x.val ∈ closure S ∧ x.val ∉ interior S ↔ _
  rw [and_iff_right (subset_closure x.prop),hu,not_lt]
  exact ⟨fun hz => le_antisymm hz ((h _ hx).mp x.prop),fun he => he.le⟩

private lemma chart {S : Set E} (f : OpenPartialHomeomorph E V) {x : ↥S} (hx : x.val ∈ f.source)
    (h : ∀ z ∈ f.source, z ∈ S ↔ 0 ≤ f z 0) :
    (∃ F : OpenPartialHomeomorph (↥S) (EuclideanHalfSpace 4), x ∈ F.source) ∧
    (x ∈ manifoldBoundary 4 (↥S) ↔ x.val ∈ frontier S) := by
  let J := (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph
  let A : Set (↥S) := Subtype.val ⁻¹' f.source
  let D : Set (EuclideanHalfSpace 4) := (fun y => J y.val) ⁻¹' f.target
  have hA : IsOpen A := f.open_source.preimage continuous_subtype_val
  have hD : IsOpen D := f.open_target.preimage (J.continuous.comp continuous_subtype_val)
  let H : (↥A) ≃ₜ (↥D) := {
    toFun z := ⟨⟨J.symm (f z.val.val),(h _ z.prop).mp z.val.prop⟩,f.map_source z.prop⟩
    invFun y := ⟨⟨f.symm (J y.val.val),(h _ (f.map_target y.prop)).mpr (by
      rw [f.right_inv y.prop]; exact y.val.prop)⟩,f.map_target y.prop⟩
    left_inv z := Subtype.ext (Subtype.ext (f.left_inv z.prop))
    right_inv y := Subtype.ext (Subtype.ext (congrArg J.symm (f.right_inv y.prop)))
    continuous_toFun := by
      apply Continuous.subtype_mk; apply Continuous.subtype_mk
      exact J.symm.continuous.comp (f.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) (fun z => z.prop))
    continuous_invFun := by
      apply Continuous.subtype_mk; apply Continuous.subtype_mk
      exact f.symm.continuousOn.comp_continuous
        (J.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) (fun y => y.prop) }
  let a : ↥A := ⟨x,hx⟩
  have : Nonempty (↥A) := ⟨a⟩
  have : Nonempty (EuclideanHalfSpace 4) := ⟨(H a).val⟩
  let G := (hD.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding).toOpenPartialHomeomorph _
  let F := G.liftOpenEmbedding hA.isOpenEmbedding_subtypeVal
  have hm : x ∈ F.source := by
    rw [OpenPartialHomeomorph.liftOpenEmbedding_source]
    exact ⟨a,by rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial,rfl⟩
  have hf : F x = (H a).val := by
    change F a.val = _
    rw [OpenPartialHomeomorph.liftOpenEmbedding_apply]
    rfl
  refine ⟨⟨F,hm⟩,?_⟩
  rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff F hm,hf,
    mem_manifoldBoundary_halfSpace_iff,wall (x := x) f hx h]
  rfl

theorem base : Base_Stmt := by
  intro d e r T a ha lt
  let S := RudolphDiskExterior.exterior e a
  have C (x : ↥S) : (∃ F : OpenPartialHomeomorph (↥S) (EuclideanHalfSpace 4), x ∈ F.source) ∧
      (x ∈ manifoldBoundary 4 (↥S) ↔ x.val ∈ frontier S) := by
    obtain ⟨f,hx,hf⟩ := charts d e r T a ha lt x.val x.prop
    exact chart (x := x) f hx hf
  have hS : IsTopologicalManifoldWithBoundary 4 (↥S) :=
    ⟨inferInstance,inferInstance,fun x => (C x).1⟩
  have sub := (RudolphDiskExterior.boundary d e r T a ha lt).2.2.1
  let H : X d e a ≃ₜ (↥S) := {
    toFun x := ⟨x.val.val,x.prop⟩
    invFun x := ⟨⟨x.val,sub x.prop⟩,x.prop⟩
    left_inv x := rfl
    right_inv x := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  refine ⟨hS.of_homeomorph H.symm,Set.ext fun x => ?_⟩
  exact (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff H.toOpenPartialHomeomorph
    (mem_univ x)).trans (C (H x)).2

theorem cover : Cover_Stmt := by
  intro d e r T a ha lt Y _ _ _ p s hp hc hh
  obtain ⟨hX,hB⟩ := base d e r T a ha lt
  have bd : manifoldBoundary 4 Y = p ⁻¹' edge d e a := by
    rw [← hB]
    ext y
    obtain ⟨g,hy,he⟩ := hp.cover.isLocalHomeomorph y
    rw [he]
    exact Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff g hy
  have cc (y : Y) : ∃ g : OpenPartialHomeomorph Y (EuclideanHalfSpace 4), y ∈ g.source := by
    obtain ⟨g,hy,-⟩ := hp.cover.isLocalHomeomorph y
    obtain ⟨f,hf⟩ := hX.exists_chart (g y)
    exact ⟨g.trans f,hy,hf⟩
  choose c h using cc
  let : ChartedSpace (EuclideanHalfSpace 4) Y := ⟨univ,c,h,fun _ => trivial⟩
  have : SecondCountableTopology (EuclideanHalfSpace 4) := by unfold EuclideanHalfSpace; infer_instance
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace 4) Y
  have hY : IsTopologicalManifoldWithBoundary 4 Y := isTopologicalManifoldWithBoundary_of_chartedSpace
  rw [← bd] at hc
  exact ⟨hY,bd,isPathConnected_iff_pathConnectedSpace.mp hc,(middle Y 4 hY hh).2⟩

end Frontier.Portfolio08Charts
