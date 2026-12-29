module

public import Frontier.RudolphCohom6Radial.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Radial

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]


theorem bound (z : Disc) (t : I) : 0 < max (1 - (t : ℝ)/2) ‖z.val‖ :=
  lt_of_lt_of_le (by linarith [t.2.2]) (le_max_left _ _)

def bulge (z : Disc) (t : I) : Disc :=
  ⟨(max (1 - (t : ℝ)/2) ‖z.val‖)⁻¹ • z.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (bound z t))]
    exact (inv_mul_le_iff₀ (bound z t)).2 (by rw [mul_one]; exact le_max_right _ _)⟩

theorem bulge_cont : Continuous (fun x : Disc × I => bulge x.1 x.2) := by
  apply Continuous.subtype_mk
  exact ((show Continuous (fun x : Disc × I => max (1 - (x.2 : ℝ)/2) ‖x.1.val‖) by
    fun_prop).inv₀ (fun x => (bound _ _).ne')).smul (continuous_subtype_val.comp continuous_fst)

theorem bulge_start (z : Disc) : bulge z 0 = z := by
  apply Subtype.ext
  simp [bulge,max_eq_left z.property]

theorem bulge_fix (z : Disc) (h : ‖z.val‖ = 1) (t : I) : bulge z t = z := by
  apply Subtype.ext
  simp only [bulge,h,max_eq_right (by linarith [t.2.1] : 1 - (t:ℝ)/2 ≤ 1),inv_one,one_smul]

theorem bulge_end (z : Disc) (h : 1/2 < ‖z.val‖) : ‖(bulge z 1).val‖ = 1 := by
  have hz : 0 < ‖z.val‖ := by linarith
  change ‖(max (1 - (1:ℝ)/2) ‖z.val‖)⁻¹ • z.val‖ = 1
  rw [norm_smul,max_eq_right (by linarith : 1 - (1:ℝ)/2 ≤ ‖z.val‖),Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hz),inv_mul_cancel₀ hz.ne']

variable (γ : B → C(Circle,S))

def slide (b : B) : C(Disc,C(I,Space γ)) :=
  ContinuousMap.curry ((cap γ b).comp ⟨_,bulge_cont⟩)

def push (x : Space γ) : C(I,Space γ) :=
  Sum.elim (fun s => ContinuousMap.const I (base γ s))
    (fun a => slide γ a.1 (includeCore a.2)) x.val

theorem push_fill (b : B) (z : Disc) : push γ (fill γ b z) = slide γ b z := by
  unfold RudolphCaps5Glue.fill
  split
  · rfl
  next h =>
    apply ContinuousMap.ext
    intro t
    change base γ (γ b (polar z h)) = fill γ b (bulge z t)
    rw [bulge_fix z (le_antisymm z.property (le_of_not_gt h)) t]
    exact (fillEdge b (polar z h)).symm

theorem push_cont : Continuous (push γ) := by
  apply (quotient γ).continuous_iff.mpr
  refine continuous_sum_dom.mpr ⟨?_,continuous_sigma_iff.mpr ?_⟩
  · have h : Continuous (fun st : S × I => base γ st.1) :=
      (closes γ).continuous.comp continuous_fst
    exact (ContinuousMap.curry (⟨_,h⟩ : C(S × I,Space γ))).continuous
  intro b
  change Continuous (fun z => push γ (fill γ b z))
  simp_rw [push_fill]
  exact (slide γ b).continuous

theorem outer_open : IsOpen (outer γ) := by
  apply isOpen_coinduced.mpr
  refine isOpen_sum_iff.mpr ⟨isOpen_univ,isOpen_sigma_iff.mpr ?_⟩
  intro b
  change IsOpen (fill γ b ⁻¹' outer γ)
  have eq : fill γ b ⁻¹' outer γ = {z : Disc | 1/2 < ‖z.val‖} := by
    ext z
    change fill γ b z ∈ outer γ ↔ 1/2 < ‖z.val‖
    unfold RudolphCaps5Glue.fill
    split
    · exact Iff.rfl
    next h =>
      change True ↔ _
      exact iff_of_true trivial (by linarith)
  rw [eq]
  exact isOpen_lt continuous_const (by fun_prop)

theorem in_disk (e : Edge ↥(inside γ)) :
    ∃ (b : B) (a : Edge Core), ∀ t, inc (inside γ) (e t) = disk γ b (a t) := by
  let f := (inc (inside γ)).comp e
  obtain ⟨b,hb⟩ := mem_iUnion.mp (e 0).property
  let A := ⋃ (c : B) (_ : c ≠ b), range (disk γ c)
  have op : IsOpen A :=
    isOpen_iUnion (fun c => isOpen_iUnion (fun _ => (chart γ c).isOpen_range))
  have dis : Disjoint (range (disk γ b)) A := by
    rw [disjoint_left]
    rintro _ ⟨z,rfl⟩ h
    obtain ⟨c,h⟩ := mem_iUnion.mp h
    obtain ⟨ne,w,eq⟩ := mem_iUnion.mp h
    exact ne (inject eq).1
  have sub : range f ⊆ range (disk γ b) ∪ A := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨c,hc⟩ := mem_iUnion.mp (e t).property
    by_cases h : c = b
    · exact Or.inl (h ▸ hc)
    exact Or.inr (mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨h,hc⟩⟩)
  have rf := (isPreconnected_range f.continuous).subset_left_of_subset_union
    (chart γ b).isOpen_range op dis sub ⟨f 0,mem_range_self _,hb⟩
  choose a ha using fun t => rf (mem_range_self t)
  have hc : Continuous a := (chart γ b).isEmbedding.continuous_iff.mpr
    (show Continuous (disk γ b ∘ a) by rw [show disk γ b ∘ a = f from funext ha]; exact f.continuous)
  exact ⟨b,⟨a,hc⟩,fun t => (ha t).symm⟩

theorem collar : Collar_Stmt := by
  intro S B _ γ
  let P : C(Space γ,C(I,Space γ)) := ⟨_,push_cont γ⟩
  let H : C(I × Space γ,Space γ) :=
    ⟨fun x => P.uncurry (x.2,x.1),P.uncurry.continuous.comp continuous_swap⟩
  let F : C(Space γ,Space γ) := ⟨fun x => H (1,x),by fun_prop⟩
  refine ⟨outer_open γ,isOpen_iUnion (fun c => (chart γ c).isOpen_range),?_,F,
    ⟨⟨H,?_,fun _ => rfl⟩⟩,fun _ => rfl,?_,?_⟩
  · apply eq_univ_of_forall
    rintro ⟨x|⟨b,z⟩⟩
    · exact Or.inl trivial
    exact Or.inr (mem_iUnion.mpr ⟨b,z,rfl⟩)
  · rintro ⟨x|⟨b,z⟩⟩
    · rfl
    change fill γ b (bulge (includeCore z) 0) = disk γ b z
    rw [bulge_start,fillCore]
  · rintro ⟨x|⟨b,z⟩⟩ hx
    · exact ⟨x,rfl⟩
    let w := bulge (includeCore z) 1
    have hw : ¬ ‖w.val‖ < 1 := (bulge_end (includeCore z) hx).ge.not_gt
    exact ⟨_,(fillEdge b (polar w hw)).symm⟩
  intro e
  obtain ⟨b,a,ha⟩ := in_disk γ e
  let d : Edge Disc :=
    ⟨fun t => bulge (includeCore (a t)) 1,
      bulge_cont.comp (show Continuous (fun t => (includeCore (a t),(1 : I))) by
        unfold includeCore; fun_prop)⟩
  refine ⟨b,d,ContinuousMap.ext (fun t => ?_),?_⟩
  · change F (inc (inside γ) (e t)) = cap γ b (d t)
    rw [ha]
    rfl
  intro t ht
  rw [ha] at ht
  exact bulge_end _ ht

theorem disc : Disc_Stmt := by
  intro z
  let o : Disc := ⟨0,by simp⟩
  let H : (ContinuousMap.const Disc o).Homotopy (ContinuousMap.id Disc) := {
    toFun := fun x => ⟨(x.1:ℝ) • x.2.val, by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg x.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) x.1.2.2).trans x.2.property⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => Subtype.ext (by simp [o])
    map_one_left := fun _ => Subtype.ext (by simp) }
  obtain ⟨u,hu⟩ := prism ℝ H z
  have zz : z.val (ContinuousMap.const I o) = 0 := by
    have h : z.val (ContinuousMap.const I o) + z.val (ContinuousMap.const I o) =
        z.val (ContinuousMap.const I o) := z.property (ContinuousMap.const Δ2 o)
    exact (add_eq_right.mp h)
  refine ⟨fun x => u x - u (edge 1),?_,sub_self _⟩
  intro e
  have he : z.val e - z.val (ContinuousMap.const I o) = u (e 1) - u (e 0) := hu e
  rw [zz,sub_zero] at he
  rw [he,sub_sub_sub_cancel_right]

end Frontier.RudolphCohom6Radial
end
