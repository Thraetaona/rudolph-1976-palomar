module

public import Frontier.RudolphFilled.Statements
public import Frontier.RudolphDiskExterior.Proofs
public import Frontier.RudolphRimFill.Proofs
public import Frontier.RudolphCompact.Proofs
public import Frontier.RudolphSmoothBoundary.Proofs
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFilled
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphSingular Frontier.RudolphMeridian Frontier.RudolphCircle
  Frontier.RudolphSpace Frontier.RudolphSmoothBoundary FreeAddCommGroup Set
open scoped unitInterval
noncomputable section

variable {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}

private lemma seam_mem (T : Tube d e r) (ha : 0 < a) (lt : a < r) {z w : ℂ}
    (hz : z ∈ circle1) (hw : ‖w‖ = a) :
    e (z,w) ∈ outer e a ∩ wall e a := by
  rw [(RudolphDiskExterior.boundary d e r T a ha lt).2.2.2.2.1]
  exact ⟨(z,w),⟨hz,mem_sphere_zero_iff_norm.mpr hw⟩,rfl⟩

private lemma rim_map (T : Tube d e r) (ha : 0 < a) (lt : a < r) :
    ∃ f : C(↥(rim d),↥(outer e a)), Function.Surjective f ∧
      ∀ y, y.val.val ∈ outer e a → (f y).val = y.val.val := by
  obtain ⟨H,_,last,fix,sph⟩ := RudolphDiskExterior.retract d e r T a ha lt
  have sub := (RudolphDiskExterior.boundary d e r T a ha lt).2.2.1
  let f : C(↥(rim d),↥(outer e a)) := {
    toFun y := ⟨(H (1,y.val)).val,(sph _ _).mpr y.property,(last _).2⟩
    continuous_toFun := by fun_prop }
  have eq (y : ↥(rim d)) (hy : y.val.val ∈ outer e a) : (f y).val = y.val.val :=
    congrArg Subtype.val (fix 1 y.val ⟨le_of_eq hy.1,hy.2⟩)
  refine ⟨f,?_,eq⟩
  intro y
  let z : ↥(rim d) := ⟨⟨y.val,sub ⟨le_of_eq y.property.1,y.property.2⟩⟩,y.property.1⟩
  exact ⟨z,Subtype.ext (eq z y.property)⟩

theorem framing : Framing_Stmt := by
  intro k d hd e r T a ha lt
  obtain ⟨f,_,fix⟩ := rim_map T ha lt
  obtain ⟨l,h,y,hy⟩ := RudolphRimFill.longitude k d hd e r T a ha lt
  refine ⟨f.comp l,?_,push₂ f y,by rw [natural₂,hy]; rfl⟩
  intro u
  refine (fix (l u) ?_).trans (h u)
  rw [h]
  exact (seam_mem T ha lt (Circle.norm_coe (turn u)) (by
    rw [Complex.norm_real,Real.norm_of_nonneg ha.le])).1

theorem body : Body_Stmt := by
  intro xs k d hs hd e r T a ha lt
  obtain ⟨_,hc,sub,front,_,_⟩ := RudolphDiskExterior.boundary d e r T a ha lt
  obtain ⟨H,h₀,last,fix,_⟩ := RudolphDiskExterior.retract d e r T a ha lt
  have hk : IsCompact (K d e a) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,K,image_preimage_eq_inter_range,
      Subtype.range_coe,inter_eq_left.mpr sub]
    exact hc
  have hf : full d e a ⊆ K d e a := preimage_mono hc.isClosed.frontier_subset
  refine ⟨hk,hk.of_isClosed_subset (isClosed_frontier.preimage continuous_subtype_val) hf,
    hf,?_,RudolphCompact.disk k d hd ⟨H,h₀,_,hk,last⟩,?_⟩
  · obtain ⟨f,sur,_⟩ := rim_map T ha lt
    let _ := isPathConnected_iff_pathConnectedSpace.mp (connected_rim xs k d hs hd)
    have ho : IsPathConnected (outer e a) := by
      have h := isPathConnected_range (continuous_subtype_val.comp f.continuous)
      rwa [range_comp,sur.range_eq,image_univ,Subtype.range_coe] at h
    have hw : IsPathConnected (wall e a) := by
      have disk : IsPathConnected disk2 := by
        simpa [disk2,Metric.closedBall] using Metric.isPathConnected_closedBall
          (x := (0:ℂ)) zero_le_one
      have cir := isPathConnected_sphere (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num)
        (0 : ℂ) ha.le
      apply (disk.prod cir).image'
      apply e.continuousOn.mono
      intro p hp
      exact T.band ⟨hp.1,Metric.closedBall_subset_closedBall lt.le
        (Metric.sphere_subset_closedBall hp.2)⟩
    apply Topology.IsInducing.subtypeVal.isPathConnected_iff.mpr
    rw [full,image_preimage_eq_inter_range,Subtype.range_coe,
      inter_eq_left.mpr (hc.isClosed.frontier_subset.trans sub),front]
    exact ho.union hw ⟨_,seam_mem T ha lt (show (1:ℂ) ∈ circle1 by simp [circle1])
      (show ‖(a:ℂ)‖ = a by rw [Complex.norm_real,Real.norm_of_nonneg ha.le])⟩
  · intro G _ _ x π W reg
    have eq : range (fun y => H (1,y)) = K d e a := by
      exact subset_antisymm (range_subset_iff.mpr last) (fun y hy => ⟨y,fix _ y hy⟩)
    rw [← eq]
    exact RudolphCompact.lift reg H h₀

theorem cyclic : Cyclic_Stmt := by
  intro X _ x A conn hx t ht π Z reg one
  let y (n : ℤ) : Z.TotalSpace := ⟨x,n⟩
  have h₀ : y 0 ∈ Z.proj ⁻¹' A := hx
  have succ (j : ℤ) : JoinedIn (Z.proj ⁻¹' A) (y j) (y (j+1)) := by
    have u := reg.monodromy t j
    rw [transport,one] at u
    obtain ⟨q,he⟩ := u
    refine ⟨q,?_⟩
    intro a
    change Z.proj (q a) ∈ A
    rw [he]
    exact ht a
  have move (j : ℤ) : JoinedIn (Z.proj ⁻¹' A) (y 0) (y j) := by
    induction j using Int.induction_on with
    | zero => exact JoinedIn.refl h₀
    | succ n ih => exact ih.trans (succ _)
    | pred n ih =>
      have z := succ (-(n:ℤ)-1)
      rw [sub_add_cancel] at z
      exact ih.trans z.symm
  refine ⟨y 0,h₀,?_⟩
  intro u hu
  obtain ⟨⟨b,g⟩,hb,hj⟩ := sheets _ reg.cover _ conn x hx u hu
  change b = x at hb
  subst b
  exact (move g).trans hj.symm
private lemma pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X,Y)) (r : C(Y,X)) (ri : ∀ x, r (i x) = x)
    {b : Y} (t : Path b b) (ht : Integral t) (fix : ∀ u, i (r (t u)) = t u) :
    Integral (t.map r.continuous) := by
  have rt : push₁ r (of t.toContinuousMap) = of (t.map r.continuous).toContinuousMap := rfl
  have it : push₁ i (of (t.map r.continuous).toContinuousMap) = of t.toContinuousMap :=
    congrArg of (ContinuousMap.ext fix)
  have e : r.comp i = ContinuousMap.id X := ContinuousMap.ext ri
  have e₁ (c : C₁ X) : push₁ r (push₁ i c) = c := by
    rw [← show push₁ (r.comp i) c = push₁ r (push₁ i c) from
          map_comp_apply (f := fun w => i.comp w) (g := fun w => r.comp w) c,
        e]
    exact map_id_apply c
  have e₂ (c : C₂ X) : push₂ r (push₂ i c) = c := by
    rw [← show push₂ (r.comp i) c = push₂ r (push₂ i c) from
          map_comp_apply (f := fun w => i.comp w) (g := fun w => r.comp w) c,
        e]
    exact map_id_apply c
  constructor
  · intro c hc
    have D := ht.one (push₁ i c) (by rw [natural₁,hc,map_zero])
    obtain ⟨m,y,hy⟩ := D.exists
    refine ⟨m,⟨push₂ r y,by rw [natural₂,hy,map_sub,map_zsmul,rt,e₁]⟩,?_⟩
    rintro n ⟨w,hw⟩
    exact D.unique ⟨push₂ i w,by rw [natural₂,hw,map_sub,map_zsmul,it]⟩ ⟨y,hy⟩
  · intro c hc
    obtain ⟨y,hy⟩ := ht.two (push₂ i c) (by rw [natural₂,hc,map_zero])
    exact ⟨push₃ r y,by rw [natural₃,hy,e₂]⟩


theorem integral : Integral_Stmt := by
  intro d e r T a ha lt
  obtain ⟨H,_,last,fix,_⟩ := RudolphDiskExterior.retract d e r T a ha lt
  obtain ⟨_,hc,_,front,_,_⟩ := RudolphDiskExterior.boundary d e r T a ha lt
  let f : C(↥(complement d),↥(K d e a)) := ⟨fun y => ⟨H (1,y),last y⟩,by fun_prop⟩
  have hf (y : ↥(K d e a)) : f y.val = y := Subtype.ext (fix _ _ y.property)
  have sub : full d e a ⊆ K d e a := preimage_mono hc.isClosed.frontier_subset
  have atWall (y : ↥(complement d)) (w : ℂ) (hw : ‖w‖ = a)
      (hy : y.val = e (1,w)) : y ∈ full d e a := by
    change y.val ∈ frontier (RudolphDiskExterior.exterior e a)
    rw [front,hy]
    exact Or.inr (seam_mem T ha lt (by simp [circle1]) hw).2
  obtain ⟨x,hx,eq,h⟩ := meridian d e r T a ha lt
  have xw := atWall x (a:ℂ) (by rw [Complex.norm_real,Real.norm_of_nonneg ha.le]) eq
  have xf : (f x).val = x := fix _ x (sub xw)
  refine ⟨f x,by rw [xf]; exact ⟨hx,xw⟩,by rw [xf,eq],?_⟩
  intro s
  obtain ⟨t,ht,hr,hi⟩ := h s
  have wt (b : I) : t b ∈ full d e a := by
    apply atWall _ _ _ (ht b)
    cases s <;> simp [angle,Complex.norm_real,Real.norm_of_nonneg ha.le]
  have idt (b : I) : (f (t b)).val = t b := fix _ _ (sub (wt b))
  have ei' : ((t.map f.continuous).map continuous_subtype_val).toContinuousMap =
      t.toContinuousMap := ContinuousMap.ext idt
  refine ⟨t.map f.continuous,fun b => (congrArg Subtype.val (idt b)).trans (ht b),
    fun b => show (f (t b)).val ∈ _ by rw [idt]; exact ⟨hr b,wt b⟩,
    pull (RudolphSmall.incl _) f hf t hi idt,⟨?_,hi.two⟩⟩
  rw [ei']
  exact hi.one

end
end Frontier.RudolphFilled
