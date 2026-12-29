module

public import Frontier.RudolphPatch7.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
open Canon Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict Frontier.RudolphCohom6Collar
  Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Cup
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphCaps5Open
variable {X Y S B D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
namespace Frontier.RudolphPatch7

open Frontier.RudolphBand7 Frontier.RudolphHaus7
lemma polar_norm (z : Circle) (t : I) : ‖(polarPoint z t).val‖ = 1 - (t:ℝ)/2 := by
  simp only [polarPoint,norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,
    abs_of_pos (show (0:ℝ) < 1-t.val/2 by linarith [t.2.2])]

lemma polar_zero (z : Circle) : polarPoint z 0 = edge z := by
  exact Subtype.ext (by simp [polarPoint,edge])

lemma polar_open (z : Core) (hz : 1/2 < ‖z.val‖) :
    ∃ w t, t ≠ (1 : I) ∧ polarPoint w t = includeCore z := by
  have pos : 0 < ‖z.val‖ := by linarith
  let w : Circle := ⟨‖z.val‖⁻¹ • z.val,by
    change _ ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']⟩
  let t : I := ⟨2*(1-‖z.val‖),by constructor <;> linarith [z.property]⟩
  refine ⟨w,t,fun h => ?_,?_⟩
  · have : 2*(1-‖z.val‖) = 1 := congrArg Subtype.val h
    linarith
  exact Subtype.ext (show (1-(t:ℝ)/2) • (‖z.val‖⁻¹ • z.val) = z.val by
    rw [show 1-(t:ℝ)/2 = ‖z.val‖ from by unfold t;simp,smul_smul,mul_inv_cancel₀ pos.ne',one_smul])

lemma descend_range {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space X] [T2Space S]
    (p : W → X) (q : W → S) (cp : Continuous p) (cq : Continuous q)
    (eq : ∀ u v, p u = p v ↔ q u = q v) :
    ∃ f : C(↥(range p),S), IsEmbedding f ∧ ∀ w, f ⟨p w,mem_range_self w⟩ = q w := by
  let r := Set.rangeFactorization p
  choose i hi using (Set.rangeFactorization_surjective (f := p))
  have cr : Continuous r := cp.subtype_mk _
  have hr := cr.isClosedMap.isQuotientMap cr (Set.rangeFactorization_surjective (f := p))
  have h (w) : q (i (r w)) = q w := (eq _ _).mp (congrArg Subtype.val (hi _))
  have cf : Continuous (q ∘ i) := hr.continuous_iff.mpr (cq.congr (fun w => (h w).symm))
  have inj : Function.Injective (q ∘ i) := by
    intro u v he
    rw [← hi u,← hi v]
    exact Subtype.ext ((eq _ _).mpr he)
  let _ : CompactSpace ↥(range p) := isCompact_iff_compactSpace.mp (isCompact_range cp)
  exact ⟨⟨_,cf⟩,(cf.isClosedEmbedding inj).isEmbedding,h⟩

variable {A : Set Y} {γ : B → C(Circle,↥A)}

def imageStrip (γ : B → C(Circle,↥A)) (p : (B × Circle) × I) :=
  RudolphCaps5Glue.fill γ p.1.1 (polarPoint p.1.2 p.2)

lemma image_zero (b : B) (z : Circle) :
    imageStrip γ ((b,z),0) = base γ (γ b z) := by
  change RudolphCaps5Glue.fill γ b (polarPoint z 0) = _
  rw [polar_zero,fillEdge]

lemma image_pos (b : B) (z : Circle) {t : I} (ht : t ≠ 0) :
    ∃ c : Core, c.val = (polarPoint z t).val ∧ imageStrip γ ((b,z),t) = disk γ b c := by
  have pos : 0 < (t:ℝ) := lt_of_le_of_ne t.2.1 (fun h => ht (Subtype.ext h.symm))
  have h : ‖(polarPoint z t).val‖ < 1 := by rw [polar_norm];linarith
  exact ⟨⟨_,h⟩,rfl,dite_eq_left h⟩

variable [TopologicalSpace B]

lemma mixed (s : Strip A γ) (u : A) (p : (B × Circle) × I) :
    u.val = s.e p ↔ base γ u = imageStrip γ p := by
  rcases p with ⟨⟨b,z⟩,t⟩
  by_cases ht : t = 0
  · subst t
    rw [s.start,image_zero]
    exact ⟨fun h => congrArg (base γ) (Subtype.ext h),
      fun h => congrArg Subtype.val ((closes γ).injective h)⟩
  obtain ⟨c,_,hc⟩ := image_pos (γ := γ) b z ht
  rw [hc]
  exact ⟨fun h => (ht ((s.enters _ _).mp (h ▸ u.property))).elim,
    fun h => by have bad := congrArg Space.val h; cases bad⟩

lemma image_inj (s : Strip A γ) : Function.Injective (imageStrip γ) := by
  rintro ⟨⟨b,z⟩,t⟩ ⟨⟨c,w⟩,u⟩ h
  by_cases ht : t = 0
  · subst t
    rw [image_zero] at h
    exact s.inj ((s.start _ _).trans ((mixed s _ _).mpr h))
  by_cases hu : u = 0
  · subst u
    rw [image_zero] at h
    exact s.inj (((mixed s _ _).mpr h.symm).symm.trans (s.start _ _).symm)
  obtain ⟨a,ha,ea⟩ := image_pos (γ := γ) b z ht
  obtain ⟨d,hd,ed⟩ := image_pos (γ := γ) c w hu
  obtain ⟨rfl,eq⟩ := RudolphCaps5Glue.inject (ea.symm.trans (h.trans ed))
  have e := ha.symm.trans ((congrArg Subtype.val eq).trans hd)
  have et := congrArg norm e
  rw [polar_norm,polar_norm] at et
  have tu : t = u := Subtype.ext (by linarith)
  subst u
  have zw : z = w := by
    change (1-(t:ℝ)/2) • (z:ℂ) = (1-(t:ℝ)/2) • (w:ℂ) at e
    apply_fun (fun v : ℂ => (1-(t:ℝ)/2)⁻¹ • v) at e
    have hn : 1-(t:ℝ)/2 ≠ 0 := by linarith [t.2.2]
    simp only [inv_smul_smul₀ hn] at e
    exact Subtype.ext e
  rw [zw]

theorem patch : Patch_Stmt := by
  intro Y B _ _ _ _ _ _ A γ cl s
  let _ : CompactSpace ↥A := isCompact_iff_compactSpace.mp cl.isCompact
  let _ := (haus γ).2
  let p := Sum.elim (inc A) s.e
  let q := Sum.elim (base γ) (imageStrip γ)
  have cp : Continuous p := continuous_sum_dom.mpr ⟨(inc A).continuous,s.e.continuous⟩
  have cq : Continuous q := by
    refine continuous_sum_dom.mpr ⟨(attach γ).continuous,?_⟩
    have cf : Continuous (fun x : B × Disc => RudolphCaps5Glue.fill γ x.1 x.2) :=
      continuous_prod_of_discrete_left.mpr (cont γ)
    exact cf.comp (show Continuous (fun x : (B × Circle) × I =>
      (x.1.1,polarPoint x.1.2 x.2)) by unfold polarPoint; fun_prop)
  have eq (u v) : p u = p v ↔ q u = q v := by
    rcases u with a|a <;> rcases v with b|b
    · exact ⟨fun h => congrArg (base γ) (Subtype.ext h),
        fun h => congrArg Subtype.val ((closes γ).injective h)⟩
    · exact mixed s a b
    · exact ⟨fun h => ((mixed s b a).mp h.symm).symm,fun h => ((mixed s b a).mpr h.symm).symm⟩
    exact ⟨fun h => congrArg (imageStrip γ) (s.inj h),fun h => congrArg s.e (image_inj s h)⟩
  obtain ⟨j,ej,hj⟩ := descend_range p q cp cq eq
  let U := A ∪ s.e '' {x | x.2 ≠ 1}
  have sub : U ⊆ range p := by
    rintro x (h|⟨a,_,rfl⟩)
    · exact ⟨.inl ⟨_,h⟩,rfl⟩
    exact ⟨.inr a,rfl⟩
  let f := j.comp (ContinuousMap.inclusion sub)
  have fix (x : A) : f ⟨x.val,Or.inl x.property⟩ = base γ x := hj (.inl x)
  have go (a : (B × Circle) × I) (ha : a.2 ≠ 1) :
      f ⟨s.e a,Or.inr ⟨a,ha,rfl⟩⟩ = imageStrip γ a := hj (.inr a)
  have rd (b : B) (z : Core) (hz : 1/2 < ‖z.val‖) : disk γ b z ∈ range f := by
    obtain ⟨a,t,ht,he⟩ := polar_open z hz
    refine ⟨_,(go ((b,a),t) ht).trans ?_⟩
    change RudolphCaps5Glue.fill γ b (polarPoint a t) = _
    rw [he,fillCore]
  have rr : range f = outer γ := by
    ext x
    constructor
    · rintro ⟨⟨y,h|⟨⟨⟨b,z⟩,t⟩,ht,rfl⟩⟩,rfl⟩
      · rw [fix ⟨y,h⟩]
        exact trivial
      change t ≠ 1 at ht
      rw [go ((b,z),t) ht]
      by_cases ht' : t = 0
      · subst t;rw [image_zero]; exact trivial
      obtain ⟨c,hc,h⟩ := image_pos (γ := γ) b z ht'
      rw [h]
      change 1/2 < ‖c.val‖
      have lt : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))
      rw [hc,polar_norm]
      linarith
    rcases x with ⟨a|⟨b,z⟩⟩
    · exact fun _ => ⟨_,fix a⟩
    exact rd b z
  refine ⟨⟨U,s.opened,fun _ h => Or.inl h,f,⟨ej.comp (IsEmbedding.inclusion sub),
    rr.symm ▸ outer_open γ⟩,fix,?_,?_⟩⟩
  · rintro ⟨x,h|⟨⟨⟨b,z⟩,t⟩,ht,rfl⟩⟩ hn
    · exact (hn h).elim
    have n : t ≠ 0 := fun h => hn ((s.enters _ _).mpr h)
    obtain ⟨c,_,hc⟩ := image_pos (γ := γ) b z n
    rw [go ((b,z),t) ht,hc]
    exact mem_iUnion.mpr ⟨b,c,rfl⟩
  intro b
  let z : Core := ⟨(3:ℂ)/4,by norm_num⟩
  exact ⟨z,rd b z (by norm_num [z])⟩

end Frontier.RudolphPatch7
end
