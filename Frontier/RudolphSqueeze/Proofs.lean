module

public import Frontier.RudolphSqueeze.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSqueeze
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphSmall Frontier.RudolphMayer Frontier.RudolphOriented Frontier.RudolphCapCycle Frontier.RudolphSmooth Frontier.RudolphCapPage Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X] {d : Loop} {e : OpenPartialHomeomorph E E} {a r : ℝ}
    {φ : C(↥(outer e a),Circle)} {F : Motion ↥(outer e a)} {s : Bool}

def denom (z : ↥disk2) (t : I) : ℝ := max (1-(t:ℝ)/2) ‖z.val‖
theorem pos (z : ↥disk2) (t : I) : 0 < denom z t :=
  lt_of_lt_of_le (by linarith [t.property.2] : (0:ℝ) < 1-(t:ℝ)/2) (le_max_left _ _)

def swell (z : ↥disk2) (t : I) : ↥disk2 :=
  ⟨(denom z t)⁻¹ • z.val,by
    change ‖_‖ ≤ (1:ℝ)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos z t).le),inv_mul_le_iff₀ (pos z t),mul_one]
    exact le_max_right _ _⟩

theorem sphere (z : ↥disk2) (hz : z.val ∈ circle1) (t : I) : swell z t = z := by
  have h : denom z t = 1 := by
    unfold denom
    rw [show ‖z.val‖ = 1 from hz,max_eq_right (by linarith [t.property.1])]
  exact Subtype.ext (by simp [swell,h])

theorem enter (z : ↥disk2) (hz : 1/2 < ‖z.val‖) : (swell z 1).val ∈ circle1 := by
  have h : denom z 1 = ‖z.val‖ := max_eq_right (by change 1-(1:ℝ)/2 ≤ _; linarith)
  change ‖(denom z 1)⁻¹ • z.val‖ = (1:ℝ)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos z 1).le),h,inv_mul_cancel₀ (by linarith)]

theorem glue {Z : Type} [TopologicalSpace Z] (L : Quot (bindRim e a φ) ≃ₜ X)
    (i : C(↥(page φ),Z)) (j : C(↥disk2,Z))
    (eq : ∀ y z, z.val ∈ circle1 → L (Quot.mk _ (.inl y)) = L (Quot.mk _ (.inr z)) → i y = j z) :
    ∃ f : C(X,Z), (∀ y, f (L (Quot.mk _ (.inl y))) = i y) ∧
      ∀ z, f (L (Quot.mk _ (.inr z))) = j z := by
  let g := Sum.elim (⇑i) (⇑j)
  have ok (u v) (h : bindRim e a φ u v) : g u = g v := by
    obtain ⟨y,z,hz,he,rfl,rfl⟩ := h
    exact eq y z hz (congrArg L (Quot.sound ⟨y,z,hz,he,rfl,rfl⟩))
  let f : C(Quot (bindRim e a φ),Z) := ⟨Quot.lift g ok,
    continuous_quot_lift ok (i.continuous.sumElim j.continuous)⟩
  exact ⟨f.comp ⟨L.symm,L.symm.continuous⟩,
    fun y => congrArg f (L.symm_apply_apply _),fun z => congrArg f (L.symm_apply_apply _)⟩

theorem rim (T : Tube d e r) (ha : 0 < a) (lt : a < r) (m : Matches s φ F)
    (z : ↥disk2) (hz : z.val ∈ circle1) :
    ∃ y : ↥(page φ), Quot.mk (bindRim e a φ) (.inl y) = Quot.mk _ (.inr z) := by
  have seam : e (z.val,(a:ℂ)) ∈ RudolphDiskExterior.seam e a :=
    ⟨_,⟨hz,by change (a:ℂ) ∈ Metric.sphere (0:ℂ) a
              rw [Metric.mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg ha.le]⟩,rfl⟩
  rw [← (RudolphDiskExterior.boundary d e r T a ha lt).2.2.2.2.1] at seam
  let x : ↥(outer e a) := ⟨_,seam.1⟩
  let p : Solid := (z,⟨1,by simp [circle1]⟩)
  have eq : x.val = e (coord a true p) := by simp [p,coord,x,Complex.real_smul]
  have hx : φ x = 1 := by
    rw [(m.2 x p hz eq).1]
    change orient s 1 = 1
    cases s <;> simp [orient]
  exact ⟨⟨x,hx⟩,Quot.sound ⟨_,z,hz,rfl,rfl,rfl⟩⟩

theorem closed : Closed_Stmt := by
  intro X _ d e a r φ F s T ha lt m L v j left fixed van
  let i : C(↥(page φ),X) := ⟨fun y => L (Quot.mk _ (.inl y)),
    L.continuous.comp (continuous_quot_mk.comp continuous_inl)⟩
  let b : C(↥disk2,X) := ⟨fun z => L (Quot.mk _ (.inr z)),
    L.continuous.comp (continuous_quot_mk.comp continuous_inr)⟩
  have emb : Topology.IsEmbedding i := by
    apply Topology.IsEmbedding.of_comp i.continuous j.continuous
    rw [show j ∘ i = fun y => y.val.val from funext left]
    exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have cover (x : X) : (∃ y, x = i y) ∨ ∃ z, x = b z := by
    obtain ⟨w,rfl⟩ := L.surjective x
    obtain ⟨u,rfl⟩ := Quot.exists_rep w
    cases u with
    | inl y => exact .inl ⟨y,rfl⟩
    | inr z => exact .inr ⟨z,rfl⟩
  have act (y) : v (i y) ∈ Set.range i := by
    rcases cover (v (i y)) with ⟨w,hw⟩|⟨z,hz⟩
    · exact ⟨w,hw.symm⟩
    · have he : i y = b z := v.injective (hz.trans (fixed z).symm)
      exact ⟨y,he.trans hz.symm⟩
  obtain ⟨w,wi,wb⟩ := glue L (ContinuousMap.const _ (1:ℝ))
    ⟨fun z => ‖z.val‖,by fun_prop⟩ (fun y z hz _ => (show ‖z.val‖ = 1 from hz).symm)
  let B : C(↥disk2 × I,X) := ⟨fun u => b (swell u.1 u.2),by
    apply b.continuous.comp
    apply Continuous.subtype_mk
    have h : Continuous (fun u : ↥disk2 × I => denom u.1 u.2) := by unfold denom; fun_prop
    exact (h.inv₀ (fun u => (pos u.1 u.2).ne')).smul (continuous_subtype_val.comp continuous_fst)⟩
  let J : C(↥(page φ) × I,X) := ⟨fun u => i u.1,by fun_prop⟩
  obtain ⟨G,Gi,Gb⟩ := glue L J.curry B.curry (fun y z hz eq =>
    ContinuousMap.ext fun t => show i y = b (swell z t) from by rw [sphere z hz]; exact eq)
  have l (y t) : G (i y) t = i y := DFunLike.congr_fun (Gi y) t
  have r' (z t) : G (b z) t = b (swell z t) := DFunLike.congr_fun (Gb z) t
  let f : C(X,X) := ⟨fun x => G.uncurry (x,1),by fun_prop⟩
  have hom : Nonempty ((ContinuousMap.id X).Homotopy f) := by
    refine ⟨⟨⟨fun u => G.uncurry (u.2,u.1),by fun_prop⟩,?_,fun _ => rfl⟩⟩
    intro x
    change G x 0 = x
    rcases cover x with ⟨y,rfl⟩|⟨z,rfl⟩
    · exact l _ _
    rw [r']
    have den : denom z 0 = 1 := by simp [denom,max_eq_left (show ‖z.val‖ ≤ 1 from z.property)]
    exact congrArg b (Subtype.ext (by simp [swell,den]))
  refine hold v i emb van act {x | 1/2 < w x} {x | w x < 1}
    (isOpen_lt continuous_const w.continuous) (isOpen_lt w.continuous continuous_const)
    (Set.eq_univ_of_forall (fun x => show 1/2 < w x ∨ w x < 1 from by by_cases t : 1/2 < w x; exact .inl t; exact .inr (by linarith))) f hom ?_ ?_
  · intro x hx
    change 1/2 < w x at hx
    change G x 1 ∈ Set.range i
    rcases cover x with ⟨y,rfl⟩|⟨z,rfl⟩
    · exact ⟨y,(l _ _).symm⟩
    rw [r']
    have h : 1/2 < ‖z.val‖ := hx.trans_eq (wb z)
    obtain ⟨y,hy⟩ := rim T ha lt m _ (enter z h)
    exact ⟨y,congrArg L hy⟩
  · intro x hx
    change w x < 1 at hx
    change v (G x 1) = G x 1
    rcases cover x with ⟨y,rfl⟩|⟨z,rfl⟩
    · exact False.elim ((lt_irrefl (1:ℝ)) (lt_of_eq_of_lt (wi y).symm hx))
    rw [r']
    exact fixed _

theorem slice_hold : Slice_Stmt := by
  intro d e a r φ F s T ha lt hf Φ M P ext fixed x Z h D i proj
  let j : C(Slice Z (full d e a) h,E) :=
    ⟨fun y => (i y).val.val.val,by fun_prop⟩
  apply closed T ha lt hf (P.trans i.symm) (D.act 1) j
  · intro y
    change (i (i.symm (P (Quot.mk _ (.inl y))))).val.val.val = _
    rw [i.apply_symm_apply]
    have eq := ext y 0
    rwa [M.start,F.start] at eq
  intro z
  apply i.injective
  let t := P (Quot.mk _ (.inr z))
  change i (D.act 1 (i.symm t)) = i (i.symm t)
  rw [i.apply_symm_apply]
  apply Subtype.ext
  apply Subtype.ext
  rw [proj,D.positive]
  have e : (⟨Z.proj (i.symm t).val,(i.symm t).property.1⟩ : ↥(full d e a)) = t.val :=
    Subtype.ext ((proj _).symm.trans (congrArg (fun y => y.val.val) (i.apply_symm_apply t)))
  rw [e]
  exact congrArg Subtype.val (fixed z)

end
end Frontier.RudolphSqueeze
