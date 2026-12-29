module

public import Frontier.RudolphCohom6Restrict.Statements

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
namespace Frontier.RudolphCohom6Restrict

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Frontier.RudolphCohom6Radial

variable (γ : B → C(Circle,S))

theorem boundary (b : B) : (cap γ b).comp perim = (attach γ).comp (γ b) :=
  ContinuousMap.ext (fillEdge b)

theorem descend {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Z,Y)) (hg : IsEmbedding g) (h : ∀ x, f x ∈ range g) :
    ∃ t : C(X,Z), g.comp t = f := by
  choose t ht using h
  have eq : g ∘ t = f := funext ht
  exact ⟨⟨t,hg.continuous_iff.mpr (eq.symm ▸ f.continuous)⟩,ContinuousMap.ext ht⟩

theorem mono : Mono_Stmt := by
  intro S B _ γ
  refine (injective_iff_map_eq_zero _).2 ?_
  intro x hx
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hz : pre ℝ (attach γ) z ∈ exacts ℝ S := (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨u,hu⟩ := hz
  choose g hg hg₁ using fun b => disc (pre ℝ (cap γ b) z)
  let f (x : Space γ) : ℝ := Sum.elim u
    (fun a => g a.1 (includeCore a.2) + u (γ a.1 1)) x.val
  have matchRim (b : B) (w : Circle) : g b (edge w) = u (γ b w) - u (γ b 1) := by
    let p := PathConnectedSpace.somePath (1 : Circle) w
    let a := p.toContinuousMap
    have e : (cap γ b).comp (perim.comp a) = (attach γ).comp ((γ b).comp a) :=
      ContinuousMap.ext fun t => fillEdge _ (a t)
    have h := hg b (perim.comp a)
    change z.val ((cap γ b).comp (perim.comp a)) = g b (edge (p 1)) - g b (edge (p 0)) at h
    rw [e,p.target,p.source,hg₁,sub_zero] at h
    have q := hu ((γ b).comp a)
    change z.val ((attach γ).comp ((γ b).comp a)) = u (γ b (p 1)) - u (γ b (p 0)) at q
    rw [p.target,p.source] at q
    exact h.symm.trans q
  have matchDisc (b : B) (w : Disc) : f (cap γ b w) = g b w + u (γ b 1) := by
    change f (fill γ b w) = _
    unfold RudolphCaps5Glue.fill
    split
    · rfl
    next h =>
      have e : g b w = u (γ b (polar w h)) - u (γ b 1) := matchRim b (polar w h)
      rw [e,sub_add_cancel]
      rfl
  obtain ⟨ou,ov,cov,F,⟨H⟩,_,outerF,insideF⟩ := collar γ
  rw [← LinearMap.id_apply (R := ℝ) (Submodule.Quotient.mk z : H1 ℝ (Space γ)),
    ← identity,homotopy ℝ H]
  apply (Submodule.Quotient.mk_eq_zero (exacts ℝ (Space γ))).mpr
  refine ⟨f ∘ F,RudolphCohom6Extend.local_exact ou ov cov (pre ℝ F z) _ ?_ ?_⟩
  · intro e
    obtain ⟨a,ha⟩ := descend (F.comp ((inc (outer γ)).comp e)) (attach γ)
      (closes γ).isEmbedding (fun t => outerF _ (e t).property)
    change z.val (F.comp ((inc (outer γ)).comp e)) =
      f ((F.comp ((inc (outer γ)).comp e)) 1) - f ((F.comp ((inc (outer γ)).comp e)) 0)
    rw [← ha]
    exact hu a
  intro e
  obtain ⟨b,d,ed,_⟩ := insideF e
  change z.val (F.comp ((inc (inside γ)).comp e)) =
    f ((F.comp ((inc (inside γ)).comp e)) 1) - f ((F.comp ((inc (inside γ)).comp e)) 0)
  rw [ed,ContinuousMap.comp_apply,ContinuousMap.comp_apply,matchDisc,matchDisc,
    add_sub_add_right_eq_sub]
  exact hg b d

theorem patch {U V : Set X} (ou : IsOpen U) (ov : IsOpen V) (cov : U ∪ V = univ)
    (z : closed ℝ ↥U) (g : X → ℝ)
    (agree : ∀ e : Edge ↥U, (∀ t, inc U (e t) ∈ V) →
      z.val e = g (inc U (e 1)) - g (inc U (e 0))) :
    ∃ w : closed ℝ X, ∀ e : Edge ↥U, w.val ((inc U).comp e) = z.val e := by
  classical
  let liftE (a : Edge X) (h : ∀ t, a t ∈ U) : Edge ↥U :=
    ⟨fun t => ⟨a t,h t⟩,a.continuous.subtype_mk _⟩
  let r (a : Edge X) :=
    if h : ∀ t, a t ∈ U then z.val (liftE a h) else g (a 1) - g (a 0)
  have rs (a : Edge ↥U) : r ((inc U).comp a) = z.val a :=
    dite_eq_left (fun t => (a t).property)
  have rt (a : Edge ↥V) : r ((inc V).comp a) = g (inc V (a 1)) - g (inc V (a 0)) := by
    unfold r
    split
    next h => exact agree (liftE _ h) (fun t => (a t).property)
    rfl
  have left : RudolphCohom6Extend.Local U r := by
    intro a
    rw [rs,rs,rs]
    exact z.property _
  have right : RudolphCohom6Extend.Local V r := by
    intro a
    rw [rt,rt,rt]
    change g (inc V (e01 a 1)) - g (inc V (e01 a 0)) +
      (g (inc V (e02 a 1)) - g (inc V (e01 a 1))) = g (inc V (e02 a 1)) - g (inc V (e01 a 0))
    abel
  obtain ⟨w,⟨hw,_⟩,_⟩ := RudolphCohom6Extend.extend ou ov cov r left right
  exact ⟨w,fun a => (hw a).trans (rs a)⟩

def rad (a : Core) : Circle :=
  if h : ¬ ‖(bulge (includeCore a) 1).val‖ < 1 then polar _ h else 1

theorem rad_val (a : Core) (h : 1/2 < ‖a.val‖) :
    edge (rad a) = bulge (includeCore a) 1 := by
  unfold rad
  rw [dite_eq_left (bulge_end (includeCore a) h).ge.not_gt]
  rfl

theorem image : Image_Stmt := by
  intro S B _ γ x
  constructor
  · rintro ⟨y,rfl⟩ b
    rw [← LinearMap.comp_apply,compose,← boundary,← compose,LinearMap.comp_apply]
    obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective _ (pull ℝ (cap γ b) y)
    obtain ⟨g,hg,_⟩ := disc z
    have h : (Submodule.Quotient.mk z : H1 ℝ Disc) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨g,hg⟩
    rw [← hz,h,map_zero]
  intro hx
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hz (b : B) : pre ℝ (γ b) z ∈ exacts ℝ Circle :=
    (Submodule.Quotient.mk_eq_zero _).mp (hx b)
  choose u hu using hz
  let P : C(Space γ,C(I,Space γ)) := ⟨_,push_cont γ⟩
  let F : C(↥(outer γ),Space γ) :=
    ⟨fun y => P.uncurry (y.val,1),P.uncurry.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)⟩
  have out : ∀ y, F y ∈ range (attach γ) := by
    rintro ⟨⟨s|⟨b,a⟩⟩,h⟩
    · exact ⟨s,rfl⟩
    refine ⟨γ b (rad a),?_⟩
    change base γ (γ b (rad a)) = fill γ b (bulge (includeCore a) 1)
    rw [← rad_val a h,fillEdge]
  obtain ⟨r,hr⟩ := descend F (attach γ) (closes γ).isEmbedding out
  let g (x : Space γ) : ℝ := Sum.elim (fun _ => 0) (fun a => u a.1 (rad a.2)) x.val
  have agree (e : Edge ↥(outer γ)) (h : ∀ t, inc (outer γ) (e t) ∈ inside γ) :
      (pre ℝ r z).val e = g (inc (outer γ) (e 1)) - g (inc (outer γ) (e 0)) := by
    let e' : Edge ↥(inside γ) := ⟨fun t => ⟨inc _ (e t),h t⟩,by fun_prop⟩
    obtain ⟨b,a,ha⟩ := in_disk γ e'
    have eq (t) : inc (outer γ) (e t) = disk γ b (a t) := ha t
    have rim (t) : edge (rad (a t)) = bulge (includeCore (a t)) 1 := by
      have q : inc (outer γ) (e t) ∈ outer γ := (e t).property
      rw [eq] at q
      exact rad_val _ q
    have hh : Continuous (fun t => rad (a t)) := by
      apply continuous_induced_rng.mpr
      change Continuous (fun t => (edge (rad (a t))).val)
      simp_rw [rim]
      exact continuous_subtype_val.comp (bulge_cont.comp
        (show Continuous (fun t => (includeCore (a t),(1:I))) by unfold includeCore; fun_prop))
    let d : Edge Circle := ⟨_,hh⟩
    have hrd : r.comp e = (γ b).comp d := by
      apply ContinuousMap.ext
      intro t
      apply (closes γ).injective
      change (attach γ).comp r (e t) = base γ (γ b (rad (a t)))
      rw [hr,← fillEdge,rim]
      change push γ (inc (outer γ) (e t)) 1 = _
      rw [eq]
      rfl
    rw [eq,eq]
    change z.val (r.comp e) = u b (rad (a 1)) - u b (rad (a 0))
    rw [hrd]
    exact hu _ d
  obtain ⟨ou,ov,cov,_⟩ := collar γ
  obtain ⟨w,hw⟩ := patch ou ov cov _ g agree
  refine ⟨Submodule.Quotient.mk w,congrArg Submodule.Quotient.mk ?_⟩
  apply Subtype.ext
  funext e
  let a : Edge ↥(outer γ) := ⟨fun t => ⟨base γ (e t),trivial⟩,
    ((closes γ).continuous.comp e.continuous).subtype_mk _⟩
  have ra : r.comp a = e := by
    apply ContinuousMap.ext
    intro t
    apply (closes γ).injective
    change (attach γ).comp r (a t) = _
    rw [hr]
    rfl
  change w.val ((inc _).comp a) = z.val e
  rw [hw]
  change z.val (r.comp a) = _
  rw [ra]

end Frontier.RudolphCohom6Restrict
end
