module

public import Frontier.RudolphCohom6Collar.Statements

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
namespace Frontier.RudolphCohom6Collar

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphPair5
open Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Locus Frontier.RudolphCohom6Restrict
theorem patch {U V : Set X} (ou : IsOpen U) (ov : IsOpen V) (cov : U ∪ V = univ)
    (z : closed ℝ ↥U) (g : X → ℝ)
    (agree : ∀ e : Edge ↥U, (∀ t, inc U (e t) ∈ V) →
      z.val e = g (inc U (e 1)) - g (inc U (e 0))) :
    ∃ w : closed ℝ X, (∀ e : Edge ↥U, w.val ((inc U).comp e) = z.val e) ∧ pre ℝ (inc V) w ∈ exacts ℝ ↥V := by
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
  obtain ⟨w,⟨hw,hv⟩,_⟩ := RudolphCohom6Extend.extend ou ov cov r left right
  exact ⟨w,fun a => (hw a).trans (rs a),g ∘ inc V,fun a => (hv a).trans (rt a)⟩


theorem extend : Extend_Stmt := by
  classical
  intro X B _ _ _ A γ C x hx
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hz (b : B) : pre ℝ (γ b) z ∈ exacts ℝ Circle :=
    (Submodule.Quotient.mk_eq_zero _).mp (hx b)
  choose u hu using hz
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  let j : C(B × Circle,↥A) :=
    ⟨fun p => γ p.1 p.2,continuous_prod_of_discrete_left.mpr (fun b => (γ b).continuous)⟩
  have hje : IsEmbedding j := (j.continuous.isClosedEmbedding C.joint).isEmbedding
  let G := Function.extend j (fun p => u p.1 p.2) (fun _ => 0)
  have gg (p) : G (j p) = u p.1 p.2 := Function.Injective.extend_apply hje.injective _ _ _
  let g : X → ℝ := Function.extend (inc C.U) (G ∘ C.r) (fun _ => 0)
  have ge (x : C.U) : g (inc C.U x) = G (C.r x) :=
    Function.Injective.extend_apply (show Function.Injective (inc C.U) from Subtype.val_injective) _ _ _
  have agree (e : Edge ↥C.U) (he : ∀ t, inc C.U (e t) ∈ Aᶜ) :
      (pre ℝ C.r z).val e = g (inc C.U (e 1)) - g (inc C.U (e 0)) := by
    obtain ⟨d,hd⟩ := descend (C.r.comp e) j hje (by
      intro t
      obtain ⟨b,w,h⟩ := C.lands (e t) (he t)
      exact ⟨(b,w),h.symm⟩)
    have lc : IsLocallyConstant (fun t => (d t).1) :=
      fun s => (isOpen_discrete s).preimage d.continuous.fst
    let b := (d 0).1
    let a : Edge Circle := ⟨fun t => (d t).2,d.continuous.snd⟩
    have eq : C.r.comp e = (γ b).comp a := by
      rw [← hd]
      exact ContinuousMap.ext fun t => congrArg j (show d t = (b,a t) from Prod.ext (lc.apply_eq_of_preconnectedSpace t 0) rfl)
    rw [ge,ge]
    change z.val (C.r.comp e) = G ((C.r.comp e) 1) - G ((C.r.comp e) 0)
    rw [eq]
    exact (hu b a).trans (congrArg₂ (· - ·) (gg (b,a 1)).symm (gg (b,a 0)).symm)
  have cov : C.U ∪ Aᶜ = univ := by
    apply eq_univ_of_forall
    exact fun x => (em (x ∈ A)).imp_left (fun h => C.trim h)
  obtain ⟨w,hw,hv⟩ := patch C.opened C.closed.isOpen_compl cov _ g agree
  refine ⟨Submodule.Quotient.mk w,(Submodule.Quotient.mk_eq_zero _).mpr hv,
    congrArg Submodule.Quotient.mk ?_⟩
  apply Subtype.ext
  funext e
  let a := (ContinuousMap.inclusion C.trim).comp e
  have eq : C.r.comp a = e := ContinuousMap.ext fun t => C.fixes (e t)
  change w.val ((inc C.U).comp a) = z.val e
  rw [hw]
  change z.val (C.r.comp a) = _
  rw [eq]

theorem cover : Cover_Stmt := by
  intro X B _ _ _ _ A γ C c mc M a ha nz b rd
  have cov : C.U ∪ Aᶜ = univ := eq_univ_of_forall fun x => (em (x ∈ A)).imp_left (fun h => C.trim h)
  have eq : b.orthogonal (vanishing A) = vanishing Aᶜ := by
    refine le_antisymm (locus mc M a ha nz b rd A C.closed.isCompact) ?_
    intro x hx y hy
    apply RudolphSeparate5.pair C.U Aᶜ C.opened C.closed.isOpen_compl cov a ha b rd hx y
    change pull ℝ (inc C.U) y = 0
    obtain ⟨H⟩ := C.deformation
    rw [homotopy ℝ H,← compose,LinearMap.comp_apply,show pull ℝ (inc A) y = 0 from hy,map_zero]
  refine ⟨eq,?_⟩
  rw [eq]
  ext x
  rw [RudolphCohom6Restrict.image]
  constructor
  · exact extend C x
  rintro ⟨y,hy,rfl⟩ d
  obtain ⟨t,⟨H⟩⟩ := C.slide d
  rw [← LinearMap.comp_apply,compose,homotopy ℝ H,← compose,LinearMap.comp_apply,
    show pull ℝ (inc Aᶜ) y = 0 from hy,map_zero]

end Frontier.RudolphCohom6Collar
end
