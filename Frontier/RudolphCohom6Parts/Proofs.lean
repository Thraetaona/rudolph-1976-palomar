module

public import Frontier.RudolphCohom6Parts.Statements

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
namespace Frontier.RudolphCohom6Parts

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphPair5
open Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Locus Frontier.RudolphCohom6Restrict
open Frontier.RudolphReduce5 Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Moves
  Frontier.RudolphTowers Frontier.RudolphPlaces Frontier.RudolphYLine Frontier.RudolphRimAction
  Frontier.RudolphZSurface
open Frontier.RudolphCohom6Collar
open Frontier.RudolphCohom6Disks
open Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Identify
open scoped Classical

theorem same_edge (e : Edge X) (t : I) : ZerothHomotopy.mk (e t) = ZerothHomotopy.mk (e 0) :=
  by
    let p : Path (0:I) t := ⟨⟨fun x => x*t,by fun_prop⟩,by simp,by simp⟩
    exact (ZerothHomotopy.sound (p.map e.continuous)).symm

theorem same_tri (d : Tri X) (t : Δ2) : ZerothHomotopy.mk (d t) = ZerothHomotopy.mk (d v₀) := by
  let p : Path v₀ t := ⟨⟨fun x => blow (x,t),by fun_prop⟩,blow.apply_zero t,blow.apply_one t⟩
  exact (ZerothHomotopy.sound (p.map d.continuous)).symm

def subEdge (e : Edge X) (q : ZerothHomotopy X) (h : ZerothHomotopy.mk (e 0) = q) :
    Edge ↥(part q) := ⟨fun t => ⟨e t,(same_edge e t).trans h⟩,e.continuous.subtype_mk _⟩

def subTri (a : Tri X) (q : ZerothHomotopy X) (h : ZerothHomotopy.mk (a v₀) = q) :
    Tri ↥(part q) := ⟨fun t => ⟨a t,(same_tri a t).trans h⟩,a.continuous.subtype_mk _⟩

theorem split : Split_Stmt := by
  intro X _
  let f : H1 ℝ X →ₗ[ℝ] ((q : ZerothHomotopy X) → Coh q) :=
    LinearMap.pi fun q => pull ℝ (inc (part q))
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h (q) : pre ℝ (inc (part q)) z ∈ exacts ℝ ↥(part q) :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrFun hx q)
    choose u hu using h
    let g (x : X) := u (ZerothHomotopy.mk x) ⟨x,rfl⟩
    have ge (q) (x : part q) : g x.val = u q x := by
      rcases x with ⟨y,hy⟩
      change ZerothHomotopy.mk y = q at hy
      subst q
      rfl
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨g,fun e => ?_⟩
    let a := subEdge e _ rfl
    exact (hu _ a).trans (congrArg₂ (· - ·) (ge _ (a 1)).symm (ge _ (a 0)).symm)
  have sur : Function.Surjective f := by
    intro y
    choose z hz using fun q => Submodule.Quotient.mk_surjective (exacts ℝ ↥(part q)) (y q)
    let a (e : Edge X) := (z (ZerothHomotopy.mk (e 0))).val (subEdge e _ rfl)
    have same (q) (e : Edge ↥(part q)) : a ((inc (part q)).comp e) = (z q).val e := by
      generalize h : (inc (part q)).comp e = p
      have hq : ZerothHomotopy.mk (p 0) = q := h ▸ (e 0).property
      subst q
      have eq : subEdge p _ rfl = e := ContinuousMap.ext fun t =>
        Subtype.ext (DFunLike.congr_fun h.symm t)
      unfold a
      rw [eq]
    have ha : a ∈ closed ℝ X := by
      intro d
      let b := subTri d _ rfl
      exact ((congrArg₂ (· + ·) (same _ (e01 b)) (same _ (e12 b))).trans
        ((z _).property b)).trans (same _ (e02 b)).symm
    refine ⟨Submodule.Quotient.mk ⟨a,ha⟩,funext fun q => ?_⟩
    exact (congrArg Submodule.Quotient.mk (show pre ℝ (inc (part q)) ⟨a,ha⟩ = z q from
      Subtype.ext (funext (same q)))).trans (hz q)
  refine ⟨LinearEquiv.ofBijective f ⟨inj,sur⟩,fun _ _ => rfl,?_⟩
  intro v x q
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

def local1 (q : ZerothHomotopy X) : C₁ X →+ C₁ ↥(part q) :=
  lift fun e => if h : ZerothHomotopy.mk (e 0) = q then of (subEdge e q h) else 0

def local2 (q : ZerothHomotopy X) : C₂ X →+ C₂ ↥(part q) :=
  lift fun e => if h : ZerothHomotopy.mk (e v₀) = q then of (subTri e q h) else 0

theorem faces (q : ZerothHomotopy X) (z : C₂ X) :
    boundary2 (local2 q z) = local1 q (boundary2 z) := by
  suffices e : boundary2.comp (local2 q) = (local1 q).comp boundary2 from DFunLike.congr_fun e z
  apply lift_ext
  intro d
  simp only [AddMonoidHom.comp_apply,local2,lift_apply_of,boundary2,map_sub,map_add,local1]
  by_cases h : ZerothHomotopy.mk (d v₀) = q
  · rw [dite_eq_left h,dite_eq_left (show ZerothHomotopy.mk (e01 d 0) = q from h),
      dite_eq_left (show ZerothHomotopy.mk (e12 d 0) = q from (same_tri d ⟨(1,0),bot_le⟩).trans h),
      dite_eq_left (show ZerothHomotopy.mk (e02 d 0) = q from h),lift_apply_of]
    rfl
  have ne (t) : ¬ ZerothHomotopy.mk (d t) = q := fun ht => h ((same_tri d t).symm.trans ht)
  rw [dite_eq_right h,dite_eq_right (show ZerothHomotopy.mk (e01 d 0) ≠ q from h),
    dite_eq_right (show ZerothHomotopy.mk (e12 d 0) ≠ q from ne ⟨(1,0),bot_le⟩),
    dite_eq_right (show ZerothHomotopy.mk (e02 d 0) ≠ q from h),
    map_zero,zero_add,sub_zero]

theorem total (d : C₂ X) :
    ∃ T : Finset (ZerothHomotopy X), (∀ q ∉ T, local2 q d = 0) ∧
      ∀ R : Finset (ZerothHomotopy X), T ⊆ R →
        d = ∑ q ∈ R, push₂ (inc (part q)) (local2 q d) := by
  induction d using FreeAddCommGroup.induction_on with
  | zero => exact ⟨∅,by simp⟩
  | neg z h =>
    obtain ⟨T,t,a⟩ := h
    refine ⟨T,fun q hq => by rw [map_neg,t q hq,neg_zero],fun R hr => ?_⟩
    simp only [map_neg,Finset.sum_neg_distrib,neg_inj]
    exact a R hr
  | add z w h k =>
    obtain ⟨T,t,a⟩ := h
    obtain ⟨U,u,b⟩ := k
    refine ⟨T ∪ U,?_,fun R hr => ?_⟩
    · intro q hq
      rw [map_add,t q (fun v => hq (Finset.mem_union_left _ v)),
        u q (fun v => hq (Finset.mem_union_right _ v)),add_zero]
    simp only [map_add,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (a R (Finset.subset_union_left.trans hr))
      (b R (Finset.subset_union_right.trans hr))
  | of d =>
    let p := ZerothHomotopy.mk (d v₀)
    have clear (q) (h : p ≠ q) : local2 q (of d) = 0 := by
      rw [local2,lift_apply_of,dite_eq_right h]
    refine ⟨{p},fun q hq => clear q (fun e => hq (Finset.mem_singleton.mpr e.symm)),?_⟩
    intro R hr
    rw [Finset.sum_eq_single_of_mem p (hr (Finset.mem_singleton_self p))
      (fun q _ hq => by rw [clear q hq.symm,map_zero]),local2,lift_apply_of,
      dite_eq_left (show ZerothHomotopy.mk (d v₀) = p from rfl)]
    rfl

theorem sum : Sum_Stmt := by
  intro X _ d hd
  obtain ⟨T,h,e⟩ := total d
  exact ⟨T,fun q => local2 q d,fun q => by rw [faces,hd,map_zero],h,e _ (Finset.Subset.refl _)⟩

end Frontier.RudolphCohom6Parts
end
