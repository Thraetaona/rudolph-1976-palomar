module

public import Frontier.RudolphCohom6Cup.Statements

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
namespace Frontier.RudolphCohom6Cup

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

theorem zero_patch {U V : Set X} (ou : IsOpen U) (ov : IsOpen V) (cov : U ∪ V = univ)
    (z : closed ℝ ↥U)
    (agree : ∀ e : Edge ↥U, (∀ t, inc U (e t) ∈ V) → z.val e = 0) :
    ∃ w : closed ℝ X, pre ℝ (inc U) w = z ∧ pre ℝ (inc V) w = 0 := by
  classical
  let liftE (a : Edge X) (h : ∀ t, a t ∈ U) : Edge ↥U :=
    ⟨fun t => ⟨a t,h t⟩,a.continuous.subtype_mk _⟩
  let r (a : Edge X) := if h : ∀ t, a t ∈ U then z.val (liftE a h) else 0
  have rs (a : Edge ↥U) : r ((inc U).comp a) = z.val a :=
    dite_eq_left (fun t => (a t).property)
  have rt (a : Edge ↥V) : r ((inc V).comp a) = 0 := by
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
    rw [rt,rt,rt,zero_add]
  obtain ⟨w,⟨hw,hv⟩,_⟩ := RudolphCohom6Extend.extend ou ov cov r left right
  exact ⟨w,Subtype.ext (funext fun a => (hw a).trans (rs a)),
    Subtype.ext (funext fun a => (hv a).trans (rt a))⟩

theorem clear {D : Type} [TopologicalSpace D] (F : C(D,S)) (inj : Function.Injective F)
    (ex : ∀ z : closed ℝ D, z ∈ exacts ℝ D) (x : H1 ℝ S) :
    ∃ z : closed ℝ S, Submodule.Quotient.mk z = x ∧ pre ℝ F z = 0 := by
  classical
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨u,hu⟩ := ex (pre ℝ F w)
  let g := Function.extend F u (fun _ => 0)
  have ge (a : D) : g (F a) = u a := Function.Injective.extend_apply inj _ _ _
  let d : closed ℝ S :=
    ⟨fun p => g (p 1) - g (p 0),by
      intro a
      change g (e01 a 1) - g (e01 a 0) + (g (e02 a 1) - g (e01 a 1)) = g (e02 a 1) - g (e01 a 0)
      abel⟩
  refine ⟨w-d,(Submodule.Quotient.eq _).mpr ?_,?_⟩
  · rw [sub_right_comm,sub_self,zero_sub]
    exact (exacts ℝ S).neg_mem (show d ∈ exacts ℝ S from ⟨g,fun _ => rfl⟩)
  apply Subtype.ext
  funext e
  change (pre ℝ F w).val e - (g (F (e 1)) - g (F (e 0))) = 0
  rw [hu,ge,ge,sub_self]

theorem natural (f : C(X,S)) (a b : closed ℝ S) (c : C₂ X) :
    cup a b (push₂ f c) = cup (pre ℝ f a) (pre ℝ f b) c := by
  suffices h : (cup a b).comp (push₂ f) = cup (pre ℝ f a) (pre ℝ f b)
    from DFunLike.congr_fun h c
  apply lift_ext
  intro t
  change cup a b (of (f.comp t)) = cup (pre ℝ f a) (pre ℝ f b) (of t)
  rw [cup,cup,lift_apply_of,lift_apply_of]
  rfl

theorem zero_left (z : closed ℝ X) (c : C₂ X) : cup 0 z c = 0 := by
  suffices h : cup 0 z = 0 from DFunLike.congr_fun h c
  apply lift_ext
  intro t
  rw [cup,lift_apply_of]
  exact zero_mul _

theorem evaluate : Evaluate_Stmt := by
  intro X B _ _ _ A γ C c hc
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  obtain ⟨F,inj,disks,inter⟩ := RudolphCohom6Disks.disks C
  let f := (attach γ).comp C.r
  have cov : C.U ∪ Aᶜ = univ := eq_univ_of_forall fun x => (em (x ∈ A)).imp_left (fun h => C.trim h)
  obtain ⟨d,hd,cut⟩ := close C.U Aᶜ C.opened C.closed.isOpen_compl cov f F inj inter
    (fills (B := B)).2 c hc
  refine ⟨d,hd,⟨F,disks,cut⟩,?_⟩
  obtain ⟨u,v,w,ed,_,ev,_⟩ := cut
  have pair (x : H1 ℝ (Space γ)) :
      ∃ (z : closed ℝ (Space γ)) (a : closed ℝ X), Submodule.Quotient.mk z = x ∧
        pre ℝ F z = 0 ∧ pre ℝ (inc C.U) a = pre ℝ f z ∧ pre ℝ (inc Aᶜ) a = 0 ∧
        (Submodule.Quotient.mk a : H1 ℝ X) ∈ vanishing Aᶜ ∧
        pull ℝ (inc A) (Submodule.Quotient.mk a) = pull ℝ (attach γ) x := by
    obtain ⟨z,rfl,hz⟩ := clear F inj (fills (B := B)).1 x
    obtain ⟨a,ha,h⟩ := zero_patch C.opened C.closed.isOpen_compl cov (pre ℝ f z) (by
      intro e he
      obtain ⟨g,hg⟩ := inter e he
      change z.val (f.comp e) = 0
      rw [← hg]
      exact congrArg (fun y : closed ℝ (B × Disc) => y.val g) hz)
    refine ⟨z,a,rfl,hz,ha,h,(Submodule.Quotient.mk_eq_zero _).mpr ?_,?_⟩
    · rw [h]; exact zero_mem _
    have eq : pre ℝ (inc A) a = pre ℝ (attach γ) z := by
      apply Subtype.ext
      funext t
      let t' := (ContinuousMap.inclusion C.trim).comp t
      have ht : f.comp t' = (attach γ).comp t :=
        ContinuousMap.ext fun j => congrArg (attach γ) (C.fixes (t j))
      have g : (pre ℝ (inc C.U) a).val t' = (pre ℝ f z).val t' :=
        congrArg (fun y : closed ℝ ↥C.U => y.val t') ha
      exact g.trans (congrArg z.val ht)
    exact congrArg Submodule.Quotient.mk eq
  intro b q rd rq x
  obtain ⟨z,a,rfl,hz,ha,h,ma,ea⟩ := pair x
  refine ⟨_,ma,ea,?_⟩
  intro y
  obtain ⟨z',a',rfl,_,ha',_,ma',ea'⟩ := pair y
  refine ⟨_,ma',ea',?_⟩
  rw [rq,rd,← ev,ed,map_sub,map_add,natural,natural,natural,natural,ha,ha',hz,h,
    zero_left,zero_left,sub_zero,add_zero]

theorem cup_form : Cup_Stmt := by
  intro X Y E Q _ _ _ _ _ _ p s r n _ _ T K M _ _ _ L f l i a v P A D C c mc thick y hy nz b rd ω t desc
  let _ := D.finite
  obtain ⟨e,he,et⟩ := identify D C mc thick y hy nz b rd ω t desc
  obtain ⟨d,hd,pair,hq⟩ := evaluate C y hy
  obtain ⟨q,rq,_,_⟩ := RudolphPageCups.form ℝ _ d hd
  have eq := (RudolphCohom6Collar.cover C mc thick y hy nz b rd).1
  have lift (x : H1 ℝ (Space D.γ)) (u : H1 ℝ Y) (hu : u ∈ vanishing Aᶜ)
      (h : pull ℝ (inc A) u = pull ℝ (attach D.γ) x) :
      e.symm x = projection b _ ⟨u,eq.ge hu⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply mono D.γ
    rw [he]
    exact h.symm
  refine ⟨e,he,et,d,hd,pair,?_⟩
  intro z w
  obtain ⟨u,hu,h,h'⟩ := hq b q rd rq (Submodule.Quotient.mk z)
  obtain ⟨v,hv,j,o⟩ := h' (Submodule.Quotient.mk w)
  rw [LinearMap.BilinForm.congr_apply,lift _ _ hu h,lift _ _ hv j,desc.1,← rq,o]

end Frontier.RudolphCohom6Cup
end
