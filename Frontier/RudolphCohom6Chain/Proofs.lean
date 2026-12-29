module

public import Frontier.RudolphCohom6Chain.Statements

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
namespace Frontier.RudolphCohom6Chain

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

theorem split_chain : Split_Stmt := by
  intro X _ U V ou ov union c hc
  let : CompactSpace Δ2 := isCompact_iff_compactSpace.mp
      (isClosed_le continuous_snd continuous_fst).isCompact
  have diam (x y : Δ2) : dist x y ≤ 1 := by rw [twoDist]; exact max_le (bd ..) (bd ..)
  obtain ⟨n,hn⟩ := (tiny U V ou ov union v₀ diam d₂ shrinks₂ c).exists
  have step (j : ℕ) :
      boundary2 ((end₂^j) c) = 0 ∧ ∀ z w : closed ℝ X, cup z w ((end₂^j) c) = cup z w c := by
    induction j with
    | zero => exact ⟨hc,fun _ _ => rfl⟩
    | succ j ih =>
      rw [pow_succ']
      change boundary2 (d₂ ((end₂^j) c)) = 0 ∧
        ∀ z w : closed ℝ X, cup z w (d₂ ((end₂^j) c)) = cup z w c
      constructor
      · rw [chain₂,ih.1,map_zero]
      intro z w
      have h := DFunLike.congr_fun (RudolphOriented.chain z w) (h₂ ((end₂^j) c))
      rw [AddMonoidHom.comp_apply,hom₂,ih.1,map_zero,sub_zero,map_sub,ih.2,
        AddMonoidHom.zero_apply,sub_eq_zero] at h
      exact h
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,h⟩ := AddSubgroup.mem_sup.mp hn
  change push₂ (inc U) u + push₂ (inc V) v = (end₂^n) c at h
  refine ⟨u,v,?_⟩
  rw [h]
  exact step n

variable {D : Type} [TopologicalSpace D]

theorem inject_points (F : C(D,S)) (inj : Function.Injective F) : Function.Injective (push₀ F) := by
  let t : C₀ S →+ C₀ D := lift (Function.extend F (fun y => of y) (fun _ => 0))
  have h : t.comp (push₀ F) = AddMonoidHom.id _ := by
    apply lift_ext
    intro y
    change t (of (F y)) = of y
    unfold t
    rw [lift_apply_of,Function.Injective.extend_apply inj]
  exact Function.LeftInverse.injective (show Function.LeftInverse t (push₀ F) from
    fun c => DFunLike.congr_fun h c)

theorem close : Close_Stmt := by
  classical
  intro X S D _ _ _ U V ou ov cov f F inj on fill c hc
  obtain ⟨u,v,h,e⟩ := split_chain U V ou ov cov c hc
  let restrict (a : Edge X) (ha : ∀ t, a t ∈ U) : Edge ↥U :=
    ⟨fun t => ⟨a t,ha t⟩,a.continuous.subtype_mk _⟩
  let l : C₁ X →+ C₁ S :=
    lift fun a => if h : ∀ t, a t ∈ U then of (f.comp (restrict a h)) else 0
  have leq : l.comp (push₁ (inc U)) = push₁ f := by
    apply lift_ext
    intro a
    change l (of ((inc U).comp a)) = of (f.comp a)
    unfold l
    rw [lift_apply_of,dite_eq_left (show ∀ t, ((inc U).comp a) t ∈ U from fun t => (a t).property)]
    rfl
  have smallV (y : C₁ ↥V) : l (push₁ (inc V) y) ∈ (push₁ F).range := by
    induction y using FreeAddCommGroup.induction_on with
    | zero => rw [map_zero,map_zero]; exact zero_mem _
    | neg _ ih => rw [map_neg,map_neg]; exact neg_mem ih
    | add _ _ ih jh => rw [map_add,map_add]; exact add_mem ih jh
    | of a =>
      change l (of ((inc V).comp a)) ∈ _
      unfold l
      rw [lift_apply_of]
      split
      next h =>
        obtain ⟨d,hd⟩ := on (restrict _ h) (fun t => (a t).property)
        exact ⟨of d,congrArg of hd⟩
      exact zero_mem _
  have hm : push₁ f (boundary2 u) ∈ (push₁ F).range := by
    have q := h
    rw [map_add,natural₂,natural₂,add_eq_zero_iff_eq_neg] at q
    rw [← leq,AddMonoidHom.comp_apply,q,map_neg]
    exact neg_mem (smallV _)
  obtain ⟨z,hz⟩ := hm
  have cy : boundary1 z = 0 := by
    apply inject_points F inj
    rw [← natural₁,hz,natural₁,zero₁,map_zero,map_zero]
  obtain ⟨w,rfl⟩ := fill z cy
  refine ⟨push₂ f u - push₂ F w,?_,u,v,w,rfl,h,e,hz.symm⟩
  rw [map_sub,natural₂,natural₂,hz,sub_self]

end Frontier.RudolphCohom6Chain
end
