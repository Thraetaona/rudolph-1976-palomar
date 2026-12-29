module

public import Frontier.RudolphSeparate5.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphSeparate5

open Frontier.RudolphSmall Frontier.RudolphModel5 Set

theorem clear : Clear_Stmt := by
  classical
  intro X _ U x hx
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h : pre ℝ (inc U) w ∈ exacts ℝ ↥U :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨u,hu⟩ := h
  let g : X → ℝ := fun x => if h : x ∈ U then u ⟨x,h⟩ else 0
  have e (y : U) : g (inc U y) = u y := dite_eq_left y.property
  let d : closed ℝ X :=
    ⟨fun p => g (p 1) - g (p 0),by
      intro a
      change g (e01 a 1) - g (e01 a 0) + (g (e02 a 1) - g (e01 a 1)) = g (e02 a 1) - g (e01 a 0)
      abel⟩
  refine ⟨w-d,(Submodule.Quotient.eq _).mpr ?_,?_⟩
  · rw [sub_right_comm,sub_self,zero_sub]
    exact (exacts ℝ X).neg_mem (show d ∈ exacts ℝ X from ⟨g,fun _ => rfl⟩)
  intro p
  change (pre ℝ (inc U) w).val p - (g (inc U (p 1)) - g (inc U (p 0))) = 0
  rw [hu,e,e,sub_self]

theorem pair : Pair_Stmt := by
  intro X _ U V ou ov union c hc b rd x hx y hy
  obtain ⟨z,rfl,hz⟩ := clear U _ hy
  obtain ⟨w,rfl,hw⟩ := clear V _ hx
  let : CompactSpace Δ2 := isCompact_iff_compactSpace.mp
      (isClosed_le continuous_snd continuous_fst).isCompact
  have diam (x y : Δ2) : dist x y ≤ 1 := by rw [twoDist]; exact max_le (bd ..) (bd ..)
  obtain ⟨n,hn⟩ := (tiny U V ou ov union v₀ diam d₂ shrinks₂ c).exists
  have step (j : ℕ) :
      boundary2 ((end₂^j) c) = 0 ∧ cup z w ((end₂^j) c) = cup z w c := by
    induction j with
    | zero => exact ⟨hc,rfl⟩
    | succ j ih =>
      rw [pow_succ']
      change boundary2 (d₂ ((end₂^j) c)) = 0 ∧ cup z w (d₂ ((end₂^j) c)) = cup z w c
      constructor
      · rw [chain₂,ih.1,map_zero]
      have h := DFunLike.congr_fun (RudolphOriented.chain z w) (h₂ ((end₂^j) c))
      rw [AddMonoidHom.comp_apply,hom₂,ih.1,map_zero,sub_zero,map_sub,ih.2,
        AddMonoidHom.zero_apply,sub_eq_zero] at h
      exact h
  have zero : small U V Δ2 ≤ (cup z w).ker := by
    refine sup_le ?_ ?_
    · rintro _ ⟨u,rfl⟩
      change cup z w (push₂ (inc U) u) = 0
      have h : (cup z w).comp (push₂ (inc U)) = 0 := by
        apply lift_ext
        intro a
        change cup z w (of ((inc U).comp a)) = 0
        rw [cup,lift_apply_of]
        exact mul_eq_zero_of_left (hz (e01 a)) _
      exact DFunLike.congr_fun h u
    rintro _ ⟨u,rfl⟩
    have h : (cup z w).comp (push₂ (inc V)) = 0 := by
      apply lift_ext
      intro a
      change cup z w (of ((inc V).comp a)) = 0
      rw [cup,lift_apply_of]
      exact mul_eq_zero_of_right _ (hw (e12 a))
    exact DFunLike.congr_fun h u
  exact ((rd z w).trans (step n).2.symm).trans (zero hn)

private theorem lifted (i : C(Y,X)) (cov : IsCoveringMap i) (A U : Set X)
    (f : C(↥U,X)) (hf : range f ⊆ A) (H : (inc U).Homotopy f) :
    vanishing (i ⁻¹' A) ≤ vanishing (i ⁻¹' U) := by
  let p : C(↥(i ⁻¹' U),↥U) := ⟨fun y => ⟨i y.val,y.property⟩,
    (i.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let F : C(I × ↥(i ⁻¹' U),X) := ⟨fun x => H (x.1,p x.2),by fun_prop⟩
  have start (y) : F (0,y) = i (inc (i ⁻¹' U) y) := H.apply_zero _
  let R := cov.liftHomotopy F (inc (i ⁻¹' U)) start
  have endIn (y) : R (1,y) ∈ i ⁻¹' A := by
    refine hf ⟨p y,?_⟩
    exact (H.apply_one _).symm.trans (congr_fun (cov.liftHomotopy_lifts F _ start) (1,y)).symm
  let g : C(↥(i ⁻¹' U),↥(i ⁻¹' A)) := ⟨fun y => ⟨R (1,y),endIn y⟩,
    (R.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let L : (inc (i ⁻¹' U)).Homotopy ((inc (i ⁻¹' A)).comp g) :=
    ⟨R,cov.liftHomotopy_zero F _ start,fun _ => rfl⟩
  intro x hx
  change pull ℝ (inc (i ⁻¹' A)) x = 0 at hx
  change pull ℝ (inc (i ⁻¹' U)) x = 0
  rw [RudolphPageH1.homotopy ℝ L,← compose,LinearMap.comp_apply,hx,map_zero]

theorem cover : Cover_Stmt := by
  rintro X Y _ _ i cov A U V ou ov union ⟨f,hf,⟨F⟩⟩ ⟨g,hg,⟨G⟩⟩ c hc b rd
  have both : (i ⁻¹' U) ∪ (i ⁻¹' V) = univ := by rw [← preimage_union,union,preimage_univ]
  have ort := pair _ _ (ou.preimage i.continuous) (ov.preimage i.continuous) both c hc b rd
  intro x hx y hy
  exact ort (lifted i cov A V g hg G hx) y (lifted i cov A U f hf F hy)

end Frontier.RudolphSeparate5
end
