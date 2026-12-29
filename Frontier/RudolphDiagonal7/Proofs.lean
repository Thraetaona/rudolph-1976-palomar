module

public import Frontier.RudolphDiagonal7.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3500000
noncomputable section
open Frontier.RudolphCircle Frontier.RudolphXHodge Frontier.RudolphHandles5Metric Module
  Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphCohom6Blocks
  Frontier.RudolphCohom6Parts Frontier.RudolphLocal6
open scoped Classical
namespace Frontier.RudolphDiagonal7
variable {X : Type} [TopologicalSpace X] {d : C₂ X} {η : LinearMap.BilinForm ℝ (H1 ℝ X)}

variable (B : Blocks d η)
lemma diag (q) (x) : cut B q x = focus B q (B.chart x q) := rfl
lemma twice (q) (x) : cut B q (cut B q x) = cut B q x := by rw [diag,diag B q x,on]

lemma disj {q j} (h : j ≠ q) (x) : cut B j (cut B q x) = 0 := by
  rw [diag,diag B q x,off B _ h]
  simp [focus]

lemma push (v : X ≃ₜ X) (q) (x) :
    let U := pull ℝ (⟨v,v.continuous⟩ : C(X,X))
    cut B q (U x) = U (cut B (next v q) x) := by
  apply B.chart.injective
  funext j
  rw [diag,diag,B.action,B.action]
  by_cases h : j = q
  · subst j
    rw [on,on]
  rw [off B _ h,off B _ (fun e => h ((next v).injective e)),map_zero]

lemma add_up (full : ∀ q, q ∈ B.finite) : ∑ q ∈ B.finite, cut B q = 1 := by
  apply LinearMap.ext
  intro x
  apply B.chart.injective
  funext j
  rw [LinearMap.sum_apply,map_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem j (full j)]
  · rw [diag,on,End.one_apply]
  intro k _ h
  rw [diag,off B _ h.symm]

theorem orthogonal : Orthogonal_Stmt := by
  intro X _ d η fd B v U ess nd sk keep fin
  obtain ⟨m,hm,ord⟩ := fin
  have full (q) := (RudolphComponent7.full B ess q).1
  obtain ⟨g,h⟩ := average hm ord
  let k := ∑ i ∈ B.finite, g.comp (cut B i) (cut B i)
  have val (x y) : k x y = ∑ i ∈ B.finite, g (cut B i x) (cut B i y) := by
    simp only [k,LinearMap.BilinForm.sum_apply,LinearMap.BilinForm.comp_apply]
  have inv : Invariant U k := by
    constructor
    · intro x y
      rw [val,val]
      exact Finset.sum_congr rfl fun i _ => h.symm _ _
    · intro x ne
      rw [val]
      have nz : ∃ q, cut B q x ≠ 0 := by
        by_contra! all
        apply ne
        simpa only [LinearMap.sum_apply,all,Finset.sum_const_zero,End.one_apply] using
          (DFunLike.congr_fun (add_up B full) x).symm
      obtain ⟨q,nq⟩ := nz
      apply Finset.sum_pos' _ ⟨q,full q,h.pos _ nq⟩
      intro j _
      by_cases r : cut B j x = 0
      · simp [r]
      exact (h.pos _ r).le
    intro x y
    rw [val,val]
    apply Finset.sum_bij (fun i _ => next v i) (fun _ _ => full _)
      (fun _ _ _ _ e => (next v).injective e) (fun j _ => ⟨(next v).symm j,full _,(next v).apply_symm_apply j⟩)
    intro i _
    have p (z) : cut B i (U z) = U (cut B (next v i) z) := push B v i z
    rw [p,p,h.fixed]
  obtain ⟨J,comp,aux⟩ := RudolphPolar7.polar nd sk keep inv
  have comm (q x) : J (cut B q x) = cut B q (J x) := by
    refine aux _ ?_ ?_ _
    · intro x y
      rw [diag,first,diag,second]
    intro x y
    rw [val,val]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : i = q
    · subst i;rw [twice,twice]
    rw [disj B e,disj B e,map_zero,LinearMap.zero_apply,map_zero]

  let A := J.toLinearMap * U
  have vanish (q) (move : next v q ≠ q) : LinearMap.trace ℝ _ (cut B q * A) = 0 := by
    have left : cut B q * (cut B q * A) = cut B q * A :=
      LinearMap.ext (fun x => twice B q (A x))
    have right : (cut B q * A) * cut B q = 0 := by
      apply LinearMap.ext
      intro x
      change cut B q (J (U (cut B q x))) = 0
      rw [← comm]
      have p : cut B q (U (cut B q x)) = U (cut B (next v q) (cut B q x)) := push B v q _
      rw [p,disj B move,map_zero,map_zero]
    exact (congrArg (LinearMap.trace ℝ _) left.symm).trans
      ((LinearMap.trace_mul_comm ℝ _ _).trans (by rw [right,map_zero]))
  refine ⟨J,comp,comm,vanish,?_⟩
  change LinearMap.trace ℝ _ A = stationary B v A
  unfold stationary
  conv_lhs => rw [← one_mul A,← add_up B full,Finset.sum_mul,map_sum]
  exact (Finset.sum_subset (Finset.filter_subset _ _) (fun q h n =>
    vanish q (fun e => n (Finset.mem_filter.mpr ⟨h,e⟩)))).symm

end Frontier.RudolphDiagonal7
end
