module

public import Frontier.RudolphModel5.Statements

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

namespace Frontier.RudolphModel5

open Frontier.RudolphFlight Frontier.RudolphMonodromy Frontier.RudolphMeasured
  Frontier.RudolphPageDual Frontier.RudolphDual4Rank Frontier.RudolphReduce5
  Frontier.RudolphRealCut Frontier.RudolphReduction

theorem range : Range_Stmt := by
  intro X _ v A m keep pos periodic t
  let u : C(↥A,↥A) := ⟨fun x => ⟨v x.val,keep x.property⟩,
    (v.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let a := pull ℝ (inc A)
  have stay (x) (hx : x ∈ vanishing A) : t x ∈ vanishing A := by
    have eq : a.comp t = (pull ℝ u).comp a := by
      unfold a t
      rw [compose,compose]
      rfl
    change a x = 0 at hx
    change (a.comp t) x = 0
    rw [eq,LinearMap.comp_apply,hx,map_zero]
  let f (n : ℕ) : C(↥A,X) :=
    ⟨fun x => v^[n] x.val,(v.continuous.iterate n).comp continuous_subtype_val⟩
  have power (n : ℕ) : a.comp (t^n) = pull ℝ (f n) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ]
      change (a.comp (t^n)).comp t = _
      rw [ih]
      unfold t
      rw [compose]
      congr 1
      exact ContinuousMap.ext fun x => (Function.iterate_succ_apply' v n x.val).symm
  have diff (x) : (t^m) x - x ∈ vanishing A := by
    have e : f m = inc A := ContinuousMap.ext fun y => periodic _ y.property
    change a _ = 0
    rw [map_sub,← LinearMap.comp_apply,power,e]
    exact sub_self _
  refine ⟨fun x => ⟨?_,stay x⟩,diff⟩
  intro hx
  have all (n : ℕ) : (t^n) (t x) ∈ vanishing A := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ',Module.End.mul_apply]; exact stay _ ih
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have h : (t^(n+1)) x ∈ vanishing A := by rw [pow_succ]; exact all n
  simpa using (vanishing A).sub_mem h (diff x)

theorem actual : Actual_Stmt := by
  intro X G _ _ _ K A F W l u h x le R c D tot hc fill enough g pres B m keep pos periodic b read nd L
  obtain ⟨b',rd,skew,_,iso⟩ := tot.2.2.2 c hc
  obtain rfl := RudolphPassage.unique read rd
  obtain ⟨t,eq,isom⟩ := symplectic ℝ _ _ c pres b read
  have lag := RudolphDual4Page.lag le R.lines tot.1 b nd (iso D fill).1 enough
  let _ := tot.1
  have stable (v) (hv : v ∈ L) : t v ∈ L := by
    change t.toLinearMap v ∈ L
    rw [eq]
    exact tot.2.1 g v hv
  obtain ⟨inv,diff⟩ := range (R.act g) B m keep pos periodic
  have inv' (y) : t y ∈ vanishing B ↔ y ∈ vanishing B := by
    change t.toLinearMap y ∈ _ ↔ _
    rw [eq]
    exact inv y
  have ann (P : Submodule ℝ (H1 ℝ (Slice W A h))) (s : ∀ y, t y ∈ P ↔ y ∈ P)
      (y) : t y ∈ b.orthogonal P ↔ y ∈ b.orthogonal P := by
    constructor
    · intro h z hz
      exact (isom z y).symm.trans (h _ ((s z).mpr hz))
    intro h z hz
    obtain ⟨w,rfl⟩ := t.surjective z
    exact (isom w y).trans (h w ((s w).mp hz))
  let J := seams b B
  have invJ (x) : t x ∈ J ↔ x ∈ J := and_congr (inv' x) (ann _ inv' x)
  have isoJ : J ≤ b.orthogonal J := by
    intro x hx y hy
    exact hx.2 y hy.1
  obtain ⟨ω,U,desc,n,sk,acts,S,hs,A',lag',invA,e⟩ :=
    reduce b t L J nd skew lag isoJ isom invJ stable
  have dp : ∀ x, (t.toLinearMap^m) x - x ∈ vanishing B := by rw [eq]; exact diff
  refine ⟨lag,inferInstance,?_⟩
  change t.toLinearMap = action ℝ R g at eq
  rw [← eq]
  refine ⟨ω,U,desc,n,sk,acts,?_,S,hs,A',lag',invA,e⟩
  intro hj
  exact (order b J t.toLinearMap ω U desc (fun x hx => (ann _ invJ x).mpr hx) m).mpr
    (fun x _ => ⟨dp x,hj (dp x)⟩)

end Frontier.RudolphModel5
end
