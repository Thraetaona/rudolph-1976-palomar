module

public import Frontier.RudolphLocus7.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 5000000
noncomputable section
namespace Frontier.RudolphLocus7
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6
open Frontier.RudolphList6 Frontier.RudolphXHodge
open Frontier.RudolphMark6 Frontier.RudolphSplit6 Frontier.RudolphCohom6Cup
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Restrict Frontier.RudolphLocal6
  Frontier.RudolphLocal5 Frontier.RudolphReduce5 Frontier.RudolphMarked5
  Frontier.RudolphModel5 Frontier.RudolphSingular Frontier.RudolphPageH1
  Frontier.RudolphStokes Frontier.RudolphOriented Frontier.RudolphPageCups
open Frontier.RudolphCircle Frontier.RudolphCohom6Radial Frontier.RudolphDual4Coordinates
open Frontier.RudolphExamine6 Frontier.RudolphCohom6Blocks Frontier.RudolphCohom6Parts

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
     {y : C₂ Y} {A : Set X} {g : X → X}
open Frontier.RudolphFrame6 Frontier.RudolphFailure6

open Frontier.RudolphFull6 Frontier.RudolphPatch7 Frontier.RudolphRetain7
  Frontier.RudolphActual7 Frontier.RudolphReturn7J Frontier.RudolphReturn7N
  Frontier.RudolphCross5 Canon

open Frontier.RudolphRealize7 Frontier.RudolphDiagonal7 Frontier.RudolphFixed7

open Frontier.RudolphDirection7
theorem split : Split_Stmt := by
  intro X Y E Q _ _ _ _ p s r n hp _ T K M _ _ _ L f l i a v P _ _ U D d η B ess
  let _ : ∀ j c b, Fintype (CentersOf (P.actions j c b)) :=
    fun j c b => Fintype.ofFinite (CentersOf (P.actions j c b))
  trans ∑ t : Center P, Real.cot (Real.pi * RudolphEichler.turn P t)
  · unfold centreSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    let q := ZerothHomotopy.mk (D.fixed t).val
    have stay : RudolphCohom6Parts.next D.w q = q := congrArg ZerothHomotopy.mk (D.fixed t).property
    have mem := (RudolphComponent7.full B ess q).1
    rw [Finset.sum_ite_eq]
    apply ite_eq_left
    exact Finset.mem_filter.mpr ⟨mem,stay⟩
  unfold Center
  rw [Fintype.sum_sigma]
  unfold RudolphZSurface.total
  rw [← Finset.sum_coe_sort (returning L f l)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_sigma,Fintype.sum_bool]
  rfl

theorem focus : Focus_Stmt := by
  intro X Y E Q _ _ _ _ p s r n hp _ T K M _ _ _ L f l i a v P _ _ U h D d η B ess u J tr t
  have eq := split D B ess
  rw [← eq] at h
  have mul : (∑ q ∈ B.finite with RudolphCohom6Parts.next D.w q = q,
      t * LinearMap.trace ℝ _ (cut B q * (J.toLinearMap * u))) = 0 := by
    rw [← Finset.mul_sum]
    exact (congrArg (t * ·) tr).trans (mul_zero t)
  rw [← mul] at h
  by_contra bad
  have deny (q) (hq : q ∈ B.finite.filter (fun q => RudolphCohom6Parts.next D.w q = q)) :=
    fun hit => bad ⟨q,(Finset.mem_filter.mp hq).2,hit⟩
  by_cases sign : L.positive (L.root l) = true
  · simp only [directed,ite_eq_left sign] at deny h
    exact h.not_ge (Finset.sum_le_sum (fun q hq => le_of_not_gt (deny q hq)))
  simp only [directed,ite_eq_right sign] at deny h
  exact h.not_ge (Finset.sum_le_sum (fun q hq => le_of_not_gt (deny q hq)))

end Frontier.RudolphLocus7
end
