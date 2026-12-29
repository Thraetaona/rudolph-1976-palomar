module

public import Frontier.RudolphDual4Compact.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDual4Compact
open Canon Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphHeightBoundary
  Frontier.RudolphDual4Cover Frontier.RudolphDual4Cap Frontier.RudolphDual4Gauge
  Frontier.RudolphDual4Rank Frontier.RudolphCoverRank Frontier.RudolphPageDual
open scoped LaurentPolynomial
noncomputable section

theorem duality : Duality_Stmt := by
  rintro X _ A t ⟨Y,_,_,_,p,cy,mfd,rfl,μ,hμ,localgen⟩ k _
  obtain ⟨G⟩ := RudolphDual4Gauge.gauge cy
  obtain ⟨θ,w⟩ := RudolphDual4Gauge.transport k G
  obtain ⟨c,mc⟩ := RudolphDual4Coordinates.coordinates
  obtain ⟨I,L,sums,hl,st⟩ := RudolphDual4Period.stokes (k := k) G cy mc μ hμ
  refine ⟨L,st,?_⟩
  intro x hx
  let B := manifoldBoundary 4 Y
  let ν := mapCoeffs (Int.castRingHom k[T;T⁻¹]) 4 μ
  have bv : (EdgeTwist.trivial Y k[T;T⁻¹]).boundary 3 ν ∈ twistedWithin k[T;T⁻¹] B 3 := by
    change chainBoundary Y k[T;T⁻¹] 3 ν ∈ _
    unfold ν
    rw [← mapCoeffs_chainBoundary]
    exact mapCoeffs_mem_within _ hμ
  have ac := (θ.comap (subtypeInclusion Set.univ)).capTheory_isAcyclicOn_univ_of_isLocalGenerator
    mfd isOpen_univ bv (fun y _ => mfd.mapCoeffs_isLocalGenerator (localgen y))
  obtain ⟨y,hy,ev⟩ := RudolphDual4Transfer.transfer (G := G) (θ := θ) cy mc w B x hx
  obtain ⟨φ,cl,b,hb⟩ := θ.exists_twistedCap_sub_boundary_mem bv ac
    (show 2 + (1 + 1) = 3 + 1 from rfl) hy
  obtain ⟨short,d⟩ := RudolphDual4Code.decoded (G := G) (θ := θ) cy mc w φ cl
  refine ⟨RudolphDual4Code.decode G c φ,short,d,?_⟩
  intro z hz
  obtain ⟨first,second,third⟩ := ev z hz
  have e := third _ hb
  rw [map_sub,map_sub,second,sub_zero,sub_eq_zero,first] at e
  rw [hl,← RudolphDual4Period.pair cy mc (G := G) (θ := θ) w sums]
  exact e.symm

theorem sufficient : Sufficient_Stmt := by
  intro k X G _ _ _ _ K A x ρ W l h u le reg deg hh pair orient
  exact RudolphDual4Cover.cover le reg deg hh pair (duality orient k)

end
end Frontier.RudolphDual4Compact
