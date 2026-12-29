module

public import Frontier.RudolphSense8A.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphSense8A

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


theorem ratio : Ratio_Stmt := by
  intro X Y G _ _ _ _ _ _ p T pr th L a b ca cb et c mc
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨y,_⟩ := pr.onto x₀
  let e : Y × Circle := (y,1)
  obtain ⟨U,neigh,g,_,gen⟩ := th.1.exists_nhds_isLocalGenerator e
  have hg := gen e (mem_of_mem_nhds neigh)
  rw [th.2] at hg
  have ha := sweeps mc (L.tri a) (by rw [L.one,ca,map_zero])
  have hb := sweeps mc (L.tri b) (by rw [L.one,cb,map_zero])
  obtain ⟨k,ek⟩ := hg.exists_smul _ (cycle ha _)
  obtain ⟨m,em⟩ := hg.exists_smul _ (cycle hb _)
  have hk : k ≠ 0 := mt (coefficient hg ek).mpr (et c mc e)
  let z := m • sweep c (L.tri a) - k • sweep c (L.tri b)
  have hz : chainBoundary (Y × Circle) ℤ 2 z = 0 := by
    unfold z
    rw [map_sub,map_zsmul,map_zsmul,ha,hb,smul_zero,smul_zero,sub_zero]
  have here : IsRelNull ∅ {e} z := by
    have r := (ek.smul m).sub (em.smul k)
    rw [smul_sub,smul_sub,smul_smul,smul_smul,mul_comm k,sub_sub_sub_cancel_right] at r
    exact r
  refine ⟨m,k,hk,?_⟩
  rintro ⟨x,t⟩
  let path := PathConnectedSpace.somePath (p y) (p x)
  let q := pr.cover.liftPath path.toContinuousMap y path.source
  have last : p (q 1) = p x :=
    (congrFun (pr.cover.liftPath_lifts _ _ path.source) 1).trans path.target
  obtain ⟨u,hu⟩ := pr.orbit (q 1) x last
  have join : Joined e (q 1,t) :=
    ⟨(⟨q,pr.cover.liftPath_zero _ _ path.source,rfl⟩ : Path y (q 1)).prod
      (PathConnectedSpace.somePath 1 t)⟩
  have there : IsRelNull ∅ {(q 1,t)} z := by
    by_contra bad
    exact (generator th _ hz _ bad).2.2 e join.symm here
  have he : extend (T u) (q 1,t) = (x,t) := Prod.ext hu rfl
  have act := there.pushTwisted (extend (T u)) (B' := ∅) (L := {(x,t)}) (by simp)
    (fun _ bad he' => bad (RudolphDeck5.inject pr u (Eq.trans he' he.symm)))
  unfold z at act
  rwa [map_sub,map_zsmul,map_zsmul,transport,transport,
    (normLaw pr L a).2 u,(normLaw pr L b).2 u] at act

theorem cups : Cups_Stmt := by
  rintro X F _ _ c mc d z m k ⟨w,hw⟩ u v
  have e : cup u v (m • d - k • z) = 0 := by
    by_contra bad
    apply visible mc _ _ _ bad
    exact ⟨w,by simp only [hw,sweep,map_sub,map_zsmul]⟩
  rwa [map_sub,map_zsmul,map_zsmul,sub_eq_zero] at e

end Frontier.RudolphSense8A
end
