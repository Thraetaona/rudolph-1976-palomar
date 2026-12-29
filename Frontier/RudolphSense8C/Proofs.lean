module

public import Frontier.RudolphSense8C.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphSense8C

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


theorem orbit : Orbit_Stmt := by
  rintro X Y G _ _ _ _ _ _ p T pr th L a b A ⟨x₀,h₀⟩ u ca et bd c mc
  obtain ⟨y,hy⟩ := pr.onto x₀
  let e : Y × Circle := (y,1)
  let incU := inc (p ⁻¹' A)
  let z := push₂ incU u + L.tri b
  have closedZ : boundary2 z = 0 := by
    unfold z incU
    rw [map_add,natural₂,bd,L.one,neg_add_cancel]
  obtain ⟨U,neigh,g,_,gen⟩ := th.1.exists_nhds_isLocalGenerator e
  have hg := gen e (mem_of_mem_nhds neigh)
  rw [th.2] at hg
  have ha := sweeps mc (L.tri a) (by rw [L.one,ca,map_zero])
  have hb := sweeps mc z closedZ
  obtain ⟨k,ek⟩ := hg.exists_smul _ (cycle ha _)
  obtain ⟨m,em⟩ := hg.exists_smul _ (cycle hb _)
  have hk : k ≠ 0 := mt (coefficient hg ek).mpr (et c mc e)
  let w := m • sweep c (L.tri a) - k • sweep c z
  have hw : chainBoundary (Y × Circle) ℤ 2 w = 0 := by
    unfold w
    rw [map_sub,map_zsmul,map_zsmul,ha,hb,smul_zero,smul_zero,sub_zero]
  have here : IsRelNull ∅ {e} w := by
    have r := (ek.smul m).sub (em.smul k)
    rw [smul_sub,smul_sub,smul_smul,smul_smul,mul_comm k,sub_sub_sub_cancel_right] at r
    exact r
  let w' := m • sweep c (L.tri a) - k • sweep c (L.tri b)
  have diff (q : Y) (hq : p q = x₀) (t : Circle) :
      IsRelNull ∅ {(q,t)} (w' - w) := by
    have miss : q ∉ range incU := by
      rintro ⟨v,rfl⟩
      exact h₀ (hq ▸ (show p (incU v) ∈ A from v.property))
    have hm := (misses incU u miss c t).smul k
    unfold w' w z
    have add : sweep c (push₂ incU u + L.tri b) =
        sweep c (push₂ incU u) + sweep c (L.tri b) := by simp only [sweep,map_add]
    rw [add,smul_add]
    convert hm using 1
    abel
  have he : IsRelNull ∅ {e} w' := by simpa only [sub_add_cancel] using (diff y hy 1).add here
  refine ⟨m,k,hk,?_⟩
  rintro ⟨x,t⟩
  let path := PathConnectedSpace.somePath (p x) x₀
  let q := pr.cover.liftPath path.toContinuousMap x path.source
  have last : p (q 1) = x₀ :=
    (congrFun (pr.cover.liftPath_lifts _ _ path.source) 1).trans path.target
  obtain ⟨j,hj⟩ := pr.orbit y (q 1) (hy.trans last.symm)
  have eq : extend (T j) e = (q 1,1) := Prod.ext hj rfl
  have act := he.pushTwisted (extend (T j)) (B' := ∅) (L := {(q 1,1)}) (by simp)
    (fun _ bad he' => bad (RudolphDeck5.inject pr j (Eq.trans he' eq.symm)))
  unfold w' at act
  rw [map_sub,map_zsmul,map_zsmul,transport,transport,
    (normLaw pr L a).2 j,(normLaw pr L b).2 j] at act
  have there : IsRelNull ∅ {(q 1,1)} w := by
    have act' : IsRelNull ∅ {(q 1,1)} w' := act
    simpa only [sub_sub_cancel] using act'.sub (diff _ last 1)
  have join : Joined (x,t) (q 1,1) :=
    ⟨(⟨q,pr.cover.liftPath_zero _ _ path.source,rfl⟩ : Path x (q 1)).prod
      (PathConnectedSpace.somePath t 1)⟩
  by_contra bad
  exact (generator th _ hw _ bad).2.2 _ join there

theorem support : Support_Stmt := by
  intro X Y G _ _ _ _ p T pr L U a
  induction a using FreeAddCommGroup.induction_on with
  | zero => exact ⟨0,by simp⟩
  | neg a ih =>
    obtain ⟨b,h⟩ := ih
    exact ⟨-b,by rw [map_neg,map_neg,h,map_neg]⟩
  | add a b ih ih' =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := ih'
    exact ⟨x+y,by rw [map_add,map_add,hx,hy,map_add]⟩
  | of a =>
    classical
    let fint : Fintype G := Fintype.ofFinite G
    obtain ⟨u,hu⟩ := RudolphSweep.liftMap RudolphSmall.blow pr.cover pr.onto ((inc U).comp a)
    let t (g : G) : Tri ↥(p ⁻¹' U) :=
      ⟨fun s => ⟨T g (u s),by
        change p (T g (u s)) ∈ U
        rw [pr.above]
        exact (show p (u s) = (a s).val from DFunLike.congr_fun hu s).symm ▸ (a s).property⟩,
        by fun_prop⟩
    refine ⟨∑ g, of (t g),?_⟩
    have eq : push₂ (inc U) (of a) = push₂ p (of u) := congrArg of hu.symm
    rw [eq,L.a,RudolphLiftSum.total,map_sum]
    exact Finset.sum_congr rfl (fun _ _ => rfl)

end Frontier.RudolphSense8C
end
