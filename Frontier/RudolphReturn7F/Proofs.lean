module

public import Frontier.RudolphReturn7F.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7F
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem magnify : Magnify_Stmt := by
  rintro X Y _ _ A D n j t x ⟨ij,c,phase,go⟩ emb hn op ⟨u,v,S,cu,z,nv,m,i,d⟩
  let w := Function.extend j u (fun _ => 0)
  have value_at (a) : w (j a) = u a := ij.extend_apply _ _ _
  have comp : w ∘ j = u := funext value_at
  have transfer := emb.isInducing.map_nhds_of_mem x (mem_interior_iff_mem_nhds.mp op)
  let T := S ∩ {y | A.phase y ^ n = A.phase x ^ n → A.phase y = A.phase x}
  have mt : T ∈ 𝓝 x := inter_mem m (rootNear A.phase hn x)
  refine ⟨w,v,j '' T,?_,(value_at _).trans z,nv,?_,?_,?_⟩
  · unfold ContinuousAt
    rw [← transfer,tendsto_map'_iff,comp,value_at]
    exact cu
  · rw [← transfer]
    exact mem_map.mpr (mem_of_superset mt (subset_preimage_image _ _))
  · have pull (a) (ma : a ∈ T) (pa : D.phase (j a) = D.phase (j x)) :
        a ∈ S ∩ {y | A.phase y = A.phase x} := by
      rw [phase,phase,mul_right_inj] at pa
      exact ⟨ma.1,ma.2 pa⟩
    rintro _ ⟨⟨a,ma,rfl⟩,pa⟩ _ ⟨⟨b,mb,rfl⟩,pb⟩ e
    rw [value_at,value_at] at e
    exact congrArg j (i (pull a ma pa) (pull b mb pb) e)
  rw [← transfer,eventually_map]
  filter_upwards [d] with y hy
  rw [go,value_at,value_at,hy]

theorem patch : RudolphReturn7F.Patch_Stmt := by
  rintro X Y _ _ _ _ A D n j V W ⟨ij,c,phase,go⟩ hn sep free s t hs x hxs hxt
  have ce := j.continuous.isClosedEmbedding ij
  by_cases mem : x ∈ range j
  · obtain ⟨u,rfl⟩ := mem
    have equiv (t : ℝ) (v : X) : Fix D t (j v) ↔ Fix A (t/n) v := by
      unfold RudolphReturn7A.Fix
      rw [go,ij.eq_iff]
    rcases sep (s/n) (t/n) (div_ne_zero hs (by exact_mod_cast hn.ne')) u
        ((equiv _ _).mp hxs) ((equiv _ _).mp hxt) with reg|⟨av,isol⟩
    · left
      rw [ce.isInducing.nhds_eq_comap u,eventually_comap] at reg
      filter_upwards [reg] with y hy mem
      obtain ⟨v,rfl⟩ := mem
      exact fun h => (equiv _ _).mpr (hy v rfl ((equiv _ _).mp h))
    right
    obtain ⟨op,out⟩ := free u av
    exact ⟨out,magnify ⟨ij,c,phase,go⟩ ce.isEmbedding hn op isol⟩
  left
  filter_upwards [ce.isClosed_range.isOpen_compl.mem_nhds mem] with y hy m
  exact (hy m).elim

theorem combine : RudolphReturn7F.Combine_Stmt := by
  intro X _ D W L R l r cover s t hs x h k
  rcases l s t hs x h k with a|a
  · rcases r s t hs x h k with b|b
    · left
      filter_upwards [a,b] with y ha hb
      exact (cover y).elim ha hb
    exact Or.inr b
  exact Or.inr a

end Frontier.RudolphReturn7F
end
