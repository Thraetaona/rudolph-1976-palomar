module

public import Frontier.RudolphComponent7.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
open Canon Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict Frontier.RudolphCohom6Collar
  Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Cup
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphCaps5Open
variable {X Y S B D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
namespace Frontier.RudolphComponent7

open Frontier.RudolphCohom6Parts Frontier.RudolphPatch7 Frontier.RudolphRetain7
open Frontier.RudolphCohom6Blocks Frontier.RudolphAcross7
open scoped Classical

lemma local_part {d : C₂ X} {b : LinearMap.BilinForm ℝ (H1 ℝ X)} (L : Blocks d b)
    (hd : Essential d) (q : ZerothHomotopy X) (x : X) (hx : x ∈ part q)
    (c : Coordinates) (mc : Matches c) (t : Circle) :
    ¬ IsRelNull ∅ {(x,t)} (sweep c (push₂ (inc (part q)) (L.cycle q))) := by
  intro n
  apply hd c mc (x,t)
  have hn (j) : IsRelNull ∅ {(x,t)} (sweep c (push₂ (inc (part j)) (L.cycle j))) := by
    by_cases eq : j = q
    · exact eq.symm ▸ n
    exact misses _ _ (fun ⟨u,hu⟩ => eq (Eq.trans (Eq.symm u.property)
      ((congrArg ZerothHomotopy.mk hu).trans hx))) c t
  rw [L.assemble,sweep,map_sum,map_sum]
  generalize L.finite = T
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact isRelNull_of_mem (zero_mem _)
  | @insert i s ne ih => rw [Finset.sum_insert ne]; exact (hn i).add ih

theorem full : Full_Stmt := by
  intro X _ d b L hd q
  refine ⟨?_,local_part L hd q⟩
  by_contra h
  obtain ⟨x,hx⟩ := ZerothHomotopy.mk_surjective q
  obtain ⟨c,mc⟩ := coordinates
  apply local_part L hd q x hx c mc 1
  rw [L.outside q h,map_zero,sweep,map_zero,map_zero]
  exact isRelNull_of_mem (zero_mem _)

lemma no_disk {γ : B → C(Circle,S)} [TopologicalSpace B]
    (F : C(B × Disc,Space γ)) (ds : ∀ b z, F (b,z) = RudolphCaps5Glue.fill γ b z)
    (emb : IsEmbedding F) {d : C₂ (Space γ)} {b : LinearMap.BilinForm ℝ (H1 ℝ (Space γ))}
    (L : Blocks d b) (hd : Essential d) (q : ZerothHomotopy (Space γ)) :
    ¬ part q ⊆ range F := by
  intro sub
  obtain ⟨i,hi⟩ := descend (inc (part q)) F emb (fun u => sub u.property)
  let o : Disc := ⟨0,by simp⟩
  let p : C(↥(part q),Space γ) := ⟨fun x => F ((i x).1,o),by fun_prop⟩
  let H : p.Homotopy (inc (part q)) := {
    toFun := fun x => F ((i x.2).1,⟨(x.1:ℝ) • (i x.2).2.val,by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg x.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) x.1.2.2).trans (i x.2).2.property⟩)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp [p,o]
    map_one_left := fun x => by simpa using DFunLike.congr_fun hi x }
  have there : ∃ a, base γ a ∈ part q := by
    obtain ⟨⟨a|⟨k,z⟩⟩,h⟩ := ZerothHomotopy.mk_surjective q
    · exact ⟨a,h⟩
    exact ⟨γ k 1,(ZerothHomotopy.sound (disk_join (γ := γ) k z).some).trans h⟩
  obtain ⟨a,ha⟩ := there
  have away : base γ a ∉ range p := by
    rintro ⟨x,h⟩
    change F ((i x).1,o) = _ at h
    rw [ds] at h
    change RudolphCaps5Glue.fill γ _ (includeCore RudolphCaps5Glue.zero) = _ at h
    rw [fillCore] at h
    cases h
  obtain ⟨c,mc⟩ := coordinates
  apply local_part L hd q _ ha c mc 1
  obtain ⟨u,hu⟩ := RudolphCarry7.carry mc (prism₂ H (L.cycle q))
  rw [prismLaw₂,L.closed,map_zero,sub_zero,sweep,map_sub,map_sub] at hu
  obtain ⟨v,hv⟩ := misses p (L.cycle q) away c 1
  refine ⟨v+u,?_⟩
  rw [map_add,hu]
  convert hv using 1
  unfold sweep
  abel

theorem meet : Interior_Stmt := by
  intro X B _ _ _ A γ C J d b L hd q
  let _ : TopologicalSpace B := ⊥
  let _ : DiscreteTopology B := ⟨rfl⟩
  let _ := (RudolphHaus7.haus γ).2
  obtain ⟨F,inj,ds,_⟩ := RudolphCohom6Disks.disks C
  let _ : CompactSpace Disc := isCompact_iff_compactSpace.mp (show IsCompact {z : ℂ | ‖z‖ ≤ 1} by
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0:ℂ) 1)
  have emb := F.continuous.isClosedEmbedding inj
  obtain ⟨⟨a|⟨k,z⟩⟩,ha,n⟩ := Set.not_subset.mp (no_disk F ds emb.isEmbedding L hd q)
  · refine ⟨a,?_,ha⟩
    let V := J.f ⁻¹' (range F)ᶜ
    have op : IsOpen V := emb.isClosed_range.isOpen_compl.preimage J.f.continuous
    apply mem_interior.mpr
    refine ⟨Subtype.val '' V,?_,J.opened.isOpenMap_subtype_val V op,⟨⟨a.val,J.sub a.property⟩,?_,rfl⟩⟩
    · rintro _ ⟨x,hx,rfl⟩
      by_contra h
      obtain ⟨k,z,e⟩ := mem_iUnion.mp (J.enters x h)
      exact hx ⟨(k,includeCore z),(ds _ _).trans ((fillCore _ _).trans e)⟩
    change J.f ⟨a.val,J.sub a.property⟩ ∉ range F
    rwa [J.fixed]
  exact (n ⟨(k,includeCore z),(ds _ _).trans (fillCore _ _)⟩).elim

end Frontier.RudolphComponent7
end
