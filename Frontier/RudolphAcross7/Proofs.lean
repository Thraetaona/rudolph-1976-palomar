module

public import Frontier.RudolphAcross7.Statements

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
namespace Frontier.RudolphAcross7

open Frontier.RudolphDeck5

theorem misses {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,Y)) (b : C₂ X) {x : Y} (away : x ∉ range p) (c : Coordinates) (z : Circle) :
    IsRelNull ∅ {(x,z)} (sweep c (push₂ p b)) := by
  rw [← transport]
  apply isRelNull_of_mem
  rw [awayChains,twistedWithin_empty,sup_bot_eq]
  refine pushTwisted_mem_within _ (A := univ) ?_ (by rw [twistedWithin_univ]; trivial)
  exact fun t _ eq => away ⟨t.1,congrArg Prod.fst (show (extend p) t = (x,z) from eq)⟩

theorem across : Across_Stmt := by
  intro X S D _ _ _ _ U V f F op u v w y d ny sub hd cy x xv xf
  obtain ⟨b,hb⟩ := sub
  have eq (c : Coordinates) (mc : Matches c) (z : Circle) :
      let a := sweep c u
      IsRelCycle ∅ {(x,z)} a ∧ ¬ IsRelNull ∅ {(x,z)} a ∧
      IsRelNull ∅ {(x.val,z)} (sweep c y - pushTwisted ℤ (extend (inc U)) 3 a) ∧
      IsRelNull ∅ {(f x,z)} (sweep c d - pushTwisted ℤ (extend f) 3 a) := by
    let a := sweep c u
    obtain ⟨t,ht⟩ := RudolphCarry7.carry mc b
    rw [hb,sweep,map_sub,map_add,map_sub,map_add] at ht
    have hy : IsRelNull ∅ {(x.val,z)} (sweep c y - pushTwisted ℤ (extend (inc U)) 3 a) := by
      have h := misses (inc V) v (x := x.val) (fun ⟨j,h⟩ => xv ((show j.val = x.val from h) ▸ j.property)) c z
      obtain ⟨t',ht'⟩ := h
      refine ⟨t'-t,?_⟩
      unfold a
      rw [transport,map_sub,ht]
      convert ht' using 1
      unfold sweep
      abel
    have hd' : IsRelNull ∅ {(f x,z)} (sweep c d - pushTwisted ℤ (extend f) 3 a) := by
      have h := (misses F w xf c z).smul (-1)
      unfold a
      rw [transport,hd,sweep,map_sub,map_sub,sweep,sub_right_comm,sub_self,zero_sub]
      simpa only [neg_one_smul,sweep] using h
    have emb : IsOpenEmbedding (extend f) := op.prodMap IsOpenEmbedding.id
    refine ⟨?_,?_,hy,hd'⟩
    · have h := (RudolphLocal5.cycle (sweeps mc _ cy) {(f x,z)}).of_isRelNull_sub hd'
      apply mem_awayChains_of_pushTwisted (extend f) emb (B := ∅) (K := {(x,z)})
      rw [image_singleton,chainBoundary_pushTwisted]
      exact h
    intro ha
    have hh := ha.pushTwisted (extend (inc U)) (B' := ∅) (L := {(x.val,z)}) (by simp)
      (fun p hp e => hp (Prod.ext (Subtype.ext (congrArg Prod.fst (show extend (inc U) p =
        (x.val,z) from e))) (show p.2 = z from congrArg (fun t : X × Circle => t.2) e)))
    exact ny c mc (x.val,z) (by simpa only [a,sub_add_cancel] using hy.add hh)
  refine ⟨fun c mc z => ⟨_,eq c mc z⟩,?_⟩
  intro c mc z null
  obtain ⟨rel,ne,_,hd'⟩ := eq c mc z
  have h := null.sub hd'
  rw [sub_sub_cancel] at h
  apply ne
  apply isRelNull_of_pushTwisted (extend f) (op.prodMap IsOpenEmbedding.id)
    (B := ∅) (K := {(x,z)}) (by rw [image_singleton];exact isClosed_singleton) rel
  rw [image_singleton]
  exact h

end Frontier.RudolphAcross7
end
