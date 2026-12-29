module

public import Frontier.RudolphCohom6Actual.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Actual

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Frontier.RudolphCohom6Collar Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic
  Frontier.RudolphCaps5Open Frontier.RudolphCohom6Restrict Filter
open Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Moves
  Frontier.RudolphTowers Frontier.RudolphPlaces Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphRings Frontier.RudolphBookLoops Frontier.RudolphMonodromy
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphCaps5Actual
  Frontier.RudolphCaps5Select Frontier.RudolphBookGlue Frontier.RudolphYLine
  Frontier.RudolphZSurface Frontier.RudolphRimAction Frontier.RudolphHelix

theorem components : Components_Stmt := by
  rintro X Y _ _ i cov a y ⟨w,hw⟩
  let q := PathConnectedSpace.somePath w (1 : Circle)
  let h := a.comp q.toContinuousMap
  have start : h 0 = i y := (congrArg a q.source).trans hw
  let p := cov.liftPath h y start
  have ep (t) : i (p t) = a (q t) := congrFun (cov.liftPath_lifts h y start) t
  let b : Fiber i a := ⟨p 1,(ep 1).trans (congrArg a q.target)⟩
  let d : Path y b.val := ⟨p,cov.liftPath_zero h y start,rfl⟩
  have j : JoinedIn (i ⁻¹' range a) y b.val := ⟨d,fun t => ⟨q t,(ep t).symm⟩⟩
  exact ⟨⟨_,b,rfl⟩,j.symm⟩

theorem lift_eq {X Y B D : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [TopologicalSpace B] [CompactSpace B] {A : Set X} (e : C(B × Radial,X))
    (inj : Function.Injective e) (cl : IsClosed A) (h : A = remainder e)
    (i : C(Y,X)) (cov : IsCoveringMap i) (γ : D → C(Circle,↥(i ⁻¹' A))) :
    Function.Injective (fun p : D × Circle => γ p.1 p.2) →
    (∀ x : ↥(i ⁻¹' A), i x.val ∈ range e ↔ ∃ b z, x = γ b z) →
    Nonempty (Collar (i ⁻¹' A) γ) := by
  subst A
  exact RudolphCohom6Band.lift e inj cl i cov γ

/- The joint band embedding is the one proved in Caps5Open.cover. -/
theorem actual : Actual_Stmt := by
  intro X Y _ _ _ n m K idx pos A D Z h x G R J V stable E Q _ _ p s r _ _ T k M _ _ _ f l W i v P cov H
  let _ := J.symm.t2Space
  let B := Σ i : Fin G.N, Fin (G.D.copies i)
  let bands : (B × Circle) × Radial → Slice Z A h := fun x =>
    (V x.1.1.1).circles (x.1.1.2,x.1.2,x.2)
  have cont : Continuous bands := by
    let f : B × Circle × Radial → Slice Z A h :=
      fun y => (V y.1.1).circles (y.1.2,y.2)
    have cf : Continuous f := by
      apply continuous_prod_of_discrete_left.mpr
      rintro ⟨i,c⟩
      exact (V i).circles.continuous.comp
        (show Continuous (fun x : Circle × Radial => (c,x)) by fun_prop)
    exact cf.comp (show Continuous (fun y : (B × Circle) × Radial => (y.1.1,y.1.2,y.2)) by fun_prop)
  let e : C((B × Circle) × Radial,Slice Z A h) := ⟨bands,cont⟩
  have eq : trim V = remainder e := by
    ext y
    constructor
    · rintro hy ⟨⟨⟨i,c⟩,z⟩,r,lo,hi,k⟩
      exact hy ⟨i,c,z,r,lo,hi,k⟩
    rintro hy ⟨i,c,z,r,lo,hi,k⟩
    exact hy ⟨(⟨i,c⟩,z),r,lo,hi,k⟩

  have inj : Function.Injective e := by
    have inside (i : Fin G.N) (c z r) :
        (J ((V i).circles (c,z,r))).val ∈ range (V i).family.place := by
      obtain ⟨_,f⟩ := stable.1
      rw [(f i).2.2.2]
      obtain ⟨u,_,eu⟩ := (V i).family.inside c z r
      exact ⟨u,eu.symm⟩
    rintro ⟨⟨⟨i,c⟩,z⟩,r⟩ ⟨⟨⟨j,d⟩,w⟩,t⟩ same
    change (V i).circles (c,z,r) = (V j).circles (d,w,t) at same
    have ij : i = j := by
      by_contra ne
      have dis := (RudolphCaps5Cuts.disjoint stable.1).1 i j ne
      exact Set.disjoint_left.mp dis (inside i c z r) (same.symm ▸ inside j d w t)
    subst j
    obtain ⟨rfl,rfl,rfl⟩ := (show c = d ∧ z = w ∧ r = t by
      simpa only [Prod.mk.injEq] using (V i).injective same)
    rfl
  let L := marked G.D W
  let a : Rims L (Slice Z A h) := fun j c side => seam (V j) (rim side) c
  have part (u : Keys i a) (z : Circle) : (H.γ u z).val ∈ u.2.2.2.val := by
    rw [H.rim,← (H.frames.coord u).2.1]
    exact mem_range_self z
  have on (u : Keys i a) (z : Circle) : ∃ w,
      e ((⟨u.1,u.2.1⟩,w),rim u.2.2.1) = i (H.γ u z).val :=
    RudolphCaps5Arcs.sub (U := u.2.2.2) (part u z)
  refine lift_eq e inj stable.2.2.1.isClosed eq i cov H.γ ?_ ?_
  · rintro ⟨u,z⟩ ⟨w,t⟩ same
    change H.γ u z = H.γ w t at same
    obtain ⟨q,hq⟩ := on u z
    obtain ⟨b,hb⟩ := on w t
    rw [same] at hq
    have h' := inj (hq.trans hb.symm)
    have hrow := congrArg (fun p => p.1.1) h'
    have hside : u.2.2.1 = w.2.2.1 := by
      have r : rim u.2.2.1 = rim w.2.2.1 := congrArg Prod.snd h'
      have hne : RudolphBookCyclic.inner ≠ outerRim := by
        intro k
        have ne : (1:ℝ)/4 = 1/2 := congrArg Subtype.val k
        norm_num at ne
      cases hx : u.2.2.1 <;> cases hy : w.2.2.1 <;>
        simp only [hx,hy,rim,Bool.false_eq_true,↓reduceIte] at r <;>
          first | rfl | exact (hne r).elim | exact (hne r.symm).elim
    have ueq : u = w := by
      obtain ⟨j,c,d,U⟩ := u
      obtain ⟨j',c',d',V'⟩ := w
      change (⟨j,c⟩ : B) = ⟨j',c'⟩ at hrow
      cases hrow
      change d = d' at hside
      subst d'
      have he : U = V' := RudolphCaps5Arcs.same
        (part ⟨j,c,d,U⟩ z) (same.symm ▸ part ⟨j,c,d,V'⟩ t)
      rw [he]
    subst w
    have ht := congrArg Subtype.val same
    rw [H.rim,H.rim] at ht
    exact Prod.ext rfl ((H.frames.coord u).1 ht)
  intro y
  constructor
  · rintro ⟨⟨⟨⟨j,c⟩,z⟩,r⟩,hy⟩
    have side : ∃ d, r = rim d := by
      by_cases h : r = RudolphBookCyclic.inner
      · exact ⟨true,h⟩
      exact ⟨false,Classical.byContradiction fun h' => y.property ⟨j,c,z,r,h,h',hy⟩⟩
    obtain ⟨d,rfl⟩ := side
    obtain ⟨u,hu⟩ := components cov (a j c d) y.val ⟨z,hy⟩
    let b : Keys i a := ⟨j,c,d,u⟩
    have h : y.val ∈ range (H.frames.param b) := (H.frames.coord b).2.1.symm ▸ hu
    obtain ⟨t,ht⟩ := h
    exact ⟨b,t,Subtype.ext (ht.symm.trans (H.rim b t).symm)⟩
  rintro ⟨b,t,rfl⟩
  obtain ⟨w,hw⟩ := on b t
  exact ⟨_,hw⟩

end Frontier.RudolphCohom6Actual
end
