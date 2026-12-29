module

public import Frontier.RudolphAnnulus8I.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion
  Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust
  Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid
  Frontier.RudolphClassical7Wide Frontier.RudolphClassical7Widen
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F Frontier.RudolphAnnulus8G Frontier.RudolphAnnulus8H
namespace Frontier.RudolphAnnulus8I

variable {k l b a : Loop} {r : ℝ} {F : E → E} {U V : Set E}

theorem point (H : Direct k l r a) (A : Room a r F U)
    (S : ∀ x ∈ V, ∀ t ∈ Icc r 1, t • x ∈ U) (_B : Knot b)
    (N : Near b V) {z : ℂ} (h : z ∈ annulus r) :
    cone b z ∈ U ∨ (cone b =ᶠ[𝓝 z] standard ∧ insert F b =ᶠ[𝓝 z] a) := by
  have n := nzA H.1.range.1 h
  rcases N _ (dmem n) with d|d
  · exact .inl (S _ d.1 _ h)
  have e : cone b =ᶠ[𝓝 z] standard := by
    filter_upwards [(ddir n).continuousAt.eventually d,eventually_ne_nhds n] with y j m
    rw [cone,j (dmem m)]
    exact coneStd _ m
  refine .inr ⟨e,?_⟩
  filter_upwards [e] with y j
  rw [insert,Function.comp_apply,j,A.1]

theorem endpoints (H : Direct k l r a) (A : Room a r F U)
    (S : ∀ x ∈ V, ∀ t ∈ Icc r 1, t • x ∈ U) (B : Knot b)
    (N : Near b V) (z) (h : z ∈ circle1) :
    insert F b z = sumLoop k b z ∧ insert F b (r • z) = r • sumLoop l b z := by
  have p := H.1.range.1
  have q := H.1.range.2.le
  rw [insert,Function.comp_apply,Function.comp_apply,cscale b p,cunit b h,sumLoop,sumLoop]
  rcases N z h with d|d
  · have keep {x} (m : x ∈ V) (v : x ∈ sphere3) : F x = x ∧ F (r • x) = r • x := by
      have e := S _ m 1 ⟨q,le_rfl⟩
      rw [one_smul] at e
      exact ⟨(A.2.2 _ e).2.2.2.2 (.inr v),
        (A.2.2 _ (S _ m r ⟨le_rfl,q⟩)).2.2.2.2 (.inl
          (by rw [scaleRad,show radiusSq x = 1 from v,mul_one]))⟩
    obtain ⟨x,y⟩ := keep d.1 (B.round h)
    obtain ⟨i,j⟩ := keep d.2 (standard_knot.round h)
    rw [A.1,H.2.1 h] at i
    rw [scaled,A.1,H.2.2 _ h] at j
    rw [← scaled] at j
    have e := nz p.ne' j
    rw [x,y,i,e,add_sub_cancel_left]
    exact ⟨rfl,rfl⟩
  rw [d.self_of_nhds h,A.1,H.2.1 h,scaled,A.1,H.2.2 _ h,add_sub_cancel_right,add_sub_cancel_right]
  exact ⟨rfl,rfl⟩

theorem insertBand : Insert_Stmt := by
  intro k l r a H F U V A S b B N
  have p := H.1.range
  have D := (cylinder B p).1
  have point' := fun {z} h => point H A S B N (z := z) h
  have e := endpoints H A S B N

  refine make p (ofLocal ?_) ?_ ?_ ?_ ?_ (fun _ h => (e _ h).1) (fun _ h => (e _ h).2)
  · intro z h
    rcases point' h with d|d
    · have j := localD D.smooth h
      filter_upwards [j,j.self_of_nhds.continuousAt.eventually (A.2.2 _ d).1] with y t u
      exact u.comp y t
    filter_upwards [localD H.1.smooth h,eventually_eventually_nhds.mpr d.2] with y t u
    exact t.congr_of_eventuallyEq u
  · intro x i y j v
    rcases point' i with d|d <;> rcases point' j with f|f
    · exact D.inj i j (A.2.1 d f v)
    · exact D.inj i j (((A.2.2 _ d).2.2.2.1 y j (v.trans f.2.self_of_nhds)).trans
        f.1.self_of_nhds.symm)
    · exact D.inj i j (d.1.self_of_nhds.trans
        ((A.2.2 _ f).2.2.2.1 x i (v.symm.trans d.2.self_of_nhds)).symm)
    exact H.1.inj i j (d.2.self_of_nhds.symm.trans (v.trans f.2.self_of_nhds))
  · intro z h
    rcases point' h with d|d
    · rw [insert,fderiv_comp _ ((A.2.2 _ d).1.self_of_nhds.differentiableAt (by simp))
        ((localD D.smooth h).self_of_nhds.differentiableAt (by simp))]
      exact (A.2.2 _ d).2.1.comp (D.immersion _ h)
    rw [d.2.fderiv_eq]
    exact H.1.immersion _ h
  · intro z h y
    rcases point' h with d|d
    · rcases (A.2.2 _ d).2.2.1 with t|t
      · rw [insert,Function.comp_apply,t]; exact D.lower _ h y
      exact t.1
    rw [d.2.self_of_nhds]
    exact H.1.lower _ h y
  intro z h y
  rcases point' h with d|d
  · rcases (A.2.2 _ d).2.2.1 with t|t
    · rw [insert,Function.comp_apply,t]; exact D.upper _ h y
    exact t.2
  rw [d.2.self_of_nhds]
  exact H.1.upper _ h y

theorem add : Add_Stmt := by
  rintro k l b K L ⟨r,a,H⟩ B
  obtain ⟨a',D⟩ := both K.1 L.1 H
  obtain ⟨F,U,op,m,A⟩ := room K L D
  obtain ⟨V,v,S⟩ := uniform op m
  obtain ⟨b',B',i⟩ := lower _ B
  obtain ⟨_,J⟩ := splice K B'
  obtain ⟨t,p,q,N,C⟩ := shrink J V v
  have g : Isotopic b (Frontier.RudolphAmbientBoost.push b' (-t)) := .trans _ _ _ i (.rel _ _
    ((motion (-t) (by rw [abs_neg,abs_of_pos p];exact q)).2.2 _ B'.1).2)
  obtain ⟨u,X⟩ := splice K C
  obtain ⟨v,Y⟩ := splice L C
  refine ⟨u,v,⟨K.1,B,X.result,k,_,_,.refl _,g,X,.refl _⟩,
    ⟨L.1,B,Y.result,l,_,_,.refl _,g,Y,.refl _⟩,?_⟩
  have T := insertBand D.1 A S C.1 N
  refine ⟨_,_,make T.1.range T.1.smooth T.1.inj T.1.immersion T.1.lower T.1.upper
    (T.2.1.trans (agreement X)) ?_⟩
  intro z h
  rw [T.2.2 _ h,agreement Y h]

end Frontier.RudolphAnnulus8I
end
