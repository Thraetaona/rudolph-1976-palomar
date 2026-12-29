module

public import Frontier.RudolphAnnulus8J.Statements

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F Frontier.RudolphAnnulus8G Frontier.RudolphAnnulus8H Frontier.RudolphAnnulus8I
namespace Frontier.RudolphAnnulus8J

variable {k l a b c : Loop} {r : ℝ}

theorem common : Common_Stmt := by
  intro k l b x y P Q C
  obtain ⟨k',K,h⟩ := Frontier.RudolphAmbientBoost.upper _ P.1
  obtain ⟨l',L,g⟩ := Frontier.RudolphAmbientBoost.upper _ Q.1
  have T := (Frontier.RudolphAnnulus8E.move P.1 Q.1 K.1 L.1 h g).mp C
  obtain ⟨u,v,A,B,D⟩ := Frontier.RudolphAnnulus8I.add K L T P.2.1
  exact (Frontier.RudolphAnnulus8E.move P.2.2.1 Q.2.2.1 A.2.2.1 B.2.2.1
    (laws.2.2.2 P A h (.refl _)) (laws.2.2.2 Q B g (.refl _))).mpr D

theorem vanishes (K : Knot k) : value k = 0 ↔ ∃ d, Disk k d := by
  rw [classes.zero _ K,criterion _ K]

theorem plusValue (P : Plus k l c) : value c = value k + value l :=
  congrArg Frontier.RudolphClassical7Group.q (cls_add P).symm

theorem sliceTo (K : Knot k) (e : value k = 0) : Concord k standard := by
  obtain ⟨a,r,H⟩ := (classes.zero _ K).mp e
  refine ⟨r,a,make H.range H.smooth H.inj H.immersion H.lower H.upper H.outer ?_⟩
  obtain ⟨t,p,h⟩ := H.collar
  intro z hz
  rw [h _ (up H.range hz) (by rw [normS H.range.1,show ‖z‖ = 1 from hz,mul_one];exact p.1),scaled]

theorem erase (P : Plus k l c) (e : value k = 0) : Concord c l :=
  common P (laws.2.1 (laws.2.2.1 P.2.1)) (sliceTo P.1 e)

theorem concord : Concord_Stmt := by
  intro k l K L
  have M := inverse_laws.2.1 _ L
  obtain ⟨x,P⟩ := laws.1 K M
  obtain ⟨y,Q⟩ := laws.1 L M
  have X := P.2.2.1
  have Y := Q.2.2.1
  have y0 : value y = 0 := by rw [plusValue Q,classes.negative _ L,add_neg_cancel]
  have x0 : value x = 0 ↔ value k = value l := by
    rw [plusValue P,classes.negative _ L,← sub_eq_add_neg,sub_eq_zero]
  constructor
  · intro C
    obtain ⟨_,_,H⟩ := common P Q C
    exact x0.mp ((vanishes X).mpr (transfer X Y H.1 ((vanishes Y).mp y0)))
  intro e
  obtain ⟨z,Z⟩ := laws.1 X L
  have R : Plus y k z := by
    apply (quotient.2 Y K Z.2.2.1).mp
    rw [← cls_add Q,← cls_add Z,← cls_add P]
    ac_rfl
  exact Frontier.RudolphAnnulus8E.trans K Z.2.2.1 L
    (Frontier.RudolphAnnulus8B.symm Z.2.2.1 K (erase R y0)) (erase Z (x0.mpr e))

theorem outerKnot (K : Knot k) (H : Band k l r a) : Knot a := by
  refine ⟨ofLocal (fun _ h => localD H.smooth (outer H.range h)),?_,
    H.inj.mono (fun _ h => outer H.range h),?_⟩
  · intro z h
    have x : a z ∈ k '' circle1 := by rw [← H.outer];exact mem_image_of_mem _ h
    obtain ⟨w,d,e⟩ := x
    exact e ▸ K.round d
  intro z h
  exact (map_ne_zero_iff _ (H.immersion _ (outer H.range h))).mpr (mul_ne_zero I_ne_zero (cnz h))

theorem angleAgree (K : Knot k) (L : Knot l) (p : EqOn k l circle1) : Oriented k l := by
  refine ⟨p.image_eq,?_⟩
  intro z h w j e
  have u := L.injective h j ((p h).symm.trans e)
  subst w
  refine ⟨1,zero_lt_one,?_⟩
  rw [one_smul]
  exact same_tangent k l z h ((ksmooth K h).differentiableAt (by simp))
    ((ksmooth L h).differentiableAt (by simp)) (Eventually.of_forall fun _ v => p v)

theorem annular (K : Knot k) (L : Knot l) : Annular k l ↔ Concord k l := by
  constructor
  · rintro ⟨r,a,H,x,y⟩
    have A := outerKnot K H
    have B := innerKnot L H
    apply (Frontier.RudolphAnnulus8E.move K L A B (.rel _ _ (orient _ _ A K x).2)
      (.rel _ _ (orient _ _ B L y).2)).mpr
    refine ⟨r,a,make H.range H.smooth H.inj H.immersion H.lower H.upper (fun _ _ => rfl) ?_⟩
    intro z _
    rw [zoom,inv_inv,smul_inv_smul₀ H.range.1.ne']
  rintro ⟨r,a,H⟩
  refine ⟨r,a,H.1,angleAgree (outerKnot K H.1) K H.2.1,angleAgree (innerKnot L H.1) L ?_⟩
  intro z h
  rw [zoom,inv_inv,H.2.2 _ h,inv_smul_smul₀ H.1.range.1.ne']

theorem equality : Equality_Stmt := by
  intro k l K L
  exact (annular K L).trans (concord K L)

theorem difference : Difference_Stmt := by
  intro k l c L P
  rw [equality P.1 L,← vanishes P.2.2.1,plusValue P,classes.negative _ L,
    ← sub_eq_add_neg,sub_eq_zero]

end Frontier.RudolphAnnulus8J
end
