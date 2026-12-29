module

public import Frontier.RudolphSplice5Strip.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half
namespace Frontier.RudolphSplice5Strip

theorem strip : Strip_Stmt := by
  intro η A ha
  have cl : IsClosed (Strip η A) := (isClosed_le RudolphAmbientPatch.nsmooth.continuous continuous_const).inter
    ((isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const))
  have cp : IsCompact (Strip η A) := by
    apply (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset cl
    intro u h
    have e := h.1.trans_lt ha
    rw [normSq_eq_norm_sq] at e
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith
  refine ⟨isCompact_iff_compactSpace.mp cp,?_,?_⟩
  · rintro ⟨u,w⟩ ⟨v,z⟩ e
    change leaf u.val w = leaf v.val z at e
    have first : u = v := Subtype.ext (congrArg Prod.fst e)
    subst v
    have ru := leaf_spec.2 _ (u.property.1.trans_lt ha)
    exact Prod.ext rfl (by rw [← (ru w).2,e,(ru z).2])
  intro x
  constructor
  · rintro ⟨⟨u,w⟩,rfl⟩
    exact ⟨(leaf_spec.2 _ (u.property.1.trans_lt ha) w).1,u.property⟩
  rintro ⟨h,e⟩
  exact ⟨(⟨x.1,e⟩,direction x.2),leaf_spec.1 x h⟩

theorem place : Place_Stmt := by
  intro T U V r t A tb ub ft fu h pt ht ha
  let η := t/2
  have pos : 0 < η := half_pos pt
  have lt : η < t := half_lt_self pt
  obtain ⟨f,a⟩ := half (by norm_num : (1:ℝ)^2 = 1) ht ha lt tb ft
  obtain ⟨g,b⟩ := half (by norm_num : (-1:ℝ)^2 = 1) ht ha lt ub fu
  have up (x : E) : x ∈ f '' outside T r ↔ x ∈ outside T r ∧ η ≤ x.1.im := by
    rw [a.image]; simp
  have down (x : E) : x ∈ g '' outside U r ↔ x ∈ outside U r ∧ x.1.im ≤ -η := by
    rw [b.image]; simp only [mem_inter_iff,mem_ofPred_eq,neg_one_mul,le_neg]
  have low (x : E) (hx : x ∈ sphere3) (e : -η ≤ x.1.im) (k : x.1.im ≤ η) :
      x ∈ outside V r ↔ normSq x.1 ≤ A := by
    rcases le_total 0 x.1.im with j|j
    · exact (h.up x j).trans (ft.outside_iff x hx (by linarith))
    exact (h.down x j).trans (fu.outside_iff x hx (by linarith))
  obtain ⟨_,mi,m⟩ := strip (η := η) ha
  refine ⟨f,g,⟨a.cont,a.inj⟩,⟨b.cont,b.inj⟩,?_,mi,?_,?_,?_⟩
  · rw [disjoint_left]
    intro x i j
    have c := ((up x).mp i).2
    have d := ((down x).mp j).2
    linarith
  · ext x
    rw [mem_union,mem_union,up,down,m]
    constructor
    · intro hx
      rcases le_total η x.1.im with y|y
      · exact Or.inl (Or.inl ⟨(h.up x (pos.le.trans y)).mp hx,y⟩)
      rcases le_total x.1.im (-η) with k|k
      · exact Or.inl (Or.inr ⟨(h.down x (k.trans (neg_nonpos.mpr pos.le))).mp hx,k⟩)
      exact Or.inr ⟨hx.1,(low _ hx.1 k y).mp hx,k,y⟩
    rintro ((⟨e,z⟩|⟨e,z⟩)|⟨e,m,k,l⟩)
    · exact (h.up x (pos.le.trans z)).mpr e
    · exact (h.down x (z.trans (neg_nonpos.mpr pos.le))).mpr e
    exact (low _ e k l).mpr m
  · intro y v hit
    rcases hit with i|i
    · have e : η ≤ y.val.im := ((up _).mp i).2
      exact Or.inl (a.seam _ y.property.1 (by rw [one_mul]; exact le_antisymm e y.property.2.2))
    have e : y.val.im ≤ -η := ((down _).mp i).2
    exact Or.inr (b.seam _ y.property.1 (by rw [neg_one_mul,le_antisymm e y.property.2.1,neg_neg]))
  intro z
  rcases h.edge z with l|j|⟨u,nu,s,d,eq⟩
  · left; left
    refine ⟨z,fun w => ?_⟩
    have hs : ray T (z,w) r ∈ sphere3 := tb.round (tip_norm (z,w) tb.pos.le).le
    exact (a.straight _ hs (by simpa using (l w).2)).trans (l w).1.symm
  · left; right
    refine ⟨z,fun w => ?_⟩
    have hs : ray U (z,w) r ∈ sphere3 := ub.round (tip_norm (z,w) ub.pos.le).le
    exact (b.straight _ hs (by linarith [(j w).2])).trans (j w).1.symm
  rcases le_total η u.im with y|y
  · obtain ⟨v,hv⟩ := a.periphery u nu (by simpa using y) (by simpa using d)
    exact Or.inl (Or.inl ⟨v,fun w => (hv w).trans (eq w).symm⟩)
  rcases le_total u.im (-η) with k|k
  · obtain ⟨v,hv⟩ := b.periphery u nu (by linarith) (by linarith)
    exact Or.inl (Or.inr ⟨v,fun w => (hv w).trans (eq w).symm⟩)
  exact Or.inr ⟨⟨u,nu.le,k,y⟩,fun w => (eq w).symm⟩

end Frontier.RudolphSplice5Strip
end
