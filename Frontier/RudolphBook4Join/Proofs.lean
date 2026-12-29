module

public import Frontier.RudolphBook4Join.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Graph Frontier.RudolphBook4Bridge Frontier.RudolphPatternChart
open Filter
namespace Frontier.RudolphBook4Join

theorem fuse : Fuse_Stmt := by
  intro P Q _ _ _ _ i j hi hj h
  let l : C(P,E) := ⟨fun p => i (p,1),by fun_prop⟩
  let r : C(Q,E) := ⟨fun p => j (p,1),by fun_prop⟩
  let S := range l ∪ range r
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp
    ((isCompact_range l.continuous).union (isCompact_range r.continuous))
  let L : C(P,↥S) := ⟨fun p => ⟨l p,Or.inl (mem_range_self _)⟩,by fun_prop⟩
  let R : C(Q,↥S) := ⟨fun p => ⟨r p,Or.inr (mem_range_self _)⟩,by fun_prop⟩
  have iL : Function.Injective L := fun x y e =>
    (Prod.mk.inj (hi (show i (x,1) = i (y,1) from congrArg Subtype.val e))).1
  have iR : Function.Injective R := fun x y e =>
    (Prod.mk.inj (hj (show j (x,1) = j (y,1) from congrArg Subtype.val e))).1
  have cov (x : ↥S) : (∃ p, x = L p) ∨ ∃ q, x = R q := by
    rcases x.property with ⟨p,e⟩|⟨q,e⟩
    · exact Or.inl ⟨p,Subtype.ext e.symm⟩
    · exact Or.inr ⟨q,Subtype.ext e.symm⟩
  obtain ⟨A,hl,hr⟩ := paste L R L.continuous R.continuous iL iR cov i.curry j.curry (by
    intro x y m
    exact ContinuousMap.ext (h x y 1 1 (congrArg Subtype.val m)).2)
  let F := A.uncurry
  have left (p w) : F (L p,w) = i (p,w) := DFunLike.congr_fun (hl p) w
  have right (q w) : F (R q,w) = j (q,w) := DFunLike.congr_fun (hr q) w
  have cross (p q u v) (e : i (p,u) = j (q,v)) : (L p,u) = (R q,v) :=
    Prod.ext (Subtype.ext ((h _ _ _ _ e).2 1)) (h _ _ _ _ e).1
  refine ⟨S,inferInstance,F,?_,?_,fun p => ⟨L p,left p⟩,fun q => ⟨R q,right q⟩,?_⟩
  · rintro ⟨x,u⟩ ⟨y,v⟩ e
    rcases cov x with ⟨p,rfl⟩|⟨p,rfl⟩ <;> rcases cov y with ⟨q,rfl⟩|⟨q,rfl⟩
    · rw [left,left] at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hi e)
      rfl
    · rw [left,right] at e
      exact cross p q u v e
    · rw [right,left] at e
      exact (cross q p v u e.symm).symm
    · rw [right,right] at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hj e)
      rfl
  · ext x
    constructor
    · rintro ⟨⟨z,w⟩,rfl⟩
      rcases cov z with ⟨p,rfl⟩|⟨q,rfl⟩
      · exact Or.inl ⟨(p,w),(left p w).symm⟩
      · exact Or.inr ⟨(q,w),(right q w).symm⟩
    rintro (⟨⟨p,w⟩,rfl⟩|⟨⟨q,w⟩,rfl⟩)
    · exact ⟨(L p,w),left p w⟩
    · exact ⟨(R q,w),right q w⟩
  intro x
  rcases cov x with ⟨p,rfl⟩|⟨q,rfl⟩
  · exact Or.inl ⟨p,left p⟩
  · exact Or.inr ⟨q,right q⟩

theorem layout : Layout_Stmt := by
  rintro m W k ⟨T,R,B,A,P,top,cp,i,j,L⟩ ready d e r D E
  filter_upwards [bridge D E B A,Ioo_mem_nhdsGT E.pos] with a h ha
  obtain ⟨j',q,J⟩ := h
  have hit (y : Ann) (v : Circle) (hy : j' (y,v) ∈ RudolphBookSatellite.outside T R) :
      ∃ x : P, ∀ w, j' (y,w) = j (x,w) := by
    obtain ⟨t,z⟩ := y
    obtain rfl := (J.endcap _ _ _).mp hy
    obtain ⟨x,hx⟩ := L.rim z
    exact ⟨x,fun w => (J.start z w).trans (hx w).symm⟩
  have compat : Compatible j j' := by
    intro x y u v h
    obtain ⟨x',eq⟩ := hit y v (by rw [← h,L.cover]; exact Or.inr (mem_range_self _))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (L.right (h.trans (eq v)))
    exact ⟨rfl,fun w => (eq w).symm⟩
  obtain ⟨S,cs,F,inj,cov,_,old,new⟩ := fuse j j' L.right J.inj compat
  have parts : Parts W e a ↥S i F := by
    refine ⟨L.left,inj,?_,?_⟩
    · rw [J.cover,L.cover,cov,union_assoc]
    intro k x p v h
    obtain ⟨u,hu⟩ : ∃ u, ∀ w, F (p,w) = j (u,w) := by
      rcases new p with a|⟨y,hy⟩
      · exact a
      obtain ⟨x',eq⟩ := hit y v (by rw [← hy,← h,L.cover]; exact Or.inl (mem_range_self _))
      exact ⟨x',fun w => (hy w).trans (eq w)⟩
    obtain ⟨z,hz,eq⟩ := L.seam k x u v (h.trans (hu v))
    exact ⟨z,hz,fun w y h => (eq w y h).trans (hu w).symm⟩
  choose U hU using old
  have hj : Along e a F (fun z => U (1,z)) q := by
    intro w z
    obtain ⟨v,hv⟩ := J.along w z
    exact ⟨v,(hU _ _).trans hv⟩
  obtain ⟨_,_,L'⟩ := shear E ha.1 ha.2 parts hj J.base.1 J.base.2
  obtain ⟨s,i',j'',H⟩ := mark E ha.1 ha.2 (slopes _ _ D _ _ E _ ha.1 ha.2) ready L'
  exact ⟨ha.1,ha.2,s,S,cs,i',j'',H⟩

end Frontier.RudolphBook4Join
end
