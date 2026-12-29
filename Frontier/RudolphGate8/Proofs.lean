module

public import Frontier.RudolphGate8.Statements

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
open Frontier.RudolphBook4Join Frontier.RudolphForest8
set_option maxHeartbeats 2000000
open Frontier.RudolphCollar8
namespace Frontier.RudolphGate8

variable {m : ℕ} {W : Fin m → Chart} {d : Loop} {e : OpenPartialHomeomorph E E}
    {a r : ℝ} {P : Type} [TopologicalSpace P] {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}

theorem layout : Layout_Stmt := by
  rintro m W k ⟨T,R,B,BT,P,top,cp,i,j,l,g,L,roots,rim,order⟩ ready d e r D E
  filter_upwards [bridge D E B (RudolphForest8.forget BT),Ioo_mem_nhdsGT E.pos] with a h ha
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
  obtain ⟨S,cs,F,inj,cov,prev,old,new⟩ := fuse j j' L.right J.inj compat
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
  obtain ⟨U,hU⟩ := RudolphForest8.index (i := j') inj old
  obtain ⟨V,hV⟩ := RudolphForest8.index (i := j) inj prev
  have hj : Along e a F (fun z => U (1,z)) q := by
    intro w z
    obtain ⟨v,hv⟩ := J.along w z
    exact ⟨v,(hU _ _).trans hv⟩
  let leaves := fun k => V.comp (l k)
  have rs : Roots W i F leaves := by
    intro k z w
    obtain ⟨x,hx,eq⟩ := roots k z w
    exact ⟨x,hx,eq.trans (hV _ w).symm⟩
  obtain ⟨_,_,b,L',rs',meter⟩ := shearRoots E ha.1 ha.2 parts hj J.base.1 J.base.2 rs
  obtain ⟨s,i',j'',H,rs'',tight⟩ := markRoots E ha.1 ha.2 (slopes _ _ D _ _ E _ ha.1 ha.2)
    ready L' rs' meter
  refine ⟨ha.1,ha.2,s,S,cs,i',j'',H,leaves,V.comp g,U,b,rs'',?_,?_,tight⟩
  · intro Y _ f y paths
    exact order (f.comp V) paths
  intro z
  have he : F (U (0,z),1) = F (V (g z),1) := by
    rw [hU,hV,J.start,rim]
  exact (Prod.mk.inj (inj he)).1

end Frontier.RudolphGate8
end
