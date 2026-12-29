module

public import Frontier.RudolphSplice5Sides.Statements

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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphCapPage
namespace Frontier.RudolphSplice5Sides

theorem sides : Sides_Stmt := by
  rintro m W T R rev ⟨s,P,top,cp,i,j,L,rim⟩
  cases s
  · exact ⟨P,top,cp,i,j,L.left,L.right,L.cover,L.seam,rim⟩
  choose h hh using rev
  let a : PiecesOf W → PiecesOf W := fun x => ⟨x.1,h x.1 x.2⟩
  let b : PiecesOf W → PiecesOf W := fun x => ⟨x.1,(h x.1).symm x.2⟩
  have ia : Function.LeftInverse b a := by rintro ⟨u,x⟩; simp [b,a]
  have ib : Function.LeftInverse a b := by rintro ⟨u,x⟩; simp [b,a]
  have ca : Continuous a := continuous_sigma_iff.mpr fun k =>
    continuous_sigmaMk.comp (h k).continuous
  let d : P × Circle → P × Circle := fun y => (y.1,y.2⁻¹)
  have dd : Function.Involutive d := fun x => by simp [d]
  let i' : C(PiecesOf W,E) := ⟨i ∘ a,i.continuous.comp ca⟩
  let j' : C(P × Circle,E) := ⟨j ∘ d,j.continuous.comp (continuous_fst.prodMk continuous_snd.inv)⟩
  refine ⟨_,top,cp,i',j',L.left.comp ia.injective,L.right.comp dd.injective,?_,?_,?_⟩
  · change outside T R = range (i ∘ a) ∪ range (j ∘ d)
    rw [L.cover,ib.surjective.range_comp,dd.surjective.range_comp]
  · intro k x u v e
    obtain ⟨z,eq,rest⟩ := L.seam k (h k x) u v⁻¹ e
    refine ⟨z⁻¹,(hh k x z⁻¹ v).mpr (by rw [inv_inv]; exact eq),?_⟩
    intro w y hy
    exact rest w⁻¹ (h k y) (by simpa only [inv_inv] using (hh k _ _ _).mp hy)
  intro z
  obtain ⟨u,hu⟩ := rim z
  exact ⟨u,fun w => by change j (u,w⁻¹) = _; simpa only [orient,ite_true,inv_inv] using hu w⁻¹⟩

theorem move : Move_Stmt := by
  rintro m W T R ⟨P,top,cp,i,j,L⟩ f ct inj
  have a (x) : i x ∈ outside T R := by rw [L.cover]; exact Or.inl (mem_range_self _)
  have b (x) : j x ∈ outside T R := by rw [L.cover]; exact Or.inr (mem_range_self _)
  let i' : C(PiecesOf W,E) := ⟨f ∘ i,ct.comp_continuous i.continuous a⟩
  let j' : C(P × Circle,E) := ⟨f ∘ j,ct.comp_continuous j.continuous b⟩
  refine ⟨P,top,cp,i',j',⟨fun _ _ e => L.left (inj (a _) (a _) e),
    fun _ _ e => L.right (inj (b _) (b _) e),?_,?_⟩,?_⟩
  · rw [L.cover,image_union,← range_comp,← range_comp]; rfl
  · intro k x u v h
    obtain ⟨z,hz,eq⟩ := L.seam k x u v (inj (a _) (b _) h)
    exact ⟨z,hz,fun w y e => congrArg f (eq w y e)⟩
  intro z
  obtain ⟨x,hx⟩ := L.rim z
  exact ⟨x,fun w => congrArg f (hx w)⟩

end Frontier.RudolphSplice5Sides
end
