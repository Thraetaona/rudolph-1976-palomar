module

public import Frontier.RudolphForest8A.Statements

@[expose] public section


set_option maxHeartbeats 1700000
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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip Frontier.RudolphSplice5Window
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Axes
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift
open Frontier.RudolphSplice5Unary Frontier.RudolphSplice5Gauge
open Frontier.RudolphCrop7
open Frontier.RudolphSlide7 Frontier.RudolphSingular Frontier.RudolphZHolonomy
  Frontier.RudolphSurface7IWall Frontier.RudolphSurface6KPath Frontier.RudolphCircle
open Frontier.RudolphDiameter7
open Frontier.RudolphBook4Angle Frontier.RudolphBook4Shear Frontier.RudolphBook4Bridge
  Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked Frontier.RudolphSplice5Refit
  Frontier.RudolphSplice5Mark Frontier.RudolphSplice5Corridor Frontier.RudolphSplice5Ring
  Frontier.RudolphSplice5Turn Frontier.RudolphRouted7
namespace Frontier.RudolphForest8

theorem forget {k T} (b : Bright k T) : Independent k T := by
  obtain ⟨g,h,_,_,_,r⟩ := b
  exact ⟨g,h,r⟩

theorem groveBook {m : ℕ} {W : Fin m → Chart} {k} (b : Grove W k) : SumBook W k := by
  obtain ⟨T,R,t,h,P,top,cp,i,j,_,_,l,_⟩ := b
  exact ⟨T,R,t,forget h,P,top,cp,i,j,l⟩

theorem move : Move_Stmt := by
  rintro M m W k l iso ⟨T,R,t,h,P,top,cp,i,j,L,r,B,roots,rim,ord⟩
  obtain ⟨f,ct,inj,cov,t',h'⟩ := M iso t h
  have a (x) : i x ∈ outside T R := by rw [B.cover]; exact Or.inl (mem_range_self _)
  have b (x) : j x ∈ outside T R := by rw [B.cover]; exact Or.inr (mem_range_self _)
  let i' : C(PiecesOf W,E) := ⟨f ∘ i,ct.comp_continuous i.continuous a⟩
  let j' : C(P × Circle,E) := ⟨f ∘ j,ct.comp_continuous j.continuous b⟩
  have edge (z w) : j' (r z,w) = ray (f ∘ T) (z,w) R := congrArg f (rim z w)
  refine ⟨_,_,t',h',P,top,cp,i',j',L,r,⟨fun _ _ e => B.left (inj (a _) (a _) e),
    fun _ _ e => B.right (inj (b _) (b _) e),?_,?_,fun z => ⟨r z,edge z⟩⟩,?_,edge,ord⟩
  · rw [cov,B.cover,image_union,← range_comp,← range_comp]; rfl
  · intro u x y v eq
    obtain ⟨z,hz,rest⟩ := B.seam u x y v (inj (a _) (b _) eq)
    exact ⟨z,hz,fun w p e => congrArg f (rest w p e)⟩
  intro u z w
  obtain ⟨x,hx,hj⟩ := roots u z w
  exact ⟨x,hx,congrArg f hj⟩

theorem reflFree {Q : Type} [AddGroup Q] (x : Q) : Free x x :=
  ⟨0,by simp [RudolphSurface7DCollect.move]⟩

theorem one : One_Stmt := by
  intro W k T h
  let i : C(PiecesOf W,E) := ⟨fun x => x.2.val,continuous_sigma_iff.mpr
    (fun _ => continuous_subtype_val)⟩
  let F := fun p : Circle × Circle => (p.1,(1/4:ℂ)*p.2)
  have norm (p : Circle × Circle) : ‖(F p).2‖ = 1/4 := by
    simp only [F,norm_mul,Circle.norm_coe]; norm_num
  have mem (p) : F p ∈ solid (1/4) := (norm p).le
  let j : C(Circle × Circle,E) := ⟨W 0 ∘ F,T.cont.comp_continuous
    (show Continuous F by unfold F; fun_prop) mem⟩
  have in_j (p) : j p ∈ RudolphBookSatellite.outside (W 0) (1/4) := by
    refine ⟨T.round (mem p),?_⟩
    rintro ⟨x,xm,eq⟩
    change ‖x.2‖ < 1/4 at xm
    rw [T.inj xm.le (mem p) eq] at xm
    exact (norm p).not_lt xm
  refine ⟨_,_,T,h,Circle,inferInstance,inferInstance,i,j,fun _ => ContinuousMap.id _,ContinuousMap.id _,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rintro ⟨p,x⟩ ⟨q,y⟩ e
    obtain rfl := Subsingleton.elim p q
    exact congrArg (Sigma.mk p) (Subtype.ext e)
  · rintro ⟨z,v⟩ ⟨y,w⟩ e
    obtain ⟨a,b⟩ := Prod.mk.inj (T.inj (mem (z,v)) (mem (y,w)) e)
    exact Prod.ext a (Circle.ext (mul_left_cancel₀ (by norm_num : (1/4:ℂ) ≠ 0) b))
  · ext x
    constructor
    · exact fun hx => Or.inl ⟨⟨0,x,hx⟩,rfl⟩
    rintro (⟨⟨p,x⟩,rfl⟩|⟨q,rfl⟩)
    · obtain rfl : p = 0 := Subsingleton.elim _ _
      exact x.property
    · exact in_j q
  · intro p x z v e
    obtain rfl : p = 0 := Subsingleton.elim _ _
    exact ⟨z,e,fun _ _ eq => eq⟩
  · intro z
    exact ⟨z,fun w => by change face (W 0) z w = _; simp [face,ray]⟩

  · intro k z w
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact ⟨⟨_,in_j (z,w)⟩,rfl,rfl⟩
  · intro z w
    change face (W 0) z w = _
    simp [face,ray]
  intro Y _ g y a
  exact ⟨fun _ => valueAt a g,fun _ => reflFree _,by simp [List.ofFn_succ]⟩

end Frontier.RudolphForest8
end
