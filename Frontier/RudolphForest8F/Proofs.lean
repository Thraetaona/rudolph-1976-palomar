module

public import Frontier.RudolphForest8F.Statements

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

open Frontier.RudolphDiskExterior Frontier.RudolphCapPage

theorem shear : Shear_Stmt := by
  intro m W k e R T a ha lt P _ _ i j l r L roots ord q hit inj zero plus v hv eq
  obtain ⟨A,h₀,h₁,b⟩ := positive q inj zero plus
  let D : C(I × Torus,Torus) := ⟨fun p => (A (p.1,p.2.2,p.2.1),p.2.2),by fun_prop⟩
  have ds : Causes D := by
    constructor
    · rintro ⟨z,w⟩
      exact Prod.ext (h₀ w z) rfl
    intro t
    constructor
    · rintro ⟨x,w⟩ ⟨y,u⟩ h
      obtain ⟨h,rfl⟩ := Prod.mk.inj h
      exact Prod.ext ((b t w).1 h) rfl
    rintro ⟨z,w⟩
    obtain ⟨x,hx⟩ := (b t w).2 z
    exact ⟨(x,w),Prod.ext hx rfl⟩
  obtain ⟨h,he,_⟩ := extend₅ T ha lt D ds
  obtain ⟨i',j',L',roots',hj⟩ := relocateRoots L roots h
  have pass (w x u) (held : j (r (q (w,x)),u) = ringAt e a (x,w)) :
      j' (r (q (w,x)),u) = ringAt e a (q (w,x),w) := by
    let y : ↥(outer e a) := ⟨_,(in_outer T ha lt.le (x,w)).mpr le_rfl⟩
    rw [← hj y _ held.symm,he y (x,w) rfl]
    exact congrArg (ringAt e a) (Prod.ext (h₁ w x) rfl)
  have on (z w) : ∃ u, j' (r z,u) = ringAt e a (z,w) := by
    obtain ⟨x,hx⟩ := (b 1 w).2 z
    change A (1,w,x) = z at hx
    rw [h₁] at hx
    subst z
    obtain ⟨u,hu⟩ := hit w x
    exact ⟨u,pass w x u hu⟩
  choose f hf using on
  let F (p : Torus) := (r p.1,f p.1 p.2)
  have cont : Continuous F := (j'.continuous.isClosedEmbedding L'.right).isEmbedding.continuous_iff.mpr
    (by rw [show j' ∘ F = ringAt e a from funext fun p => hf p.1 p.2]; exact ring_cont₅ T ha lt.le)
  let V : C(Torus,Circle) := ⟨fun p => f p.1 p.2,cont.snd⟩
  refine ⟨i',j',L',roots',ord,V,hv.trans ?_,hf⟩
  have roweq (w) : V (q (w,1),w) = v w :=
    (Prod.mk.inj (L'.right ((hf _ w).trans (pass w 1 (v w) (eq w)).symm))).2
  apply ContinuousMap.Homotopic.symm
  exact ⟨{ toFun := fun x => V (A (x.1,x.2,1),x.2)
           continuous_toFun := by fun_prop
           map_zero_left := fun z => congrArg (fun t => V (t,z)) (h₀ z 1)
           map_one_left := fun z => by rw [h₁,roweq] }⟩

theorem mark : Mark_Stmt := by
  rintro m W k e R T a ha lt P _ _ i j l r ⟨L,roots,ord,q,hom,hf⟩ s hs
  have inj : Fiberwise q := by
    intro z x y eq
    have h := (hf z x).symm.trans ((congrArg (fun v => j (r z,v)) eq).trans (hf z y))
    exact (Prod.mk.inj (ring_inj₅ T ha lt.le ha lt.le h).2).2
  obtain ⟨b,β,D,t,ds,sur,done⟩ := adjust hs q inj
  have beta : β 1 = 1 := by
    obtain ⟨B,hB,H⟩ := t
    apply Circle.ext
    rw [← hB]
    exact ((H _ (Circle.norm_coe 1)).2 (by simp)).self_of_nhds
  let f : C(Circle,Circle) := ⟨orient b,by cases b;exact continuous_id;exact continuous_inv⟩
  have d : f.Homotopic (row q) := by
    refine ⟨{ toFun := fun x => f (D (x.1,1,x.2)).2
              continuous_toFun := by fun_prop
              map_zero_left := fun z => by rw [ds.1]
              map_one_left := ?_ }⟩
    intro z
    rw [done,beta,one_mul]
    exact twice b _
  have hb : b = false := sense b f (fun _ => rfl) (hom.trans d.symm)
  subst b
  obtain ⟨h,he,_⟩ := extend₅ T ha lt D ds
  obtain ⟨i',j',L',roots',hj⟩ := relocateRoots L roots h
  obtain ⟨tb,ec⟩ := RudolphSplice5Ring.tube T ha lt.le
  have edge (z w) : j' (r z,w) = ray (twist (fun x => e (x.1,x.2)) β) (z,w) a := by
    obtain ⟨x,hx⟩ := sur z w
    change q (z,x) = w at hx
    let y : ↥(outer e a) := ⟨_,(in_outer T ha lt.le (z,x)).mpr le_rfl⟩
    have eq : y.val = j (r z,w) := (hf z x).symm.trans (congrArg (fun v => j (r z,v)) hx)
    rw [← hj _ _ eq,he y (z,x) rfl]
    change ringAt e a (D (1,z,x)) = _
    rw [done,hx]
    simp only [RudolphCapPage.orient,Bool.false_eq_true,ite_false,twist,ray,ringAt,Circle.coe_mul,mul_smul_comm]
  exact ⟨β,t,P,inferInstance,inferInstance,i',j',l,r,
    ⟨L'.left,L'.right,((twist_tube tb β).2.trans ec).trans L'.cover,L'.seam,
      fun z => ⟨r z,edge z⟩⟩,roots',edge,ord⟩


theorem corridorTree : Corridor_Stmt := by
  rintro m W k e R E' lamp ⟨T,R₀,B,A,P,top,cp,i,j,l,r,L,roots,rim,ord⟩ s hs
  filter_upwards [extendRight E' lamp B A,Ioo_mem_nhdsGT E'.pos] with a h ha
  obtain ⟨j',q,J,qpos,v,vpos,vrow⟩ := h
  have hit (y : Ann) (v : Circle) (hy : j' (y,v) ∈ RudolphBookSatellite.outside T R₀) :
      ∃ x : P, ∀ w, j' (y,w) = j (x,w) := by
    obtain ⟨t,z⟩ := y
    obtain rfl := (J.endcap _ _ _).mp hy
    obtain ⟨x,hx⟩ := L.rim z
    exact ⟨x,fun w => (J.start z w).trans (hx w).symm⟩
  have compat : RudolphBook4Join.Compatible j j' := by
    intro x y u v h
    obtain ⟨x',eq⟩ := hit y v (by rw [← h,L.cover]; exact Or.inr (mem_range_self _))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (L.right (h.trans (eq v)))
    exact ⟨rfl,fun w => (eq w).symm⟩
  obtain ⟨S,cs,F,inj,cov,first,old,new⟩ := fuse j j' L.right J.inj compat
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

  obtain ⟨f,hf⟩ := index (i := j) inj first
  obtain ⟨g,hg⟩ := index (i := j') inj old
  let r' : C(Circle,↥S) := ⟨fun z => g (1,z),by fun_prop⟩
  have hom : (f.comp r).Homotopic r' := by
    refine ⟨{ toFun := g
              continuous_toFun := g.continuous
              map_zero_left := ?_
              map_one_left := fun _ => rfl }⟩
    intro z
    exact (Prod.mk.inj (inj ((hg (0,z) 1).trans ((J.start z 1).trans
      (((rim z 1).symm).trans (hf _ _).symm))))).1
  have ordered : Ordered (fun k => f.comp (l k)) r' := carry (P := P) (Q := ↥S) l r ord f r' hom
  have roots' : Roots W i F (fun k => f.comp (l k)) := by
    intro k z w
    obtain ⟨x,xv,ij⟩ := roots k z w
    exact ⟨x,xv,ij.trans (hf _ _).symm⟩
  have hj : Along e a F r' q := by
    intro w z
    obtain ⟨u,hu⟩ := J.along w z
    exact ⟨u,(hg _ _).trans hu⟩
  obtain ⟨i',j'',tr⟩ := shear E' ha.1 ha.2 parts roots' ordered hj J.base.1 J.base.2
    qpos v vpos (fun w => (hg _ _).trans (vrow w))
  exact ⟨ha.1,ha.2,mark E' ha.1 ha.2 tr hs⟩

end Frontier.RudolphForest8
end
