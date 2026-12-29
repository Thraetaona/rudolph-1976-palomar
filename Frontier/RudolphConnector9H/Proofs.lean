module

public import Frontier.RudolphConnector9H.Statements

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
open Frontier.RudolphForest8
namespace Frontier.RudolphConnector9

theorem plant {m : ℕ} {W : Fin m → Chart} {T R} (tr : Tree9 W T R)
    (f : E → E) (ct : ContinuousOn f (outside T R)) (inj : InjOn f (outside T R)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
      (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) (l : Fin m → C(Circle,P)) (r : C(Circle,P)),
      Deck W (f '' outside T R) i j ∧ Roots W i j l ∧ (∀ z w, j (r z,w) = f (ray T (z,w) R)) ∧ Ordered l r ∧ Planar l r := by
  obtain ⟨P,top,cp,i,j,ls,r,L,roots,rim,ord,pic⟩ := tr
  have a (x) : i x ∈ outside T R := by rw [L.cover]; exact Or.inl (mem_range_self _)
  have b (x) : j x ∈ outside T R := by rw [L.cover]; exact Or.inr (mem_range_self _)
  let i' : C(PiecesOf W,E) := ⟨f ∘ i,ct.comp_continuous i.continuous a⟩
  let j' : C(P × Circle,E) := ⟨f ∘ j,ct.comp_continuous j.continuous b⟩
  refine ⟨P,top,cp,i',j',ls,r,⟨fun _ _ e => L.left (inj (a _) (a _) e),
    fun _ _ e => L.right (inj (b _) (b _) e),?_,?_⟩,?_,(fun z w => congrArg f (rim z w)),ord,pic⟩
  · rw [L.cover,image_union,← range_comp,← range_comp]; rfl
  · intro k x u v h
    obtain ⟨z,hz,eq⟩ := L.seam k x u v (inj (a _) (b _) h)
    exact ⟨z,hz,fun w y e => congrArg f (eq w y e)⟩
  intro k z w
  obtain ⟨x,hx,h⟩ := roots k z w
  exact ⟨x,hx,congrArg f h⟩

theorem merge : Merge_Stmt := by
  intro p q W x y z S a b
  obtain ⟨r,⟨hr,le⟩,⟨T,hT,wT,gT,lT⟩,⟨U,hU,wU,gU,lU⟩⟩ :=
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (1/2) from Ioo_mem_nhdsGT
      (by norm_num)).and (a.and b)).exists
  have sm : r < 1 := by linarith
  have ht : (0:ℝ) < 1/4 := by norm_num
  have ha : 1-r^2 < 1 := by nlinarith
  have hV := (spherical ht sm hT hU wT wU).1
  obtain ⟨f,g,c₁,c₂,hf,hg,gl⟩ := fitExact hT hU le wT wU
  let _ := (strip (η := 1/4/2) ha).1
  obtain ⟨P,_,_,i,j,l,r₁,hj,roots₁,u,o,p₁⟩ := plant lT f gl.left.1 gl.left.2
  obtain ⟨Q,_,_,i',j',l',r₂,hj',roots₂,v,o',p₂⟩ := plant lU g gl.right.1 gl.right.2
  have rj := fun z => (show Carries j (fun w => f (ray T (z,w) r)) from ⟨r₁ z,u z⟩)
  have rj' := fun z => (show Carries j' (fun w => g (ray U (z,w) r)) from ⟨r₂ z,v z⟩)
  obtain ⟨_,cp,i₀,J,hJ,carry,sameL,sameR⟩ := combine (W := W) hj hj' gl.separate
  have ports (v : Circle → E) : Port T r f v ∨ Port U r g v → Carries J v := by
    rintro (⟨z,hz⟩|⟨z,hz⟩)
    · exact carry _ (Or.inl ((funext hz : (fun w => f (ray T (z,w) r)) = v) ▸ rj z))
    exact carry _ (Or.inr ((funext hz : (fun w => g (ray U (z,w) r)) = v) ▸ rj' z))
  obtain ⟨D,cp',H,dh,go⟩ := attach hJ gl.middle (fun y w e => ports _ (gl.hit _ _ e))
  have built : Built W (joint T U) r ↥D i₀ H :=
    ⟨dh.left,dh.right,gl.cover.trans dh.cover,dh.seam,fun z => go _ ((gl.rim z).imp_left (ports _))⟩
  obtain ⟨α,hα⟩ := index (i := j) dh.right (fun t => go _ (Or.inl
    (carry _ (Or.inl ⟨t,fun _ => rfl⟩))))
  obtain ⟨β,hβ⟩ := index (i := j') dh.right (fun t => go _ (Or.inl
    (carry _ (Or.inr ⟨t,fun _ => rfl⟩))))
  choose d hd using built.rim
  have dc : Continuous (fun t => (d t,(1:Circle))) :=
    (H.continuous.isClosedEmbedding dh.right).isEmbedding.continuous_iff.mpr (by
      rw [show (⇑H ∘ fun t => (d t, (1:Circle))) = (fun t => ray (joint T U) (t,1) r)
        from funext fun t => hd t 1]
      exact (peripheral hV 1).1)
  let R : C(Circle,↥D) := ⟨d,dc.fst⟩
  let L₁ := fun k => α.comp (l k)
  let L₂ := fun k => β.comp (l' k)
  have roots : Roots W i₀ H (Fin.append L₁ L₂) := by
    intro k z w
    induction k using Fin.addCases with
    | left x =>
      obtain ⟨t,et,eq⟩ := roots₁ x z w
      refine ⟨t,et,?_⟩
      rw [Fin.append_left,sameL,eq]
      exact (hα _ _).symm
    | right x =>
      obtain ⟨t,et,eq⟩ := roots₂ x z w
      refine ⟨t,et,?_⟩
      rw [Fin.append_right,sameR,eq]
      exact (hβ _ _).symm
  obtain ⟨δ,hδ⟩ := index (i := middle (1/4/2) (1-r^2)) dh.right
    (fun x => go _ (Or.inr ⟨x,fun _ => rfl⟩))
  have assigned (k : Fin (p+q)) (z) :
      (∃ x, Fin.append L₁ L₂ k z = α x) ∨ ∃ y, Fin.append L₁ L₂ k z = β y := by
    induction k using Fin.addCases with
    | left x => rw [Fin.append_left]; exact Or.inl ⟨l x z,rfl⟩
    | right y => rw [Fin.append_right]; exact Or.inr ⟨l' y z,rfl⟩
  have all := exhaust (W := W) hj hj' dh roots α β δ sameL sameR hα hβ hδ assigned
  have ai : Function.Injective α := fun x y e =>
    (Prod.mk.inj (hj.right ((hα x 1).symm.trans (by rw [e,hα])))).1
  have bi : Function.Injective β := fun x y e =>
    (Prod.mk.inj (hj'.right ((hβ x 1).symm.trans (by rw [e,hβ])))).1
  have di : Function.Injective δ := fun x y e =>
    (Prod.mk.inj (gl.middle ((hδ x 1).symm.trans (by rw [e,hδ])))).1
  have plan : Planar (Fin.append L₁ L₂) R := by
    refine fork (h := fun s => H (s,1)) (z := R) p₁ p₂ hr sm wT wU hf hg ai bi di
      (fun _ _ e => (Prod.mk.inj (dh.right e)).1) ?_ ?_
      (fun z => (hα _ _).trans (u z 1)) (fun z => (hβ _ _).trans (v z 1))
      (fun x => hδ x 1) (fun z => hd z 1) all
    · intro x
      rw [hα,hj.cover]
      exact Or.inr (mem_range_self _)
    intro y
    rw [hβ,hj'.cover]
    exact Or.inr (mem_range_self _)
  refine ⟨_,_,hV,RudolphSplice5Germ.join S gT gU,↥D,inferInstance,cp',i₀,H,
      Fin.append L₁ L₂,R,built,roots,hd,?_,plan⟩
  intro Y _ F y a
  let w : Circle := 1
  have mem (v) (hv : Carries H v) : v w ∈ ring H w := by
    obtain ⟨d,hd⟩ := hv
    exact ⟨d,hd w⟩
  have sub : Within (1/4/2) (1-r^2) w (ring H w) := by
    intro v hv
    exact mem _ (go (leaf v) (Or.inr ⟨⟨v,hv⟩,fun _ => rfl⟩))
  have l (z) : f (ray T (z,w) r) ∈ ring H w :=
    mem _ (go _ (Or.inl (carry _ (Or.inl (rj z)))))
  have m (z) : g (ray U (z,w) r) ∈ ring H w :=
    mem _ (go _ (Or.inl (carry _ (Or.inr (rj' z)))))
  have n (z) : ray (joint T U) (z,w) r ∈ ring H w :=
    mem (fun w => ray (joint T U) (z,w) r) (built.rim z)
  let L : C(Circle,↥(ring H w)) :=
    ⟨_,(gl.left.1.comp_continuous (peripheral hT w).1 (peripheral hT w).2).subtype_mk l⟩
  let M : C(Circle,↥(ring H w)) :=
    ⟨_,(gl.right.1.comp_continuous (peripheral hU w).1 (peripheral hU w).2).subtype_mk m⟩
  let N : C(Circle,↥(ring H w)) := ⟨_,(peripheral hV w).1.subtype_mk n⟩
  have calculation : ProductLaw L M N := RudolphDiameter7.splice (by norm_num) (by norm_num)
    sm hT hU wT wU hf.1 hg.1 sub (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨h,_,cancel⟩ := back dh.right
  obtain ⟨b,c,hb,hc,eq⟩ := calculation (F.comp h) a
  have a₁ : (F.comp h).comp L = (F.comp α).comp r₁ := ContinuousMap.ext fun t =>
    congrArg F (cancel (L t) _ ((hα _ _).trans (u t 1)))
  have a₂ : (F.comp h).comp M = (F.comp β).comp r₂ := ContinuousMap.ext fun t =>
    congrArg F (cancel (M t) _ ((hβ _ _).trans (v t 1)))
  have a₃ : (F.comp h).comp N = F.comp R := ContinuousMap.ext fun t =>
    congrArg F (cancel (N t) _ (hd t 1))
  rw [a₁] at hb
  rw [a₂] at hc
  rw [a₃] at eq
  obtain ⟨u₁,h₁,e₁⟩ := absorb o _ a hb
  obtain ⟨u₂,h₂,e₂⟩ := absorb o' _ a hc
  refine ⟨Fin.append u₁ u₂,?_,by rw [eq,e₁,e₂,appended]⟩
  intro k
  induction k using Fin.addCases with
  | left x => rw [Fin.append_left,Fin.append_left]; exact h₁ x
  | right x => rw [Fin.append_right,Fin.append_right]; exact h₂ x

open Frontier.RudolphDiskExterior Frontier.RudolphCapPage

theorem mark : Mark_Stmt := by
  rintro m W k e R T a ha lt P _ _ i j l r ⟨L,roots,ord,q,hom,hf⟩ pic s hs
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
      fun z => ⟨r z,edge z⟩⟩,roots',edge,ord,pic⟩


theorem corridorTree : Corridor_Stmt := by
  rintro m W k e R E' lamp ⟨T,R₀,B,A,P,top,cp,i,j,l,r,L,roots,rim,ord,pic⟩ s hs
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
  exact ⟨ha.1,ha.2,mark E' ha.1 ha.2 tr (fusion L rim pic J inj hf hg new) hs⟩

open Frontier.RudolphSplice5Germ

private theorem prep {k : Loop} {s : ℝ} (free : FreeSide s k) (f : Bare s k) :
    ∃ e : Local, Lamp k e ∧ Centered k (fun x => e (x.1,x.2)) ∧
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x ∈ solid a,
        (s*(x.1:ℂ).im ≤ 1/2 ∧ e (x.1,x.2) = initial x) ∨
        (1/4 < s*(initial x).1.im ∧ 1/4 < s*(e (x.1,x.2)).1.im) := by
  obtain ⟨h,H⟩ := f
  have q : Centered k (fun x => h (x.1,x.2)) :=
    ⟨h,fun p hp => ⟨(H p hp).1,(H p hp).2.1,(H p hp).2.2.1,
      fun e => (H p hp).2.2.2 (by rw [e,mul_zero]; norm_num)⟩,
      Eventually.of_forall fun _ _ _ _ => rfl⟩
  obtain ⟨e,m,read⟩ := coreLamp free.1 q
  refine ⟨e,m,⟨h,fun p hp => ⟨(H p hp).1,(H p hp).2.1,(H p hp).2.2.1,fun d => (H p hp).2.2.2 (by rw [d,mul_zero]; norm_num)⟩,?_⟩,?_⟩
  · filter_upwards [read] with a ha
    exact fun z y hy => (ha z y hy).symm
  let U := {x : E | (s*x.1.im ≤ 1/2 ∧ h x = RudolphSplice5Germ.base x) ∨
    (1/4 < s*(RudolphSplice5Germ.base x).1.im ∧ 1/4 < s*(h x).1.im)}
  have sub : Core ⊆ interior U := by
    intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    rcases le_or_gt (s*p.1.im) (3/8) with l|l
    · have bound : s*p.1.im < 1/2 := by linarith
      have c : ContinuousAt (fun y : E => s*y.1.im) p := by fun_prop
      filter_upwards [(H p hp).2.2.2 l,c.eventually (gt_mem_nhds bound)] with y hy ne
      exact Or.inl ⟨le_of_lt ne,hy⟩
    have ep : (RudolphSplice5Germ.base p).1.im = p.1.im :=
      by simp [RudolphSplice5Germ.base,show p.2 = 0 from hp.2]
    have high : 1/4 < s*(h p).1.im := by
      rw [(H p hp).1]
      obtain ⟨low,high⟩ := free.2 p.1 hp.1
      rcases le_or_gt (s*p.1.im) (1/2) with j|j
      · rw [low j]; change 1/4 < s*p.1.im; linarith
      linarith [high j]
    have c : ContinuousAt (fun x : E => s*(RudolphSplice5Germ.base x).1.im) p :=
      by unfold RudolphSplice5Germ.base; fun_prop
    have d : ContinuousAt (fun x : E => s*(h x).1.im) p := continuousAt_const.mul
      (continuous_im.continuousAt.comp (H p hp).2.2.1.self_of_nhds.1.continuousAt.fst)
    have b : 1/4 < s*(RudolphSplice5Germ.base p).1.im := by rw [ep]; linarith
    filter_upwards [c.eventually (lt_mem_nhds b),d.eventually (lt_mem_nhds high)] with y hb hd
    exact Or.inr ⟨hb,hd⟩
  filter_upwards [thin isOpen_interior sub,read] with a l eq
  intro x hx
  have z := interior_subset (l x.1 (Circle.norm_coe _) x.2 hx)
  rw [← eq _ _ hx]
  exact z

theorem refit : Refit_Stmt := by
  intro m W s k hs free book
  have bare := RudolphSplice5Derivative.bare s hs k free
  obtain ⟨e,H,K,P⟩ := prep free bare
  obtain ⟨r,T⟩ := (RudolphSplice5Ring.ring H.1).exists
  filter_upwards [corridorTree T H book hs,P] with a j ctl
  obtain ⟨ha,lt,β,hβ,signed⟩ := j

  refine ⟨_,(twist_tube (RudolphSplice5Ring.tube T ha lt.le).1 β).1,?_,twist_centered K hβ,signed⟩
  intro x hx hit
  let y : Point := (x.1,(β x.1:ℂ)*x.2)
  have ny : ‖y.2‖ = ‖x.2‖ := by simp [y]
  have ym : y ∈ solid a := ny.le.trans hx
  have eq : (initial y).1 = (initial x).1 := by
    unfold initial RudolphLongitude.chart
    rw [normSq_eq_norm_sq,ny,normSq_eq_norm_sq]
  rcases ctl y ym with ⟨b,l⟩|⟨i,j⟩
  · obtain ⟨f,hf,g⟩ := hβ
    have one : (β x.1:ℂ) = 1 :=
      (hf x.1).symm.trans ((g x.1 (Circle.norm_coe _)).2 b).self_of_nhds
    exact l.trans (congrArg initial (show y = x by simp [y,one]))
  rcases hit with p|p
  · rw [eq] at i
    exact (i.not_ge p).elim
  exact (j.not_ge p).elim


theorem pair : Pair_Stmt := by
  intro mob p q W a b c Sp L R
  obtain ⟨x,y,z,l,r,e,u,v,sp⟩ := slack Sp
  obtain ⟨T,R,t,g,q⟩ := merge (W := W) sp (refit (by norm_num) u (move mob _ l L))
    (refit (by norm_num) v (move mob _ r R))
  exact move mob W (.symm _ _ e) ⟨T,R,t,bright sp.result g,q⟩

theorem branches (mob : Mobility) {m : ℕ} {W : Fin m → Chart} {Y : Fin m → Loop}
    (r : ∀ j, Tube (W j) (1/4) ∧ Bright (Y j) (W j))
    {xs : List Loop} {k : Loop} (s : HasSum xs k) :
    ∀ (p : ℕ) (j : Fin p → Fin m), xs = List.ofFn (Y ∘ j) → Grove9 (W ∘ j) k := by
  induction s with
  | nil k _ iso =>
    intro p j e
    have n : p = 0 := by simpa using congrArg List.length e.symm
    subst p
    exact move mob _ iso (nil _)
  | one a k _ _ iso =>
    intro p j e
    have n : p = 1 := by simpa using congrArg List.length e.symm
    subst p
    have g : a = Y (j 0) := by simpa [List.ofFn_succ] using e
    subst a
    exact move mob _ iso (one _ (r _).1 (r _).2)
  | @join xs ys a d c k _ _ sp _ iso il ir =>
    intro p j e
    have n : p = xs.length + ys.length := by simpa using congrArg List.length e.symm
    subst p
    let x : Fin xs.length → Fin m := j ∘ Fin.castAdd ys.length
    let y : Fin ys.length → Fin m := j ∘ Fin.natAdd xs.length
    have split : xs ++ ys = List.ofFn (Y ∘ x) ++ List.ofFn (Y ∘ y) := by
      rw [List.ofFn_add] at e
      exact e
    obtain ⟨ex,ey⟩ := List.append_inj split (by simp)
    exact move mob _ iso (pair (W := W ∘ j) mob sp (il _ x ex) (ir _ y ey))

theorem assemble : Assemble_Stmt := by
  intro M m W Y r k h
  exact branches M r h m id rfl

end Frontier.RudolphConnector9
end
