module

public import Frontier.RudolphSplice5Corridor.Statements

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
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift Frontier.RudolphSplice5Unary
  Frontier.RudolphBook4Angle Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Bridge Frontier.RudolphCapPage Frontier.RudolphDiskExterior
  Frontier.RudolphMeridianLog Frontier.RudolphCircle
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Ring
namespace Frontier.RudolphSplice5Corridor

-- Radial graph, annulus, shear and joining calculations specialized from
-- Book4Graph, Bridge, Shear and Join to the circle-only independent chart.
theorem graph₅ : Graph_Stmt := by
  rintro k e r T G R B ⟨h,H,read⟩
  let f := h.trans e.symm
  have C : Change f := change H T.frame
  have smallR : ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioo 0 R := Ioo_mem_nhdsGT B.pos
  obtain ⟨c,⟨pc,cR⟩,raysC,hc⟩ := (smallR.and ((rays C).and read)).exists
  filter_upwards [small (reverse C) pc,projection (reverse C),self_mem_nhdsWithin,
    Ioo_mem_nhdsGT T.pos] with a shrink q pa ar
  change 0 < a at pa
  obtain ⟨q,fq,uq,eq⟩ := q
  have near (x : E) (hx : x.1 ∈ circle1) (hn : ‖x.2‖ ≤ a) :
      ∃ y : Point, ‖y.2‖ < c ∧ G y = e x := by
    obtain ⟨g,m,l⟩ := shrink x hx hn
    let z : Circle := ⟨(f.symm x).1,by
      change (f.symm x).1 ∈ Metric.sphere (0:ℂ) 1
      rw [Metric.mem_sphere,dist_zero_right]
      exact m⟩
    refine ⟨(z,(f.symm x).2),l,(hc _ _ l.le).trans ?_⟩
    exact h.right_inv (show e x ∈ h.target from g.2)
  have sub : RudolphBookSatellite.outside G c ⊆ outer e a := by
    intro x hx
    refine ⟨hx.1,?_⟩
    rintro ⟨p,⟨hp,hn⟩,ep⟩
    obtain ⟨y,hy,he⟩ := near p ((T.sphere _ hp).mp (ep.symm ▸ hx.1)) (le_of_lt hn)
    exact hx.2 ⟨y,hy,he.trans ep⟩
  have member (p : Torus) {t} (ht : t ∈ Icc 0 c) : tip p t ∈ f.source :=
    (raysC p t ht).1
  have level (p : Torus) {t} (ht : t ∈ Icc 0 c) :
      ray G p t = e (f (tip p t)) :=
    (hc p.1 _ ((tip_norm p ht.1).le.trans ht.2)).trans
      (e.right_inv (show h (tip p t) ∈ e.target from (member p ht).2)).symm
  have test (p : Torus) {t} (ht : t ∈ Icc 0 c) :
      ray G p t ∈ outer e a ↔ a ≤ height f p t := by
    have hs : f (tip p t) ∈ e.source :=
      e.symm.map_source (show h (tip p t) ∈ e.target from (member p ht).2)
    rw [level p ht]
    refine ⟨fun u => le_of_not_gt (fun lt => u.2 ⟨_,⟨hs,lt⟩,rfl⟩),?_⟩
    intro le
    refine ⟨(T.sphere _ hs).mpr ((C.round _ (member p ht)).mpr (Circle.norm_coe _)),?_⟩
    rintro ⟨u,⟨hu,hn⟩,v⟩
    rw [e.injOn hu hs v] at hn
    exact le.not_gt hn
  have outside (p : Torus) {t} (ht : t ∈ Icc c R) :
      ray G p t ∈ RudolphBookSatellite.outside G c := by
    have n := tip_norm p (pc.le.trans ht.1)
    have m : (p.1,t • (p.2:ℂ)) ∈ solid R := n.le.trans ht.2
    refine ⟨B.round m,?_⟩
    rintro ⟨x,hx,hg⟩
    change ‖x.2‖ < c at hx
    rw [B.inj (hx.le.trans cR.le) m hg] at hx
    exact ht.1.not_gt (n.symm.trans_lt hx)
  have top (p : Torus) : a < height f p c := by
    refine lt_of_le_of_ne ((test p (right_mem_Icc.mpr pc.le)).mp
      (sub (outside p (left_mem_Icc.mpr cR.le)))) ?_
    intro eq
    have m := member p (right_mem_Icc.mpr pc.le)
    obtain ⟨y,hy,hg⟩ := near (f (tip p c)) ((C.round _ m).mpr (Circle.norm_coe _)) eq.ge
    exact (outside p (left_mem_Icc.mpr cR.le)).2
      ⟨y,hy,hg.trans (level p (right_mem_Icc.mpr pc.le)).symm⟩
  have ct : ContinuousOn (fun x : Torus × ℝ => height f x.1 x.2) (univ ×ˢ Icc 0 c) := by
    have g : Continuous (fun x : Torus × ℝ => tip x.1 x.2) := by unfold tip; fun_prop
    exact (f.continuousOn.comp (g.continuousOn (s := univ ×ˢ Icc 0 c)) (fun p hp => member p.1 (Set.mem_prod.mp hp).2)).snd.norm
  have mono (p) := (raysC p c (right_mem_Icc.mpr pc.le)).2
  obtain ⟨g,hg⟩ := root c a pc pa _ ct (fun p => ⟨start C p,top p,mono p⟩)
  refine ⟨g,q,fun p => ⟨(hg p).1.1,(hg p).1.2.trans cR⟩,⟨fq,uq⟩,?_,?_,?_⟩
  · intro x hx
    exact sub ⟨hx.1,fun ⟨y,hy,e⟩ => hx.2 ⟨y,lt_trans hy cR,e⟩⟩
  · intro p t ht
    rcases le_total t c with l|l
    · rw [test p ⟨ht.1,l⟩,← (hg p).2]
      exact (mono p).le_iff_le (Ioo_subset_Icc_self (hg p).1) ⟨ht.1,l⟩
    exact iff_of_true (sub (outside p ⟨l,ht.2⟩)) ((hg p).1.2.le.trans l)
  intro z w
  let x := tip (z,w) a
  obtain ⟨m,_,l⟩ := shrink x (Circle.norm_coe z) (tip_norm (z,w) pa.le).le
  let b := ‖(f.symm x).2‖
  let v := direction (f.symm x).2
  let p := (q (w,z),v)
  have tip_eq : tip p b = f.symm x := Prod.ext (eq z w) (decompose _)
  have bb : b ∈ Icc 0 c := ⟨norm_nonneg _,l.le⟩
  have root_eq : height f p b = a := by
    rw [height,tip_eq,f.right_inv m]
    exact tip_norm (z,w) pa.le
  have b_eq : g p = b := (mono p).injOn (Ioo_subset_Icc_self (hg p).1)
    bb ((hg p).2.trans root_eq.symm)
  refine ⟨v,?_⟩
  change ray G p (g p) = e x
  rw [b_eq,level p bb,tip_eq,f.right_inv m]

theorem bridge₅ : Bridge_Stmt := by
  intro k e r T G R B independent
  filter_upwards [graph₅ T B independent] with a A
  obtain ⟨g,q,H⟩ := A
  let u (t : I) (p : Torus) := R - (t:ℝ)*(R-g p)
  have lo (t p) : g p ≤ u t p :=
    le_sub_comm.mpr (mul_le_of_le_one_left (sub_nonneg.mpr (H.size p).2.le) t.property.2)
  have pos (t p) := (H.size p).1.trans_le (lo t p)
  have hi (t p) : u t p ≤ R :=
    sub_le_self _ (mul_nonneg t.property.1 (sub_nonneg.mpr (H.size p).2.le))
  have inj (p) : Function.Injective (fun t => u t p) := by
    intro s t eq
    exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr (H.size p).2).ne' (sub_right_inj.mp eq))
  have h₀ (p) : u 0 p = R := by simp [u]
  have h₁ (p) : u 1 p = g p := by simp [u]
  let F (x : Ann × Circle) : Point := (x.1.2,u x.1.1 (x.1.2,x.2) • (x.2:ℂ))
  have mem (x) : F x ∈ solid R :=
    (RudolphBook4Collar.norm (pos x.1.1 (x.1.2,x.2)) x.2).le.trans (hi _ _)
  let j : C(Ann × Circle,E) := ⟨G ∘ F,B.cont.comp_continuous
    (show Continuous F by unfold F u; fun_prop) mem⟩
  have ray_eq (t z w) : j ((t,z),w) = ray G (z,w) (u t (z,w)) := rfl
  refine ⟨j,q,?_,?_,?_,?_,H.base,?_⟩
  · rintro ⟨⟨s,z⟩,w⟩ ⟨⟨t,x⟩,v⟩ eq
    obtain ⟨rfl,h⟩ := Prod.mk.inj (B.inj (mem _) (mem _) eq)
    change u s (z,w) • (w:ℂ) = u t (z,v) • (v:ℂ) at h
    have e₁ := congrArg (fun x : ℂ => ‖x‖) h
    change ‖u s (z,w) • (w:ℂ)‖ = ‖u t (z,v) • (v:ℂ)‖ at e₁
    rw [RudolphBook4Collar.norm (pos _ _),RudolphBook4Collar.norm (pos _ _)] at e₁
    rw [e₁] at h
    obtain rfl : w = v := Circle.ext (smul_right_injective ℂ (pos t (z,v)).ne' h)
    rw [inj (z,w) e₁]
  · ext x
    constructor
    · intro hx
      by_cases k : x ∈ RudolphBookSatellite.outside G R
      · exact Or.inl k
      obtain ⟨⟨z,y⟩,m,rfl⟩ := (show x ∈ G '' {p | ‖p.2‖ < R} from
        by_contra fun h => k ⟨hx.1,h⟩)
      change ‖y‖ < R at m
      let p := (z,direction y)
      have eq : ray G p ‖y‖ = G (z,y) := by simp only [ray,p,decompose]
      have b := (H.cut p ‖y‖ ⟨norm_nonneg _,m.le⟩).mp (eq.symm ▸ hx)
      let t : I := ⟨(R-‖y‖)/(R-g p),div_nonneg (sub_nonneg.mpr m.le)
        (sub_nonneg.mpr (H.size p).2.le),
        (div_le_one (sub_pos.mpr (H.size p).2)).mpr (sub_le_sub_left b _)⟩
      have h : u t p = ‖y‖ := by
        change R - (R-‖y‖)/(R-g p) * (R-g p) = _
        rw [div_mul_cancel₀ _ (sub_pos.mpr (H.size p).2).ne',sub_sub_cancel]
      refine Or.inr ⟨((t,z),direction y),?_⟩
      change ray G p (u t p) = _
      rw [h,eq]
    rintro (hx|⟨⟨⟨t,z⟩,w⟩,rfl⟩)
    · exact H.sub hx
    exact (H.cut (z,w) _ ⟨(pos t _).le,hi _ _⟩).mpr (lo t _)
  · intro t z w
    have l := RudolphBook4Collar.norm (pos t (z,w)) w
    constructor
    · intro hx
      apply inj (z,w)
      change u t (z,w) = u 0 (z,w)
      rw [h₀]
      exact le_antisymm (hi _ _) (le_of_not_gt (fun h =>
        hx.2 ⟨F ((t,z),w),l.trans_lt h,rfl⟩))
    rintro rfl
    refine ⟨B.round (mem _),?_⟩
    rintro ⟨y,hy,eq⟩
    change ‖y.2‖ < R at hy
    rw [B.inj hy.le (mem ((0,z),w)) eq] at hy
    exact (l.trans (h₀ _)).not_lt hy
  · intro z w
    rw [ray_eq,h₀]
  intro w z
  obtain ⟨v,eq⟩ := H.edge z w
  exact ⟨v,by rw [ray_eq,h₁,eq]⟩

theorem shear₅ : Shear_Stmt := by
  intro m W d e r T a ha lt P _ i j L u q hit inj zero
  obtain ⟨s,A,h₀,h₁,b⟩ := angle q inj zero
  let D : C(I × Torus,Torus) := ⟨fun p => (orient s (A (p.1,p.2.2,p.2.1)),p.2.2),
    by cases s <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop⟩
  have ds : Causes D := by
    constructor
    · rintro ⟨z,w⟩
      change (orient s (A (0,w,z)),w) = _
      rw [h₀,twice]
    intro t
    have bb (w) := (show Function.Involutive (orient s) from twice s).bijective.comp (b t w)
    constructor
    · rintro ⟨x,w⟩ ⟨y,v⟩ h
      obtain ⟨h,rfl⟩ := Prod.mk.inj h
      exact Prod.ext ((bb w).1 h) rfl
    rintro ⟨z,w⟩
    obtain ⟨x,hx⟩ := (bb w).2 z
    exact ⟨(x,w),Prod.ext hx rfl⟩
  obtain ⟨h,he,_⟩ := extend₅ T ha lt D ds
  obtain ⟨i',j',L',hj⟩ := relocate L h
  refine ⟨i',j',L',fun z => ⟨u (orient s z),fun w => ?_⟩⟩
  obtain ⟨x,hx⟩ := (b 1 w).2 (orient s z)
  change A (1,w,x) = orient s z at hx
  obtain ⟨v,hv⟩ := hit w x
  have t : q (w,x) = orient s z := (h₁ w x).symm.trans hx
  let y : ↥(outer e a) := ⟨_,(in_outer T ha lt.le (x,w)).mpr le_rfl⟩
  refine ⟨v,?_⟩
  rw [← t,← hj y _ hv.symm,he y (x,w) rfl]
  change ringAt e a (orient s (A (1,w,x)),w) = _
  rw [hx,twice]

theorem corridor : Corridor_Stmt := by
  rintro m W k e r ⟨T,R,B,A,P,top,cp,i,j,L⟩ E
  filter_upwards [bridge₅ E B A,Ioo_mem_nhdsGT E.pos] with a h ha
  obtain ⟨j',q,J⟩ := h
  have hit (y : Ann) (v : Circle) (hy : j' (y,v) ∈ RudolphBookSatellite.outside T R) :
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
  obtain ⟨_,_,L'⟩ := shear₅ E ha.1 ha.2 parts hj J.base.1 J.base.2
  exact ⟨ha.1,ha.2,S,cs,_,_,L'⟩

end Frontier.RudolphSplice5Corridor
end
