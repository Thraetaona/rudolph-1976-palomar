module

public import Frontier.RudolphForest8B.Statements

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

theorem shift : Shift_Stmt := by
  intro m Q _ l v h
  obtain ⟨g,hg⟩ := h.reverseFree
  let t : Q →+ Q := {
    toFun := RudolphSurface7DCollect.move g
    map_zero' := by simp [RudolphSurface7DCollect.move]
    map_add' := fun x y => by
      simp [RudolphSurface7DCollect.move,sub_eq_add_neg,add_assoc] }
  refine ⟨t ∘ l,fun k => (show Free (t (l k)) (l k) from ⟨g,rfl⟩).reverseFree,?_⟩
  change v = t (List.ofFn l).sum at hg
  rw [hg,map_list_sum,List.map_ofFn]

theorem absorb {m : ℕ} {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    {l : Fin m → C(Circle,P)} {r : C(Circle,P)} (h : Ordered l r)
    (f : C(P,Y)) {y : Y} (a : ∀ z, Path y z) {v} (e : Free (valueAt a (f.comp r)) v) :
    ∃ u : Fin m → Travel y, (∀ k, Free (valueAt a (f.comp (l k))) (u k)) ∧
      v = (List.ofFn u).sum := by
  obtain ⟨w,hit,eq⟩ := h f a
  obtain ⟨u,hu,es⟩ := shift w v (eq ▸ e)
  exact ⟨u,fun k => (hit k).thenFree (hu k),es⟩

theorem index : Index_Stmt := by
  intro P Q _ _ _ i j inj h
  choose f hf using h
  have c : Continuous (fun x => (f x,(1:Circle))) :=
    (j.continuous.isClosedEmbedding inj).isEmbedding.continuous_iff.mpr (by
      rw [show (⇑j ∘ fun x => (f x, (1:Circle))) = (fun x => i (x,1)) from funext fun x => hf x 1]
      fun_prop)
  exact ⟨⟨f,c.fst⟩,hf⟩

theorem combine : Combine_Stmt := by
  intro p q W X Y P Q _ _ _ _ i j f g L R dis
  have no {x y : E} (a : x ∈ X) (b : y ∈ Y) : x ≠ y :=
    fun e => disjoint_left.mp dis a (e.symm ▸ b)
  have im x : i x ∈ X := by rw [L.cover]; exact Or.inl (mem_range_self _)
  have jm x : j x ∈ X := by rw [L.cover]; exact Or.inr (mem_range_self _)
  have fm x : f x ∈ Y := by rw [R.cover]; exact Or.inl (mem_range_self _)
  have gm x : g x ∈ Y := by rw [R.cover]; exact Or.inr (mem_range_self _)
  obtain ⟨S,cs,J,ij,cov,old₁,old₂,both⟩ :=
    fuse j g L.right R.right (fun _ _ _ _ e => (no (jm _) (gm _) e).elim)
  let A : Fin p → Chart := W ∘ Fin.castAdd q
  let B : Fin q → Chart := W ∘ Fin.natAdd p
  let l : PiecesOf A → PiecesOf W := fun x => ⟨Fin.castAdd q x.1,x.2⟩
  let r : PiecesOf B → PiecesOf W := fun x => ⟨Fin.natAdd p x.1,x.2⟩
  let F (k : Fin (p+q)) : C(Piece W k,E) := Fin.addCases
    (motive := fun t => C(Piece W t,E))
    (fun a => ⟨fun x => i ⟨a,x⟩,i.continuous.comp continuous_sigmaMk⟩)
    (fun b => ⟨fun x => f ⟨b,x⟩,f.continuous.comp continuous_sigmaMk⟩) k
  let ii : C(PiecesOf W,E) :=
    ⟨fun x => F x.1 x.2,continuous_sigma_iff.mpr fun k => (F k).continuous⟩
  have il (x : PiecesOf A) : ii (l x) = i x := by
    change F (Fin.castAdd q x.1) x.2 = _
    unfold F
    rw [Fin.addCases_left]
    rfl
  have ir (x : PiecesOf B) : ii (r x) = f x := by
    change F (Fin.natAdd p x.1) x.2 = _
    unfold F
    rw [Fin.addCases_right]
    rfl
  have cover (x : PiecesOf W) : (∃ y, x = l y) ∨ ∃ y, x = r y := by
    obtain ⟨k,u⟩ := x
    induction k using Fin.addCases with
    | left a => exact Or.inl ⟨⟨a,u⟩,rfl⟩
    | right b => exact Or.inr ⟨⟨b,u⟩,rfl⟩
  refine ⟨S,cs,ii,J,⟨?_,ij,?_,?_⟩,?_,(fun k x => il ⟨k,x⟩),(fun k x => ir ⟨k,x⟩)⟩
  · intro x y e
    rcases cover x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases cover y with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [il,il] at e; exact congrArg l (L.left e)
    · rw [il,ir] at e; exact (no (im _) (fm _) e).elim
    · rw [ir,il] at e; exact (no (im _) (fm _) e.symm).elim
    rw [ir,ir] at e; exact congrArg r (R.left e)
  · have u : range ii = range i ∪ range f := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        rcases cover y with ⟨z,rfl⟩|⟨z,rfl⟩
        · exact Or.inl ⟨z,(il z).symm⟩
        exact Or.inr ⟨z,(ir z).symm⟩
      rintro (⟨z,rfl⟩|⟨z,rfl⟩)
      · exact ⟨l z,il z⟩
      exact ⟨r z,ir z⟩
    rw [L.cover,R.cover,u,cov]
    ext x; simp only [mem_union]; tauto
  · intro k x y v e
    induction k using Fin.addCases with
    | left a =>
      have h := (il ⟨a,x⟩).symm.trans e
      rcases both y with ⟨u,hu⟩|⟨u,hu⟩
      · obtain ⟨z,hz,hw⟩ := L.seam _ _ _ _ (h.trans (hu v))
        exact ⟨z,hz,fun w t ht => (il ⟨a,t⟩).trans ((hw w t ht).trans (hu w).symm)⟩
      exact (no (im _) (gm _) (h.trans (hu v))).elim
    | right b =>
      have h := (ir ⟨b,x⟩).symm.trans e
      rcases both y with ⟨u,hu⟩|⟨u,hu⟩
      · exact (no (jm _) (fm _) (h.trans (hu v)).symm).elim
      obtain ⟨z,hz,hw⟩ := R.seam _ _ _ _ (h.trans (hu v))
      exact ⟨z,hz,fun w t ht => (ir ⟨b,t⟩).trans ((hw w t ht).trans (hu w).symm)⟩
  rintro u (⟨a,ha⟩|⟨a,ha⟩)
  · obtain ⟨x,hx⟩ := old₁ a
    exact ⟨x,fun w => (hx w).trans (ha w)⟩
  obtain ⟨x,hx⟩ := old₂ a
  exact ⟨x,fun w => (hx w).trans (ha w)⟩

theorem plant {m : ℕ} {W : Fin m → Chart} {T R} (tr : Tree W T R)
    (f : E → E) (ct : ContinuousOn f (outside T R)) (inj : InjOn f (outside T R)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
      (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) (l : Fin m → C(Circle,P)) (r : C(Circle,P)),
      Deck W (f '' outside T R) i j ∧ Roots W i j l ∧ (∀ z w, j (r z,w) = f (ray T (z,w) R)) ∧ Ordered l r := by
  obtain ⟨P,top,cp,i,j,ls,r,L,roots,rim,ord⟩ := tr
  have a (x) : i x ∈ outside T R := by rw [L.cover]; exact Or.inl (mem_range_self _)
  have b (x) : j x ∈ outside T R := by rw [L.cover]; exact Or.inr (mem_range_self _)
  let i' : C(PiecesOf W,E) := ⟨f ∘ i,ct.comp_continuous i.continuous a⟩
  let j' : C(P × Circle,E) := ⟨f ∘ j,ct.comp_continuous j.continuous b⟩
  refine ⟨P,top,cp,i',j',ls,r,⟨fun _ _ e => L.left (inj (a _) (a _) e),
    fun _ _ e => L.right (inj (b _) (b _) e),?_,?_⟩,?_,(fun z w => congrArg f (rim z w)),ord⟩
  · rw [L.cover,image_union,← range_comp,← range_comp]; rfl
  · intro k x u v h
    obtain ⟨z,hz,eq⟩ := L.seam k x u v (inj (a _) (b _) h)
    exact ⟨z,hz,fun w y e => congrArg f (eq w y e)⟩
  intro k z w
  obtain ⟨x,hx,h⟩ := roots k z w
  exact ⟨x,hx,congrArg f h⟩

theorem appended {p q : ℕ} {Q : Type} [AddGroup Q] (u : Fin p → Q) (v : Fin q → Q) :
    (List.ofFn (Fin.append u v)).sum = (List.ofFn u).sum + (List.ofFn v).sum := by
  rw [List.ofFn_add,List.sum_append]
  congr 3
  · exact funext (Fin.append_left u v)
  exact funext (Fin.append_right u v)

theorem back {D : Set E} [CompactSpace ↥D] {H : C(↥D × Circle,E)} (inj : Function.Injective H) :
    ∃ h : C(↥(ring H 1),↥D), (∀ x, H (h x,1) = x.val) ∧
      ∀ x t, H (t,1) = x.val → h x = t := by
  choose k hk using fun x : ↥(ring H 1) => x.property
  have c : Continuous (fun x => (k x,(1:Circle))) :=
    (H.continuous.isClosedEmbedding inj).isEmbedding.continuous_iff.mpr (by
      rw [show (⇑H ∘ fun x => (k x, (1:Circle))) = Subtype.val from funext hk]
      exact continuous_subtype_val)
  exact ⟨⟨k,c.fst⟩,hk,fun x t ht => (Prod.mk.inj (inj ((hk x).trans ht.symm))).1⟩

theorem merge : Merge_Stmt := by
  intro p q W x y z S a b
  obtain ⟨r,⟨hr,le⟩,⟨T,hT,wT,gT,lT⟩,⟨U,hU,wU,gU,lU⟩⟩ :=
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (1/2) from Ioo_mem_nhdsGT
      (by norm_num)).and (a.and b)).exists
  have sm : r < 1 := by linarith
  have ht : (0:ℝ) < 1/4 := by norm_num
  have ha : 1-r^2 < 1 := by nlinarith
  have hV := (spherical ht sm hT hU wT wU).1
  obtain ⟨f,g,hf,hg,gl⟩ := RudolphRouted7.fit hT hU le wT wU
  let _ := (strip (η := 1/4/2) ha).1
  obtain ⟨P,_,_,i,j,l,r₁,hj,roots₁,u,o⟩ := plant lT f gl.left.1 gl.left.2
  obtain ⟨Q,_,_,i',j',l',r₂,hj',roots₂,v,o'⟩ := plant lU g gl.right.1 gl.right.2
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
  refine ⟨_,_,hV,RudolphSplice5Germ.join S gT gU,↥D,inferInstance,cp',i₀,H,
      Fin.append L₁ L₂,R,built,?_,hd,?_⟩
  · intro k z w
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
    sm hT hU wT wU hf hg sub (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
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

end Frontier.RudolphForest8
end
