module

public import Frontier.RudolphStraighten.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphStraighten
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphCompact
  Frontier.RudolphSmall Set Metric
open scoped unitInterval
noncomputable section

/-- The metric is the product metric. The round ball is convex in its
underlying real vector space. -/
private lemma round : Convex ℝ ball4 := by
  intro x hx y hy a b ha hb he
  change radiusSq x ≤ 1 at hx
  change radiusSq y ≤ 1 at hy
  change radiusSq (a • x + b • y) ≤ 1
  have he' : radiusSq (a • x + b • y) =
      a * radiusSq x + b * radiusSq y - a*b * radiusSq (x - y) := by
    rw [show a = 1 - b by linarith]
    simp only [radiusSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hn : 0 ≤ radiusSq (x-y) := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg ha hb) hn]

def mix (x y : E) (t : I) : E := (1-(t:ℝ)) • x + (t:ℝ) • y
def tile (x y z : E) (u : Δ2) : E :=
  (1-(u.val.1:ℝ)) • x + ((u.val.1:ℝ)-u.val.2) • y + (u.val.2:ℝ) • z

lemma convex_mix {s : Set E} (hs : Convex ℝ s) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) (t : I) : mix x y t ∈ s :=
  hs hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

lemma convex_tile {s : Set E} (hs : Convex ℝ s) {x y z : E}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (u : Δ2) : tile x y z u ∈ s := by
  let w : Fin 3 → ℝ :=
    ![1-(u.val.1:ℝ),(u.val.1:ℝ)-u.val.2,(u.val.2:ℝ)]
  let a : Fin 3 → E := ![x,y,z]
  have pos : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact sub_nonneg.mpr u.val.1.property.2
    · exact sub_nonneg.mpr u.property
    · exact u.val.2.property.1
  have add : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_three]
    change 1-(u.val.1:ℝ) + ((u.val.1:ℝ)-u.val.2) + (u.val.2:ℝ) = 1
    ring
  have mem : ∀ i ∈ Finset.univ, a i ∈ s := by
    intro i _
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have h := hs.sum_mem pos add mem
  rw [Fin.sum_univ_three] at h
  exact h

variable {k d : Loop} {Y D : Type} [TopologicalSpace Y] [TopologicalSpace D]

def place (p : C(Y,↥(complement d))) (y : Y) : E := (p y).val

/-- Coherent lifts of any safe affine sweep. Away from safe sweeps the
chosen map has no required behavior. -/
lemma sweep (p : C(Y,↥(complement d))) (hp : IsCoveringMap p) (D : Type)
    [TopologicalSpace D] :
    ∃ J : C(D,Y) → C(D,E) → C(I × D,Y),
      ∀ f r, (∀ t z, mix (place p (f z)) (r z) t ∈ complement d) →
        (∀ z, J f r (0,z) = f z) ∧
        ∀ t z, place p (J f r (t,z)) = mix (place p (f z)) (r z) t := by
  have h (f : C(D,Y)) (r : C(D,E)) : ∃ H : C(I × D,Y),
      (∀ t z, mix (place p (f z)) (r z) t ∈ complement d) →
        (∀ z, H (0,z) = f z) ∧
        ∀ t z, place p (H (t,z)) = mix (place p (f z)) (r z) t := by
    by_cases good : ∀ t z, mix (place p (f z)) (r z) t ∈ complement d
    · let A : C(I × D,↥(complement d)) := ⟨fun z =>
        ⟨mix (place p (f z.2)) (r z.2) z.1,good _ _⟩,by unfold mix place; fun_prop⟩
      have z : ∀ a, A (0,a) = p (f a) := fun a => Subtype.ext (by simp [A,mix,place])
      refine ⟨hp.liftHomotopy A f z,fun _ => ⟨hp.liftHomotopy_zero A f z,?_⟩⟩
      intro t a
      exact congrArg Subtype.val (congrFun (hp.liftHomotopy_lifts A f z) (t,a))
    · exact ⟨⟨fun z => f z.2,by fun_prop⟩,fun hg => (good hg).elim⟩
  choose J hJ using h
  exact ⟨J,hJ⟩

lemma match_edge (p : C(Y,↥(complement d))) (hp : IsCoveringMap p)
    (f : Tri Y) (r : C(Δ2,E)) (H : C(I × Δ2,Y))
    (h₀ : ∀ z, H (0,z) = f z)
    (h : ∀ t z, place p (H (t,z)) = mix (place p (f z)) (r z) t)
    (J : Edge Y → C(I,E) → C(I × I,Y))
    (hJ : ∀ g s, (∀ t z, mix (place p (g z)) (s z) t ∈ complement d) →
        (∀ z, J g s (0,z) = g z) ∧
        ∀ t z, place p (J g s (t,z)) = mix (place p (g z)) (s z) t)
    (g : Edge Y) (s : C(I,E)) (ι : I → Δ2)
    (eg : ∀ z, f (ι z) = g z) (es : ∀ z, r (ι z) = s z) :
    ∀ t z, H (t,ι z) = J g s (t,z) := by
  obtain ⟨start,proj⟩ := hJ g s (by
    intro t z
    rw [← eg,← es,← h]
    exact (p _).property)
  intro t z
  have eq : (fun u => H (u,ι z)) = (fun u => J g s (u,z)) := by
    refine hp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 ?_
    · exact funext fun u => Subtype.ext (show place p (H (u,ι z)) = place p (J g s (u,z)) by
        rw [h,proj,eg,es])
    · exact (h₀ _).trans ((eg _).trans (start _).symm)
  exact congrFun eq t

lemma compress (p : C(Y,↥(complement d))) (hp : IsCoveringMap p)
    (B : C(I × ↥(complement d),↥(complement d))) (hB : ∀ y, B (0,y) = y) :
    ∃ Q : C(Y,Y), (ContinuousMap.id Y).Homotopic Q ∧ ∀ y, p (Q y) = B (1,p y) := by
  let F : C(I × Y,↥(complement d)) := ⟨fun z => B (z.1,p z.2),by fun_prop⟩
  have start : ∀ y, F (0,y) = p (ContinuousMap.id Y y) := fun y => hB _
  let H := hp.liftHomotopy F _ start
  refine ⟨⟨fun y => H (1,y),by fun_prop⟩,⟨?_⟩,fun y =>
    congrFun (hp.liftHomotopy_lifts F _ start) (1,y)⟩
  exact { toFun := H, continuous_toFun := H.continuous,
          map_zero_left := hp.liftHomotopy_zero F _ start, map_one_left := fun _ => rfl }


/-- A single finite net and a radius that works even along the sphere.
Convexity holds after intersecting each ambient metric ball with ball4. -/
lemma net (hd : Disk k d) (K : Set ↥(complement d)) (hk : IsCompact K) :
    ∃ (δ : ℝ) (T : Set E) (N : ↥(complement d) → E), 0 < δ ∧ T.Finite ∧
      (∀ x ∈ K, N x ∈ T) ∧
      ∀ x ∈ K, ∃ V ⊆ complement d, Convex ℝ V ∧ x.val ∈ V ∧
        ∀ y ∈ K, dist x y < δ → N y ∈ V := by
  obtain ⟨_,_,hsub,hc⟩ := hd.smooth
  have compact : IsCompact disk2 := by
    simpa [disk2, Metric.closedBall] using isCompact_closedBall (0 : ℂ) 1
  have cl : IsClosed (d '' disk2) :=
    (compact.image_of_continuousOn (hc.continuousOn.mono hsub)).isClosed
  have disj : Subtype.val '' K ⊆ (d '' disk2)ᶜ := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property.2
  obtain ⟨ε,hε,havo⟩ := (hk.image continuous_subtype_val).exists_thickening_subset_open
    cl.isOpen_compl disj
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨S,hS,fin,cov⟩ := finite_cover_balls_of_compact hk hδ
  have exists_near (x : ↥(complement d)) : ∃ y, x ∈ K → y ∈ S ∧ dist x y < δ := by
    by_cases hx : x ∈ K
    · obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (cov hx)
      exact ⟨y,fun _ => ⟨hy,he⟩⟩
    · exact ⟨x,fun e => (hx e).elim⟩
  choose n hn using exists_near
  refine ⟨δ,Subtype.val '' S,fun x => (n x).val,hδ,fin.image _,fun x hx =>
    ⟨_,(hn x hx).1,rfl⟩,?_⟩
  intro x hx
  refine ⟨ball4 ∩ ball x.val ε,?_,round.inter (convex_ball _ _),
    ⟨x.property.1,mem_ball_self hε⟩,?_⟩
  · intro z hz
    exact ⟨hz.1,havo (mem_thickening_iff.mpr ⟨_,⟨_,hx,rfl⟩,hz.2⟩)⟩
  · intro y hy hxy
    refine ⟨(n y).property.1,?_⟩
    change dist (n y) x < ε
    rw [dist_comm]
    exact (dist_triangle x y (n y)).trans_lt
      ((add_lt_add hxy (hn y hy).2).trans_eq (add_halves ε))

def v₁ : Δ2 := ⟨(1,0),bot_le⟩
def v₂ : Δ2 := ⟨(1,1),le_rfl⟩

def draw (m : Y → E) (u : Tri Y) : C(Δ2,E) :=
  ⟨tile (m (u v₀)) (m (u v₁)) (m (u v₂)),by unfold tile; fun_prop⟩

def drawEdge (m : Y → E) (u : Edge Y) : C(I,E) :=
  ⟨mix (m (u 0)) (m (u 1)),by unfold mix; fun_prop⟩

lemma jaw₀ (m : Y → E) (a : Tri Y) (t : I) :
    draw m a ⟨(t,0),bot_le⟩ = drawEdge m (e01 a) t := by
  simp [draw,tile,drawEdge,mix,e01,v₀,v₁]

lemma jaw₁ (m : Y → E) (a : Tri Y) (t : I) :
    draw m a ⟨(1,t),le_top⟩ = drawEdge m (e12 a) t := by
  simp [draw,tile,drawEdge,mix,e12,v₁,v₂]

lemma jaw₂ (m : Y → E) (a : Tri Y) (t : I) :
    draw m a ⟨(t,t),le_rfl⟩ = drawEdge m (e02 a) t := by
  simp [draw,tile,drawEdge,mix,e02,v₀,v₂]

theorem straighten : Straighten_Stmt := by
  intro k d hd C
  obtain ⟨B,hB,K,hk,hk'⟩ := C
  obtain ⟨δ,T,N,hδ,hT,hN,locality⟩ := net hd K hk
  let cast : Tri ↥(complement d) → (Δ2 → E) := fun a z => (a z).val
  let S := cast ⁻¹' ((fun w : E × E × E => tile w.1 w.2.1 w.2.2) '' (T ×ˢ T ×ˢ T))
  have inj : Function.Injective cast := by
    intro a b h
    exact ContinuousMap.ext fun z => Subtype.ext (congrFun h z)
  refine ⟨S,(hT.prod (hT.prod hT)).image _ |>.preimage inj.injOn,?_⟩
  intro Y _ p hp
  obtain ⟨Q,hQ,hend⟩ := compress p hp B hB
  let b := p.comp Q
  let m := N ∘ b
  have mem (y) : b y ∈ K := by
    change p (Q y) ∈ K
    rw [hend]
    exact hk' _
  obtain ⟨J,hJ⟩ := sweep p hp I
  obtain ⟨L,hL⟩ := sweep p hp Δ2
  refine ⟨Q,δ,fun u => J (Q.comp u) (drawEdge m u),hQ,hδ,?_⟩
  intro a ha
  let f := Q.comp a
  let r := draw m a
  have safe : ∀ t z, mix (place p (f z)) (r z) t ∈ complement d := by
    intro t z
    obtain ⟨V,hV,cv,x,sub⟩ := locality (b (a z)) (mem _)
    have points (w : Δ2) : m (a w) ∈ V := sub _ (mem _) (ha z w)
    exact hV (convex_mix cv x (convex_tile cv (points v₀) (points v₁) (points v₂) z) t)
  obtain ⟨start,proj⟩ := hL f r safe
  have edge := match_edge p hp f r (L f r) start proj J hJ
  refine ⟨L f r,start,?_,?_,?_,?_⟩
  · refine ⟨(m (a v₀),m (a v₁),m (a v₂)),⟨hN _ (mem _),hN _ (mem _),hN _ (mem _)⟩,?_⟩
    funext z
    change r z = place p (L f r (1,z))
    rw [proj]
    simp [mix]
  · exact edge _ _ (fun z => ⟨(z,0),bot_le⟩) (fun _ => rfl) (jaw₀ m a)
  · exact edge _ _ (fun z => ⟨(1,z),le_top⟩) (fun _ => rfl) (jaw₁ m a)
  · exact edge _ _ (fun z => ⟨(z,z),le_rfl⟩) (fun _ => rfl) (jaw₂ m a)

end
end Frontier.RudolphStraighten
