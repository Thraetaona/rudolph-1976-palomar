module

public import Frontier.RudolphRouted7.Statements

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
namespace Frontier.RudolphRouted7

-- Repeat place with the exact clipped rim kept for each chosen half.
theorem fit : Fit_Stmt := by
  intro T U r tb ub le wt wu
  let t : ℝ := 1/4
  let A := 1-r^2
  let V := joint T U
  have pt : 0 < t := by norm_num [t]
  have ht : t^2 < A := by dsimp [t,A];nlinarith [tb.pos]
  have ha : A < 1 := by dsimp [A];nlinarith [tb.pos]
  have sm : r < 1 := by linarith
  have ft := flat tb.pos sm wt
  have fu := flat ub.pos sm wu
  have h := (spherical pt sm tb ub wt wu).2
  let η := t/2
  have pos : 0 < η := half_pos pt
  have lt : η < t := half_lt_self pt
  obtain ⟨f,hf⟩ := RudolphCrop7.push (by norm_num : (1:ℝ)^2 = 1) ht lt tb.pos sm tb wt
  obtain ⟨g,hg⟩ := RudolphCrop7.push (by norm_num : (-1:ℝ)^2 = 1) ht lt ub.pos sm ub wu
  have a := hf.1
  have b := hg.1
  have up (x : E) : x ∈ f '' outside T r ↔ x ∈ outside T r ∧ η ≤ x.1.im := by
    rw [a.image]; simp
  have down (x : E) : x ∈ g '' outside U r ↔ x ∈ outside U r ∧ x.1.im ≤ -η := by
    rw [b.image]; simp only [mem_inter_iff,mem_ofPred_eq,neg_one_mul,le_neg]
  have low (x : E) (hx : x ∈ sphere3) (e : -η ≤ x.1.im) (k : x.1.im ≤ η) :
      x ∈ outside V r ↔ normSq x.1 ≤ A := by
    rcases le_total 0 x.1.im with j|j
    · exact (h.up x j).trans (ft.outside_iff x hx (by rw [one_mul]; exact k.trans lt.le))
    exact (h.down x j).trans (fu.outside_iff x hx (by rw [neg_one_mul]; exact le_trans (neg_le.mp e) lt.le))
  obtain ⟨_,mi,m⟩ := strip (η := η) ha
  refine ⟨f,g,hf,hg,⟨a.cont,a.inj⟩,⟨b.cont,b.inj⟩,?_,mi,?_,?_,?_⟩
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

theorem peripheral {T : Chart} {r} (b : Tube T r) (w : Circle) :
    Continuous (fun z => ray T (z,w) r) ∧ ∀ z, ray T (z,w) r ∈ outside T r := by
  refine ⟨b.cont.comp_continuous (show Continuous (fun z : Circle => (z,r • (w:ℂ))) from
    continuous_id.prodMk continuous_const) (fun z => (tip_norm (z,w) b.pos.le).le),?_⟩
  intro z
  have e := tip_norm (z,w) b.pos.le
  have m : (z,r • (w:ℂ)) ∈ solid r := e.le
  refine ⟨b.round m,?_⟩
  rintro ⟨x,hx,hg⟩
  change ‖x.2‖ < r at hx
  rw [b.inj hx.le m hg] at hx
  exact lt_irrefl _ (e.symm.trans_lt hx)

theorem pair : Pair_Stmt := by
  intro p q W x y z rev S a b
  obtain ⟨r,⟨hr,le⟩,⟨T,hT,wT,gT,lT⟩,⟨U,hU,wU,gU,lU⟩⟩ :=
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (1/2) from Ioo_mem_nhdsGT
      (by norm_num)).and (a.and b)).exists
  have sm : r < 1 := by linarith
  have ht : (0:ℝ) < 1/4 := by norm_num
  have ha : 1-r^2 < 1 := by nlinarith
  have hV := (spherical ht sm hT hU wT wU).1
  obtain ⟨f,g,hf,hg,gl⟩ := fit hT hU le wT wU
  let _ := (strip (η := 1/4/2) ha).1
  obtain ⟨_,_,_,i,j,hj,rj⟩ := RudolphSplice5Sides.move
    (sides (fun k => rev (Fin.castAdd q k)) lT) f gl.left.1 gl.left.2
  obtain ⟨_,_,_,i',j',hj',rj'⟩ := RudolphSplice5Sides.move
    (sides (fun k => rev (Fin.natAdd p k)) lU) g gl.right.1 gl.right.2
  obtain ⟨_,cp,i₀,J,hJ,carry⟩ := RudolphSplice5Union.append (W := W) hj hj' gl.separate
  have ports (v : Circle → E) : Port T r f v ∨ Port U r g v → Carries J v := by
    rintro (⟨z,hz⟩|⟨z,hz⟩)
    · exact carry _ (Or.inl ((funext hz : (fun w => f (ray T (z,w) r)) = v) ▸ rj z))
    exact carry _ (Or.inr ((funext hz : (fun w => g (ray U (z,w) r)) = v) ▸ rj' z))
  obtain ⟨D,cp',H,dh,go⟩ := attach hJ gl.middle (fun y w e => ports _ (gl.hit _ _ e))
  have built : Built W (joint T U) r ↥D i₀ H :=
    ⟨dh.left,dh.right,gl.cover.trans dh.cover,dh.seam,fun z => go _ ((gl.rim z).imp_left (ports _))⟩
  refine ⟨r,T,U,hr,le,gT,gU,RudolphSplice5Germ.join S gT gU,hT,hU,hV,lT,lU,f,g,D,cp',i₀,H,gl,built,?_⟩
  intro w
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
  refine ⟨L,M,N,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  exact RudolphDiameter7.splice (by norm_num) (by norm_num) sm hT hU wT wU hf hg sub
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem actual : Actual_Stmt := by
  intro n m K idx pos G
  filter_upwards [RudolphSplice5Symmetry.occurrences G] with ρ occ
  intro W A src p q j a b c S L R
  obtain ⟨x,y,z,l,r,e,u,v,sp⟩ := slack S
  have left := RudolphSplice5Books.unary (W ∘ j ∘ Fin.castAdd q) p id Function.injective_id
    1 (by norm_num) x u (RudolphBook4Atoms.move l L)
  have right := RudolphSplice5Books.unary (W ∘ j ∘ Fin.natAdd p) q id Function.injective_id
    (-1) (by norm_num) y v (RudolphBook4Atoms.move r R)
  exact ⟨x,y,z,l,r,e,sp,pair (fun k => occ W A src (j k)) sp left right⟩

end Frontier.RudolphRouted7
end
