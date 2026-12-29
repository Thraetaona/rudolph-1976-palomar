module

public import Frontier.RudolphConnector9C.Statements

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

theorem pushExact : Push_Stmt := by
  intro s t η a T hs ht he pa sm tb win
  let A := 1-a^2
  have ha : A < 1 := by dsimp [A]; nlinarith
  have flat := RudolphSplice5Window.flat pa sm win
  obtain ⟨f,h,hf⟩ := tighten hs ht he
  let F (x : E) := leaf (f x.1) (direction x.2)
  have fixed (x : E) (e : x ∈ sphere3) (ge : t ≤ s*x.1.im) : F x = x := by
    unfold F; rw [h.fixed _ ge]; exact leaf_spec.1 x e
  have below (x : ℂ) : s*x.im ≤ t ↔ s*(f x).im ≤ t := by
    constructor
    · intro l
      by_contra! p
      have e : f x = x := h.bij.1 (h.fixed _ p.le)
      rw [e] at p
      exact l.not_gt p
    intro l
    by_contra! p
    rw [h.fixed _ p.le] at l
    exact l.not_gt p
  have outside_iff (x : E) (hx : x ∈ outside T a) (le : s*x.1.im ≤ t) :
      normSq x.1 ≤ A := (flat.outside_iff _ hx.1 le).mp hx
  have continuous : ContinuousOn F (outside T a) := by
    let U := outside T a ∩ {x | s*x.1.im ≤ t}
    let V := outside T a ∩ {x | t ≤ s*x.1.im}
    have top : ContinuousOn F V := continuousOn_id.congr (fun x hx => fixed x hx.1.1 hx.2)
    have nz (x : ↥U) : x.val.2 ≠ 0 := by
      have q := (outside_iff _ x.property.1 x.property.2).trans_lt ha
      have round : normSq x.val.1 + normSq x.val.2 = 1 := x.property.1.1
      exact normSq_pos.mp (by linarith)
    have bot : ContinuousOn F U := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have d := direction_cont continuous_subtype_val.snd nz
      have e : Continuous (fun x : ↥U => f x.val.1) := h.cont.comp continuous_subtype_val.fst
      change Continuous (fun x : ↥U => leaf (f x.val.1) (direction x.val.2))
      exact e.prodMk ((continuous_const.sub (RudolphAmbientPatch.nsmooth.continuous.comp e)).sqrt.smul
        (continuous_subtype_val.comp d))
    have ucl : IsClosed U := tb.compact.isClosed.inter (isClosed_le (by fun_prop) continuous_const)
    have vcl : IsClosed V := tb.compact.isClosed.inter (isClosed_le continuous_const (by fun_prop))
    exact (bot.union_of_isClosed top ucl vcl).mono fun x hx =>
      (le_total (s*x.1.im) t).imp (fun p => ⟨hx,p⟩) (fun p => ⟨hx,p⟩)
  have phase (x : E) (hx : x ∈ outside T a) : direction (F x).2 = direction x.2 := by
    rcases le_total t (s*x.1.im) with p|p
    · rw [fixed _ hx.1 p]
    exact (leaf_spec.2 _ (((h.inside _).mp (outside_iff _ hx p)).1.trans_lt ha) _).2
  have inj : InjOn F (outside T a) := by
    intro x hx y hy e
    have first : x.1 = y.1 := h.bij.1 (congrArg Prod.fst e)
    have second : direction x.2 = direction y.2 := by rw [← phase _ hx,e,phase _ hy]
    exact (leaf_spec.1 x hx.1).symm.trans (by rw [first,second]; exact leaf_spec.1 y hy.1)
  have ports (u : ℂ) (m : normSq u = A) (l : s*u.im ≤ t) : Port T a F (leaf (f u)) := by
    obtain ⟨z,hz⟩ := flat.edge u m l
    refine ⟨z,fun w => ?_⟩
    have e : ray T (z,w) a = leaf u w := hz w
    rw [e]
    unfold F
    rw [(leaf_spec.2 u (m.trans_lt ha) w).2]
    rfl
  have good : Half s t η A T a F := by
    refine ⟨continuous,inj,?_,fixed,?_,?_⟩
    · ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        rcases le_total t (s*y.1.im) with p|p
        · rw [fixed _ hy.1 p]
          exact ⟨hy,he.le.trans p⟩
        obtain ⟨inside,level⟩ := (h.inside _).mp (outside_iff _ hy p)
        have e : F y ∈ sphere3 := (leaf_spec.2 _ (inside.trans_lt ha) _).1
        exact ⟨(flat.outside_iff _ e ((below _).mp p)).mpr inside,level⟩
      rintro ⟨hx,ge⟩
      rcases le_total t (s*x.1.im) with p|p
      · exact ⟨x,hx,fixed _ hx.1 p⟩
      obtain ⟨u,hu⟩ := h.bij.2 x.1
      have nu : normSq u ≤ A := (h.inside u).mpr (by rw [hu]; exact ⟨outside_iff _ hx p,ge⟩)
      have l := (below u).mpr (by rw [hu]; exact p)
      obtain ⟨e,v⟩ := leaf_spec.2 _ (nu.trans_lt ha) (direction x.2)
      refine ⟨_,(flat.outside_iff _ e l).mpr nu,?_⟩
      unfold F
      rw [v,show (leaf u (direction x.2)).1 = u from rfl,hu]
      exact leaf_spec.1 x hx.1
    · intro u m l
      obtain ⟨x,hx,rfl⟩ := chord h u m l
      exact ports _ hx ((below x).mpr (l.ge.trans he.le))
    intro u m lo hi
    obtain ⟨x,rfl⟩ := h.bij.2 u
    exact ports x ((h.edge x).mpr ⟨⟨m.le,lo⟩,Or.inl m⟩) ((below x).mpr hi)
  refine ⟨F,f,⟨good,?_⟩,⟨h,hf⟩,?_⟩
  intro z w
  let u := edgePoint a z
  have m : normSq u = A := edge_norm pa sm _
  have std (lo : s*u.im ≤ t) : ray T (z,w) a = leaf u w := by
    have e := radial pa sm z w
    have a' : s*(ray initial (z,w) a).1.im ≤ t := by rw [e]; exact lo
    exact (win _ (tip_norm (z,w) pa.le).le (Or.inl a')).trans e
  have trans (lo : s*u.im ≤ t) : F (ray T (z,w) a) = leaf (f u) w := by
    rw [std lo]
    unfold F
    rw [(leaf_spec.2 u (m.trans_lt ha) _).2]
    rfl
  constructor
  · intro hi
    by_cases low : s*(ray T (z,w) a).1.im ≤ t
    · have r := (win _ (tip_norm (z,w) pa.le).le (Or.inr low)).trans (radial pa sm z w)
      change ray T (z,w) a = leaf u w at r
      rw [r] at low
      rw [trans low,(hf u m).1 hi,r]
    exact fixed _ (tb.round (tip_norm (z,w) pa.le).le) (le_of_not_ge low)
  intro lo
  exact ⟨f u,((h.inside u).mp m.le).1,(hf u m).2 lo,trans (le_trans lo he.le)⟩

  intro z w
  let u := edgePoint a z
  have m : normSq u = A := edge_norm pa sm _
  have std (lo : s*u.im ≤ t) : ray T (z,w) a = leaf u w := by
    have e := radial pa sm z w
    have a' : s*(ray initial (z,w) a).1.im ≤ t := by rw [e]; exact lo
    exact (win _ (tip_norm (z,w) pa.le).le (Or.inl a')).trans e
  have trans (lo : s*u.im ≤ t) : F (ray T (z,w) a) = leaf (f u) w := by
    rw [std lo]
    unfold F
    rw [(leaf_spec.2 u (m.trans_lt ha) _).2]
    rfl
  exact fun lo => trans (le_trans lo he.le)

theorem fitExact : Fit_Stmt := by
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
  obtain ⟨f,u,hf⟩ := pushExact (by norm_num : (1:ℝ)^2 = 1) ht lt tb.pos sm tb wt
  obtain ⟨g,v,hg⟩ := pushExact (by norm_num : (-1:ℝ)^2 = 1) ht lt ub.pos sm ub wu
  have a := hf.1.1
  have b := hg.1.1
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
  refine ⟨f,g,u,v,hf,hg,⟨a.cont,a.inj⟩,⟨b.cont,b.inj⟩,?_,mi,?_,?_,?_⟩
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


theorem port : Port_Stmt := by
  intro s t η r T F f hr sm H v nv level
  obtain ⟨u,hu,eq⟩ := chord H.2.1.1 v nv level.symm
  let R := Real.sqrt (1-r^2)
  have hr' : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : R^2 = 1-r^2 := Real.sq_sqrt (by nlinarith)
  let z : Circle := ⟨R⁻¹ • u,by
    change R⁻¹ • u ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,← (scales hr' _).2,smul_inv_smul₀ hr'.ne',hu,hr2]⟩
  have val : edgePoint r z = u := smul_inv_smul₀ hr'.ne' _
  have a : s*u.im ≤ η := by
    rcases le_total (s*u.im) η with a|a
    · exact a
    rw [← eq,(H.2.1.2 u hu).1 a] at level
    exact level.le
  refine ⟨z,by rw [val,eq],fun w => ?_⟩
  rw [H.2.2 _ _ (by rw [val]; exact a),val,eq]

end Frontier.RudolphConnector9
end
