module

public import Frontier.RudolphCrop7.Statements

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
namespace Frontier.RudolphCrop7

-- Keep the boundary equalities in the gauge and half constructions of Splice5.
theorem tighten : Cut_Stmt := by
  intro s t η A hs ha lt
  let c : ℂ := ⟨0,s*t⟩
  let D := A-t^2
  let g := gauge s t D
  let h := sliced s t η D
  obtain ⟨a,b,eq⟩ := gauges (s := s) (show 0 < D from sub_pos.mpr ha) lt
  obtain ⟨ct,bij,p⟩ := projection a b (fun _ => le_max_left _ _)
  let f (u : ℂ) := c + project g h (u-c)
  have ev (u : ℂ) : h (f u-c) = g (u-c) := by
    unfold f; rw [add_sub_cancel_left]; exact (p _).1
  have size (u : ℂ) : normSq (u-c) + 2*(s*t*(u-c).im) = normSq u - t^2 := by
    simp only [normSq_apply,sub_re,sub_im,c]
    linear_combination -t^2*hs
  have disk (u : ℂ) : g (u-c) ≤ 1 ↔ normSq u ≤ A := by
    refine ((eq _).1.trans ?_)
    rw [size]
    exact sub_le_sub_iff_right _
  have circ (u : ℂ) : g (u-c) = 1 ↔ normSq u = A := by
    refine ((eq _).2.trans ?_)
    rw [size]
    exact sub_left_inj
  have m (u : ℂ) : -s*(u-c).im = t - s*u.im := by
    rw [sub_im]
    change -s*(u.im-s*t) = _
    linear_combination t*hs
  have inside (u : ℂ) : h (u-c) ≤ 1 ↔ normSq u ≤ A ∧ η ≤ s*u.im := by
    change max (g (u-c)) (-s*(u-c).im/(t-η)) ≤ 1 ↔ _
    rw [max_le_iff,disk,m,div_le_iff₀ (sub_pos.mpr lt),one_mul,sub_le_sub_iff_left]
  have store : Clips s t η A f := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact continuous_const.add (ct.comp (continuous_id.sub continuous_const))
    · constructor
      · intro x y e
        exact sub_left_inj.mp (bij.1 (add_left_cancel e))
      intro y
      obtain ⟨x,hx⟩ := bij.2 (y-c)
      exact ⟨x+c,by change c + project g h (x+c-c) = y; rw [add_sub_cancel_right,hx,add_sub_cancel]⟩
    · intro u hu
      have ng : 0 ≤ g (u-c) := by
        by_cases e : u-c = 0
        · rw [e]; exact a.zero.ge
        exact (a.pos _ e).le
      have fixed : h (u-c) = g (u-c) := max_eq_left
        ((div_nonpos_of_nonpos_of_nonneg (by rw [m]; exact sub_nonpos.mpr hu)
          (sub_nonneg.mpr lt.le)).trans ng)
      exact (congrArg (c+·) ((p _).2 fixed)).trans (add_sub_cancel _ _)
    · intro u
      rw [← inside,ev,disk]
    intro u
    rw [← circ,← ev,← inside,← circ]
    change max (g (f u-c)) (-s*(f u-c).im/(t-η)) = 1 ↔
      max (g (f u-c)) (-s*(f u-c).im/(t-η)) ≤ 1 ∧ _
    let z := f u
    have e : -s*(z-c).im/(t-η) = 1 ↔ η = s*z.im := by
      rw [div_eq_iff (sub_pos.mpr lt).ne',one_mul,m,sub_right_inj,eq_comm]
    rw [← e]
    rcases le_total (g (z-c)) (-s*(z-c).im/(t-η)) with a|a
    · rw [max_eq_right a]; constructor
      · intro b; exact ⟨b.le,Or.inr b⟩
      rintro ⟨b,d|d⟩
      · exact le_antisymm b (d ▸ a)
      exact d
    rw [max_eq_left a]
    constructor
    · intro b; exact ⟨b.le,Or.inl b⟩
    rintro ⟨b,d|d⟩
    · exact d
    exact le_antisymm b (d ▸ a)
  have fixed (u) (e : normSq u = A) (a : η ≤ s*u.im) : f u = u := by
    have cut : h (u-c) = g (u-c) := max_eq_left
      (by change -s*(u-c).im/(t-η) ≤ g (u-c); rw [(circ u).mpr e,m,div_le_iff₀ (sub_pos.mpr lt),one_mul]; linarith)
    exact (congrArg (c+·) ((p _).2 cut)).trans (add_sub_cancel _ _)
  refine ⟨f,store,fun u e => ⟨fixed u e,?_⟩⟩
  intro lo
  obtain ⟨⟨_,hi⟩,w⟩ := (store.edge u).mp e
  rcases w with w|w
  · have same : f u = u := store.bij.1 (fixed (f u) w hi)
    rw [same] at hi ⊢
    exact le_antisymm lo hi
  exact w.symm

theorem push : Push_Stmt := by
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
  refine ⟨F,good,?_⟩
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

end Frontier.RudolphCrop7
end
