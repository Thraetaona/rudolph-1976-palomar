module

public import Frontier.RudolphSplice5Half.Statements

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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip
namespace Frontier.RudolphSplice5Half

theorem leaf_spec : Leaf_Stmt := by
  constructor
  · intro x hx
    change normSq x.1 + normSq x.2 = 1 at hx
    have e : Real.sqrt (1-normSq x.1) = ‖x.2‖ := by
      rw [show 1-normSq x.1 = normSq x.2 by linarith,normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    simp only [leaf,e,decompose]
  intro u hu w
  have p := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  constructor
  · change normSq u + normSq (Real.sqrt (1-normSq u) • (w:ℂ)) = 1
    rw [normSq_eq_norm_sq (z := Real.sqrt (1-normSq u) • (w:ℂ)),norm_smul_of_nonneg p.le,
      Circle.norm_coe,mul_one,Real.sq_sqrt (sub_nonneg.mpr hu.le)]
    ring
  change direction (Real.sqrt (1-normSq u) • (w:ℂ)) = w
  rw [real_smul,direction_pos (Circle.coe_ne_zero w) p]
  apply Circle.ext
  rw [direction_val (Circle.coe_ne_zero _),Circle.norm_coe,ofReal_one,div_one]

theorem half : Half_Stmt := by
  intro s t η A T a hs ht ha he tb flat
  obtain ⟨f,h⟩ := clip hs ht he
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
  refine ⟨F,continuous,inj,?_,fixed,?_,?_⟩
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

end Frontier.RudolphSplice5Half
end
