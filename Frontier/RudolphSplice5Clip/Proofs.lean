module

public import Frontier.RudolphSplice5Clip.Statements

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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Gauge
namespace Frontier.RudolphSplice5Clip

theorem clip : Clip_Stmt := by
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
  refine ⟨f,?_,?_,?_,?_,?_⟩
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

theorem chord : Chord_Stmt := by
  intro s t η A f h v m e
  obtain ⟨u,rfl⟩ := h.bij.2 v
  exact ⟨u,(h.edge _).mpr ⟨⟨m,e.le⟩,Or.inr e⟩,rfl⟩

end Frontier.RudolphSplice5Clip
end
