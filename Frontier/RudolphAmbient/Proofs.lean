module

public import Frontier.RudolphAmbient.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphAmbient

open Frontier.RudolphAmbientMove

variable {F G A B : Timed} {t : ℝ} {x : E}

theorem ball (h : Side F G t) (hx : x ∈ ball4) : F (t,x) ∈ ball4 :=
  le_trans (h x hx).self_of_nhds.2.1.le hx

theorem sphere (h : Side F G t) (hx : x ∈ sphere3) : F (t,x) ∈ sphere3 :=
  (h x (le_of_eq hx)).self_of_nhds.2.1.trans hx

theorem undo (h : Side F G t) (hx : x ∈ ball4) : G (t,F (t,x)) = x :=
  (h x hx).self_of_nhds.2.2

theorem reverse (m : Move F G) : Move G F := by
  refine ⟨fun t => (m.1 t).symm,fun x hx => ?_⟩
  have h := undo (m.1 0).1 hx
  rwa [m.2 x hx] at h

def thenDo (F A : Timed) : Timed := fun p => A (p.1,F p)

private lemma side_comp (h : Side F G t) (a : Side A B t) :
    Side (thenDo F A) (thenDo B G) t := by
  intro x hx
  let g := fun p : ℝ × E => (p.1,F p)
  have gc : ContinuousAt g (t,x) :=
    continuousAt_fst.prodMk (h x hx).self_of_nhds.1.continuousAt
  filter_upwards [h x hx,gc.eventually (a _ (ball h hx))] with p hp hq
  refine ⟨hq.1.comp p (contDiffAt_fst.prodMk hp.1),hq.2.1.trans hp.2.1,?_⟩
  have e : B (p.1,A (p.1,F p)) = F p := hq.2.2
  change G (p.1,B (p.1,A (p.1,F p))) = p.2
  rw [e,hp.2.2]

theorem frame_comp (h : Frame F G) (a : Frame A B) :
    Frame (thenDo F A) (thenDo B G) :=
  fun t => ⟨side_comp (h t).1 (a t).1,side_comp (a t).2 (h t).2⟩

theorem move_comp (h : Move F G) (a : Move A B) :
    Move (thenDo F A) (thenDo B G) := by
  refine ⟨frame_comp h.1 a.1,fun x hx => ?_⟩
  change A (0,F (0,x)) = x
  rw [h.2 x hx,a.2 x hx]

theorem stationary : Move Prod.snd Prod.snd := by
  have h (t) : Side Prod.snd Prod.snd t :=
    fun _ _ => Eventually.of_forall (fun _ => ⟨contDiffAt_snd,rfl,rfl⟩)
  exact ⟨fun t => ⟨h t,h t⟩,fun _ _ => rfl⟩

private def changeTime (σ : ℝ → ℝ) (F : Timed) : Timed :=
  fun p => F (σ p.1,p.2)

private lemma clock {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (m : Frame F G) :
    Frame (changeTime σ F) (changeTime σ G) :=
  fun t => ⟨side_clock hσ (m (σ t)).1,side_clock hσ (m (σ t)).2⟩

/-- Stop smoothly at u, modifying the clock only within a prescribed
neighborhood V of u up to the stopping time. -/
private lemma stop {V : Set ℝ} (op : IsOpen V) (cv : Convex ℝ V) {u : ℝ} (hu : 0 ≤ u)
    (m : u ∈ V) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧
      (∀ s, 0 ≤ s → σ s ∈ Icc (0:ℝ) u) ∧
      (∀ s ≥ u, σ s = u) ∧
      ∀ s ∈ Icc (0:ℝ) u, σ s = s ∨ s ∈ V ∧ σ s ∈ V := by
  rcases hu.eq_or_lt with eq | pos
  · subst u
    refine ⟨fun _ => 0,contDiff_const,rfl,fun _ _ => by simp,fun _ _ => rfl,?_⟩
    intro s hs
    exact .inl (le_antisymm hs.1 hs.2)
  let K := (Iic u ∩ Vᶜ) ∪ {0}
  have cl : IsClosed K := (isClosed_Iic.inter op.isClosed_compl).union isClosed_singleton
  have sub : K ⊆ Iio u := by
    rintro s (hs | rfl)
    · exact lt_of_le_of_ne (show s ≤ u from hs.1) (fun e => hs.2 (e.symm ▸ m))
    · exact pos
  obtain ⟨β,sβ,rβ,sup,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_Iio cl sub
  let σ := fun s => u + β s • (s-u)
  have hi (s) (h : u ≤ s) : σ s = u := by
    have b : β s = 0 := by
      by_contra bad
      have a : s ∈ Function.support β := bad
      rw [sup] at a
      exact h.not_gt a
    simp [σ,b]
  have lo (s) (h : s ∈ K) : σ s = s := by
    simp [σ,(one s).mp h]
  refine ⟨σ,contDiff_const.add (sβ.smul (contDiff_id.sub contDiff_const)),
    lo _ (.inr rfl),?_,hi,?_⟩
  · intro s hs
    rcases le_total u s with h|h
    · exact (hi s h).symm ▸ (show u ∈ Icc (0:ℝ) u from ⟨hu,le_rfl⟩)
    · exact (convex_Icc (0:ℝ) u).add_smul_sub_mem ⟨hu,le_rfl⟩ ⟨hs,h⟩ (rβ (mem_range_self s))
  · intro s hs
    by_cases vs : s ∈ V
    · exact .inr ⟨vs,cv.add_smul_sub_mem m vs (rβ (mem_range_self s))⟩
    · exact .inl (lo _ (.inl ⟨hs.2,vs⟩))

section
variable {H : ℝ × ℂ → E}

private def Through (H : ℝ × ℂ → E) (u : ℝ) : Prop :=
  ∃ F G, Move F G ∧ ∀ s ∈ Icc (0 : ℝ) u, ∀ z ∈ circle1, F (s,H (0,z)) = H (s,z)

private lemma next (kh : ∀ t ∈ J, Knot (fun z => H (t,z)))
    {V : Set ℝ} (op : IsOpen V) (cv : Convex ℝ V)
    {u v : ℝ} (ju : u ∈ J) (jv : v ∈ J) (vu : u ∈ V) (vv : v ∈ V)
    {a : ℝ} (ja : a ∈ J) (ab : Frame A B)
    (ha : ∀ s ∈ V, s ∈ J → ∀ z ∈ circle1, A (s,H (a,z)) = H (s,z))
    (h : Through H u) : Through H v := by
  obtain ⟨F,G,m,hf⟩ := h
  obtain ⟨σ,hs,s0,ran,hi,lo⟩ := stop op cv ju.1 vu
  let C := thenDo (changeTime σ F) (changeTime σ B)
  let D := thenDo (changeTime σ A) (changeTime σ G)
  have aux : Frame C D := frame_comp (clock hs m.1) (clock hs (fun s => (ab s).symm))
  refine ⟨thenDo C A,thenDo B D,⟨frame_comp aux ab,?_⟩,?_⟩
  · intro x hx
    change A (0,B (σ 0,F (σ 0,x))) = x
    rw [s0,m.2 x hx,undo (ab 0).2 hx]
  intro s js z hz
  have js' : s ∈ J := ⟨js.1,js.2.trans jv.2⟩
  have jσ := ran s js.1
  have jσ' : σ s ∈ J := ⟨jσ.1,jσ.2.trans ju.2⟩
  change A (s,B (σ s,F (σ s,H (0,z)))) = H (s,z)
  rw [hf _ jσ z hz]
  have cases : σ s = s ∨ s ∈ V ∧ σ s ∈ V := by
    rcases le_total s u with h|h
    · exact lo s ⟨js.1,h⟩
    · exact .inr ⟨(cv.ordConnected.out vu vv ⟨h,js.2⟩), (hi s h).symm ▸ vu⟩
  rcases cases with e | ⟨vs,vσ⟩
  · rw [e,undo (ab s).2 (le_of_eq ((kh s js').round hz))]
  · have back : B (σ s,H (σ s,z)) = H (a,z) := by
      rw [← ha _ vσ jσ' z hz,undo (ab (σ s)).1 (le_of_eq ((kh a ja).round hz))]
    rw [back,ha _ vs js' z hz]

theorem follow : Follow_Stmt := by
  intro H sm kh
  have ev (t) (ht : t ∈ J) : ∀ᶠ u in 𝓝[J] t, Through H t ↔ Through H u := by
    obtain ⟨A,B,m,_,ha⟩ := lift H sm kh t ht
    obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp ha
    have vt := Metric.mem_ball_self (x := t) rp
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t rp)]
      with u hu vu
    exact ⟨next kh Metric.isOpen_ball (convex_ball t r) ht hu vt vu ht m (fun _ h => sub h),
      next kh Metric.isOpen_ball (convex_ball t r) hu ht vu vt ht m (fun _ h => sub h)⟩
  have base : Through H 0 := by
    refine ⟨_,_,stationary,?_⟩
    intro s hs z _
    have e := le_antisymm hs.2 hs.1
    subst s
    rfl
  have c : IsPreconnected J := isPreconnected_Icc
  exact (c.induction₂ (fun a b => Through H a ↔ Through H b) ev
    (fun _ _ _ _ _ _ p q => p.trans q) (fun _ _ _ _ p => p.symm)
    (show (0:ℝ) ∈ J from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ) ∈ J from ⟨zero_le_one,le_rfl⟩)).mp base

end

private lemma joined_symm {k l : Loop} (hk : MapsTo k circle1 sphere3) (h : Joined k l) :
    MapsTo l circle1 sphere3 ∧ Joined l k := by
  obtain ⟨F,G,m,g⟩ := h
  refine ⟨?_,G,F,reverse m,?_⟩
  · intro z hz
    rw [← g z hz]
    exact sphere (m.1 1).1 (hk hz)
  · intro z hz
    rw [← g z hz,undo (m.1 1).1 (le_of_eq (hk hz))]

theorem joined_trans {k l r : Loop} (h : Joined k l) (a : Joined l r) : Joined k r := by
  obtain ⟨F,G,m,g⟩ := h
  obtain ⟨A,B,n,j⟩ := a
  refine ⟨_,_,move_comp m n,fun z hz => ?_⟩
  change A (1,F (1,k z)) = _
  rw [g z hz,j z hz]

theorem ambient : Ambient_Stmt := by
  intro k l h
  suffices k = l ∨ MapsTo k circle1 sphere3 ∧ Joined k l by
    rcases this with rfl | a
    · exact ⟨_,_,stationary,fun _ _ => rfl⟩
    · exact a.2
  induction h with
  | rel k l h =>
    obtain ⟨H,sm,kh,h0,h1⟩ := h
    obtain ⟨F,G,m,followH⟩ := follow H sm kh
    refine .inr ⟨?_,F,G,m,?_⟩
    · intro z hz
      rw [← h0 z hz]
      exact (kh 0 ⟨le_rfl,zero_le_one⟩).round hz
    · intro z hz
      rw [← h0 z hz,followH _ ⟨zero_le_one,le_rfl⟩ z hz,h1 z hz]
  | refl _ => exact .inl rfl
  | symm _ _ _ ih =>
    rcases ih with e | a
    · exact .inl e.symm
    · exact .inr (joined_symm a.1 a.2)
  | trans _ _ _ _ _ i j =>
    rcases i with rfl | a
    · exact j
    rcases j with rfl | b
    · exact .inr a
    exact .inr ⟨a.1,joined_trans a.2 b.2⟩

def atTime (F : Timed) (t : ℝ) (x : E) := F (t,x)

theorem smooth (m : Side F G t) (hx : x ∈ ball4) : ContDiffAt ℝ ∞ (atTime F t) x :=
  (m x hx).self_of_nhds.1.comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem inj (m : Side F G t) : InjOn (atTime F t) ball4 := by
  intro a ha b hb e
  exact (undo m ha).symm.trans ((congrArg (atTime G t) e).trans (undo m hb))

theorem immersion (m : Frame F G) (t : ℝ) (hx : x ∈ ball4) :
    Function.Injective (fderiv ℝ (atTime F t) x) := by
  have q := (smooth (m t).1 hx).differentiableAt (by simp)
  have r : DifferentiableAt ℝ (atTime G t) (atTime F t x) :=
    (smooth (m t).2 (ball (m t).1 hx)).differentiableAt (by simp)
  have h := r.hasFDerivAt.comp x q.hasFDerivAt
  have c : ContinuousAt (fun y : E => (t,y)) x := continuousAt_const.prodMk continuousAt_id
  have eq : atTime G t ∘ atTime F t =ᶠ[𝓝 x] id := by
    filter_upwards [c.eventually ((m t).1 x hx)] with y hy
    exact hy.2.2
  have he := h.unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq eq)
  have left (a : E) :
      fderiv ℝ (atTime G t) (atTime F t x) (fderiv ℝ (atTime F t) x a) = a :=
    DFunLike.congr_fun he a
  exact Function.LeftInverse.injective left

theorem smooth_family {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {g : V → E} (m : Frame F G) (h : SmoothNear s g)
    (b : MapsTo g s ball4) :
    SmoothNear (J ×ˢ s) (fun p => F (p.1,g p.2)) := by
  obtain ⟨U,op,sub,sm⟩ := h
  let f := fun p : ℝ × V => F (p.1,g p.2)
  let good := {p | ContDiffAt ℝ ∞ f p}
  refine ⟨interior good,isOpen_interior,?_,fun p hp =>
    (show ContDiffAt ℝ ∞ f p from interior_subset hp).contDiffWithinAt⟩
  rintro ⟨u,y⟩ ⟨_,hy⟩
  have smooth_g := sm.contDiffAt (op.mem_nhds (sub hy))
  let r := fun p : ℝ × V => (p.1,g p.2)
  have rc : ContinuousAt r (u,y) :=
    continuousAt_fst.prodMk (smooth_g.continuousAt.comp continuousAt_snd)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [rc.eventually ((m u).1 _ (b hy)),
    continuousAt_snd.preimage_mem_nhds (op.mem_nhds (sub hy))] with p hf hp
  exact hf.1.comp p (contDiffAt_fst.prodMk
    ((sm.contDiffAt (op.mem_nhds hp)).comp p contDiffAt_snd))

theorem smooth_at_time {s : Set ℂ} {g : Loop} (m : Side F G t) (h : SmoothNear s g)
    (b : MapsTo g s ball4) : SmoothNear s (atTime F t ∘ g) := by
  obtain ⟨U,op,sub,sm⟩ := h
  let good := {z | ContDiffAt ℝ ∞ (atTime F t ∘ g) z}
  refine ⟨interior good,isOpen_interior,?_,fun z hz =>
    (show ContDiffAt ℝ ∞ (atTime F t ∘ g) z from interior_subset hz).contDiffWithinAt⟩
  intro z hz
  have c : ContinuousAt (fun w => (t,g w)) z :=
    continuousAt_const.prodMk (sm.contDiffAt (op.mem_nhds (sub hz))).continuousAt
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [c.eventually (m _ (b hz)),op.mem_nhds (sub hz)] with w hf hw
  exact hf.1.comp w (contDiffAt_const.prodMk (sm.contDiffAt (op.mem_nhds hw)))

theorem knot (m : Frame F G) (t : ℝ) {k : Loop} (hk : Knot k) :
    Knot (atTime F t ∘ k) := by
  have b : MapsTo k circle1 ball4 := fun _ h => le_of_eq (hk.round h)
  refine ⟨smooth_at_time (m t).1 hk.smooth b,fun _ h => sphere (m t).1 (hk.round h),
    (inj (m t).1).comp hk.injective b,?_⟩
  intro z hz
  obtain ⟨_,op,sub,sm⟩ := hk.smooth
  have hd := (sm.contDiffAt (op.mem_nhds (sub hz))).differentiableAt (by simp)
  have hf := (smooth (m t).1 (b hz)).differentiableAt (by simp)
  unfold tangent
  rw [fderiv_comp z hf hd,ContinuousLinearMap.comp_apply]
  exact (map_ne_zero_iff _ (immersion m t (b hz))).mpr (hk.regular _ hz)

theorem track {k l : Loop} (hk : Knot k) (h : Joined k l) : Track k l := by
  obtain ⟨F,G,m,c⟩ := h
  exact ⟨_,smooth_family m.1 hk.smooth (fun _ h => le_of_eq (hk.round h)),
    fun t _ => knot m.1 t hk,fun _ h => m.2 _ (le_of_eq (hk.round h)),c⟩

theorem compare : Compare_Stmt := by
  intro k l hk
  exact ⟨⟨ambient k l,fun h => .rel _ _ (track hk h)⟩,
    ⟨fun h => track hk (ambient _ _ h),fun h => .rel _ _ h⟩⟩

end Frontier.RudolphAmbient
end
