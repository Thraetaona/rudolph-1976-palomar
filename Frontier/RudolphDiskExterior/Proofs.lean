module

public import Frontier.RudolphDiskExterior.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDiskExterior
open Frontier.RudolphSmooth Frontier.RudolphTube Set Filter Complex
open scoped Topology ContDiff
noncomputable section

variable {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}

private lemma compact_disk : IsCompact disk2 := by
  simpa [disk2, Metric.closedBall] using isCompact_closedBall (0 : ℂ) 1

private lemma compact_circle : IsCompact circle1 := by
  simpa [circle1, Metric.sphere] using isCompact_sphere (0 : ℂ) 1

private lemma rad_cont : Continuous radiusSq := by
  unfold radiusSq
  fun_prop

private lemma compact_ball : IsCompact ball4 := by
  have cl : IsClosed ball4 := isClosed_le rad_cont continuous_const
  apply (isCompact_closedBall (0:E) 1).of_isClosed_subset cl
  intro x hx
  change normSq x.1 + normSq x.2 ≤ 1 at hx
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at hx
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (by nlinarith [sq_nonneg ‖x.2‖]) (by nlinarith [sq_nonneg ‖x.1‖])

private lemma open_hole (e : OpenPartialHomeomorph E E) (a : ℝ) : IsOpen (hollow e a) :=
  e.isOpen_image_of_subset_source
    (e.open_source.inter (isOpen_lt continuous_snd.norm continuous_const)) inter_subset_left

private lemma hollow_iff {p : E} (hp : p ∈ e.source) :
    e p ∈ hollow e a ↔ ‖p.2‖ < a := by
  constructor
  · rintro ⟨q,⟨qs,ql⟩,eq⟩
    exact (e.injOn qs hp eq) ▸ ql
  · exact fun lt => ⟨p,⟨hp,lt⟩,rfl⟩

private lemma in_band (h : Tube d e r) (lt : a < r) {p : E}
    (hz : p.1 ∈ disk2) (hn : ‖p.2‖ ≤ a) : p ∈ e.source :=
  h.band ⟨hz,by rw [Metric.mem_closedBall,dist_zero_right]; exact hn.trans lt.le⟩

private lemma encloses (h : Tube d e r) (lt : a < r) :
    IsCompact (e '' (disk2 ×ˢ Metric.closedBall (0:ℂ) a)) := by
  apply (compact_disk.prod (isCompact_closedBall _ _)).image_of_continuousOn
  exact fun p hp => (e.continuousAt (h.band
    ⟨hp.1,Metric.closedBall_subset_closedBall lt.le hp.2⟩)).continuousWithinAt

private lemma buffer (h : Tube d e r) (lt : a < r) :
    closure (ball4 ∩ hollow e a) ⊆ e '' (disk2 ×ˢ Metric.closedBall (0:ℂ) a) := by
  refine closure_minimal ?_ (encloses h lt).isClosed
  rintro _ ⟨hx,p,⟨hp,hn⟩,rfl⟩
  refine ⟨p,⟨(h.ball _ hp).mp hx,?_⟩,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_lt hn

private lemma on_wall (h : Tube d e r) (lt : a < r) {x : E}
    (hx : x ∈ closure (ball4 ∩ hollow e a)) (out : x ∉ hollow e a) : x ∈ wall e a := by
  obtain ⟨p,⟨hz,hn⟩,rfl⟩ := buffer h lt hx
  have ps := h.band (a := p) ⟨hz,Metric.closedBall_subset_closedBall lt.le hn⟩
  refine ⟨p,⟨hz,?_⟩,rfl⟩
  rw [Metric.mem_sphere,dist_zero_right]
  rw [Metric.mem_closedBall,dist_zero_right] at hn
  exact le_antisymm hn (le_of_not_gt (fun bad => out ((hollow_iff ps).mpr bad)))

private lemma wall_info (h : Tube d e r) (lt : a < r) {p : E}
    (hp : p ∈ disk2 ×ˢ Metric.sphere (0:ℂ) a) :
    p ∈ e.source ∧ e p ∈ exterior e a := by
  have eq : ‖p.2‖ = a := by simpa [Metric.mem_sphere] using hp.2
  have ps := in_band h lt (p := p) hp.1 eq.le
  exact ⟨ps,(h.ball _ ps).mpr hp.1,fun bad => eq.not_lt ((hollow_iff ps).mp bad)⟩

/-- Approach the wall from within the removed tube, also when the
base point is constrained to lie on the sphere. -/
private lemma from_inside (h : Tube d e r) (pos : 0 < a) (lt : a < r) {Y : Set E}
    {p : E} (hp : p ∈ disk2 ×ˢ Metric.sphere (0:ℂ) a)
    (inY : ∀ q ∈ e.source, q.1 = p.1 → e q ∈ Y) :
    e p ∈ closure (Y ∩ hollow e a) := by
  have eq : ‖p.2‖ = a := by simpa [Metric.mem_sphere] using hp.2
  let f := fun t : ℝ => (p.1,t • p.2)
  have fc : Continuous f := by unfold f; fun_prop
  have fe : f 1 = p := by simp [f]
  have ec := (e.continuousAt (wall_info h lt hp).1).comp_of_eq fc.continuousAt fe
  have tc : Tendsto (e ∘ f) (𝓝[<] (1:ℝ)) (𝓝 (e p)) :=
    (show (e ∘ f) 1 = e p by rw [Function.comp_apply,fe]) ▸ ec.continuousWithinAt
  apply mem_closure_of_tendsto tc
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with t ht
  have hn : ‖(f t).2‖ < a := by
    dsimp only [f]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,eq]
    exact mul_lt_of_lt_one_left pos ht.2
  have hs := in_band h lt (p := f t) hp.1 hn.le
  exact ⟨inY _ hs rfl,(hollow_iff hs).mpr hn⟩

private lemma relative_mem {Y : Set E} (x : ↥Y) :
    x ∈ frontier ((Subtype.val : ↥Y → E) ⁻¹' (Y \ hollow e a)) ↔
      x.val ∉ hollow e a ∧ x.val ∈ closure (Y ∩ hollow e a) := by
  let S := (Subtype.val : ↥Y → E) ⁻¹' (Y \ hollow e a)
  have c : Sᶜ = (Subtype.val : ↥Y → E) ⁻¹' hollow e a := by
    ext u
    simp only [S,mem_compl_iff,mem_preimage,Set.mem_sdiff,u.property,true_and,not_not]
  have closed : IsClosed S := isOpen_compl_iff.mp (c.symm ▸ (open_hole e a).preimage
    (continuous_subtype_val (p := (· ∈ Y))))
  have img : Subtype.val '' Sᶜ = Y ∩ hollow e a := by
    rw [c]
    ext y
    exact ⟨fun ⟨u,hu,eu⟩ => eu ▸ (show u.val ∈ Y ∩ hollow e a from ⟨u.property,hu⟩),
      fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩⟩
  change x ∈ frontier S ↔ _
  rw [frontier_eq_closure_inter_closure,closed.closure_eq,
    Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image Sᶜ,img]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨x.property,h.1⟩,h.2⟩⟩

private lemma wall_seam (h : Tube d e r) (lt : a < r) :
    outer e a ∩ wall e a = seam e a := by
  ext x
  constructor
  · rintro ⟨hx,p,hp,rfl⟩
    exact ⟨p,⟨(h.sphere _ (wall_info h lt hp).1).mp hx.1,hp.2⟩,rfl⟩
  · rintro ⟨p,⟨hz,hn⟩,rfl⟩
    have hp : p ∈ disk2 ×ˢ Metric.sphere (0:ℂ) a := ⟨le_of_eq hz,hn⟩
    obtain ⟨ps,he⟩ := wall_info h lt hp
    exact ⟨⟨(h.sphere _ ps).mpr hz,he.2⟩,p,hp,rfl⟩

theorem relative : Relative_Stmt := by
  intro d e r h a pos lt
  constructor
  · ext x
    rw [exterior,relative_mem]
    refine ⟨fun h' => on_wall h lt h'.2 h'.1,?_⟩
    rintro ⟨p,hp,eq⟩
    rw [← eq]
    exact ⟨(wall_info h lt hp).2.2,from_inside h pos lt hp
      (fun q hq q0 => (h.ball q hq).mpr (q0.symm ▸ hp.1))⟩
  · ext x
    rw [outer,relative_mem,mem_preimage,← wall_seam h lt]
    have sub : sphere3 ⊆ ball4 := fun _ hx => le_of_eq hx
    refine ⟨fun h' => ⟨⟨x.property,h'.1⟩,on_wall h lt
      (closure_mono (s := sphere3 ∩ hollow e a) (t := ball4 ∩ hollow e a) (fun _ hh => ⟨sub hh.1,hh.2⟩) h'.2) h'.1⟩,?_⟩
    rintro ⟨hx,p,hp,eq⟩
    have hp' : p.1 ∈ circle1 := (h.sphere p (wall_info h lt hp).1).mp (eq.symm ▸ hx.1)
    refine ⟨hx.2,?_⟩
    rw [← eq]
    exact from_inside h pos lt hp (fun q hq q0 => (h.sphere q hq).mpr (q0.symm ▸ hp'))

private lemma from_outside {x : E} (hx : x ∈ sphere3) : x ∈ closure ball4ᶜ := by
  have c : Continuous (fun t : ℝ => t • x) := by fun_prop
  have t : Tendsto (fun t : ℝ => t • x) (𝓝[>] (1:ℝ)) (𝓝 x) :=
    by simpa only [one_smul] using (show Tendsto (fun t : ℝ => t • x) (𝓝[>] (1:ℝ)) (𝓝 ((1:ℝ) • x)) from c.continuousAt.continuousWithinAt)
  apply mem_closure_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with b hb
  change 1 < b at hb
  have eq : radiusSq (b • x) = b^2 * radiusSq x := by
    simp [radiusSq,normSq_eq_norm_sq,mul_pow,sq_abs,mul_add]
  change ¬radiusSq (b • x) ≤ 1
  rw [eq,show radiusSq x = 1 from hx]
  nlinarith

private lemma compact_ext (e : OpenPartialHomeomorph E E) (a : ℝ) :
    IsCompact (exterior e a) := compact_ball.diff (open_hole e a)

private lemma full (h : Tube d e r) (pos : 0 < a) (lt : a < r) :
    frontier (exterior e a) = outer e a ∪ wall e a := by
  rw [frontier_eq_closure_inter_closure,(compact_ext e a).isClosed.closure_eq]
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    by_cases hs : x ∈ sphere3
    · exact Or.inl ⟨hs,hx.2⟩
    · have rad : radiusSq x < 1 := lt_of_le_of_ne hx.1 hs
      have near : ∀ᶠ y in 𝓝 x, y ∈ ball4 := by
        filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds rad)] with y hy
        exact le_of_lt hy
      refine Or.inr (on_wall h lt ?_ hx.2)
      apply mem_closure_iff_frequently.mpr
      apply ((mem_closure_iff_frequently.mp hn).and_eventually near).mono
      intro y hy
      exact ⟨hy.2,by by_contra bad; exact hy.1 ⟨hy.2,bad⟩⟩
  · rintro (hx|⟨p,hp,rfl⟩)
    · exact ⟨⟨le_of_eq hx.1,hx.2⟩,closure_mono (compl_subset_compl.mpr sdiff_subset)
        (from_outside hx.1)⟩
    · refine ⟨(wall_info h lt hp).2,?_⟩
      have sub : ball4 ∩ hollow e a ⊆ (exterior e a)ᶜ := fun _ y bad => bad.2 y.2
      exact closure_mono sub (from_inside h pos lt hp
        (fun q hq eq => (h.ball _ hq).mpr (eq.symm ▸ hp.1)))

private lemma framed (h : Tube d e r) (pos : 0 < a) (lt : a < r) :
    ∃ Φ : (↥disk2 × ↥circle1) ≃ₜ ↥(wall e a),
      ∀ u, (Φ u).val = e (u.1.val, a • u.2.val) := by
  let f : ↥disk2 × ↥circle1 → E := fun u => (u.1.val, a • u.2.val)
  have fm (u) : f u ∈ disk2 ×ˢ Metric.sphere (0:ℂ) a := by
    refine ⟨u.1.property,?_⟩
    rw [Metric.mem_sphere,dist_zero_right]
    change ‖a • u.2.val‖ = a
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,show ‖u.2.val‖ = 1 from u.2.property,mul_one]
  let g : ↥disk2 × ↥circle1 → ↥(wall e a) :=
    fun u => ⟨e (f u),f u,fm u,rfl⟩
  have bij : Function.Bijective g := by
    constructor
    · intro u v eq
      have fe := e.injOn (wall_info h lt (fm u)).1 (wall_info h lt (fm v)).1
        (congrArg Subtype.val eq)
      refine Prod.ext (Subtype.ext (congrArg Prod.fst fe)) (Subtype.ext ?_)
      have e2 : a • u.2.val = a • v.2.val := congrArg Prod.snd fe
      exact smul_right_injective ℂ pos.ne' e2
    · rintro ⟨_,p,⟨hp,hv⟩,rfl⟩
      let v := a⁻¹ • p.2
      have vc : v ∈ circle1 := by
        have pe : ‖p.2‖ = a := by simpa [Metric.mem_sphere] using hv
        change ‖a⁻¹ • p.2‖ = 1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),pe,inv_mul_cancel₀ pos.ne']
      refine ⟨(⟨p.1,hp⟩,⟨v,vc⟩),Subtype.ext ?_⟩
      change e (p.1,a • a⁻¹ • p.2) = e p
      rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by
    have ce : Continuous (e ∘ f) := continuous_iff_continuousAt.mpr
      (fun u => (e.continuousAt (wall_info h lt (fm u)).1).comp cf.continuousAt)
    exact ce.subtype_mk _
  let _ : CompactSpace ↥disk2 := isCompact_iff_compactSpace.mp compact_disk
  let _ : CompactSpace ↥circle1 := isCompact_iff_compactSpace.mp compact_circle
  have ct : Continuous (Equiv.ofBijective g bij) := cg
  exact ⟨ct.homeoOfEquivCompactToT2,fun _ => rfl⟩

theorem boundary : Boundary_Stmt := by
  intro d e r h a pos lt
  refine ⟨open_hole e a,compact_ext e a,?_,full h pos lt,wall_seam h lt,framed h pos lt⟩
  intro x hx
  refine ⟨hx.1,?_⟩
  rintro ⟨z,hz,rfl⟩
  apply hx.2
  rw [← h.zero z hz]
  have nz : ‖((z,0):E).2‖ < a := by simpa using pos
  exact (hollow_iff (in_band h lt (p := (z,0)) hz nz.le)).mpr nz

private def stretch (a : ℝ) (t : unitInterval) (p : E) : E :=
  (p.1,(1 + t.val * max (a - ‖p.2‖) 0 / ‖p.2‖) • p.2)

private lemma stretch_norm (a : ℝ) (t : unitInterval) {p : E} (hp : p.2 ≠ 0) :
    ‖(stretch a t p).2‖ = ‖p.2‖ + t.val * max (a - ‖p.2‖) 0 := by
  have b := mul_nonneg t.property.1 (le_max_right (a - ‖p.2‖) 0)
  dsimp only [stretch]
  rw [norm_smul,Real.norm_eq_abs, abs_of_nonneg (add_nonneg zero_le_one
    (div_nonneg b (norm_nonneg _))),add_mul,one_mul,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hp)]

private lemma stretch_ne (a : ℝ) (t : unitInterval) {p : E} (hp : p.2 ≠ 0) :
    (stretch a t p).2 ≠ 0 := by
  apply norm_pos_iff.mp
  rw [stretch_norm a t hp]
  exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hp)
    (mul_nonneg t.property.1 (le_max_right _ _))

private lemma stretch_bound {p : E} (t : unitInterval) (hp : p.2 ≠ 0)
    (hi : ‖p.2‖ ≤ a) : ‖(stretch a t p).2‖ ≤ a := by
  rw [stretch_norm a t hp,max_eq_left (sub_nonneg.mpr hi)]
  linarith [mul_le_of_le_one_left (sub_nonneg.mpr hi) t.property.2]

private lemma stretch_cont {p : E} (hp : p.2 ≠ 0) (t : unitInterval) :
    ContinuousAt (fun q : unitInterval × E => stretch a q.1 q.2) (t,p) := by
  have c : Continuous (fun q : unitInterval × E =>
      q.1.val * max (a - ‖q.2.2‖) 0) := by fun_prop
  exact continuousAt_snd.fst.prodMk
    ((continuousAt_const.add (c.continuousAt.div continuousAt_snd.snd.norm
      (norm_ne_zero_iff.mpr hp))).smul continuousAt_snd.snd)

open scoped Classical in
private def retractRaw (e : OpenPartialHomeomorph E E) (a : ℝ)
    (t : unitInterval) (x : E) : E :=
  if x ∈ hollow e a then e (stretch a t (e.symm x)) else x

private lemma retract_chart {p : E} (ps : p ∈ e.source) (t : unitInterval) :
    retractRaw e a t (e p) = e (stretch a t p) := by
  rw [retractRaw,e.left_inv ps]
  split
  · rfl
  · next nh =>
    have le : a ≤ ‖p.2‖ := le_of_not_gt (fun bad => nh ((hollow_iff ps).mpr bad))
    simp [stretch,max_eq_right (sub_nonpos.mpr le)]

private lemma retract_ok (h : Tube d e r) (lt : a < r)
    (t : unitInterval) {x : E} (hx : x ∈ complement d) :
    retractRaw e a t x ∈ complement d ∧
    (retractRaw e a t x ∈ sphere3 ↔ x ∈ sphere3) ∧
    retractRaw e a 0 x = x ∧ retractRaw e a 1 x ∈ exterior e a := by
  by_cases y : x ∈ hollow e a
  · obtain ⟨p,⟨ps,hp⟩,rfl⟩ := y
    have hn : ‖p.2‖ < a := hp
    have dz := (h.ball _ ps).mp hx.1
    have pn : p.2 ≠ 0 := fun bad => hx.2 ((h.section_iff _ ps).mpr ⟨dz,bad⟩)
    have mem (u : unitInterval) : stretch a u p ∈ e.source :=
      in_band h lt dz (stretch_bound u pn hn.le)
    rw [retract_chart ps,retract_chart ps,retract_chart ps]
    refine ⟨⟨(h.ball _ (mem _)).mpr dz,fun bad => stretch_ne a t pn
      ((h.section_iff _ (mem _)).mp bad).2⟩,
      (h.sphere _ (mem _)).trans (h.sphere _ ps).symm,?_,(h.ball _ (mem _)).mpr dz,?_⟩
    · simp [stretch]
    · rw [hollow_iff (mem 1),stretch_norm a 1 pn,max_eq_left (sub_nonneg.mpr hn.le),
        show (1:unitInterval).val = (1:ℝ) from rfl,one_mul,add_sub_cancel]
      exact lt_irrefl a
  · simp only [retractRaw,ite_eq_right y]
    exact ⟨hx,trivial,trivial,hx.1,y⟩

/-- At the boundary of the support the global formula still agrees
with the chart formula. This avoids any seam differentiability assumption. -/
private lemma retract_cont (h : Tube d e r) (lt : a < r) :
    Continuous (fun q : unitInterval × ↥(complement d) => retractRaw e a q.1 q.2.val) := by
  rw [continuous_iff_continuousAt]
  intro q
  let g := fun y : unitInterval × ↥(complement d) => y.2.val
  have gc : ContinuousAt g q := (continuous_subtype_val.comp continuous_snd).continuousAt
  by_cases y : g q ∈ closure (ball4 ∩ hollow e a)
  · obtain ⟨p,⟨hz,hn⟩,peq⟩ := buffer h lt y
    rw [Metric.mem_closedBall,dist_zero_right] at hn
    have ps := in_band h lt (p := p) hz hn
    have pn : p.2 ≠ 0 := by
      intro bad
      apply q.2.property.2
      change g q ∈ d '' disk2
      rw [← peq]
      exact (h.section_iff p ps).mpr ⟨hz,bad⟩
    have pt : g q ∈ e.target := peq ▸ e.map_source ps
    have pi' : e.symm (g q) = p := by rw [← peq,e.left_inv ps]
    have ci := continuousAt_fst.prodMk ((e.symm.continuousAt pt).comp gc)
    have cs := (stretch_cont (a := a) pn q.1).comp_of_eq ci (Prod.ext rfl pi')
    have cc := (e.continuousAt (in_band h lt (p := stretch a q.1 p) hz
      (stretch_bound q.1 pn hn))).comp_of_eq cs (by simp only [Function.comp_apply,pi'])
    apply cc.congr_of_eventuallyEq
    filter_upwards [gc.preimage_mem_nhds (e.open_target.mem_nhds pt)] with v hv
    change g v ∈ e.target at hv
    change retractRaw e a v.1 (g v) = e (stretch a v.1 (e.symm (g v)))
    exact (congrArg (retractRaw e a v.1) (e.right_inv hv).symm).trans
      (retract_chart (e.symm.map_source hv) v.1)
  · apply gc.congr_of_eventuallyEq
    filter_upwards [gc.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds y)] with v hv
    have no : g v ∉ hollow e a := fun bad => hv (subset_closure ⟨v.2.property.1,bad⟩)
    exact ite_eq_right no

theorem retract : Retract_Stmt := by
  intro d e r h a _ lt
  let ok := fun q : unitInterval × ↥(complement d) => (retract_ok h lt q.1 q.2.property).1
  let H : C(unitInterval × ↥(complement d), ↥(complement d)) :=
    ⟨fun q => ⟨_,ok q⟩,(retract_cont h lt).subtype_mk ok⟩
  refine ⟨H,fun x => Subtype.ext (retract_ok h lt 0 x.property).2.2.1,
    fun x => (retract_ok h lt 1 x.property).2.2.2,?_,
    fun t x => (retract_ok h lt t x.property).2.1⟩
  intro t x hx
  exact Subtype.ext (ite_eq_right hx.2)

end
end Frontier.RudolphDiskExterior
