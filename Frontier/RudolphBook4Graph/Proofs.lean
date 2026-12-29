module

public import Frontier.RudolphBook4Graph.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphPatternChart
open Filter
namespace Frontier.RudolphBook4Graph

theorem root : Root_Stmt := by
  intro c a hc ha h cont data
  let S := (univ : Set Torus) ×ˢ Icc (0:ℝ) c
  let A := {p : Torus × ℝ | p ∈ S ∧ h p.1 p.2 = a}
  have cp : IsCompact A := by
    have cS : IsCompact S := isCompact_univ.prod isCompact_Icc
    let _ := isCompact_iff_compactSpace.mp cS
    have cl : IsClosed {p : ↥S | h p.val.1 p.val.2 = a} :=
      isClosed_eq (continuousOn_iff_continuous_domRestrict.mp cont) continuous_const
    have e : A = Subtype.val '' {p : ↥S | h p.val.1 p.val.2 = a} := by
      ext x
      exact ⟨fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩⟩
    rw [e]
    exact cl.isCompact.image continuous_subtype_val
  let _ := isCompact_iff_compactSpace.mp cp
  let F : ↥A → Torus := fun p => p.val.1
  have hi : Function.Injective F := by
    rintro ⟨⟨p,x⟩,hx⟩ ⟨⟨q,y⟩,hy⟩ e
    change p = q at e
    subst q
    exact Subtype.ext (Prod.ext rfl ((data p).2.2.injOn hx.1.2 hy.1.2 (hx.2.trans hy.2.symm)))
  have hs : Function.Surjective F := by
    intro p
    have co : ContinuousOn (h p) (Icc 0 c) := cont.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨mem_univ p,h⟩)
    obtain ⟨x,hx,eq⟩ := intermediate_value_Icc hc.le co (show a ∈ Icc (h p 0) (h p c)
      from ⟨(data p).1.trans_le ha.le,(data p).2.1.le⟩)
    exact ⟨⟨(p,x),⟨mem_univ p,hx⟩,eq⟩,rfl⟩
  have ct : Continuous (Equiv.ofBijective F ⟨hi,hs⟩) := continuous_subtype_val.fst
  let E := ct.homeoOfEquivCompactToT2
  let g : C(Torus,ℝ) := ⟨fun p => (E.symm p).val.2,by fun_prop⟩
  refine ⟨g,fun p => ?_⟩
  have z : (E.symm p).val.1 = p := E.apply_symm_apply _
  have mem : (p,g p) ∈ A := by
    change (p,(E.symm p).val.2) ∈ A
    rw [← show (E.symm p).val = (p,(E.symm p).val.2) from Prod.ext z rfl]
    exact (E.symm p).property
  have eq : h p (g p) = a := mem.2
  have lt : 0 < g p := lt_of_le_of_ne mem.1.2.1
    (fun l => ha.ne ((data p).1.symm.trans (by rw [l]; exact eq)))
  have gt : g p < c := lt_of_le_of_ne mem.1.2.2
    (fun l => (data p).2.1.ne (eq.symm.trans (congrArg (h p) l)))
  exact ⟨⟨lt,gt⟩,eq⟩

theorem tip_norm (p : Torus) {t : ℝ} (h : 0 ≤ t) : ‖t • (p.2:ℂ)‖ = t := by
  rw [norm_smul,Circle.norm_coe,Real.norm_of_nonneg h,mul_one]

theorem decompose (x : ℂ) : ‖x‖ • (direction x:ℂ) = x := by
  by_cases h : x = 0
  · simp [h]
  rw [Complex.real_smul,direction_val h,mul_div_cancel₀ _ (by simpa using h)]

theorem small {f : Local} (C : Change f) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x : E, x.1 ∈ circle1 → ‖x.2‖ ≤ a →
      x ∈ f.source ∧ (f x).1 ∈ circle1 ∧ ‖(f x).2‖ < c := by
  let U := f.source ∩ {p | ‖(f p).2‖ < c}
  have op : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    exact inter_mem (f.open_source.mem_nhds hp.1)
      ((f.continuousAt hp.1).snd.norm.preimage_mem_nhds (gt_mem_nhds hp.2))
  have sub : Core ⊆ U := by
    intro p hp
    have q : f p ∈ Core := C.center ▸ mem_image_of_mem _ hp
    refine ⟨C.defined hp,?_⟩
    change ‖(f p).2‖ < c
    rw [show (f p).2 = 0 from q.2,norm_zero]
    exact hc
  filter_upwards [thin op sub] with a ha
  intro p hp hn
  have h : p ∈ U := ha p.1 hp p.2 hn
  exact ⟨h.1,(C.round _ h.1).mpr hp,h.2⟩

theorem graph : Graph_Stmt := by
  rintro k d e r D T G R B ⟨h,H,read⟩
  let f := h.trans e.symm
  have C : Change f := change H (frame D T)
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

end Frontier.RudolphBook4Graph
end
