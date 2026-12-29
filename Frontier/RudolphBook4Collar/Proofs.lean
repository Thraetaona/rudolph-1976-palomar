module

public import Frontier.RudolphBook4Collar.Statements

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
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow

namespace Frontier.RudolphBook4Collar

variable {d : Loop} {e : OpenPartialHomeomorph E E} {a r b : ℝ}

theorem norm (hb : 0 < b) (w : Circle) : ‖b • (w:ℂ)‖ = b := by
  rw [norm_smul,Circle.norm_coe,Real.norm_of_nonneg hb.le,mul_one]

theorem source (T : RudolphTube.Tube d e r) (hb : 0 < b) (l : b ≤ r) (p : Torus) :
    ((p.1:ℂ),b • (p.2:ℂ)) ∈ e.source :=
  T.band ⟨(Circle.norm_coe p.1).le,by rw [Metric.mem_closedBall,dist_zero_right]; exact (norm hb _).le.trans l⟩

theorem ring_inj (T : RudolphTube.Tube d e r) (hb : 0 < b) (l : b ≤ r)
    (ha : 0 < a) (m : a ≤ r) {p q : Torus} (eq : ringAt e b p = ringAt e a q) :
    b = a ∧ p = q := by
  obtain ⟨z,w⟩ := Prod.mk.inj (e.injOn (source T hb l p) (source T ha m q) eq)
  have c := congrArg (fun x : ℂ => ‖x‖) w
  change ‖b • (p.2:ℂ)‖ = ‖a • (q.2:ℂ)‖ at c
  rw [norm hb,norm ha] at c
  subst b
  exact ⟨rfl,Prod.ext (Circle.ext z) (Circle.ext (smul_right_injective ℂ ha.ne' w))⟩

theorem outside (T : RudolphTube.Tube d e r) (hb : 0 < b) (l : b ≤ r) (p : Torus) :
    ringAt e b p ∈ outer e a ↔ a ≤ b := by
  have hs := source T hb l p
  refine ⟨fun h => le_of_not_gt (fun lt => h.2 ⟨_,⟨hs,(norm hb p.2).trans_lt lt⟩,rfl⟩),?_⟩
  intro le
  refine ⟨(T.sphere _ hs).mpr (Circle.norm_coe _),?_⟩
  rintro ⟨q,⟨hq,lt⟩,eq⟩
  rw [e.injOn hq hs eq] at lt
  exact le.not_gt ((norm hb p.2).symm.trans_lt lt)

theorem ring_cont (T : RudolphTube.Tube d e r) (ha : 0 < a) (l : a ≤ r) :
    Continuous (ringAt e a) :=
  continuous_iff_continuousAt.mpr fun p =>
    (e.continuousAt (source T ha l p)).comp_of_eq (show Continuous
      (fun x : Torus => ((x.1:ℂ),a • (x.2:ℂ))) by fun_prop).continuousAt rfl

theorem phase : Phase_Stmt := by
  intro d e r T a ha lt slopes Φ
  let g : C(Torus,↥(outer e a)) := ⟨fun p =>
    ⟨_,(outside T ha lt.le p).mpr le_rfl⟩,(ring_cont T ha lt.le).subtype_mk _⟩
  refine ⟨Φ.comp g,?_,fun x p h => congrArg Φ (Subtype.ext h.symm)⟩
  obtain ⟨l,hl,y,hy⟩ := slopes.1
  refine ⟨push₂ Φ y,?_⟩
  rw [natural₂,hy]
  change of (Φ.comp l) = _
  congr 1
  apply ContinuousMap.ext
  intro u
  change Φ (l u) = Φ (g (turn u,1))
  exact congrArg Φ (Subtype.ext (by
    change (l u).val = e ((turn u:ℂ),a • ((1:Circle):ℂ))
    rw [hl,Circle.coe_one,Complex.real_smul,mul_one]))

private theorem compact (e : OpenPartialHomeomorph E E) (a : ℝ) :
    CompactSpace ↥(outer e a) := by
  have op : IsOpen (hollow e a) :=
    e.isOpen_image_of_subset_source
      (e.open_source.inter (isOpen_lt continuous_snd.norm continuous_const)) inter_subset_left
  have sc : IsCompact sphere3 := by
    have h : Continuous radiusSq := by unfold radiusSq; fun_prop
    exact RudolphAmbientMove.compact.of_isClosed_subset (isClosed_eq h continuous_const)
      (fun _ hx => le_of_eq hx)
  exact isCompact_iff_compactSpace.mp (sc.diff op)

private def rad (a r : ℝ) (t : I) := r - (t:ℝ)*(r-a)

private theorem lo (lt : a < r) (t : I) : a ≤ rad a r t :=
  le_sub_comm.mpr (show (t:ℝ)*(r-a) ≤ r-a from
    mul_le_of_le_one_left (sub_nonneg.mpr lt.le) t.property.2)

private theorem hi (lt : a < r) (t : I) : rad a r t ≤ r :=
  sub_le_self _ (mul_nonneg t.property.1 (sub_nonneg.mpr lt.le))

private theorem runs (T : RudolphTube.Tube d e r) (ha : 0 < a) (lt : a < r) :
    ∃ J : C(I × Torus,↥(outer e a)), Function.Injective J ∧
    (∀ t p, (J (t,p)).val = ringAt e (rad a r t) p) ∧
    (∀ t p, (J (t,p)).val ∈ outer e r ↔ t = 0) ∧
    ∀ x : ↥(outer e a), x.val ∈ outer e r ∨ ∃ q, x = J q := by
  have hp t := ha.trans_le (lo lt t)
  let J : C(I × Torus,↥(outer e a)) := ⟨fun y =>
    ⟨_,(outside T (hp y.1) (hi lt y.1) y.2).mpr (lo lt _)⟩,by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (e.continuousAt (source T (hp y.1) (hi lt y.1) y.2)).comp_of_eq
      (show Continuous (fun y : I × Torus => ((y.2.1:ℂ),rad a r y.1 • (y.2.2:ℂ)))
        by unfold rad; fun_prop).continuousAt rfl⟩
  have rad_inj : Function.Injective (rad a r) := by
    intro t u h
    unfold rad at h
    exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr lt).ne' (sub_right_inj.mp h))
  refine ⟨J,?_,fun _ _ => rfl,?_,?_⟩
  · rintro ⟨s,p⟩ ⟨t,q⟩ h
    obtain ⟨g,k⟩ := ring_inj T (hp s) (hi lt s) (hp t) (hi lt t)
      (p := p) (q := q) (congrArg Subtype.val h)
    exact Prod.ext (rad_inj g) k
  · intro t p
    change ringAt e (rad a r t) p ∈ _ ↔ _
    rw [outside T (hp t) (hi lt t) p]
    refine ⟨fun h => rad_inj ((le_antisymm (hi lt t) h).trans ?_),?_⟩
    · simp [rad]
    · rintro rfl
      simp [rad]
  intro x
  by_cases hx : x.val ∈ outer e r
  · exact Or.inl hx
  right
  obtain ⟨p,⟨hs,hr⟩,eq⟩ := (show x.val ∈ hollow e r from
    by_contra fun h => hx ⟨x.property.1,h⟩)
  have hn : a ≤ ‖p.2‖ := le_of_not_gt (fun l => x.property.2 ⟨p,⟨hs,l⟩,eq⟩)
  have hz : p.1 ∈ circle1 := (T.sphere p hs).mp (eq.symm ▸ x.property.1)
  have nz := norm_pos_iff.mp (ha.trans_le hn)
  let z : Circle := ⟨p.1,by change p.1 ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right]; exact hz⟩
  change ‖p.2‖ < r at hr
  let t : I := ⟨(r-‖p.2‖)/(r-a),div_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr lt.le),
    (div_le_one (sub_pos.mpr lt)).mpr (sub_le_sub_left hn _)⟩
  have q : rad a r t = ‖p.2‖ := by
    change r - (r - ‖p.2‖)/(r-a) * (r-a) = _
    rw [div_mul_cancel₀ _ (sub_pos.mpr lt).ne',sub_sub_cancel]
  refine ⟨(t,z,direction p.2),Subtype.ext (eq.symm.trans ?_)⟩
  change e p = e (p.1,rad a r t • (direction p.2:ℂ))
  rw [q,Complex.real_smul,direction_val nz,mul_div_cancel₀ _ (by simpa using nz)]

theorem extend : Extend_Stmt := by
  intro d e r T a ha lt D hD
  let _ := compact e r
  let _ := compact e a
  have sub : outer e r ⊆ outer e a := by
    intro x hx
    refine ⟨hx.1,?_⟩
    rintro ⟨p,⟨hp,hn⟩,eq⟩
    exact hx.2 ⟨p,⟨hp,lt_trans hn lt⟩,eq⟩
  let L : C(↥(outer e r),↥(outer e a)) :=
    ⟨fun x => ⟨_,sub x.property⟩,continuous_subtype_val.subtype_mk _⟩
  have hL : Function.Injective L := fun _ _ eq => Subtype.ext (congrArg (fun x : ↥(outer e a) => x.val) eq)
  obtain ⟨J,hJ,eq,cut,cover⟩ := runs T ha lt
  let M : C(I × Torus,↥(outer e a)) := ⟨fun p => J (p.1,D p),by fun_prop⟩
  have cov (x) : (∃ y, x = L y) ∨ ∃ p, x = J p := by
    rcases cover x with h|h
    · exact Or.inl ⟨⟨_,h⟩,rfl⟩
    · exact Or.inr h
  obtain ⟨H,h₀,h₁⟩ := paste L J L.continuous J.continuous hL hJ cov L M (by
    rintro y ⟨t,p⟩ q
    have h : (J (t,p)).val ∈ outer e r := q ▸ (show (L y).val ∈ outer e r from y.property)
    obtain rfl := (cut _ _).mp h
    change L y = J (0,D (0,p))
    rw [hD.1,q])
  have act (t p) : H (J (t,p)) = J (t,D (t,p)) := h₁ _
  have cross (y t p) (he : H (L y) = H (J (t,p))) : L y = J (t,p) := by
    rw [h₀,act] at he
    have h : (J (t,D (t,p))).val ∈ outer e r := he ▸ (show (L y).val ∈ outer e r from y.property)
    obtain rfl := (cut _ _).mp h
    rw [hD.1] at he
    exact he
  have hi : Function.Injective H := by
    intro x y e
    rcases cov x with ⟨x,rfl⟩|⟨⟨t,p⟩,rfl⟩ <;> rcases cov y with ⟨y,rfl⟩|⟨⟨u,q⟩,rfl⟩
    · rwa [h₀,h₀] at e
    · exact cross _ _ _ e
    · exact (cross _ _ _ e.symm).symm
    rw [act,act] at e
    obtain ⟨rfl,k⟩ := Prod.mk.inj (hJ e)
    rw [(hD.2 t).1 (a₁ := p) (a₂ := q) k]
  have sur : Function.Surjective H := by
    intro x
    rcases cov x with ⟨x,rfl⟩|⟨⟨t,p⟩,rfl⟩
    · exact ⟨L x,h₀ _⟩
    obtain ⟨q,rfl⟩ := (hD.2 t).2 p
    exact ⟨J (t,q),act _ _⟩
  have c : Continuous (Equiv.ofBijective H ⟨hi,sur⟩) := H.continuous
  refine ⟨c.homeoOfEquivCompactToT2,?_,fun x hx => h₀ ⟨_,hx⟩⟩
  intro x p hx
  have one : rad a r 1 = a := by simp [rad]
  have xx : x = J (1,p) := Subtype.ext (by rw [hx,eq,one])
  change (H x).val = _
  rw [xx,act,eq,one]

end Frontier.RudolphBook4Collar
end
