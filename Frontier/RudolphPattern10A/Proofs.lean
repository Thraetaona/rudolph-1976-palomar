module

public import Frontier.RudolphPattern10A.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
  Frontier.RudolphTiles8 Frontier.RudolphTiles8Rims Frontier.RudolphBookAnnuli
  Frontier.RudolphBookCyclic Frontier.RudolphBookSatellite Frontier.RudolphWide9
open scoped Classical ComplexConjugate

namespace Frontier.RudolphPattern10A

variable {p q : ℕ} {R : ℝ} {u : Circle}

theorem normView (σ : Bool) (z : ℂ) : ‖view σ z‖ = ‖z‖ := by cases σ <;> simp [view]

theorem values : Values_Stmt := by
  intro R hR p q hp hq σ u b z
  have r : (outerRim.val:ℂ) = 1/2 := by norm_num [outerRim]
  have h : ‖(1/2:ℂ)*(u:ℂ)‖ ≤ 1/2 := by norm_num
  refine ⟨?_,?_,?_,?_⟩
  · rw [small,normView]; norm_num
  · rw [big,norm_inv,normView,norm_mul,norm_pow,norm_pow,Circle.norm_coe,
      one_pow,mul_one,norm_real,Real.norm_of_nonneg (by linarith)]
  · rw [near,location,r,(orbit hp hq).2.1 _ _ h,map_add,map_one,map_div₀,map_pow,
      viewed,show ((z⁻¹:Circle):ℂ) = (z:ℂ)⁻¹ by simp,inv_pow,div_inv_eq_mul]
    rfl
  · change (view σ (((R:ℂ)*(b:ℂ))^p / (longitude σ z:ℂ)^q))⁻¹ = _
    rw [mul_pow,map_div₀,map_pow (view σ) (longitude σ z:ℂ),viewed,
      inv_div,div_eq_mul_inv,mul_comm,big]

theorem scale : Resize_Stmt := by
  intro s ns _ T σ b z
  apply congrArg T
  refine Prod.ext rfl ?_
  change s * ((extent s:ℂ)*(b:ℂ)) = (1/4:ℂ)*((direction s * b : Circle):ℂ)
  rw [Circle.coe_mul,direction_val ns,extent,ofReal_div,ofReal_div,ofReal_one,ofReal_ofNat]
  ring

theorem roots (hp : 0 < p) (u : Circle) : Finite (Roots p u) ∧ Nonempty (Roots p u) := by
  constructor
  · let _ : Finite {a : ℂ // a^p = (u:ℂ)} := (fin hp (u:ℂ)).to_subtype
    let f : Roots p u → {a : ℂ // a^p = (u:ℂ)} :=
      fun b => ⟨b.val,by rw [← Circle.coe_pow,b.property]⟩
    exact Finite.of_injective f (fun _ _ e => Subtype.ext (Circle.ext (congrArg (fun a : {a : ℂ // a^p = (u:ℂ)} => a.val) e)))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (u:ℂ) hp
  have n : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne').mp
    (by rw [← norm_pow,hz,Circle.norm_coe])
  let b : Circle := ⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; rwa [Metric.mem_sphere,dist_zero_right]⟩
  exact ⟨b,Circle.ext (by rw [Circle.coe_pow]; exact hz)⟩

theorem farNorm (hR : 4 ≤ R) (σ : Bool) (b z : Circle) : ‖(far R σ b z).2‖ = R := by
  rw [far,norm_mul,Circle.norm_coe,mul_one,norm_real,Real.norm_of_nonneg (by linarith)]

theorem radiusDir {x : ℂ} (hx : x ≠ 0) : (‖x‖:ℂ)*(direction x:ℂ) = x := by
  rw [direction_val hx,mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))]

theorem high (hp : 0 < p) (q : ℕ) (x : Point) (hx : 3 ≤ ‖x.2‖) :
    1/2 ≤ ‖value p q x‖ ∧ direction (value p q x) = direction x.2 ^ p := by
  have n : x.2 ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [value,cutoff_zero hx,ofReal_zero,zero_mul,sub_zero,norm_pow,direction_pow n]
  exact ⟨le_trans (by linarith) (le_self_pow₀ (by linarith) hp.ne'),rfl⟩

theorem nearSide (hp : 0 < p) (q : ℕ) (x : Point) (σ : Bool) :
    ‖view σ (proj p q x) - 1‖ = 1/2 ↔ ‖value p q x‖ = 1/2 := by
  rw [← map_one (view σ),← map_sub,normView,contrast,norm_mul,Circle.norm_coe,one_mul]
  by_cases e : ‖x.2‖ ≤ 2
  · rw [cutoff_one e,ofReal_one]
  have r : 2 < ‖proj p q x‖ := by
    rw [radius]
    exact (lt_of_not_ge e).trans_le (le_self_pow₀ (by linarith) hp.ne')
  have g : ‖(cutoff x.2:ℂ)‖ ≤ 1 := by
    rw [norm_real,Real.norm_of_nonneg (show 0 ≤ cutoff x.2 from le_max_left _ _)]
    exact max_le (by norm_num) (min_le_left _ _)
  have a := norm_sub_norm_le (proj p q x) (cutoff x.2:ℂ)
  have b := norm_sub_norm_le (proj p q x) 1
  rw [norm_one] at b
  exact iff_of_false (by linarith) (by linarith)

theorem nearMem (hR : 4 ≤ R) (hp : 0 < p) (q : ℕ) (σ : Bool) (u z : Circle) :
    near p q σ u z ∈ sheet R p q u := by
  have h := (belongs hp q σ u z⁻¹ outerRim).1
  refine ⟨⟨le_trans (show ‖(near p q σ u z).2‖ ≤ 4 from h) hR,?_⟩,?_⟩
  · change 1/2 ≤ ‖value p q (location p q σ u z⁻¹ outerRim)‖
    rw [loc_value hp,RudolphBookAnnuli.norm]
    exact le_rfl
  rw [near,loc_value hp,RudolphBookAnnuli.unit]

theorem farMem (hR : 4 ≤ R) (hp : 0 < p) (q : ℕ) (σ : Bool) (b : Roots p u) (z : Circle) :
    far R σ b.val z ∈ sheet R p q u := by
  have n := farNorm hR σ b.val z
  have h := high hp q (far R σ b.val z) (by linarith)
  refine ⟨⟨n.le,h.1⟩,h.2.trans ?_⟩
  have d : direction (far R σ b.val z).2 = b.val := by
    apply Circle.ext
    rw [direction_val (norm_pos_iff.mp (by linarith)),n]
    exact mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (by linarith))
  rw [d,b.property]

theorem nearPre (hp : 0 < p) (cop : p.Coprime q) (σ : Bool) (x : Point)
    (hx : x ∈ sheet R p q u) :
    ‖view σ (proj p q x) - 1‖ = 1/2 ↔ ∃ z, x = near p q σ u z := by
  rw [nearSide hp]
  constructor
  · intro E
    obtain ⟨w,hw⟩ := RudolphPatternChart.onto hp cop (x := x) E.le
    have V := radiusDir (x := value p q x) (norm_pos_iff.mp (by linarith))
    rw [E,hx.2] at V
    refine ⟨(longitude σ w)⁻¹,?_⟩
    have l : longitude σ (longitude σ w) = w := by cases σ <;> simp [longitude]
    rw [near,location,inv_inv,l,show outerRim.val = 1/2 by rfl,V,hw]
  rintro ⟨z,rfl⟩
  rw [near,loc_value hp,RudolphBookAnnuli.norm]
  rfl

theorem farPre (hR : 4 ≤ R) (hp : 0 < p) (σ : Bool) (x : Point)
    (hx : x ∈ sheet R p q u) :
    ‖view σ (proj p q x)‖ = R^p ↔ ∃ (b : Roots p u) (z : Circle), x = far R σ b.val z := by
  rw [normView,radius,pow_left_inj₀ (norm_nonneg _) (by linarith : 0 ≤ R) hp.ne']
  constructor
  · intro E
    have b : direction x.2 ^ p = u := (high hp q x (by linarith)).2.symm.trans hx.2
    refine ⟨⟨direction x.2,b⟩,longitude σ x.1,Prod.ext ?_ ?_⟩
    · cases σ <;> simp [far,longitude]
    have v := radiusDir (x := x.2) (norm_pos_iff.mp (by linarith))
    rw [E] at v
    exact v.symm
  rintro ⟨b,z,rfl⟩
  exact farNorm hR σ b.val z

theorem nearContinuous (p q : ℕ) (σ : Bool) (u : Circle) : Continuous (near p q σ u) := by
  let f : Circle → Point := fun z => (longitude σ z⁻¹,(outerRim.val:ℂ)*u)
  have c : Continuous f := by cases σ <;> simp only [f,longitude,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have m (z) : f z ∈ solid (1/2) := (coord σ u z⁻¹ outerRim).1
  exact ((continuousOn_iff_continuous_domRestrict.mp (normal_cont p q)).comp
    (c.subtype_mk m))

theorem nearInj (hp : 0 < p) (cop : p.Coprime q) (σ : Bool) (u : Circle) :
    Function.Injective (near p q σ u) := by
  intro z w e
  have eq := RudolphPatternChart.injective hp cop (coord σ u z⁻¹ outerRim).1
    (coord σ u w⁻¹ outerRim).1 e
  have h : longitude σ z⁻¹ = longitude σ w⁻¹ := congrArg Prod.fst eq
  cases σ <;> simpa [longitude] using h

theorem farInj (hR : 4 ≤ R) (σ : Bool) :
    Function.Injective (fun x : Circle × Circle => far R σ x.1 x.2) := by
  rintro ⟨b,z⟩ ⟨c,w⟩ e
  have h : longitude σ z = longitude σ w := congrArg Prod.fst e
  have m : (R:ℂ)*(b:ℂ) = (R:ℂ)*(c:ℂ) := congrArg Prod.snd e
  refine Prod.ext (Circle.ext (mul_left_cancel₀ (ofReal_ne_zero.mpr (by linarith)) m)) ?_
  cases σ <;> simpa [longitude] using h

theorem boundaries : Boundaries_Stmt := by
  intro R hR p q hp _ cop σ u
  refine ⟨(roots hp u).1,(roots hp u).2,nearContinuous p q σ u,nearInj hp cop σ u,
    nearMem hR hp q σ u,?_,farInj hR σ,farMem hR hp q σ,?_,
    fun x hx => ⟨nearPre hp cop σ x hx,farPre hR hp σ x hx⟩⟩
  · cases σ <;> simp only [far,longitude,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  intro b z w e
  have low : ‖(near p q σ u z).2‖ < 2 :=
    (normal_value hp q (coord σ u z⁻¹ outerRim).1).2
  rw [e,farNorm hR] at low
  linarith

end Frontier.RudolphPattern10A
end
