module

public import Frontier.RudolphWide9.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
open scoped Classical

namespace Frontier.RudolphWide9

open Frontier.RudolphTiles8 Frontier.RudolphTiles8Rims Frontier.RudolphBookAnnuli
  Frontier.RudolphCaps5Arcs Frontier.RudolphBookSatellite
open scoped ComplexConjugate
variable {R : ℝ} {p q : ℕ} {u : Circle}
theorem wideIff (hR : 0 ≤ R) (hp : 0 < p) (q : ℕ) (x : Point) :
    x ∈ rigid R p q ↔ proj p q x ∈ region R p := by
  change (‖x.2‖ ≤ R ∧ 1/2 ≤ ‖value p q x‖) ↔
    ‖proj p q x‖ ≤ R^p ∧ 1/2 ≤ ‖proj p q x - 1‖
  rw [radius,pow_le_pow_iff_left₀ (norm_nonneg _) hR hp.ne',
    contrast,norm_mul,Circle.norm_coe,one_mul]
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
  exact and_congr_right fun _ => iff_of_true (by linarith) (by linarith)

theorem compactWide (R : ℝ) (p q : ℕ) (u : Circle) : CompactSpace ↥(sheet R p q u) := by
  have b : IsCompact (rigid R p q) :=
    (solid_compact _).inter_right (isClosed_le continuous_const (cont_value p q).norm)
  let _ := isCompact_iff_compactSpace.mp b
  have c : Continuous fun x : ↥(rigid R p q) => direction (value p q x.val) :=
    direction_cont ((cont_value p q).comp continuous_subtype_val)
      (fun x => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) x.property.2))
  rw [← isCompact_iff_compactSpace]
  have e : sheet R p q u = Subtype.val '' {x : ↥(rigid R p q) | direction (value p q x.val) = u} := by
    ext x
    exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,by rintro ⟨x,h,rfl⟩; exact ⟨x.property,h⟩⟩
  rw [e]
  exact (isClosed_eq c continuous_const).isCompact.image continuous_subtype_val

theorem wideSection (hR : 0 ≤ R) (hp : 0 < p) (hq : 0 < q) (u : Circle) (v : ↥(region R p)) :
    ∃ x : ↥(sheet R p q u), proj p q x.val = v.val := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq v.val hp
  let c := u / direction (v.val - (cutoff a:ℂ))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (c:ℂ) hq
  have nz : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne').mp
    (by rw [← norm_pow,hz,Circle.norm_coe])
  let b : Circle := ⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; rwa [Metric.mem_sphere,dist_zero_right]⟩
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (v.val * (c:ℂ)) hp
  let x : Point := (b,w)
  have e : proj p q x = v.val := by
    change w ^ p / z ^ q = _
    rw [hw,hz,mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]
  have hx : x ∈ rigid R p q := (wideIff hR hp q x).mpr (e.symm ▸ v.property)
  have n : ‖x.2‖ = ‖a‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hp.ne').mp
      (by rw [← radius p q x,e,← norm_pow,ha])
  have f : cutoff x.2 = cutoff a := by rw [cutoff,n,cutoff]
  have g : x.1 ^ q = c := Circle.ext (by rw [Circle.coe_pow]; exact hz)
  have k : v.val - (cutoff a:ℂ) ≠ 0 := by
    intro eq
    have t : value p q x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.2)
    exact t (by rw [contrast,e,f,eq,mul_zero])
  refine ⟨⟨x,hx,?_⟩,e⟩
  rw [contrast,e,f,g,direction_mul _ k]
  exact div_mul_cancel _ _


theorem samePowers (hp : 0 < p) (x y : ↥(sheet R p q u))
    (e : proj p q x.val = proj p q y.val) :
    x.val.1^q = y.val.1^q ∧ x.val.2^p = y.val.2^p := by
  have N : ‖x.val.2‖ = ‖y.val.2‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hp.ne').mp
      (by rw [← radius p q x.val,e,radius])
  have c : cutoff x.val.2 = cutoff y.val.2 := by rw [cutoff,N,cutoff]
  have h : proj p q y.val - (cutoff y.val.2 : ℂ) ≠ 0 := by
    intro eq
    have t : value p q y.val ≠ 0 := norm_pos_iff.mp
      (lt_of_lt_of_le (by norm_num) y.property.1.2)
    exact t (by rw [contrast,eq,mul_zero])
  have eq := x.property.2.trans y.property.2.symm
  rw [contrast,contrast,e,c,direction_mul _ h,direction_mul _ h] at eq
  have a := mul_right_cancel eq
  refine ⟨a,?_⟩
  rw [proj,proj,← Circle.coe_pow,← Circle.coe_pow,a] at e
  exact (div_left_inj' (Circle.coe_ne_zero _)).mp e

theorem slide (hR : 0 ≤ R) (hp : 0 < p) (x y : ↥(sheet R p q u))
    (e : proj p q x.val = proj p q y.val) :
    ∃ f : C(↥(sheet R p q u),↥(sheet R p q u)), f x = y ∧
      ∀ z, proj p q (f z).val = proj p q z.val := by
  obtain ⟨ez,ew⟩ := samePowers hp x y e
  let a := y.val.1 / x.val.1
  have a1 : a^q = 1 := by rw [show a = _ from rfl,div_pow,ez,div_self']
  have ab : ∃ b : ℂ, b^p = 1 ∧ b*x.val.2 = y.val.2 := by
    by_cases n : x.val.2 = 0
    · have h : y.val.2 = 0 := by
        by_contra bad
        exact pow_ne_zero p bad (ew.symm.trans (by rw [n,zero_pow hp.ne']))
      exact ⟨1,one_pow _,by rw [h,n,one_mul]⟩
    exact ⟨y.val.2/x.val.2,by rw [div_pow,← ew,div_self (pow_ne_zero _ n)],
      div_mul_cancel₀ _ n⟩
  obtain ⟨b,b1,bx⟩ := ab
  have bn : ‖b‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne').mp
    (by rw [← norm_pow,b1,norm_one])
  let g : Point → Point := fun z => (a*z.1,b*z.2)
  have gp (z : Point) : proj p q (g z) = proj p q z := by
    simp only [g,proj,mul_pow,b1,one_mul,← Circle.coe_pow,a1]
  have h (z : ↥(sheet R p q u)) : g z.val ∈ sheet R p q u := by
    refine ⟨(wideIff hR hp q _).mpr (by rw [gp];exact (wideIff hR hp q _).mp z.property.1),?_⟩
    have h : value p q (g z.val) = value p q z.val := by
      simp only [value,g,mul_pow,b1,one_mul,← Circle.coe_pow,a1,cutoff,norm_mul,bn]
    rw [h]
    exact z.property.2
  refine ⟨⟨fun z => ⟨g z.val,h z⟩,by unfold g;fun_prop⟩,?_,fun z => gp z.val⟩
  exact Subtype.ext (Prod.ext (div_mul_cancel _ _) bx)

theorem unsigned (hR : 0 ≤ R) (hp : 0 < p) (hq : 0 < q) (u : Circle) :
    ∃ F : C(↥(sheet R p q u),↥(region R p)),
      (∀ x, (F x).val = proj p q x.val) ∧ Function.Surjective F ∧
      IsOpenMap F ∧ (∀ v, (F ⁻¹' {v}).Finite) ∧
      IsCoveringMapOn F {v | v.val ≠ 0} := by
  let _ := compactWide R p q u
  let F : C(↥(sheet R p q u),↥(region R p)) := ⟨fun x => ⟨proj p q x.val,
    (wideIff hR hp q x.val).mp x.property.1⟩,by
      apply Continuous.subtype_mk
      unfold proj
      exact Continuous.div₀ (by fun_prop) (by fun_prop) fun _ =>
        pow_ne_zero _ (Circle.coe_ne_zero _)⟩
  have sur : Function.Surjective F := by
    intro v
    obtain ⟨x,e⟩ := wideSection hR hp hq u v
    exact ⟨x,Subtype.ext e⟩
  have O : IsOpenMap F := by
    have Q := F.continuous.isClosedMap.isQuotientMap F.continuous sur
    intro U hU
    apply Q.isCoinducing.isOpen_preimage.mp
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨y,hy,he⟩
    obtain ⟨f,hf,pr⟩ := slide hR hp x y (congrArg Subtype.val he.symm)
    have H := (hU.preimage f.continuous).mem_nhds (x := x)
      (show f x ∈ U from hf.symm ▸ hy)
    exact Filter.mem_of_superset H fun w hw => ⟨f w,hw,Subtype.ext (pr w)⟩
  refine ⟨F,fun _ => rfl,sur,O,?_,?_⟩
  · intro v
    obtain ⟨x,rfl⟩ := sur v
    let enc : ↥(sheet R p q u) → ℂ × ℂ := fun z => ((z.val.1:ℂ),z.val.2)
    have i : Function.Injective enc := fun _ _ h =>
      Subtype.ext (Prod.ext (Circle.ext (congrArg Prod.fst h)) (congrArg (fun x : ℂ × ℂ => x.2) h))
    apply Set.Finite.of_finite_image (f := enc) _ i.injOn
    apply ((fin hq ((x.val.1:ℂ)^q)).prod (fin hp (x.val.2^p))).subset
    rintro _ ⟨y,hy,rfl⟩
    have e : F y = F x := hy
    obtain ⟨a,b⟩ := samePowers hp y x (congrArg Subtype.val e)
    exact ⟨show (y.val.1:ℂ)^q = (x.val.1:ℂ)^q by rw [← Circle.coe_pow,a,Circle.coe_pow],b⟩
  apply IsCoveringMapOn.of_isLocalHomeomorphOn F.continuous
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  change proj p q x.val ≠ 0 at hx
  have nz : x.val.2 ≠ 0 := fun h => hx (by rw [proj,h,zero_pow hp.ne',zero_div])
  obtain ⟨U,opU,hU,injU⟩ := isolates hq _ (Circle.coe_ne_zero x.val.1)
  obtain ⟨V,opV,hV,injV⟩ := isolates hp _ nz
  let W := {y : ↥(sheet R p q u) | (y.val.1:ℂ) ∈ U ∧ y.val.2 ∈ V}
  have ow : IsOpen W := (opU.preimage (show Continuous (fun y : ↥(sheet R p q u) =>
    (y.val.1:ℂ)) by fun_prop)).inter (opV.preimage (by fun_prop))
  refine ⟨W,ow.mem_nhds ⟨hU,hV⟩,.of_continuous_injective_isOpenMap
    (F.continuous.comp continuous_subtype_val) ?_ (O.domRestrict ow)⟩
  intro y z e
  obtain ⟨a,b⟩ := samePowers hp y.val z.val (congrArg Subtype.val e)
  refine Subtype.ext (Subtype.ext (Prod.ext (Circle.ext (injU y.property.1 z.property.1 ?_))
    (injV y.property.2 z.property.2 b)))
  change (y.val.val.1:ℂ)^q = (z.val.val.1:ℂ)^q
  rw [← Circle.coe_pow,a,Circle.coe_pow]


theorem signedCover : Cover_Stmt := by
  intro R hR p q hp hq u σ
  let _ := compactWide R p q u
  obtain ⟨F,he,s,o,finF,c⟩ := unsigned hR hp hq u
  have nr (z : ℂ) : ‖view σ z‖ = ‖z‖ := by cases σ <;> simp [view]
  let g : ↥(region R p) → ↥(region R p) := fun x => ⟨view σ x.val,by
    change ‖view σ x.val‖ ≤ R^p ∧ 1/2 ≤ ‖view σ x.val - 1‖
    rw [nr,← map_one (view σ),← map_sub,nr]
    exact x.property⟩
  have cg : Continuous g := by
    apply Continuous.subtype_mk
    cases σ <;> simp [view] <;> fun_prop
  have inv : Function.Involutive g := by
    intro x
    apply Subtype.ext
    change view σ (view σ x.val) = x.val
    cases σ <;> simp [view]
  let e : ↥(region R p) ≃ₜ ↥(region R p) :=
    ⟨⟨g,g,inv,inv⟩,cg,cg⟩
  let f : C(↥(sheet R p q u),↥(region R p)) := ⟨e ∘ F,e.continuous.comp F.continuous⟩
  refine ⟨f,fun x => congrArg (view σ) (he x),e.surjective.comp s,e.isOpenMap.comp o,?_,?_⟩
  · intro y
    exact (finF (e.symm y)).subset fun x hx =>
      e.injective ((show e (F x) = y from hx).trans (e.apply_symm_apply y).symm)
  apply IsCoveringMapOn.of_isLocalHomeomorphOn f.continuous
  intro x hx
  have nz : (F x).val ≠ 0 := by
    intro z
    exact hx (show view σ (F x).val = 0 by rw [z,map_zero])
  obtain ⟨a,m,ha⟩ := c.isLocalHomeomorphOn x nz
  exact ⟨a.trans e.toOpenPartialHomeomorph,⟨m,mem_univ _⟩,by
    change ⇑e ∘ ⇑F = ⇑e ∘ ⇑a
    rw [ha]⟩

theorem seam : Seam_Stmt := by
  intro s ns small p q hp _ T r σ a t R x
  have h : 4 ≤ R := (le_div_iff₀ (norm_pos_iff.mpr ns)).mpr small
  have hr : 0 ≤ R := by linarith
  have n : ‖x.2‖ = R := by
    change ‖(R:ℂ)*(a:ℂ)‖ = R
    rw [norm_mul,Circle.norm_coe,mul_one,norm_real,Real.norm_of_nonneg hr]
  refine ⟨h,?_,?_,?_⟩
  · rw [wideIff hr hp]
    have N : ‖proj p q x‖ = R^p := by rw [radius,n]
    refine ⟨N.le,?_⟩
    have k := norm_sub_norm_le (proj p q x) 1
    rw [N,norm_one] at k
    linarith [le_self_pow₀ (show 1 ≤ R by linarith) hp.ne']
  · apply congrArg T
    refine Prod.ext rfl ?_
    change s * ((R:ℂ)*(a:ℂ)) = (1/4:ℂ)*((direction s * a : Circle):ℂ)
    have hns := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ns)
    rw [Circle.coe_mul,direction_val ns,show R = 1/4/‖s‖ by rfl,ofReal_div,ofReal_div,ofReal_one,
      ofReal_ofNat]
    ring
  change (view σ (((R:ℂ)*(a:ℂ))^p / (longitude σ (cis (winding r true*t)):ℂ)^q))⁻¹ = _
  rw [mul_pow,map_div₀,map_pow (view σ) (longitude σ (cis (winding r true*t)):ℂ),
    viewed,(turns r t).1,inv_div,pow_mul]

end Frontier.RudolphWide9
end
