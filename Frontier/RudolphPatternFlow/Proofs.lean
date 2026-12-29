module

public import Frontier.RudolphPatternFlow.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue
namespace Frontier.RudolphPatternFlow

theorem direction_val {v : ℂ} (h : v ≠ 0) :
    (direction v : ℂ) = v / (‖v‖:ℂ) := by simp [direction,h]

theorem direction_cont {X : Type} [TopologicalSpace X] {f : X → ℂ} (h : Continuous f)
    (nz : ∀ x, f x ≠ 0) : Continuous (fun x => direction (f x)) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x => (direction (f x) : ℂ))
  simp only [direction_val (nz _)]
  exact h.div₀ (by fun_prop) (fun x => ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nz x)))

theorem direction_mul (z : Circle) {w : ℂ} (hw : w ≠ 0) :
    direction ((z:ℂ)*w) = z * direction w := by
  apply Circle.ext
  rw [direction_val (mul_ne_zero (Circle.coe_ne_zero _) hw),Circle.coe_mul,
    direction_val hw,norm_mul,Circle.norm_coe,one_mul,mul_div_assoc]

theorem direction_pow {w : ℂ} (hw : w ≠ 0) (p : ℕ) :
    direction (w^p) = direction w ^ p := by
  apply Circle.ext
  rw [direction_val (pow_ne_zero _ hw),Circle.coe_pow,direction_val hw,norm_pow,
    ofReal_pow,div_pow]

theorem direction_pos {w : ℂ} (hw : w ≠ 0) {v : ℝ} (hv : 0 < v) :
    direction ((v:ℂ)*w) = direction w := by
  apply Circle.ext
  rw [direction_val (mul_ne_zero (ofReal_ne_zero.mpr hv.ne') hw),direction_val hw,
    norm_mul,norm_real,Real.norm_of_nonneg hv.le,ofReal_mul,
    mul_div_mul_left _ _ (ofReal_ne_zero.mpr hv.ne')]

theorem spin_norm (p q : ℕ) (t : ℝ) (x : Point) : ‖(spin p q t x).2‖ = ‖x.2‖ := by
  simp [spin]

theorem roll_norm (b t : ℝ) (x : Point) : ‖(roll b t x).2‖ = ‖x.2‖ := by
  simp [roll]

theorem roll_start (b : ℝ) (x : Point) : roll b 0 x = x := by
  simp [roll,cis_zero]

theorem roll_add (b t u : ℝ) (x : Point) : roll b t (roll b u x) = roll b (t+u) x := by
  simp only [roll,add_mul,cis_add,Circle.coe_mul,mul_assoc]

theorem by_body {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ B : Book ↥(body p q), (∀ x, B.phase x = direction (value p q x.val)) ∧
      ∀ t x, (B.flow.go (t,x)).val = spin p q t x.val := by
  have nz (x : ↥(body p q)) : value p q x.val ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) x.property.2)
  let P : C(↥(body p q),Circle) := ⟨fun x => direction (value p q x.val),
    direction_cont ((cont_value p q).comp continuous_subtype_val) nz⟩
  have mem (t : ℝ) (x : ↥(body p q)) : spin p q t x.val ∈ body p q := by
    refine ⟨?_,?_⟩
    · change ‖(spin p q t x.val).2‖ ≤ 4
      rw [spin_norm]
      exact x.property.1
    · change 1/2 ≤ ‖value p q (spin p q t x.val)‖
      rw [spin_value hp hq,norm_mul,Circle.norm_coe,one_mul]
      exact x.property.2
  let F : C(ℝ × ↥(body p q),↥(body p q)) := ⟨fun u => ⟨_,mem u.1 u.2⟩,by
    apply Continuous.subtype_mk
    unfold spin
    fun_prop⟩
  have start (x) : F (0,x) = x := by
    apply Subtype.ext
    change spin p q 0 x.val = x.val
    simp [spin,cis_zero]
  have add (t u x) : F (t,F (u,x)) = F (t+u,x) := by
    apply Subtype.ext
    change spin p q t (spin p q u x.val) = spin p q (t+u) x.val
    simp only [spin,add_div,cis_add,Circle.coe_mul,mul_assoc]
  refine ⟨⟨P,⟨F,start,add⟩,?_⟩,fun _ => rfl,fun _ _ => rfl⟩
  intro t x
  change direction (value p q (spin p q t x.val)) = cis t * direction (value p q x.val)
  rw [spin_value hp hq,direction_mul _ (nz _)]

theorem by_collar (p q : ℕ) (b : ℝ) :
    ∃ B : Book ↥annulus, (∀ x, B.phase x = direction x.val.2) ∧
      ∀ t x, (B.flow.go (t,x)).val = roll (speed p q b x.val.2) t x.val := by
  have nz (x : ↥annulus) : x.val.2 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) x.property.2)
  let P : C(↥annulus,Circle) := ⟨fun x => direction x.val.2,
    direction_cont (continuous_subtype_val.snd) nz⟩
  have mem (t : ℝ) (x : ↥annulus) : roll (speed p q b x.val.2) t x.val ∈ annulus := by
    change ‖(roll _ _ _).2‖ ≤ 1/2 ∧ 1/4 ≤ ‖(roll _ _ _).2‖
    rw [roll_norm]
    exact x.property
  let F : C(ℝ × ↥annulus,↥annulus) := ⟨fun u => ⟨_,mem u.1 u.2⟩,by
    apply Continuous.subtype_mk
    unfold roll speed
    fun_prop⟩
  have start (x) : F (0,x) = x := Subtype.ext (roll_start _ _)
  have add (t u x) : F (t,F (u,x)) = F (t+u,x) := by
    apply Subtype.ext
    let v := speed p q b x.val.2
    change roll (speed p q b (roll v u x.val).2) t (roll v u x.val) = roll v (t+u) x.val
    rw [show speed p q b (roll v u x.val).2 = v from by
      unfold speed
      rw [roll_norm]
      rfl,roll_add]
  refine ⟨⟨P,⟨F,start,add⟩,?_⟩,fun _ => rfl,fun _ _ => rfl⟩
  intro t x
  exact direction_mul _ (nz x)


variable {p q : ℕ}

theorem cover (hp : 0 < p) (cop : p.Coprime q) :
    shell p q = range (Subtype.val : ↥(body p q) → Point) ∪
      range (fun y : ↥annulus => normal p q y.val) := by
  ext x
  constructor
  · intro h
    rcases le_total (1/2) ‖value p q x‖ with e|e
    · exact Or.inl ⟨⟨x,h.1,e⟩,rfl⟩
    obtain ⟨z,hz⟩ := onto hp cop (x := x) e
    exact Or.inr ⟨⟨(z,value p q x),e,h.2⟩,hz⟩
  · rintro (⟨x,rfl⟩ | ⟨y,rfl⟩)
    · exact ⟨x.property.1,le_trans (by norm_num : (1:ℝ)/4 ≤ 1/2) x.property.2⟩
    obtain ⟨h,k⟩ := normal_value hp q (x := y.val) y.property.1
    refine ⟨k.le.trans (by norm_num),?_⟩
    change 1/4 ≤ ‖value p q (normal p q y.val)‖
    rw [h]
    exact y.property.2

theorem edge_body (hp : 0 < p) {x : Point} (e : ‖x.2‖ = 4) :
    1/2 ≤ ‖value p q x‖ := by
  by_contra! bad
  have k := small (x := x) (q := q) hp bad.le
  linarith

theorem flow : Flow_Stmt := by
  intro p q hp hq cop
  have compact : IsCompact (shell p q) :=
    (solid_compact _).inter_right (isClosed_le continuous_const (cont_value p q).norm)
  refine ⟨compact,?_⟩
  intro b
  let _ : CompactSpace ↥(body p q) := isCompact_iff_compactSpace.mp
    ((solid_compact _).inter_right (isClosed_le continuous_const (cont_value p q).norm))
  let _ : CompactSpace ↥annulus := isCompact_iff_compactSpace.mp
    ((solid_compact _).inter_right (isClosed_le continuous_const continuous_snd.norm))
  obtain ⟨A,pa,ma⟩ := by_body hp hq
  obtain ⟨B,pb,mb⟩ := by_collar p q b
  let i := (Subtype.val : ↥(body p q) → Point)
  let j := fun y : ↥annulus => normal p q y.val
  have cj : Continuous j := continuousOn_iff_continuous_domRestrict.mp
    ((normal_cont p q).mono inter_subset_left)
  have hj : Function.Injective j := fun x y e =>
    Subtype.ext (injective hp cop x.property.1 y.property.1 e)
  have same : Compatible A i B j := by
    intro x y eq
    change x.val = normal p q y.val at eq
    have he : value p q x.val = y.val.2 := eq ▸ (normal_value hp q y.property.1).1
    refine ⟨by rw [pa,pb,he],?_⟩
    have n : ‖y.val.2‖ = 1/2 :=
      le_antisymm y.property.1 (he ▸ (show 1/2 ≤ ‖value p q x.val‖ from x.property.2))
    have k : speed p q b y.val.2 = 1/(p*q:ℝ) := by rw [speed,n]; ring
    intro t
    unfold i j
    rw [ma,mb,k,eq,(rotation _ _ hp hq t _).2]
  obtain ⟨_,D,hl,hr⟩ := glue A B i j continuous_subtype_val cj Subtype.val_injective hj
    same _ (cover hp cop)
  have phase (x) : D.phase x = direction (value p q x.val) := by
    have hx := (Set.ext_iff.mp (cover hp cop) x.val).mp x.property
    rcases hx with ⟨y,he⟩|⟨y,he⟩
    · rw [(hl y x he.symm).1,pa,← he]
    · change normal p q y.val = x.val at he
      rw [(hr y x he.symm).1,pb,← he,(normal_value hp q y.property.1).1]
  have rigid (x : ↥(shell p q)) (h : 1/2 ≤ ‖value p q x.val‖) (t : ℝ) :
      (D.flow.go (t,x)).val = spin p q t x.val := by
    let y : ↥(body p q) := ⟨x.val,x.property.1,h⟩
    exact ((hl y x rfl).2 t).trans (ma _ _)
  refine ⟨D,phase,rigid,?_,?_⟩
  · intro x y hy he t
    rw [(hr ⟨y,hy⟩ x he).2 t]
    unfold j
    rw [mb]
  · intro x hx
    have ne : x.val.2 ≠ 0 := norm_pos_iff.mp (by rw [hx]; norm_num)
    refine ⟨?_,?_⟩
    · rw [phase,value,cutoff_zero (by rw [hx]; norm_num),ofReal_zero,zero_mul,sub_zero,
        direction_pow ne]
    · intro t
      rw [rigid x (edge_body hp hx)]
      have e : t/p * (p/(q:ℝ)) = t/q := by field_simp
      simp only [spin,roll,e]

theorem returns : Return_Stmt := by
  intro p q hp hq b A pat
  constructor
  · intro x hx
    apply Subtype.ext
    have k (n : ℕ) : cis n = 1 := by exact_mod_cast cis_int n
    rw [pat.rigid x hx,spin,mul_div_cancel_right₀ _ (by positivity : (q:ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (by positivity : (p:ℝ) ≠ 0),k,k,Circle.coe_one,one_mul,one_mul]
  · intro x y hy he
    have h : y ∈ annulus := ⟨le_trans hy.le (by norm_num),hy.ge⟩
    have k : speed p q b y.2 = b := by rw [speed,hy]; ring
    refine ⟨?_,fun t => ?_⟩
    · rw [pat.phase,he,(normal_value hp q h.1).1]
    · rw [pat.collar x y h he,k]

end Frontier.RudolphPatternFlow
end
