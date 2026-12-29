module

public import Frontier.RudolphTiles8.Statements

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

namespace Frontier.RudolphTiles8

theorem orbit : Orbit_Stmt := by
  intro p q hp hq
  refine ⟨?_,?_,?_⟩
  · intro t x
    simp only [proj,spin,Circle.coe_mul,mul_pow,← Circle.coe_pow,turn_div t hp,turn_div t hq]
    exact mul_div_mul_left _ _ (Circle.coe_ne_zero _)
  · intro z d hd
    let x := normal p q (z,d)
    have h : value p q x = d ∧ ‖x.2‖ < 2 :=
      normal_value hp q (x := (z,d)) hd
    have e : x.2 ^ p - (x.1:ℂ)^q = d := by
      simpa only [value,cutoff_one h.2.le,ofReal_one,one_mul] using h.1
    change x.2 ^ p / (x.1:ℂ)^q = _
    have a : (x.1:ℂ)^q = (z:ℂ)^(p*q) := by
      change ((z^p:Circle):ℂ)^q = _
      rw [Circle.coe_pow,pow_mul]
    rw [sub_eq_iff_eq_add.mp e,add_div,div_self (pow_ne_zero _ (Circle.coe_ne_zero _)),a,add_comm]
  · intro z a
    exact congrArg (fun c : ℂ => c / (z:ℂ)^q) (mul_pow _ _ _)

variable {p q : ℕ} {u : Circle}

theorem contrast (p q : ℕ) (x : Point) :
    value p q x = ((x.1^q:Circle):ℂ) * (proj p q x - (cutoff x.2:ℂ)) := by
  rw [value,proj,Circle.coe_pow,mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ (Circle.coe_ne_zero _)),
    mul_comm _ (cutoff x.2:ℂ)]

theorem radius (p q : ℕ) (x : Point) : ‖proj p q x‖ = ‖x.2‖ ^ p := by
  simp [proj]

theorem threshold (hp : 0 < p) (q : ℕ) (x : Point) :
    x ∈ body p q ↔ proj p q x ∈ zone p := by
  change (‖x.2‖ ≤ 4 ∧ 1/2 ≤ ‖value p q x‖) ↔
    ‖proj p q x‖ ≤ 4^p ∧ 1/2 ≤ ‖proj p q x - 1‖
  rw [radius,pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) hp.ne',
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

theorem compact (p q : ℕ) (u : Circle) : CompactSpace ↥(level p q u) := by
  have b : IsCompact (body p q) :=
    (solid_compact _).inter_right (isClosed_le continuous_const (cont_value p q).norm)
  let _ := isCompact_iff_compactSpace.mp b
  have c : Continuous fun x : ↥(body p q) => direction (value p q x.val) :=
    direction_cont ((cont_value p q).comp continuous_subtype_val)
      (fun x => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) x.property.2))
  rw [← isCompact_iff_compactSpace]
  have e : level p q u = Subtype.val '' {x : ↥(body p q) | direction (value p q x.val) = u} := by
    ext x
    exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,by rintro ⟨x,h,rfl⟩; exact ⟨x.property,h⟩⟩
  rw [e]
  exact (isClosed_eq c continuous_const).isCompact.image continuous_subtype_val

theorem sectionAt (hp : 0 < p) (hq : 0 < q) (u : Circle) (v : ↥(zone p)) :
    ∃ x : ↥(level p q u), proj p q x.val = v.val := by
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
  have hx : x ∈ body p q := (threshold hp q x).mpr (e.symm ▸ v.property)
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


theorem powers (hp : 0 < p) (x y : ↥(level p q u))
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

theorem transfer (hp : 0 < p) (x y : ↥(level p q u))
    (e : proj p q x.val = proj p q y.val) :
    ∃ f : C(↥(level p q u),↥(level p q u)), f x = y ∧
      ∀ z, proj p q (f z).val = proj p q z.val := by
  obtain ⟨ez,ew⟩ := powers hp x y e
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
  have h (z : ↥(level p q u)) : g z.val ∈ level p q u := by
    refine ⟨(threshold hp q _).mpr (by rw [gp];exact (threshold hp q _).mp z.property.1),?_⟩
    have h : value p q (g z.val) = value p q z.val := by
      simp only [value,g,mul_pow,b1,one_mul,← Circle.coe_pow,a1,cutoff,norm_mul,bn]
    rw [h]
    exact z.property.2
  refine ⟨⟨fun z => ⟨g z.val,h z⟩,by unfold g;fun_prop⟩,?_,fun z => gp z.val⟩
  exact Subtype.ext (Prod.ext (div_mul_cancel _ _) bx)

theorem isolates {n : ℕ} (hn : 0 < n) (z : ℂ) (nz : z ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ InjOn (fun a => a ^ n) V := by
  obtain ⟨e,hz,h⟩ := (isCoveringMapOn_npow n (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)).isLocalHomeomorphOn
    z (show z ^ n ≠ 0 from pow_ne_zero _ nz)
  exact ⟨e.source,e.open_source,hz,h.symm ▸ e.injOn⟩

theorem fin {n : ℕ} (hn : 0 < n) (z : ℂ) : {a : ℂ | a ^ n = z}.Finite := by
  open Polynomial in
    exact (rootSet_finite (X ^ n - C z) ℂ).subset fun x hx =>
      mem_rootSet.mpr ⟨X_pow_sub_C_ne_zero hn _,by
        change x ^ n = z at hx
        simp [hx]⟩

theorem cover : Cover_Stmt := by
  intro p q hp hq u
  let _ := compact p q u
  let F : C(↥(level p q u),↥(zone p)) := ⟨fun x => ⟨proj p q x.val,
    (threshold hp q x.val).mp x.property.1⟩,by
      apply Continuous.subtype_mk
      unfold proj
      exact Continuous.div₀ (by fun_prop) (by fun_prop) fun _ =>
        pow_ne_zero _ (Circle.coe_ne_zero _)⟩
  have sur : Function.Surjective F := by
    intro v
    obtain ⟨x,e⟩ := sectionAt hp hq u v
    exact ⟨x,Subtype.ext e⟩
  have O : IsOpenMap F := by
    have Q := F.continuous.isClosedMap.isQuotientMap F.continuous sur
    intro U hU
    apply Q.isCoinducing.isOpen_preimage.mp
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨y,hy,he⟩
    obtain ⟨f,hf,pr⟩ := transfer hp x y (congrArg Subtype.val he.symm)
    have H := (hU.preimage f.continuous).mem_nhds (x := x)
      (show f x ∈ U from hf.symm ▸ hy)
    exact Filter.mem_of_superset H fun w hw => ⟨f w,hw,Subtype.ext (pr w)⟩
  refine ⟨F,fun _ => rfl,sur,O,?_,?_⟩
  · intro v
    obtain ⟨x,rfl⟩ := sur v
    let enc : ↥(level p q u) → ℂ × ℂ := fun z => ((z.val.1:ℂ),z.val.2)
    have i : Function.Injective enc := fun _ _ h =>
      Subtype.ext (Prod.ext (Circle.ext (congrArg Prod.fst h)) (congrArg (fun x : ℂ × ℂ => x.2) h))
    apply Set.Finite.of_finite_image (f := enc) _ i.injOn
    apply ((fin hq ((x.val.1:ℂ)^q)).prod (fin hp (x.val.2^p))).subset
    rintro _ ⟨y,hy,rfl⟩
    have e : F y = F x := hy
    obtain ⟨a,b⟩ := powers hp y x (congrArg Subtype.val e)
    exact ⟨show (y.val.1:ℂ)^q = (x.val.1:ℂ)^q by rw [← Circle.coe_pow,a,Circle.coe_pow],b⟩
  apply IsCoveringMapOn.of_isLocalHomeomorphOn F.continuous
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  change proj p q x.val ≠ 0 at hx
  have nz : x.val.2 ≠ 0 := fun h => hx (by rw [proj,h,zero_pow hp.ne',zero_div])
  obtain ⟨U,opU,hU,injU⟩ := isolates hq _ (Circle.coe_ne_zero x.val.1)
  obtain ⟨V,opV,hV,injV⟩ := isolates hp _ nz
  let W := {y : ↥(level p q u) | (y.val.1:ℂ) ∈ U ∧ y.val.2 ∈ V}
  have ow : IsOpen W := (opU.preimage (show Continuous (fun y : ↥(level p q u) =>
    (y.val.1:ℂ)) by fun_prop)).inter (opV.preimage (by fun_prop))
  refine ⟨W,ow.mem_nhds ⟨hU,hV⟩,.of_continuous_injective_isOpenMap
    (F.continuous.comp continuous_subtype_val) ?_ (O.domRestrict ow)⟩
  intro y z e
  obtain ⟨a,b⟩ := powers hp y.val z.val (congrArg Subtype.val e)
  refine Subtype.ext (Subtype.ext (Prod.ext (Circle.ext (injU y.property.1 z.property.1 ?_))
    (injV y.property.2 z.property.2 b)))
  change (y.val.val.1:ℂ)^q = (z.val.val.1:ℂ)^q
  rw [← Circle.coe_pow,a,Circle.coe_pow]

end Frontier.RudolphTiles8
end
