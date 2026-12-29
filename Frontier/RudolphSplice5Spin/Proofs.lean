module

public import Frontier.RudolphSplice5Spin.Statements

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

namespace Frontier.RudolphSplice5Spin

theorem extend : Extend_Stmt := by
  intro T r h
  let _ := isCompact_iff_compactSpace.mp h.1.compact
  let _ := isCompact_iff_compactSpace.mp (solid_compact r)
  let i : ↥(outside T r) → ↥sphere3 := fun x => ⟨x.val,x.property.1⟩
  let j : ↥(solid r) → ↥sphere3 := fun x => ⟨T x.val,h.1.round x.property⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have cj : Continuous j := (continuousOn_iff_continuous_domRestrict.mp h.1.cont).subtype_mk _
  have hi : Function.Injective i := fun _ _ e => Subtype.ext (congrArg (fun z : ↥sphere3 => z.val) e)
  have hj : Function.Injective j := fun x y e =>
    Subtype.ext (h.1.inj x.property y.property (congrArg Subtype.val e))
  have cover (x : ↥sphere3) : (∃ y, x = i y) ∨ ∃ y, x = j y := by
    by_cases a : x.val ∈ T '' {u | ‖u.2‖ < r}
    · obtain ⟨p,hp,e⟩ := a
      exact Or.inr ⟨⟨p,(show ‖p.2‖ < r from hp).le⟩,Subtype.ext e.symm⟩
    exact Or.inl ⟨⟨_,x.property,a⟩,rfl⟩
  obtain ⟨A,ha⟩ := h.2 0
  let rot (t : ℝ) (x : ↥(solid r)) : ↥(solid r) :=
    ⟨roll 0 t x.val,by change ‖(roll _ _ _).2‖ ≤ r; rw [roll_norm]; exact x.property⟩
  have lift (t : ℝ) : ∃ f : C(↥sphere3,↥sphere3),
      (∀ x, f (i x) = i (A.flow.go (t,x))) ∧ ∀ y, f (j y) = j (rot t y) := by
    let F : C(↥(outside T r),↥sphere3) :=
      ⟨fun x => i (A.flow.go (t,x)),ci.comp (A.flow.go.continuous.comp
        (continuous_const.prodMk continuous_id))⟩
    let G : C(↥(solid r),↥sphere3) :=
      ⟨j ∘ rot t,cj.comp (Continuous.subtype_mk (by unfold roll; fun_prop) _)⟩
    refine paste i j ci cj hi hj cover F G ?_
    intro x y e
    have eq : x.val = T y.val := congrArg Subtype.val e
    have rr := (rim h.1 y.property).mp (eq ▸ x.property)
    exact Subtype.ext ((ha x y.val rr eq).2 t)
  choose f hf hg using lift
  have inv (t u : ℝ) (zero : t+u = 0) : Function.LeftInverse (f t) (f u) := by
    intro x
    rcases cover x with ⟨x,rfl⟩|⟨y,rfl⟩
    · rw [hf,hf,A.flow.add,zero,A.flow.start]
    rw [hg,hg]
    exact congrArg j (Subtype.ext ((roll_add _ _ _ _).trans (by rw [zero,roll_start])))
  intro t
  let H : ↥sphere3 ≃ₜ ↥sphere3 := ⟨⟨f t,f (-t),inv _ _ (neg_add_cancel t),
    inv _ _ (add_neg_cancel t)⟩,(f _).continuous,(f _).continuous⟩
  refine ⟨H,?_⟩
  intro x y hy e
  rw [show x = j ⟨y,hy⟩ from Subtype.ext e]
  exact congrArg Subtype.val (hg _ _)

theorem resize_star : Resize_Stmt := by
  rintro T r h ⟨g,hg⟩ s ns le
  let u : Circle := ⟨s/conj s,by
    change s/conj s ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr ns)]⟩
  obtain ⟨θ,e⟩ := Circle.exp_surjective u
  let t := θ/(2*Real.pi)
  have st : (cis t:ℂ) = s/conj s := by
    change (Circle.exp (θ/(2*Real.pi)*(2*Real.pi)):ℂ) = _
    rw [div_mul_cancel₀ _ (by positivity),e]
  obtain ⟨f,hf⟩ := extend h t
  refine ⟨g.trans f,?_⟩
  intro x y hy xy
  have mem : (y.1,s*y.2) ∈ solid r := by
    change ‖s*y.2‖ ≤ r
    rw [norm_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right hy (norm_nonneg s)).trans le
  have ms : starPair (y.1,s*y.2) ∈ solid r := by
    change ‖conj (s*y.2)‖ ≤ r
    rwa [norm_conj]
  refine (hf _ _ ms (hg _ _ mem xy)).trans (congrArg T ?_)
  simp only [roll,starPair,mul_zero,cis_zero,one_mul,st,map_mul,← mul_assoc,
    div_mul_cancel₀ _ (show conj s ≠ 0 by simpa using ns)]

theorem commute (p q : ℕ) (x : Point) (hx : x ∈ solid (1/2)) :
    starPair (normal p q x) = normal p q (starPair x) := by
  let y := 1 + x.2 / (x.1:ℂ)^(p*q)
  have good : y.arg ≠ Real.pi := by
    intro e
    have l := (arg_eq_pi_iff.mp e).1
    have w := (abs_le.mp (abs_re_le_norm (x.2 / (x.1:ℂ)^(p*q)))).1
    rw [norm_div,norm_pow,Circle.norm_coe,one_pow,div_one] at w
    change ‖x.2‖ ≤ 1/2 at hx
    unfold y at l
    rw [add_re,one_re] at l
    linarith
  have law := log_conj y good
  simp only [y,map_add,map_one,map_div₀,map_pow] at law
  simp only [starPair,normal,Circle.coe_inv_eq_conj,inv_pow,map_mul,← exp_conj,map_div₀,
    map_pow,map_natCast,law]

theorem cable_star : Cable_Stmt := by
  rintro T _ ⟨g,hg⟩ p q hp
  refine ⟨g,?_⟩
  intro x y hy xy
  have mem : y ∈ solid (1/2) := le_trans (show ‖y.2‖ ≤ 1/4 from hy) (by norm_num)
  exact (hg _ _ (in_tube hp q mem) xy).trans (congrArg T (commute p q y mem))

end Frontier.RudolphSplice5Spin
end
