module

public import Frontier.RudolphClassical7Corner.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink Frontier.RudolphClassical7Binary
namespace Frontier.RudolphClassical7Corner

theorem cmul {x z} (hx : x ∈ circle1) (hz : z ∈ circle1) : x*z ∈ circle1 := by
  change ‖x*z‖ = 1
  rw [norm_mul,show ‖x‖ = 1 from hx,one_mul]
  exact hz

theorem fix {x} (hx : x ∈ circle1) (z : ℂ) : conj x • standard (x*z) = standard z := by
  have e : conj x * x = 1 := by
    rw [mul_comm,mul_conj,normSq_eq_norm_sq,show ‖x‖ = 1 from hx]
    simp
  simp [standard,← mul_assoc,e]

theorem support {x k z} (hx : x ∈ circle1) (h : rot x k z ≠ standard z) :
    k (x*z) ≠ standard (x*z) := by
  intro e
  apply h
  rw [rot,e,fix hx]

theorem corner : Corner_Stmt := by
  intro a h s t hs ht
  let r := Real.sqrt 2
  have p : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have q : r^2 = 2 := Real.sq_sqrt (by norm_num)
  let x : ℂ := ⟨-s/r,-t/r⟩
  have hx : x ∈ circle1 := by
    have n : normSq x = 1 := by
      rw [normSq_apply]
      change (-s/r)*(-s/r)+(-t/r)*(-t/r) = 1
      field_simp
      linarith
    rw [normSq_eq_norm_sq] at n
    change ‖x‖ = 1
    nlinarith [norm_nonneg x]
  let f := fun y : E => sqzone s t (conj x * y.1)
  have c : Continuous f := by unfold f sqzone; fun_prop
  have m : 0 < f (standard (-I)) := by
    simp only [f,sqzone,standard,mul_neg,mul_I_im,mul_I_re,neg_im,neg_re,conj_re,conj_im,x]
    refine lt_min ?_ ?_ <;> field_simp <;> nlinarith
  let U := {y : E | f (standard (-I))/2 < f y}
  have u : U ∈ 𝓝 (standard (-I)) := c.continuousAt.eventually (lt_mem_nhds (half_lt_self m))
  obtain ⟨_,b,_,_,_,_,i,S⟩ := position _ _ standard_knot h
  obtain ⟨t₀,tp,lt,n,k⟩ := shrink S U u
  have at' : |-t₀| < 1 := by rwa [abs_neg,abs_of_pos tp]
  obtain ⟨K,T⟩ := rotate x hx k.1
  refine ⟨_,.trans _ _ _ i (.trans _ _ _ (.rel _ _ ((motion _ at').2.2 _ S.right).2)
    (.rel _ _ T)),K,_,half_pos m,?_⟩
  intro z hz e
  have ne := support hx e
  obtain ⟨a,b⟩ := (n _ (cmul hx hz)).resolve_right fun q => ne (q.self_of_nhds (cmul hx hz))
  have g : conj x * (x*z) = z := congrArg Prod.fst (fix hx z)
  change f (standard (-I))/2 < sqzone s t (conj x * (x*z)) at b
  rw [g] at b
  exact ⟨b,a⟩

theorem plus {a} (h : Region (fun z => z.im) a) : Upper a := by
  obtain ⟨k,r,rp,q⟩ := h
  refine ⟨k,?_,r,rp,?_⟩
  · intro z hz p
    by_cases e : a z = standard z
    · rw [e]; exact p
    exact rp.trans (q z hz e).2
  intro z hz l
  by_contra e
  exact l.not_ge (q z hz e).1.le

theorem minus {a} (h : Region (fun z => -z.im) a) : Lower a := by
  obtain ⟨k,r,rp,q⟩ := h
  refine ⟨k,?_,r,rp,?_⟩
  · intro z hz p
    by_cases e : a z = standard z
    · rw [e]; exact p
    exact neg_pos.mp (rp.trans (q z hz e).2)
  intro z hz l
  by_contra e
  linarith [(q z hz e).1]

theorem sides : Sides_Stmt := by
  rintro a s t ⟨K,r,p,e⟩
  have ci : I ∈ circle1 := by simp [circle1]
  have k := (rotate _ ci K).1
  have h {z} (hz : z ∈ circle1) (q : a z ≠ standard z) :
      (r < s*z.im ∧ r < t*z.re) ∧ (r < s*(a z).1.im ∧ r < t*(a z).1.re) :=
    ⟨lt_min_iff.mp (e z hz q).1, lt_min_iff.mp (e z hz q).2⟩
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    refine plus ⟨K,r,p,fun _ hz q => ?_⟩
    simpa using And.intro (h hz q).1.1 (h hz q).2.1
  · rintro rfl
    refine minus ⟨K,r,p,fun _ hz q => ?_⟩
    simpa using And.intro (h hz q).1.1 (h hz q).2.1
  · rintro rfl
    refine minus ⟨k,r,p,fun _ hz q => ?_⟩
    have m := h (cmul ci hz) (support ci q)
    simpa [rot] using And.intro m.1.2 m.2.2
  rintro rfl
  refine plus ⟨k,r,p,fun _ hz q => ?_⟩
  have m := h (cmul ci hz) (support ci q)
  simpa [rot] using And.intro m.1.2 m.2.2

end Frontier.RudolphClassical7Corner
end

