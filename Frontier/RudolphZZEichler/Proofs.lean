module

public import Frontier.RudolphZZEichler.Statements
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphEichler
open Frontier.RudolphTowers Frontier.RudolphYLine Frontier.RudolphZSurface
  Frontier.RudolphXHodge Module Finset

noncomputable section
open scoped Classical

theorem fourier : Fourier_Stmt := by
  intro n x h hx
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ne := hx.ne_one h
  have g : ∑ i ∈ range n, x ^ i = 0 := by rw [geom_sum_eq ne, hx.pow_eq_one]; simp
  have t := sum_range_sub (fun i => (i : ℂ) * x ^ i) n
  have iden : (∑ i ∈ range n, (i : ℂ) * x ^ i) * (x - 1) + x * (∑ i ∈ range n, x ^ i) =
      (n : ℂ) * x ^ n - (↑(0 : ℕ) : ℂ) * x ^ 0 := by
    rw [← t, sum_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  rw [g,hx.pow_eq_one,Nat.cast_zero] at iden
  simp only [mul_zero,add_zero,mul_one,zero_mul,sub_zero] at iden
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℂ) / n) * x ^ i)]
  have divsum (f : ℕ → ℂ) : (∑ i ∈ range n, f i / n) = (∑ i ∈ range n, f i) / n := by
    simp only [div_eq_mul_inv, sum_mul]
  simp only [div_mul_eq_mul_div, divsum]
  apply (div_eq_div_iff hn (sub_ne_zero.mpr ne)).mpr
  rw [iden, one_mul]

theorem rotation : Rotation_Stmt := by
  intro θ
  let x := Real.pi * θ
  have c : 1 - Real.cos (2 * x) = 2 * Real.sin x ^ 2 := by
    rw [Real.cos_two_mul']
    linear_combination -(Real.sin_sq_add_cos_sq x)
  have d : Complex.normSq (inverseTurn θ - 1) = 4 * Real.sin x ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
    change (Real.cos (2*x) - 1) * (Real.cos (2*x) - 1) +
      -Real.sin (2*x) * -Real.sin (2*x) = _
    linear_combination Real.sin_sq_add_cos_sq (2*x) + 2 * c
  rw [Real.cot_eq_cos_div_sin, Complex.div_im, d]
  simp only [Complex.one_im, Complex.one_re, Complex.sub_im,zero_mul,zero_div,
    one_mul,sub_zero,zero_sub]
  change 2 * -(-Real.sin (2*x) / (4 * Real.sin x ^ 2)) = Real.cos x / Real.sin x
  rw [Real.sin_two_mul]
  by_cases h : Real.sin x = 0
  · simp [h]
  field_simp
  ring

private theorem localSum {n : ℕ} {ζ : ℂ} (hn : 1 < n) (hz : IsPrimitiveRoot ζ n)
    (p : Place n ζ) :
    (∑ j : Fin n, (((p.residue j).val : ℂ) / p.e) * ζ ^ j.val) =
      if p.d = 1 then 1 / (inverseTurn p.angle - 1) else 0 := by
  split
  next hf =>
    have hne : p.e = n := by simpa [hf] using p.size
    have eq (j : Fin n) : ζ ^ j.val = inverseTurn p.angle ^ (p.residue j).val := by
      simpa only [hf,pow_one] using p.action j
    have inj : Function.Injective p.residue := by
      intro i j hij
      apply Fin.ext
      apply hz.pow_inj i.isLt j.isLt
      rw [eq i,eq j,hij]
    have bij : Function.Bijective p.residue := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      exact ⟨inj,by simp [hne]⟩
    rw [← fourier p.e (inverseTurn p.angle) (by omega) p.primitive]
    apply Fintype.sum_equiv (Equiv.ofBijective _ bij)
    intro j
    rw [eq]
    rfl
  next hf =>
    have he : 0 < p.e := Nat.pos_of_ne_zero (by
      intro h
      have := p.size
      rw [h,mul_zero] at this
      omega)
    have hd : 1 < p.d := by
      by_contra! hh
      have h : p.d = 0 := by omega
      have := p.size
      rw [h,zero_mul] at this
      omega
    have lt : p.e < n := by
      calc
        p.e = 1 * p.e := (one_mul _).symm
        _ < p.d * p.e := Nat.mul_lt_mul_of_pos_right hd he
        _ = n := p.size
    have : NeZero n := ⟨by omega⟩
    let f := Equiv.addRight (⟨p.e,lt⟩ : Fin n)
    have step (j : Fin n) : ζ ^ (f j).val = ζ ^ j.val * ζ ^ p.e := by
      change ζ ^ (j + (⟨p.e,lt⟩ : Fin n)).val = _
      rw [Fin.val_add, ← pow_add]
      exact hz.eq_orderOf.symm ▸ pow_mod_orderOf ζ (j.val + p.e)
    have unchanged (j : Fin n) : p.residue (f j) = p.residue j := by
      apply Fin.ext
      apply p.primitive.pow_inj (p.residue (f j)).isLt (p.residue j).isLt
      rw [← p.action, ← p.action,step,mul_pow,← pow_mul ζ p.e,mul_comm p.e,p.size,hz.pow_eq_one,mul_one]
    let a := fun j : Fin n => (((p.residue j).val : ℂ) / p.e) * ζ ^ j.val
    have eq : (∑ j, a j) * ζ ^ p.e = ∑ j, a j := by
      rw [sum_mul]
      apply Fintype.sum_equiv f
      intro j
      unfold a
      rw [unchanged,step,mul_assoc]
    have ne : ζ ^ p.e ≠ 1 := fun e =>
      Nat.not_dvd_of_pos_of_lt he lt ((hz.pow_eq_one_iff_dvd _).mp e)
    exact (mul_eq_zero.mp (show (∑ j, a j) * (ζ ^ p.e - 1) = 0 by
      rw [mul_sub,eq,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr ne)

private theorem degree (C : Curve) (j : Fin C.n) :
    (∑ p, (((C.place p).pole j : ℤ) : ℂ)) =
      ∑ p, (((C.place p).residue j).val : ℂ) / (C.place p).e := by
  have hn : (C.n : ℂ) ≠ 0 := by
    have h := C.nontrivial
    exact_mod_cast (show C.n ≠ 0 by omega)
  have princ : ∑ p, ((C.place p).d : ℂ) * ((C.place p).ord j : ℂ) = 0 := by
    exact_mod_cast C.principal j
  apply mul_left_cancel₀ hn
  rw [← sub_zero ((C.n : ℂ) * _), ← princ, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  let p := C.place i
  have size : (p.d : ℂ) * p.e = C.n := by exact_mod_cast p.size
  have he : (p.e : ℂ) ≠ 0 := by
    intro e
    rw [e,mul_zero] at size
    exact hn size.symm
  have h : ((p.residue j).val : ℂ) = (p.e : ℂ) * p.pole j - p.ord j := by
    exact_mod_cast p.division j
  change (C.n : ℂ) * p.pole j - (p.d : ℂ) * p.ord j = (C.n : ℂ) * ((p.residue j).val / (p.e : ℂ))
  rw [h,← size]
  field_simp

theorem character : Character_Stmt := by
  intro C
  let z : Fin C.n := ⟨0, Nat.zero_lt_of_lt C.nontrivial⟩
  have formula (j : Fin C.n) : (C.mult j : ℂ) * C.ζ ^ j.val =
      ((C.genus : ℂ) - 1) * C.ζ ^ j.val + (if j = z then 1 else 0) +
      ∑ p, (((C.place p).residue j).val : ℂ) / (C.place p).e * C.ζ ^ j.val := by
    have rr : (C.mult j : ℂ) = (C.genus : ℂ) - 1 + (if j.val = 0 then 1 else 0) +
        ∑ p, ((C.place p).pole j : ℂ) := by
      exact_mod_cast C.rr j
    rw [rr,degree,add_mul,add_mul, sum_mul]
    by_cases h : j = z
    · subst j
      simp [z]
    have hn : j.val ≠ 0 := fun e => h (Fin.ext e)
    simp [h,hn]
  have vanish : ∑ j : Fin C.n, C.ζ ^ j.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => C.ζ ^ i),
      geom_sum_eq (C.generator.ne_one C.nontrivial),C.generator.pow_eq_one]
    simp
  simp only [formula,sum_add_distrib,← mul_sum, vanish,mul_zero,zero_add]
  rw [sum_ite_eq',ite_eq_left (mem_univ z),sum_comm]
  congr 1
  simp only [localSum C.nontrivial C.generator, ← sum_filter]
  exact sum_subtype _ (by simp) _


private theorem realTrace {V : Type} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (A : Fin k → Curve) (L : V ≃ₗ[ℝ] V) (u : Module.End ℝ V) (a : Action A L u) :
    signed L u = ∑ x : Pair A, 2 * (eigen A x).im := by
  let f := fun i => (a.b.repr (L (u (a.b i)))) i
  have left (x : Pair A) : f (.inl (x,false)) = (eigen A x).im := by
    unfold f
    rw [a.pull₁,map_sub,map_smul,map_smul,a.star₁,a.star₂]
    simp
  have right (x : Pair A) : f (.inl (x,true)) = (eigen A x).im := by
    unfold f
    rw [a.pull₂,map_add,map_smul,map_smul,a.star₁,a.star₂]
    simp
  have moved (i : Fin a.m) : f (.inr i) = 0 := by
    obtain ⟨t,ht,v,hv⟩ := a.moved i
    unfold f
    rw [hv,map_sum,Finsupp.finsetSum_apply]
    apply sum_eq_zero
    intro j hj
    have h : j ≠ i := by rintro rfl; exact ht hj
    simp [h]
  unfold signed
  rw [LinearMap.trace_eq_matrix_trace ℝ a.b]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  change (∑ i, f i) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,left,right,moved,sum_const_zero,add_zero,two_mul]

theorem signed_formula : Signed_Stmt := by
  intro V _ _ k A L u a
  rw [realTrace A L u a]
  unfold Pair
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma]
  have eq := congrArg (fun z : ℂ => 2 * z.im) (character (A i))
  simp only [Complex.im_sum,Complex.add_im,Complex.one_im,zero_add,mul_sum,
    rotation, ← Complex.ofReal_natCast,Complex.im_ofReal_mul] at eq
  rw [← eq]
  apply sum_congr rfl
  intro j _
  simp only [eigen, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem formula : Formula_Stmt := by
  intro n K E R B W _ _ _ _ _ _ _ _ _ s ℓ r T D F i V _ _ P L u g
  obtain ⟨h,A,⟨a⟩,e,angles⟩ := g
  let _ : ∀ j c b, Fintype (CentersOf (P.actions j c b)) :=
    fun j c b => Fintype.ofFinite _
  rw [signed_formula A L u a]
  trans ∑ p : Center P, Real.cot (Real.pi * turn P p)
  · apply Fintype.sum_equiv e
    intro p
    rw [angles]
  unfold Center
  rw [Fintype.sum_sigma]
  unfold total
  rw [← sum_coe_sort (returning D F i)]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_sigma,Fintype.sum_bool]
  rfl

end
end Frontier.RudolphEichler
