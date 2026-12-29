module

public import Frontier.RudolphTrace8Rims.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical
namespace Frontier.RudolphTrace8Rims
open Frontier.RudolphTrace8G Frontier.RudolphTrace8Permutation Finset
open scoped Real
variable {ι : Type} [Fintype ι]


open Frontier.RudolphTrace8K Frontier.RudolphTrace8F Frontier.RudolphTrace8E
open Module

def tallyAt (A u : Equiv.Perm ι) (n : ℕ) :=
  (n:ℝ)⁻¹ * ∑ r ∈ range n, kernel n r *
    ((∑ i : ι, if u i = i then (1:ℝ) else 0) -
      (∑ i : ι, if (A^r * u) i = i then (1:ℝ) else 0))

lemma read (u : Equiv.Perm ι) (a : central u) (n : ℕ) :
    moment (system u) a n = tallyAt a.val u n := by
  unfold moment RudolphTrace8J.fourierOp
  rw [smul_mul_assoc,Finset.sum_mul,map_smul,map_sum,smul_eq_mul]
  unfold tallyAt
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [smul_mul_assoc,map_smul,smul_eq_mul,sub_mul,one_mul,map_sub]
  change _ * (LinearMap.trace ℝ _ (action u).toLinearMap -
    LinearMap.trace ℝ _ ((action a.val ^ r).toLinearMap * (action u).toLinearMap)) = _
  rw [← map_pow]
  have eq : (action (a.val ^ r)).toLinearMap * (action u).toLinearMap =
      (action (a.val^r * u)).toLinearMap := by rw [map_mul];rfl
  rw [eq,RudolphTrace8Permutation.count,RudolphTrace8Permutation.count]

lemma independence (A u : Equiv.Perm ι) (com : Commute A u) (n d : ℕ)
    (p : 0 < n) (q : 0 < d) (x : A^n = 1) (y : A^d = 1) :
    tallyAt A u n = tallyAt A u d := by
  let a : central u := ⟨A,com⟩
  have w (t : ℕ) (e : A^t = 1) : a ^ t = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact e
  obtain ⟨M⟩ := graph (system u)
  have r (t : ℕ) (h : 0 < t) (e : A^t = 1) :
      RudolphTrace8E.mean M.R a t = tallyAt A u t := by
    rw [← show tallyAt a.val u t = tallyAt A u t from rfl,← read,
      ← moment_eq _ (fun v hv => RudolphTrace8Permutation.positive v hv) _ _ h (w t e)]
    unfold RudolphTrace8E.mean localTerm
    simp only [(RudolphTrace8F.power M _ _).2]
  have h₁ := RudolphTrace8E.powers M.R a 1 n 1 n p Nat.one_pos p (w _ x) (one_pow _)
    (by rw [mul_one,w _ x])
  have h₂ := RudolphTrace8E.powers M.R a 1 d 1 n q Nat.one_pos p (w _ y) (one_pow _)
    (by rw [mul_one,w _ x])
  rw [← r n p x,← r d q y]
  linarith

open Fin.NatCast in
lemma refineLap {d n : ℕ} (k : ℕ) (p : 0 < n) (q : 0 < d) (m : d ∣ n) :
    lap n d k = lap d d k := by
  let _ : NeZero d := ⟨q.ne'⟩
  let A : Equiv.Perm (Fin d) := Equiv.addRight 1
  have shift (r : ℕ) (i : Fin d) : (A^r) i = i + (r : Fin d) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,ih]
      change i + (r : Fin d) + 1 = _
      rw [add_assoc,Nat.cast_add,Nat.cast_one]
  have returns (r : ℕ) (i : Fin d) : (A^r) i = i ↔ d ∣ r := by
    rw [shift,add_eq_left,Fin.natCast_eq_zero]
  have ord (r : ℕ) (h : d ∣ r) : A^r = 1 :=
    Equiv.ext fun i => (returns r i).mpr h
  have eq (t : ℕ) : tallyAt A (A^k) t = d * lap t d k := by
    unfold tallyAt lap
    rw [mul_left_comm (d:ℝ)]
    congr 1
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    rw [← pow_add]
    simp only [returns,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have h := independence A (A^k) ((Commute.refl A).pow_right k) n d p q (ord _ m) (ord _ (dvd_refl _))
  rw [eq,eq] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.ne') h

lemma kernelOpposite {d k : ℕ} (h : k < d) :
    kernel d (d-k) = -kernel d k := by
  have ne : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold kernel
  rw [Nat.cast_sub h.le,sub_div,div_self ne,mul_sub,mul_one,Real.cot_eq_cos_div_sin,
    Real.cot_eq_cos_div_sin,Real.cos_pi_sub,Real.sin_pi_sub,neg_div]

theorem lap_eq : Lap_Stmt := by
  intro n d k p m l
  rw [refineLap k p (by omega) m]
  by_cases z : k = 0
  · subst k
    have e (r : ℕ) (h : r ∈ range d) : kernel d r *
        ((if d ∣ 0 then (1:ℝ) else 0) - (if d ∣ r+0 then (1:ℝ) else 0)) = kernel d r := by
      by_cases u : r = 0
      · simp [u,kernel,Real.cot_eq_cos_div_sin]
      simp [Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero u) (mem_range.mp h)]
    have opp : (∑ r ∈ range d, kernel d r) = -(∑ r ∈ range d, kernel d r) := by
      rw [← sum_neg_distrib]
      apply sum_bij (fun r _ => if r = 0 then 0 else d-r)
      · intro r hr
        have := mem_range.mp hr
        rw [mem_range]
        split <;> omega
      · intro i hi j hj
        have := mem_range.mp hi
        have := mem_range.mp hj
        split <;> split <;> omega
      · intro i hi
        have := mem_range.mp hi
        by_cases h : i = 0
        · exact ⟨0,mem_range.mpr l,by simp [h]⟩
        exact ⟨d-i,mem_range.mpr (by omega),by rw [ite_eq_right (by omega : d-i ≠ 0)]; omega⟩
      intro i hi
      split
      next h => simp [h,kernel,Real.cot_eq_cos_div_sin]
      rw [kernelOpposite (mem_range.mp hi),neg_neg]
    have s0 : (∑ r ∈ range d, kernel d r) = 0 := by linarith
    rw [lap,sum_congr rfl e,s0,mul_zero]
    simp [kernel,Real.cot_eq_cos_div_sin]
  have nz := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero z) l
  unfold lap
  rw [sum_eq_single_of_mem (d-k) (mem_range.mpr (by omega))]
  · rw [ite_eq_right nz, Nat.sub_add_cancel l.le, ite_eq_left (dvd_refl _),
      kernelOpposite l]
    ring
  intro r hr ne
  have h := mem_range.mp hr
  have nd : ¬ d ∣ r+k := by
    intro bad
    have low := Nat.le_of_dvd (by omega : 0 < r+k) bad
    have high := Nat.le_of_dvd (show 0 < r+k-d by omega)
      (Nat.dvd_sub bad (dvd_refl d))
    omega
  simp [nd,nz]

theorem fixed : Fixed_Stmt := by
  intro ι _ A u Q _ rim k lt rot period cover
  let n := orderOf A
  let f := fun (x : ι) =>
    (n:ℝ)⁻¹ * ∑ r ∈ range n, kernel n r *
      ((if u x = x then (1:ℝ) else 0) - (if (A^r * u) x = x then (1:ℝ) else 0))
  have ord : A^n = 1 := pow_orderOf_eq_one A
  have h : value A u = ∑ x, f x := by
    change tallyAt A u n = ∑ x, f x
    unfold tallyAt f
    rw [← Finset.mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun r _ => by rw [← Finset.mul_sum,sum_sub_distrib]
  have val (x : ι) (q : Q) (hx : x ∈ rim q) :
      f x = kernel (rim q).card (k q) / (rim q).card := by
    have dvd := (period q x hx n).mp (by rw [ord];rfl)
    rw [← lap_eq n _ _ (orderOf_pos A) dvd (lt q)]
    unfold f lap
    congr 1
    apply sum_congr rfl
    intro r _
    have e : (A^r * u) x = (A^(r+k q)) x := by rw [Equiv.Perm.mul_apply,rot q x hx,pow_add];rfl
    simp only [e,rot q x hx,period q x hx]
  have scan (x : ι) :
      f x = ∑ q, if x ∈ rim q then kernel (rim q).card (k q) / (rim q).card else 0 := by
    by_cases stay : ∃ i : ℕ, u x = (A^i) x
    · obtain ⟨q,hx,only⟩ := cover x stay
      rw [sum_eq_single q,ite_eq_left hx,val x q hx]
      · exact fun p _ ne => ite_eq_right fun h' => ne (only p h')
      simp
    have none (q) : x ∉ rim q := fun hx => stay ⟨k q,rot q x hx⟩
    have ne : u x ≠ x := fun e => stay ⟨0,by rw [pow_zero];exact e⟩
    have move (r) (hr : r ∈ range n) : (A^r * u) x ≠ x := by
      intro eq
      apply stay
      refine ⟨n-r,?_⟩
      have e := congrArg (⇑(A^(n-r))) eq
      rw [← Equiv.Perm.mul_apply,← mul_assoc,← pow_add,Nat.sub_add_cancel (mem_range.mp hr).le,
        ord,one_mul] at e
      exact e
    simp only [ite_eq_right (none _),sum_const_zero]
    unfold f
    rw [sum_eq_zero (fun r hr => by rw [ite_eq_right ne,ite_eq_right (move r hr),sub_zero,mul_zero]),mul_zero]
  rw [h]
  simp_rw [scan]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter,show (Finset.univ.filter (fun x => x ∈ rim q)) = rim q by ext; simp,sum_const,nsmul_eq_mul]
  have pos : ((rim q).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.zero_le _).trans_lt (lt q)).ne'
  change _ = kernel _ _
  field_simp

end Frontier.RudolphTrace8Rims
end
