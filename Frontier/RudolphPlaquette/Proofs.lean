module

public import Frontier.RudolphPlaquette.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPlaquette
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

theorem forward : Forward_Stmt := by
  intro k _ d w v nz root per
  let f (j : ℕ) := w⁻¹ ^ j * v j
  have even : f d = f 0 := by simp [f, inv_pow, root, per]
  have roll : ∑ j ∈ Finset.range d, f (j+1) = ∑ j ∈ Finset.range d, f j := by
    apply add_right_cancel (b := f 0)
    rw [← Finset.sum_range_succ', ← even, ← Finset.sum_range_succ]
  calc
    _ = w * ∑ j ∈ Finset.range d, f (j+1) := by
      unfold coeff
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]
      rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]
    _ = _ := congrArg (w * ·) roll

theorem rectangle {k : Type} [Field k] {d a b : ℕ} (w : k) (bound : a+b < d) :
    coeff d w (corners k a b) = (1 - w⁻¹ ^ a) * (1 - w⁻¹ ^ b) := by
  have nz : 0 < d := by omega
  have ha : a < d := by omega
  have hb : b < d := by omega
  simp only [coeff,corners,mul_add,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_range,nz,ha,hb,bound,ite_true,pow_zero,pow_add]
  ring

theorem selected : Corners_Stmt := by
  intro k _ S n p q z hz hS hn hp hq div a ha
  simp only [exps,Finset.mem_image,Finset.mem_sdiff,multiples,Finset.mem_union,
    Finset.mem_filter,Finset.mem_range] at ha
  obtain ⟨j,⟨hj,miss⟩,rfl⟩ := ha
  intro w
  let u := z ^ (S / (n * (p*q)))
  have hu : orderOf u = n * (p*q) := by
    simpa only [hz] using orderOf_pow_orderOf_div (by rwa [hz] : orderOf z ≠ 0)
      (show n*(p*q) ∣ orderOf z by rwa [hz])
  have hw : w = u ^ j := pow_mul _ _ _
  have root : w^(n*(p*q)) = 1 := by
    rw [hw, ← pow_mul, mul_comm, pow_mul, ← hu, pow_orderOf_eq_one, one_pow]
  have pos := Nat.mul_pos hn (Nat.mul_pos (by omega : 0 < p) (by omega : 0 < q))
  have avoid {c e : ℕ} (hc : 0 < c) (eq : p*q = c*e) (ne : ¬e ∣ j) :
      1 - w⁻¹^(n*c) ≠ 0 := by
    rw [sub_ne_zero,ne_comm,inv_pow,Ne,inv_eq_one,hw,← pow_mul,
      ← orderOf_dvd_iff_pow_eq_one,hu,eq,← Nat.mul_assoc,Nat.mul_comm j]
    exact fun he => ne (Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hn hc) he)
  have bound : n*p + n*q < n*(p*q) := by
    rw [← Nat.mul_add]
    apply Nat.mul_lt_mul_of_pos_left _ hn
    nlinarith
  refine ⟨?_,root,?_⟩
  · intro e
    rw [e,zero_pow pos.ne'] at root
    exact zero_ne_one root
  · rw [rectangle w bound]
    exact mul_ne_zero (avoid (by omega) rfl (fun h => miss (.inr ⟨hj,h⟩)))
      (avoid (by omega) (Nat.mul_comm _ _) (fun h => miss (.inl ⟨hj,h⟩)))

theorem reach : Reach_Stmt := by
  intro k _ ι J _ node lam P names step test
  have isolate (i : ι) (s : Finset ι) :
      ∃ z ∈ P, z i ≠ 0 ∧ ∀ j, (node i ≠ node j ∨ j ∈ s ∧ i ≠ j) → z j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨z,h,nz,out⟩ := test i
      exact ⟨z,h,nz,fun j hj => out _ (by simpa using hj)⟩
    | @insert a s _ ih =>
      obtain ⟨z,h,nz,out⟩ := ih
      by_cases ha : lam i = lam a
      · refine ⟨z,h,nz,fun j hj => out j ?_⟩
        rcases hj with hj|⟨hj,ne⟩
        · exact .inl hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact .inl fun e => ne (names i _ e ha)
        · exact .inr ⟨hj,ne⟩
      refine ⟨_,P.sub_mem (step z h) (P.smul_mem (lam a) h),?_,?_⟩
      · change lam i * z i - lam a * z i ≠ 0
        rw [← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr ha) nz
      intro j hj
      change lam j * z j - lam a * z j = 0
      by_cases e : j = a
      · rw [e,sub_self]
      have f : z j = 0 := out j (by simpa [Finset.mem_insert,e] using hj)
      rw [f,mul_zero,mul_zero,sub_zero]
  apply Submodule.eq_top_iff'.mpr
  intro x
  rw [← Finset.univ_sum_single x]
  apply P.sum_mem
  intro i _
  obtain ⟨z,h,nz,out⟩ := isolate i Finset.univ
  have eq : Pi.single i (x i) = (x i / z i) • z := by
    funext j
    rw [Pi.single_apply,Pi.smul_apply,smul_eq_mul]
    split
    · next h => rw [h,div_mul_cancel₀ _ nz]
    · next h => rw [out j (.inr ⟨Finset.mem_univ _,Ne.symm h⟩),mul_zero]
  rw [eq]
  exact P.smul_mem _ h

end
end Frontier.RudolphPlaquette
