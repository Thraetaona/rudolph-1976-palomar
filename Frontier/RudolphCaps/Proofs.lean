module

public import Frontier.RudolphCaps.Statements
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps

theorem fixed_centers : Centers_Stmt := by
  intro k E W _ _ _ _ _ T a f s hs period
  let u := centers T a f
  let y (n : ℕ) := (u^[n] (0,0)).1
  have step (n : ℕ) : y (n+1) = T (y n) + a := by
    unfold y
    rw [Function.iterate_succ_apply']
    rfl
  let z (n : ℕ) := ∑ i ∈ Finset.range n, y i
  have sum (m : ℕ) : T (z m) + m • a = z m + y m := by
    induction m with
    | zero =>
      have e : y 0 = 0 := rfl
      simp [e,z]
    | succ m ih =>
      have e : z (m+1) = z m + y m := Finset.sum_range_succ y m
      rw [e,step,map_add,succ_nsmul,← ih]
      abel
  have ends : y s = 0 := congrArg Prod.fst (period (0,0))
  have avg := sum s
  rw [ends,add_zero,← Nat.cast_smul_eq_nsmul k] at avg
  let x₀ := (s:k)⁻¹ • z s
  have fixed : T x₀ + a = x₀ := by
    have eqn := congrArg (fun x => (s:k)⁻¹ • x) avg
    simp only [smul_add,smul_smul,inv_mul_cancel₀ hs,one_smul] at eqn
    simpa only [x₀,map_smul] using eqn
  have noDrift (x : E) (hx : T x + a = x) : f x = 0 := by
    have iterate (n : ℕ) : u^[n] (x,0) = (x,n • f x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply',ih]
        simp only [u,centers,hx,succ_nsmul]
    have hz : s • f x = 0 := congrArg Prod.snd ((iterate s).symm.trans (period (x,0)))
    rw [← Nat.cast_smul_eq_nsmul k] at hz
    have e := congrArg (fun w => (s:k)⁻¹ • w) hz
    simpa only [smul_smul,inv_mul_cancel₀ hs,one_smul,smul_zero] using e
  have minus (p : Fixed u) : T (p.val.1 - x₀) = p.val.1 - x₀ := by
    have h : T p.val.1 + a = p.val.1 := congrArg Prod.fst p.property
    rw [map_sub,← sub_eq_iff_eq_add.mpr h.symm,← sub_eq_iff_eq_add.mpr fixed.symm]
    abel
  have plus (q : Fixed T × W) : u (q.1.val + x₀,q.2) = (q.1.val + x₀,q.2) := by
    have h : T (q.1.val + x₀) + a = q.1.val + x₀ := by
      rw [map_add,q.1.property,add_assoc,fixed]
    simp only [u,centers,h,noDrift _ h,add_zero]
  let e : Fixed u ≃ (Fixed T × W) :=
    { toFun := fun p => (⟨p.val.1 - x₀,minus p⟩,p.val.2)
      invFun := fun q => ⟨(q.1.val + x₀,q.2),plus q⟩
      left_inv := by intro p; apply Subtype.ext; simp
      right_inv := by intro q; ext <;> simp }
  exact ⟨noDrift,⟨e⟩,(Nat.card_congr e).trans (Nat.card_prod _ _)⟩

end Frontier.RudolphCaps
