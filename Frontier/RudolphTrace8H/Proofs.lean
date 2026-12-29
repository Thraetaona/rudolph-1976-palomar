module

public import Frontier.RudolphTrace8H.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical
namespace Frontier.RudolphTrace8H
open Complex Finset
open scoped Real ComplexConjugate
open Frontier.RudolphTrace8G


lemma bound {n : ℕ} (p : 0 < n) (k : ℕ) : 0 ≤ slope n k ∧ slope n k < 1 := by
  unfold slope
  have hn : (0:ℝ) < n := by exact_mod_cast p
  exact ⟨by positivity,(div_lt_one hn).mpr (by exact_mod_cast Nat.mod_lt k p)⟩

lemma zero {n : ℕ} (p : 0 < n) (k : ℕ) : slope n k = 0 ↔ k%n = 0 := by
  have pn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
  simp [slope,pn]

lemma phase {n : ℕ} (p : 0 < n) (k : ℕ) :
    root n ^ k = arc (slope n k) * arc (slope n k) := by
  unfold slope
  rw [← period p k,root_arc]

lemma conjArc (x) : conj (arc x) = (arc x)⁻¹ := by
  rw [← arc_neg]
  unfold arc
  rw [← Complex.exp_conj,mul_neg,ofReal_neg,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,neg_mul]

lemma geo {n k j : ℕ} (p : 0 < n) (hk : k%n ≠ 0) :
    (∑ r ∈ range (j+1), (root n ^ k)^r) =
      arc (slope n (k*j)) * (↑(Real.sin (π * (slope n k + slope n (k*j)))) : ℂ) /
        ↑(Real.sin (π * slope n k)) := by
  let x := slope n k
  let y := slope n (k*j)
  have pn : (Real.sin (π*x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (positive
    (lt_of_le_of_ne (bound p k).1 (Ne.symm (mt (zero p k).mp hk))) (bound p k).2).ne'
  have ne : root n ^ k ≠ 1 := fun h => hk (Nat.mod_eq_zero_of_dvd
    (((prim p).pow_eq_one_iff_dvd _).mp h))
  rw [geom_sum_eq ne]
  apply (div_eq_div_iff (sub_ne_zero.mpr ne) pn).mpr
  have a : (root n ^ k)^(j+1) = arc (x+y) * arc (x+y) := by
    rw [pow_succ',← pow_mul,phase p k,phase p (k*j),arc_plus]
    unfold x y
    ring
  rw [a,dif,phase p k,dif,arc_plus]
  unfold x y
  ring

theorem diagonal : Diagonal_Stmt := by
  intro n p k j z
  by_cases hk : k%n = 0
  · have h : z = 1 := ((prim p).pow_eq_one_iff_dvd _).mpr (Nat.dvd_of_mod_eq_zero hk)
    simp [h,amplitude,(zero p k).mpr hk]
  unfold z
  rw [geo p hk,map_div₀,map_mul,conjArc,Complex.conj_ofReal,Complex.conj_ofReal,
    ← pow_mul,phase p (k*j),← neg_sub,dif,amplitude]
  push_cast
  have ne := arc_ne (slope n (k*j))
  simp only [div_eq_mul_inv]
  field_simp

lemma posneg {x y : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    let a := 2 * Real.sin (π*y) * Real.sin (π*(x+y)) / Real.sin (π*x)
    (x+y < 1 → 0 < a) ∧ (x+y = 1 → a = 0) ∧ (1 < x+y → a < 0) := by
  intro a
  have y0 := positive hy.1 hy.2
  have x0 := positive hx.1 hx.2
  refine ⟨fun h => div_pos (mul_pos (by positivity) (positive (add_pos hx.1 hy.1) h)) x0,?_,?_⟩
  · intro h
    simp [a,h]
  intro h
  apply div_neg_of_neg_of_pos _ x0
  apply mul_neg_of_pos_of_neg (by positivity)
  rw [show π*(x+y) = π*(x+y-1) + π by ring, Real.sin_add_pi]
  exact neg_neg_of_pos (positive (by linarith) (by linarith [hx.2,hy.2]))

lemma wrap {n : ℕ} (p : 0 < n) (k j : ℕ) :
    slope n (k*(j+1)) =
      if k%n + (k*j)%n < n then slope n k + slope n (k*j)
      else slope n k + slope n (k*j) - 1 := by
  have m := Nat.mod_lt k p
  have h := Nat.mod_lt (k*j) p
  have pn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
  unfold slope
  rw [Nat.mul_succ,add_comm (k*j),Nat.add_mod]
  split
  next l =>
    rw [Nat.mod_eq_of_lt l,Nat.cast_add,add_div]
  next l =>
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ k%n + (k*j)%n),
      Nat.mod_eq_of_lt (by omega : k%n + (k*j)%n - n < n),Nat.cast_sub (by omega),
      Nat.cast_add,sub_div,add_div,div_self pn]

theorem sense : Sense_Stmt := by
  intro n p k j b c
  have a := wrap p k j
  have bn : (n:ℝ) > 0 := by exact_mod_cast p
  have hl : k%n + (k*j)%n < n ↔ slope n k + slope n (k*j) < 1 := by
    rw [slope,slope,← add_div,div_lt_one bn,← Nat.cast_add]
    exact_mod_cast Iff.rfl
  simp only [hl] at a
  have saw' (i : ℕ) : saw n i = if slope n i = 0 then 0 else 1-2*slope n i := by
    simp only [saw,zero p]
  have x := bound p k
  have y := bound p (k*j)
  unfold b c bend amplitude
  rw [saw',saw',saw',a]
  by_cases xz : slope n k = 0
  · left
    simp [xz,y.2]
  by_cases yz : slope n (k*j) = 0
  · left
    simp [yz,x.2]
  rw [ite_eq_right xz,ite_eq_right yz]
  have x0 : 0 < slope n k := lt_of_le_of_ne x.1 (Ne.symm xz)
  have y0 : 0 < slope n (k*j) := lt_of_le_of_ne y.1 (Ne.symm yz)
  have aux := posneg ⟨x0,x.2⟩ ⟨y0,y.2⟩
  rcases lt_trichotomy (slope n k+slope n (k*j)) 1 with l|e|r
  · rw [ite_eq_left l,ite_eq_right (add_pos x0 y0).ne']
    exact Or.inr (Or.inl ⟨by ring,aux.1 l⟩)
  · rw [ite_eq_right (not_lt.mpr e.ge),e,sub_self,ite_eq_left rfl]
    left
    constructor
    · linarith
    simp
  rw [ite_eq_right (not_lt.mpr r.le),ite_eq_right (sub_pos.mpr r).ne']
  exact Or.inr (Or.inr ⟨by ring,aux.2.2 r⟩)

end Frontier.RudolphTrace8H
end
