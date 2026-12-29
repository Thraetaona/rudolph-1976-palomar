module

public import Frontier.RudolphZSurface.Statements
public import Frontier.RudolphZEnds.Proofs
public import Frontier.RudolphZRoots.Proofs
public import Frontier.RudolphXTurn.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphZSurface
open Frontier.RudolphTowers Frontier.RudolphTrace Frontier.RudolphWinding
  Frontier.RudolphReduction Frontier.RudolphXPage Frontier.RudolphYLine
  Frontier.RudolphZRoots Frontier.RudolphZEnds Frontier.RudolphXHodge
  Frontier.RudolphXTurn Frontier.RudolphCaps

noncomputable section
open scoped Classical

theorem local_angle : Frontier.RudolphZSurface.Local_Stmt := by
  intro l S s r u a θ he hd hc ha h
  have e := rotation l S s r (a : Turn) ((θ-u:ℝ) : Turn) he hd hc ha h.1 h.2
  have eq : ((θ-u-a:ℝ) : Turn) = 0 := by rw [AddCircle.coe_sub,e,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp eq
  rw [zsmul_eq_mul,mul_one] at hn
  have hθ : Real.pi * θ = Real.pi * (u+a) + (n:ℝ) * Real.pi := by rw [hn]; ring
  rw [hθ,Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin,
    Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi,mul_div_mul_left]
  exact zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

private theorem fraction {S b : ℕ} (hb : b ≠ 0) (hd : b ∣ S) (a : ℤ) :
    S • ((turns (a,b)) : Turn) = 0 := by
  obtain ⟨m,rfl⟩ := hd
  rw [← AddCircle.coe_nsmul]
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨(m:ℤ)*a,?_⟩
  rw [nsmul_eq_mul,zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_one]
  change (m:ℝ)*a = (b:ℝ)*m*((a:ℝ)/b)
  have h : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  field_simp

theorem endpoint : Endpoint_Stmt := by
  intro m B S H j
  constructor
  · rcases H.step j with ⟨_,h⟩ | ⟨i,_,_,_,h,_⟩
    · rw [h]
      exact fraction one_ne_zero (one_dvd _) 0
    · rw [h]
      have hi := H.size i
      apply fraction (by omega)
      exact dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _)) (H.divides i)
  · obtain ⟨p,q⟩ := H.size j
    unfold Forest.outgoing
    apply fraction (Nat.mul_ne_zero (by omega) (by omega))
    exact dvd_trans (dvd_mul_left _ _) (H.divides j)

variable {n : ℕ} {K E R A W : Type} [Field K] [AddCommGroup E] [Module K E]
  [Field R] [AddCommGroup A] [Module R A] [AddCommGroup W]
  [Finite A] [Finite W] {s : ℕ} {T : A →ₗ[R] A}

private theorem at_fixed (O : Orbit T W s) (θ : CentersOf O → ℝ)
    (q : ℝ) (e : ∀ x, Real.cot (Real.pi * θ x) = q) : atCenters O θ = number O * q := by
  let _ := Fintype.ofFinite (CentersOf O)
  unfold atCenters number
  change (∑ p : CentersOf O, Real.cot (Real.pi * θ p)) = (Nat.card (CentersOf O) : ℝ) * q
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

theorem sum_angles {D : Forest n} {F : (Fin n → K) →ₗ[K] E} {i : Fin n} {l r S : ℕ}
    (H : Numeric D S) (he : (l : ZMod S) = -1) (hd : S ∣ s) (hc : l.Coprime s)
    (P : Points D F i l s r T W) :
    total D F P = contributions D F i l P.actions := by
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro c _
  obtain ⟨ha,hb⟩ := endpoint D S H j
  have hn : S • ((-(turns (D.outgoing j)) : ℝ) : Turn) = 0 := by
    rw [AddCircle.coe_neg,smul_neg,hb,neg_zero]
  have left := fun p => local_angle _ _ _ _ _ _ _ he hd hc ha (P.parent j hj c p)
  have right := fun p => local_angle _ _ _ _ _ _ _ he hd hc hn (P.child j hj c p)
  rw [at_fixed _ _ _ left,at_fixed _ _ _ right, ← neg_add, mul_neg]
  rw [Real.cot_eq_cos_div_sin (-(Real.pi*_)), Real.sin_neg, Real.cos_neg,
    div_neg, ← Real.cot_eq_cos_div_sin, mul_neg, ← sub_eq_add_neg]

theorem surface : Surface_Stmt := by
  intro S hS
  obtain ⟨l,p,hl,he,z,hz,h⟩ := obstruction S hS
  refine ⟨l,p,hl,he,z,hz,?_⟩
  intro m D H
  obtain ⟨rev,inside,recip,conj,main⟩ := h D H
  refine ⟨rev,inside,recip,conj,?_⟩
  intro k X Y M N I Z L C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q ω f δ hex st nd fix stab sym spl blocks
  have seq := (duality Q ω f δ hex st).1
  rcases main ω f (pairing Q) δ seq nd fix stab sym spl blocks with ok | ⟨i,hi,bad⟩
  · exact Or.inl ok
  refine Or.inr ⟨i,hi,?_⟩
  intro R A W _ _ _ _ _ _ _ s r T P hs hd hc E B Y' A' _ _ _ _ _ _ _ _ _ _ b J U hnd c cut
  rw [sum_angles H he hd hc P]
  exact bad l hl s T P.actions hs b J U hnd c cut

end
end Frontier.RudolphZSurface
