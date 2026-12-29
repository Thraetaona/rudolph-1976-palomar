module

public import Frontier.RudolphHandle4Grid.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Grid

open Frontier.RudolphPlaquette
variable {n p q : ℕ} {k : Type} [Field k]

theorem bij (co : p.Coprime q) : Function.Bijective (index n p q) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [Box]⟩
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  have he : (a.val + n * (q*b.val+p*c.val)) ≡ x.val+n*(q*y.val+p*z.val) [MOD n*(p*q)] :=
    congrArg Fin.val h
  have m := he.of_dvd (dvd_mul_right n (p*q))
  have ax : a = x := Fin.ext ((show a.val ≡ x.val [MOD n] by
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using m).eq_of_lt_of_lt a.isLt x.isLt)
  subst x
  have eq := Nat.ModEq.mul_left_cancel' (Nat.zero_lt_of_lt a.isLt).ne' (he.add_left_cancel' _)
  have mp := eq.of_dvd (dvd_mul_right p q)
  have mq := eq.of_dvd (dvd_mul_left q p)
  have b1 : q*b.val ≡ q*y.val [MOD p] := by
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using mp
  have c1 : p*c.val ≡ p*z.val [MOD q] := by
    simpa only [Nat.ModEq,Nat.mul_add_mod_self_left] using mq
  rw [Fin.ext ((b1.cancel_left_of_coprime co.gcd_eq_one).eq_of_lt_of_lt b.isLt y.isLt),
    Fin.ext ((c1.cancel_left_of_coprime co.symm.gcd_eq_one).eq_of_lt_of_lt c.isLt z.isLt)]

set_option maxHeartbeats 800000 in
theorem identify : Index_Stmt := by
  intro n p q co
  have iso : Function.Bijective (index n p q) := bij co
  refine ⟨iso,?_⟩
  intro hn hp hq k _ x
  have short : p + q < p * q := by
    nlinarith [Nat.mul_le_mul (show 1 ≤ p-1 by omega) (show 2 ≤ q-1 by omega)]
  have big : n*p + n*q < n*(p*q) := by rw [← Nat.mul_add]; exact Nat.mul_lt_mul_of_pos_left short hn
  have iff (b c : ℕ) (hb : b < p) (hc : c < q) (r : ℕ) (hr : r < n*(p*q))
      (h : n*(q*b+p*c) = r) :
      (index n p q x).val = r ↔ x.1.val = 0 ∧ x.2.1.val = b ∧ x.2.2.val = c := by
    let y : Box n p q := (⟨0,hn⟩,⟨b,hb⟩,⟨c,hc⟩)
    have he : (index n p q y).val = r := by
      simp only [index,y,offset,Nat.zero_add,h,Nat.mod_eq_of_lt hr]
    rw [← he,← Fin.ext_iff, iso.1.eq_iff, Prod.mk.injEq,Prod.mk.injEq]
    simp [Fin.ext_iff]
  unfold corners tile delta
  simp only [iff 0 0 (by omega) (by omega) 0 (by omega) (by ring),
      iff 0 1 (by omega) (by omega) (n*p) (by omega) (by ring),
      iff 1 0 (by omega) (by omega) (n*q) (by omega) (by ring),
      iff 1 1 (by omega) (by omega) (n*p+n*q) big (by ring)]
  by_cases a : x.1.val = 0
  · simp only [a, true_and, ite_true]
    by_cases b : x.2.1.val = 0
    · simp [b]
    · by_cases b' : x.2.1.val = 1
      · simp [b']; ring
      simp [b,b']
  simp [a]

theorem sumDelta (k : Type) [Field k] (hp : 2 ≤ p) :
    (∑ x ∈ Finset.range p, delta k x) = 0 := by
  unfold delta
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (by omega)),ite_eq_left (Finset.mem_range.mpr hp),sub_self]

theorem finalEntry (f g : ℕ → k) (hf : (∑ j ∈ Finset.range p, f j) = 0)
    (hg : (∑ j ∈ Finset.range p, g j) = 0)
    (e : ∀ i < p-1, f i = g i) (i : ℕ) (h : i < p) : f i = g i := by
  by_cases hi : i < p-1
  · exact e i hi
  have same := Finset.sum_congr (s₁ := Finset.range (p-1)) rfl
    (fun j hj => e j (Finset.mem_range.mp hj))
  rw [show p = i+1 by omega,Finset.sum_range_succ] at hf hg
  rw [show p-1 = i by omega] at same
  rw [same] at hf
  exact add_left_cancel (hf.trans hg.symm)

theorem complete : Complete_Stmt := by
  intro n p q k _ hp hq
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a _ c _
    by_cases ha : a = 0
    · simp only [tile,ha,ite_true,← Finset.sum_mul,sumDelta k hp,zero_mul]
    simp [tile,ha]
  · intro a _ b _
    by_cases ha : a = 0
    · simp only [tile,ha,ite_true,← Finset.mul_sum,sumDelta k (hp.trans hq.le),mul_zero]
    simp [tile,ha]
  intro f g hf hg e x
  refine finalEntry _ _ (hf.1 x.1 x.1.isLt x.2.2 x.2.2.isLt)
    (hg.1 x.1 x.1.isLt x.2.2 x.2.2.isLt) ?_ x.2.1 x.2.1.isLt
  intro b hb
  have bp : b < p := by omega
  exact finalEntry _ _ (hf.2 x.1 x.1.isLt b bp) (hg.2 x.1 x.1.isLt b bp)
    (fun c hc => e (x.1,⟨b,hb⟩,⟨c,hc⟩)) x.2.2 x.2.2.isLt

theorem size : Size_Stmt := by
  intro N S D num nz
  simp only [Crop,Ix,Fintype.card_sigma,Box,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [num.indices]
  have hp := (num.size i).1
  have hq := (num.size i).2
  have card := RudolphZRoots.size nz (show 0 < D.p i by omega) (show 0 < D.q i by omega)
    (num.coprime i) (num.divides i)
  generalize D.p i = p, D.q i = q, D.copies i = n at *
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  rw [Nat.succ_sub_one,Nat.succ_sub_one]
  linarith

end Frontier.RudolphHandle4Grid
end
