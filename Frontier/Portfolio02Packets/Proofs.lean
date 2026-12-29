module

public import Frontier.Portfolio02Packets.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.Portfolio02Packets

noncomputable section

open Finset Frontier.Review02Levine

variable (B : Pairing) {r : ℕ}

def reduction : ℚ →+ T where
  toFun x := ((x : ℝ) : T)
  map_zero' := by simp
  map_add' x y := by simp

def price (h : B.A → ℚ) : (B.A → ℤ) →+ ℚ where
  toFun z := ∑ a, z a • h a
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply, add_smul,sum_add_distrib]

theorem cardKills (a : B.A) : Nat.card B.A • B.b a a = 0 := by
  have hz : B.b 0 a = 0 := by simpa using (B.add 0 0 a).symm
  let b : B.A →+ T := ⟨⟨fun x => B.b x a, hz⟩,fun x y => B.add x y a⟩
  change Nat.card B.A • b a = 0
  rw [← map_nsmul, Nat.card_eq_fintype_card, card_nsmul_eq_zero,map_zero]

theorem existsLift : ∃ h, Lift B h := by
  have hh : ∀ a : B.A, ∃ x : ℚ, reduction x = B.b a a := by
    intro a
    obtain ⟨y,hy⟩ : ∃ y : ℝ, (y : T) = B.b a a := QuotientAddGroup.mk_surjective _
    have ha := cardKills B a
    rw [← hy, ← AddCircle.coe_nsmul] at ha
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).1 ha
    have h0 : (Nat.card B.A : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := B.A)).ne'
    simp only [zsmul_eq_mul,mul_one,nsmul_eq_mul] at hn
    refine ⟨n / (Nat.card B.A : ℚ), ?_⟩
    rw [← hy]
    apply congrArg (fun x : ℝ => (x : T))
    push_cast
    rw [div_eq_iff h0, hn, mul_comm]
  choose h hh using hh
  exact ⟨h,hh⟩

theorem valuePhase {h : B.A → ℚ} (hh : Lift B h) (z : B.A → ℤ) :
    reduction (price B h z) = phase B z := by
  change reduction (∑ a, z a • h a) = ∑ a, z a • B.b a a
  rw [map_sum]
  exact sum_congr rfl fun a _ => by rw [map_zsmul]; exact congrArg (z a • ·) (hh a)

theorem phaseBasis (a : B.A) : phase B (Pi.single a 1) = B.b a a := by
  change ∑ i : B.A, ((Pi.single a (1 : ℤ) : B.A → ℤ) i) • B.b i i = _
  simp [Pi.single_apply,ite_smul]

theorem priceBasis (h : B.A → ℚ) (a : B.A) : price B h (Pi.single a 1) = h a := by
  change ∑ i : B.A, ((Pi.single a (1 : ℤ) : B.A → ℤ) i) • h i = _
  simp [Pi.single_apply,ite_smul]

theorem valueRow (h : B.A → ℚ) (x : Fin r → B.A) :
    price B h (row B x) = ∑ i, h (x i) := by
  simp only [row, map_sum, priceBasis]

theorem phaseRow (L : AddSubgroup (Fin r → B.A)) (hL : SelfDual B L) (x : L) :
    phase B (row B x.val) = 0 := by
  simp only [row, map_sum, phaseBasis]
  exact (hL x.val).1 x.property x.val x.property

theorem phaseTally (L : AddSubgroup (Fin r → B.A)) [Fintype L] (hL : SelfDual B L)
    (w : L → ℤ) : phase B (tally B L w) = 0 := by
  change phase B (∑ x : L, w x • row B x.val) = 0
  simp only [map_sum, map_zsmul, phaseRow B L hL, smul_zero, sum_const_zero]

theorem rowRange (L : AddSubgroup (Fin r → B.A)) [Fintype L] (x : L) :
    row B x.val ∈ (tally B L).range := by
  classical
  refine ⟨Pi.single x 1, ?_⟩
  change ∑ y : L, (Pi.single x (1 : ℤ) : L → ℤ) y • row B y.val = _
  simp [Pi.single_apply,ite_smul]

/-- Project to a complement of the saturated lattice. This retains every
    additive phase vanishing on its saturation and kills all original rows. -/
theorem projectSaturation {V : Type} [AddCommGroup V] [Module.Finite ℤ V]
    (U : Submodule ℤ V) (q : V →+ T)
    (hq : ∀ z : V, ∀ m : ℕ, 0 < m → (m:ℤ) • z ∈ U → q z = 0) :
    ∃ P : V →ₗ[ℤ] V, (∀ z ∈ U, P z = 0) ∧ ∀ z, q (P z) = q z := by
  let T' := Submodule.torsion ℤ (V ⧸ U)
  let π := T'.mkQ.comp U.mkQ
  have hp : Function.Surjective π := T'.mkQ_surjective.comp U.mkQ_surjective
  let _ : Module.Free ℤ ((V ⧸ U) ⧸ T') := Module.free_of_finite_type_torsion_free'
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top_of_surjective π hp)
  refine ⟨s.comp π, ?_, ?_⟩
  · intro z hz
    have he : U.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero U).2 hz
    change s (T'.mkQ (U.mkQ z)) = 0
    rw [he,map_zero,map_zero]
  intro z
  let d := s (π z) - z
  have hd : π d = 0 := by
    rw [show d = s (π z) - z from rfl,map_sub,
      show π (s (π z)) = π z from LinearMap.congr_fun hs _,sub_self]
  have hu : U.mkQ d ∈ T' := (Submodule.Quotient.mk_eq_zero T').1 hd
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).1 hu
  have ha0 : (a:ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.property
  have hmem : (a:ℤ) • d ∈ U := by
    apply (Submodule.Quotient.mk_eq_zero U).1
    change U.mkQ ((a:ℤ) • d) = 0
    rw [map_smul]
    exact ha
  have hab : (((a:ℤ).natAbs):ℤ) • d ∈ U := by
    rw [Int.natCast_natAbs]
    rcases abs_choice (a:ℤ) with e|e
    · rwa [e]
    · rw [e,neg_smul]
      exact U.neg_mem hmem
  have eq := hq d _ (Int.natAbs_pos.mpr ha0) hab
  change q (s (π z) - z) = 0 at eq
  rw [map_sub,sub_eq_zero] at eq
  exact eq

theorem saturation : Saturation_Stmt := by
  intro B hc r hr L ft hL
  by_contra h
  push Not at h
  obtain ⟨P,hP,hpq⟩ := projectSaturation (tally B L).range (phase B) h
  obtain ⟨h0,lift⟩ := existsLift B
  let f := (price B h0).comp P.toAddMonoidHom
  let g := fun a : B.A => f (Pi.single a 1)
  have van : ∀ x : Fin r → B.A, x ∈ L → ∑ i, g (x i) = 0 := by
    intro x hx
    change ∑ i, f (Pi.single (x i) 1) = 0
    rw [← map_sum]
    change price B h0 (P (row B x)) = 0
    rw [hP _ (rowRange B L ⟨x,hx⟩),map_zero]
  have hz : g 0 = 0 := by
    have he := van 0 L.zero_mem
    simpa [nsmul_eq_mul,hr.ne'] using he
  have frac : ∀ a, reduction (g a) = B.b a a := by
    intro a
    change reduction (price B h0 (P (Pi.single a 1))) = _
    rw [valuePhase B lift, hpq, phaseBasis]
  let D : Data := { A := B.A, odd := B.odd, b := B.b, symm := B.symm,
                    add := B.add, nd := B.nd, h := g, hz := hz, frac := frac }
  exact noMultiple D hc r hr ⟨L,hL,van⟩

theorem phaseExponent (z : B.A → ℤ) :
    (Nat.card B.A : ℤ) • phase B z = 0 := by
  change (Nat.card B.A : ℤ) • (∑ a, z a • B.b a a) = 0
  rw [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [smul_comm, Nat.cast_smul_eq_nsmul, cardKills,smul_zero]

theorem tallyNonneg (L : AddSubgroup (Fin r → B.A)) [Fintype L] (w : L → ℤ)
    (hw : ∀ x, 0 ≤ w x) (a : B.A) : 0 ≤ tally B L w a := by
  change 0 ≤ (∑ x : L, w x • row B x.val) a
  rw [Finset.sum_apply]
  apply Finset.sum_nonneg
  intro x _
  rw [Pi.smul_apply, smul_eq_mul]
  apply mul_nonneg (hw x)
  rw [row, Finset.sum_apply]
  apply Finset.sum_nonneg
  intro i _
  simp only [Pi.single_apply]
  split <;> norm_num

theorem positivePacket : PositivePacket_Stmt := by
  intro B p e hp h4 he hc r hr L ft hL
  have hc4 : Nat.card B.A % 4 = 3 := hc ▸ threePower h4 he
  obtain ⟨z,m,hm,⟨w,hw⟩,hn⟩ := saturation B hc4 r hr L hL
  obtain ⟨k,u,hu,hmu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  let y := (u:ℤ) • z
  have hy : phase B y ≠ 0 := by
    intro h
    change phase B ((u : ℤ) • z) = 0 at h
    rw [map_zsmul] at h
    have hd := phaseExponent B z
    rw [hc] at hd
    obtain ⟨s,t,hst⟩ := ((hp.coprime_iff_not_dvd.mpr hu).pow_left e).isCoprime
    apply hn
    calc
      phase B z = (1 : ℤ) • phase B z := (one_smul ℤ _).symm
      _ = 0 := by rw [← hst,add_smul,mul_smul,mul_smul,hd,h,smul_zero,smul_zero,add_zero]
  let d := (p : ℤ)^k
  have hd : 0 < d := pow_pos (by exact_mod_cast hp.pos) k
  have hwy : tally B L w = d • y := by
    rw [hw,hmu,Nat.cast_mul,Nat.cast_pow,mul_smul]
  have hk : 0 < k := by
    by_contra! h
    have eq : d = 1 := by simp [d, Nat.eq_zero_of_le_zero h]
    rw [eq,one_smul] at hwy
    exact hy (hwy ▸ phaseTally B L hL w)
  let v := fun x : L => w x % d
  let b := fun x : L => w x / d
  have hv : ∀ x, 0 ≤ v x ∧ v x < d :=
    fun x => ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩
  have heq : v = w - d • b := by
    funext x
    exact Int.emod_def _ _
  have ht : tally B L v = d • (y - tally B L b) := by
    rw [heq,map_sub,map_smul,hwy,smul_sub]
  refine ⟨k,v,y - tally B L b,hk,hv,?_,ht,?_⟩
  · intro a
    have hg := tallyNonneg B L v (fun x => (hv x).1) a
    rw [ht,Pi.smul_apply,smul_eq_mul] at hg
    exact nonneg_of_mul_nonneg_right hg hd
  · rwa [map_sub,phaseTally B L hL,sub_zero]

theorem finitePrecision : FinitePrecision_Stmt := by
  intro B p r L ft k w z hpkt hp h hh
  obtain ⟨_,hw,_,ht,hz⟩ := hpkt
  by_contra hbad
  push Not at hbad
  have aux : ∀ x : L, ∃ n : ℤ,
      (w x) • (∑ i, h (x.val i)) = (p : ℚ)^k * (n : ℚ) := by
    intro x
    rcases (hw x).1.eq_or_lt with hw0|hwpos
    · exact ⟨0, by simp [← hw0]⟩
    · obtain ⟨n,hn⟩ := hbad x hwpos
      refine ⟨w x * n,?_⟩
      rw [zsmul_eq_mul,hn,Int.cast_mul]
      ring
  choose n hn using aux
  have eq : price B h (tally B L w) = (p:ℚ)^k * (↑(∑ x, n x : ℤ) : ℚ) := by
    change price B h (∑ x : L, w x • row B x.val) = _
    simp only [map_sum,map_zsmul,valueRow,Int.cast_sum,Finset.mul_sum]
    exact sum_congr rfl fun x _ => hn x
  rw [ht,map_zsmul,zsmul_eq_mul,Int.cast_pow,Int.cast_natCast] at eq
  have hnz : (p : ℚ)^k ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  have ev := mul_left_cancel₀ hnz eq
  apply hz
  rw [← valuePhase B hh,ev]
  change (((↑(∑ x, n x : ℤ) : ℚ) : ℝ) : T) = 0
  apply (AddCircle.coe_eq_zero_iff (1:ℝ)).2
  exact ⟨∑ x, n x, by simp [zsmul_eq_mul]⟩

theorem fourCopies : FourCopies_Stmt := by
  refine ⟨twist.2,?_⟩
  intro V hv B hc L ft hL
  obtain ⟨k,w,z,h⟩ := positivePacket B 3 _ (by decide) (by decide) (val_five hv) hc
    4 (by decide) L hL
  exact ⟨k,w,z,h,finitePrecision B 3 4 L k w z h (by decide)⟩

end

end Frontier.Portfolio02Packets
