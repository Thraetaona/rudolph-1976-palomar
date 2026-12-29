module

public import Frontier.Review07LensCobordism.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1200000

noncomputable section
open Matrix

namespace Frontier.Review07LensCobordism

variable {B G : Type} [AddCommGroup B] [AddCommGroup G]

/-! ## Prime-power extension

Descend to a finite quotient of the target. Finite Pontryagin duality
identifies the obstruction to lifting a character through a restriction
map with an element of the kernel. The quotient exponent is allowed to
grow by the entire p-part of the index.
-/

private theorem extendFinite [Finite G] (i : B →+ G)
    (χ : AddChar B ℂ) (hk : ∀ b, i b = 0 → χ b = 1) :
    ∃ ψ : AddChar G ℂ, ∀ b, ψ (i b) = χ b := by
  classical
  choose s hs using i.rangeRestrict_surjective
  have eq (a b : B) (e : i a = i b) : χ a = χ b := by
    have h := hk (a - b) (by rw [map_sub, e, sub_self])
    calc
      χ a = χ ((a - b) + b) := by rw [sub_add_cancel]
      _ = χ b := by rw [AddChar.map_add_eq_mul, h, one_mul]
  have h (x : i.range) : i (s x) = x.1 := congrArg Subtype.val (hs x)
  let c : AddChar i.range ℂ := ⟨χ ∘ s, hk _ (h 0), fun x y =>
    (eq (s (x + y)) (s x + s y) (by rw [h, map_add, h, h]; rfl)).trans
      (χ.map_add_eq_mul _ _)⟩
  let f : AddChar G ℂ →+ AddChar i.range ℂ :=
    AddMonoidHom.mk' (fun ψ => ψ.compAddMonoidHom i.range.subtype) (fun _ _ => rfl)
  have hc : c ∈ f.range := by
    apply (QuotientAddGroup.eq_zero_iff c).mp
    apply AddChar.forall_apply_eq_zero.mp
    intro δ
    let d := δ.compAddMonoidHom (QuotientAddGroup.mk' f.range)
    obtain ⟨x, hx⟩ := AddChar.doubleDualEquiv.surjective d
    have hz : x.val = 0 := by
      apply AddChar.forall_apply_eq_zero.mp
      intro ψ
      have hψ : ((f ψ : AddChar i.range ℂ) : AddChar i.range ℂ ⧸ f.range) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨ψ, rfl⟩
      change (AddChar.doubleDualEquiv x) (f ψ) = 1
      rw [hx]
      change δ ((f ψ : AddChar i.range ℂ) : AddChar i.range ℂ ⧸ f.range) = 1
      rw [hψ, AddChar.map_zero_eq_one]
    have x0 : x = 0 := Subtype.ext hz
    change d c = 1
    rw [← hx, x0, map_zero, AddChar.zero_apply]
  obtain ⟨ψ, hψ⟩ := hc
  refine ⟨ψ, fun b => ?_⟩
  change f ψ (i.rangeRestrict b) = χ b
  rw [hψ]
  exact eq _ _ (h _)

theorem extend : Extend_Stmt := by
  intro B G _ _ _ p hp i hi χ hχ hk
  obtain ⟨k, hχ⟩ := hχ
  let n := i.range.index
  let e := n.factorization p
  let d := n / p ^ e
  let H := (nsmulAddMonoidHom (α := G) (p ^ (k + e))).range
  have hn : n ≠ 0 := hi.index_ne_zero
  have hfin : H.FiniteIndex :=
    AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg G (pow_ne_zero _ hp.out.ne_zero)
  let π := QuotientAddGroup.mk' H
  have hker : ∀ b, (π.comp i) b = 0 → χ b = 1 := by
    intro b hb
    obtain ⟨g, hg⟩ := (QuotientAddGroup.eq_zero_iff (i b) (N := H)).mp hb
    change p ^ (k + e) • g = i b at hg
    obtain ⟨a, ha⟩ := i.range.nsmul_index_mem g
    apply (pow_eq_one_iff_of_coprime ((Nat.coprime_ordCompl hp.out hn).pow_left k)).mp
    refine ⟨hχ b, ?_⟩
    have heq : d • i b = p ^ k • i a := by
      rw [ha, ← hg, ← mul_smul, ← mul_smul, pow_add, ← mul_assoc,
        mul_comm d, mul_assoc, mul_comm d, Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)]
    have hx := hk (d • b - p ^ k • a) (by rw [map_sub, map_nsmul, map_nsmul, heq, sub_self])
    rw [AddChar.map_sub_eq_div, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow,
      hχ, div_one] at hx
    exact hx
  obtain ⟨ψ, hψ⟩ := extendFinite (π.comp i) χ hker
  refine ⟨ψ.compAddMonoidHom π, ⟨k + e, fun g => ?_⟩, hψ⟩
  rw [← AddChar.map_nsmul_eq_pow, AddChar.compAddMonoidHom_apply]
  have hz : π (p ^ (k + e) • g) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨g, rfl⟩
  rw [hz, AddChar.map_zero_eq_one]

/-! ## Surviving coefficient and Fourier selection

Work in the integral closure of ℤ in ℂ and take a prime over p. Orthogonality
is used only over ℂ. Averaging over a Sylow subgroup of the dual of the
relative quotient isolates the sum of coefficients of the determinant on
its annihilator. At the trivial twist this is the ordinary determinant
divided by the p-part of the index. Reduction shows that at least one
evaluation survives after the initial character is introduced.
-/

private theorem divisible_of_sum {p : ℕ} [hp : Fact p.Prime] {ι : Type}
    (s : Finset ι) (a : ι → ℤ) (z : ι → ℂ) (k : ℕ) (hz : ∀ i, z i ^ (p ^ k) = 1)
    (hs : ∑ i ∈ s, (a i : ℂ) * z i = 0) : (p : ℤ) ∣ ∑ i ∈ s, a i := by
  let O := integralClosure ℤ ℂ
  let P := Ideal.span ({(p : ℤ)} : Set ℤ)
  have hP : P.IsPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out))
  obtain ⟨Q, hQ, hU⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := O) P (by
      intro n hn
      have he : (n : O) = 0 := by simpa using (RingHom.mem_ker.mp hn)
      rw [Int.cast_eq_zero.mp he]
      exact P.zero_mem)
  let f := Ideal.Quotient.mk Q
  have hchar : CharP (O ⧸ Q) p := by
    apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
    have hm : (p : ℤ) ∈ Ideal.under ℤ Q := by
      rw [hU]; exact Ideal.mem_span_singleton.mpr (dvd_refl _)
    have ht := Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.mem_under ℤ Q).mp hm)
    simpa using ht
  let u : ι → O := fun i => ⟨z i, IsIntegral.of_pow (R := ℤ)
    (pow_pos hp.out.pos k) (by rw [hz]; exact isIntegral_one)⟩
  have hu (i : ι) : f (u i) = 1 := by
    have ht : u i ^ (p ^ k) = 1 := Subtype.ext (by simpa using hz i)
    have hzero : (f (u i) - 1) ^ (p ^ k) = 0 := by
      rw [sub_pow_char_pow, ← map_pow, ht, map_one, one_pow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzero)
  have ht : ∑ i ∈ s, (a i : O) * u i = 0 := by
    apply Subtype.ext
    simpa [u] using hs
  apply (CharP.intCast_eq_zero_iff (O ⧸ Q) p _).mp
  simpa only [map_sum, map_mul, map_intCast, hu, mul_one, map_zero, Int.cast_sum]
    using congrArg f ht

private theorem eval_sum (χ : AddChar G ℂ) (a : AddMonoidAlgebra ℤ G) :
    evalAt χ a = ∑ g ∈ a.coeff.support, (a.coeff g : ℂ) * χ g := by
  conv => lhs; rw [← a.sum_coeff_single]
  simp only [Finsupp.sum, map_sum, evalAt, AddMonoidAlgebra.liftNCRingHom_single,
    AddChar.toMonoidHom_apply, Int.coe_castRingHom]
  rfl

private theorem eval_one (a : AddMonoidAlgebra ℤ G) :
    evalAt 1 a = (aug G a : ℂ) := by
  rw [eval_sum]
  conv => rhs; rw [← a.sum_coeff_single]
  simp [aug, Finsupp.sum, AddMonoidAlgebra.liftNCRingHom_single]

private theorem ortho {Q : Type} [AddCommGroup Q]
    (S : Subgroup (AddChar Q ℂ)) [Fintype S] (q : Q) [Decidable (∀ t : S, t.val q = 1)] :
    (∑ t : S, t.val q) = if ∀ t : S, t.val q = 1 then (Fintype.card S : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  push Not at h
  obtain ⟨x, hx⟩ := h
  apply eq_zero_of_mul_eq_self_left hx
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun _ => rfl)

private theorem sum_twists {Q : Type} [AddCommGroup Q] (ν : G →+ Q)
    (S : Subgroup (AddChar Q ℂ)) [Fintype S] (a : AddMonoidAlgebra ℤ G)
    (base : AddChar G ℂ) :
    open scoped Classical in
    (∑ t : S, evalAt (base * t.val.compAddMonoidHom ν) a) =
      (Fintype.card S : ℂ) *
        ∑ g ∈ a.coeff.support.filter (fun x => ∀ t : S, t.val (ν x) = 1),
          (a.coeff g : ℂ) * base g := by
  classical
  simp only [eval_sum, AddChar.mul_apply, AddChar.compAddMonoidHom_apply]
  rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum, ortho]
  split_ifs <;> ring

private theorem selectTwist {Q : Type} [AddCommGroup Q] [Finite Q] {p : ℕ}
    [hp : Fact p.Prime] (ν : G →+ Q) (a : AddMonoidAlgebra ℤ G)
    (idx : (aug G a).natAbs = Nat.card Q)
    (vanish : ∀ t : AddChar Q ℂ, t ≠ 1 → evalAt (t.compAddMonoidHom ν) a = 0)
    (base : AddChar G ℂ) (hl : Primary p base) :
    ∃ t : AddChar Q ℂ, Primary p t ∧ evalAt (base * t.compAddMonoidHom ν) a ≠ 0 := by
  classical
  let T : Sylow p (AddChar Q ℂ) := Classical.arbitrary _
  let S := T.toSubgroup
  let := Fintype.ofFinite Q
  let := Fintype.ofFinite S
  let s := a.coeff.support.filter (fun x => ∀ t : S, t.val (ν x) = 1)
  have hc : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hu : (∑ t : S, evalAt ((1 : AddChar G ℂ) * t.val.compAddMonoidHom ν) a) =
      (aug G a : ℂ) := by
    rw [Finset.sum_eq_single (1 : S)]
    · rw [one_mul]; exact eval_one a
    · intro t _ ht
      rw [one_mul]
      exact vanish _ (fun he => ht (Subtype.ext he))
    · simp
  rw [sum_twists] at hu
  have hidx : Fintype.card S * (∑ g ∈ s, a.coeff g).natAbs = Nat.card Q := by
    have he : (Fintype.card S : ℤ) * ∑ g ∈ s, a.coeff g = aug G a := by
      apply Int.cast_injective (α := ℂ)
      simpa [s] using hu
    rw [← idx, ← he, Int.natAbs_mul, Int.natAbs_natCast]
  have hprime : ¬ (p : ℤ) ∣ ∑ g ∈ s, a.coeff g := by
    intro hd
    apply T.not_dvd_index
    have hi : (∑ g ∈ s, a.coeff g).natAbs = S.index := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card S from Fintype.card_pos)
      rw [hidx, mul_comm, ← Nat.card_eq_fintype_card, S.index_mul_card]
      simp [Nat.card_eq_fintype_card]
    rw [← hi]
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
  by_contra! h
  have hz : (∑ t : S, evalAt (base * t.val.compAddMonoidHom ν) a) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    apply h
    obtain ⟨e, he⟩ := T.isPGroup' t
    exact ⟨e, fun g => DFunLike.congr_fun (congrArg Subtype.val he) g⟩
  rw [sum_twists] at hz
  obtain ⟨k, hk⟩ := hl
  exact hprime (divisible_of_sum s a.coeff base k hk ((mul_eq_zero.mp hz).resolve_left hc))

/-! ## Integral column combinations and the actual quotient on cycles -/

private theorem compress {n r b : ℕ} (A : Mat ℤ n r) (I : Mat ℤ n b)
    (h : (lattice A I).index ≠ 0) :
    ∃ (U : Mat ℤ r n) (V : Mat ℤ b n),
      (A * U + I * V).det.natAbs = (lattice A I).index := by
  let L := lattice A I
  have : L.FiniteIndex := ⟨h⟩
  have he : Module.finrank ℤ L.toIntSubmodule = n := by
    rw [show Module.finrank ℤ L.toIntSubmodule = Module.finrank ℤ L from rfl,
      AddSubgroup.finrank_eq_of_finiteIndex]
    simp
  let w := Module.finBasisOfFinrankEq ℤ L.toIntSubmodule he
  have hcol (j : Fin n) : ∃ (u : Fin r → ℤ) (v : Fin b → ℤ),
      A.mulVec u + I.mulVec v = (w j).val := by
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hw⟩ :=
      Submodule.mem_sup.mp (show (w j).val ∈ LinearMap.range A.toLin' ⊔
        LinearMap.range I.toLin' from (w j).property)
    exact ⟨u, v, hw⟩
  choose u v huv using hcol
  let U : Mat ℤ r n := Matrix.of (fun k j => u j k)
  let V : Mat ℤ b n := Matrix.of (fun k j => v j k)
  refine ⟨U, V, ?_⟩
  have hw : A * U + I * V = (Pi.basisFun ℤ (Fin n)).toMatrix (fun j => (w j).val) := by
    ext k j
    simp only [Module.Basis.toMatrix_apply, Pi.basisFun_repr, ← huv]
    rfl
  rw [hw, ← Module.Basis.det_apply]
  exact (L.index_eq_natAbs_det (Pi.basisFun ℤ (Fin n)) w).symm

private theorem eval_edge (χ : AddChar G ℂ) (x : G) :
    evalAt χ (AddMonoidAlgebra.single x 1 - 1) = χ x - 1 := by
  rw [map_sub, map_one, evalAt, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  rfl

private theorem quotientVanishing {i : B →+ G} (C : Cells i)
    (U : Mat (AddMonoidAlgebra ℤ G) C.r C.n) (V : Mat (AddMonoidAlgebra ℤ G) C.b C.n)
    (θ : AddChar (G ⧸ i.range) ℂ) (hθ : θ ≠ 1) :
    evalAt (θ.compAddMonoidHom (QuotientAddGroup.mk' i.range)) (C.A * U + C.I * V).det = 0 := by
  let π := QuotientAddGroup.mk' i.range
  let ψ := θ.compAddMonoidHom π
  let f := evalAt ψ
  let M := (C.A * U + C.I * V).map f
  have hzero : C.E.map f = 0 := by
    ext j l
    have hj : j = 0 := Subsingleton.elim _ _
    have hx : π (i (C.h l)) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩
    rw [hj, Matrix.map_apply, C.e]
    change evalAt ψ _ = 0
    rw [eval_edge, AddChar.compAddMonoidHom_apply, hx, AddChar.map_zero_eq_one, sub_self]
  have hprod : C.D.map f * M = 0 := by
    unfold M
    rw [← Matrix.map_mul, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, C.dd, C.edge,
      Matrix.zero_mul, zero_add, Matrix.map_mul, hzero, Matrix.zero_mul]
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  change M.det = 0
  by_contra hdet
  have hD : C.D.map f = 0 := by
    calc
      _ = C.D.map f * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
        Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc, hprod, Matrix.zero_mul]
  let K : AddSubgroup G := {
    carrier := {x | ψ x = 1}
    zero_mem' := ψ.map_zero_eq_one
    add_mem' := fun {x y} hx hy => (ψ.map_add_eq_mul x y).trans (by rw [show ψ x = 1 from hx,
      show ψ y = 1 from hy, one_mul])
    neg_mem' := fun {x} hx => (ψ.map_neg_eq_inv x).trans (by rw [show ψ x = 1 from hx, inv_one]) }
  have hall : ∀ j, C.g j ∈ K := by
    intro j
    have he : evalAt ψ (C.D 0 j) = 0 := congrArg (fun a => a 0 j) hD
    rw [C.d, eval_edge] at he
    exact sub_eq_zero.mp he
  apply hθ
  ext x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective i.range x
  exact C.gen K hall y

private theorem betti_le {n r b t : ℕ}
    (D : Mat ℂ 1 n) (E : Mat ℂ 1 b) (A : Mat ℂ n r) (T : Mat ℂ b t)
    (I : Mat ℂ n b) (J : Mat ℂ r t) (edge : D * I = E) (face : I * T = A * J)
    (onto : ∀ x, D.mulVec x = 0 → ∃ y z, E.mulVec y = 0 ∧ x = A.mulVec z + I.mulVec y) :
    beta D A ≤ beta E T := by
  let Z := LinearMap.ker D.toLin'
  let Y := LinearMap.ker E.toLin'
  let L := (LinearMap.range A.toLin').comap Z.subtype
  let H := (LinearMap.range T.toLin').comap Y.subtype
  let f : Y →ₗ[ℂ] Z := LinearMap.codRestrict Z (I.toLin'.comp Y.subtype) (by
    intro y
    change D.mulVec (I.mulVec y.val) = 0
    rw [Matrix.mulVec_mulVec, edge]
    exact y.property)
  have hf : H ≤ L.comap f := by
    intro y hy
    obtain ⟨z, hz⟩ := (show y.val ∈ LinearMap.range T.toLin' from hy)
    refine ⟨J.mulVec z, ?_⟩
    change A.mulVec (J.mulVec z) = I.mulVec y.val
    rw [← hz, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, face]
  suffices Function.Surjective (H.mapQ L f hf) from
    LinearMap.finrank_le_finrank_of_surjective this
  intro a
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L a
  obtain ⟨y, z, hy, he⟩ := onto x.val x.property
  refine ⟨Submodule.Quotient.mk (⟨y, hy⟩ : Y), ?_⟩
  rw [Submodule.mapQ_apply, eq_comm, Submodule.Quotient.eq]
  refine ⟨z, ?_⟩
  change A.mulVec z = x.val - I.mulVec y
  rw [he, add_sub_cancel_right]

private theorem primary_mul {p : ℕ} {α β : AddChar G ℂ} (ha : Primary p α)
    (hb : Primary p β) : Primary p (α * β) := by
  obtain ⟨j, hj⟩ := ha
  obtain ⟨k, hk⟩ := hb
  refine ⟨j + k, fun x => ?_⟩
  rw [AddChar.mul_apply, mul_pow, pow_add, pow_mul, hj, one_pow, one_mul,
    mul_comm, pow_mul, hk, one_pow]

private theorem invertible_hits {i : B →+ G} (C : Cells i) (ψ : AddChar G ℂ)
    (U : Mat (AddMonoidAlgebra ℤ G) C.r C.n) (V : Mat (AddMonoidAlgebra ℤ G) C.b C.n)
    (ok : evalAt ψ (C.A * U + C.I * V).det ≠ 0) : HitsCycles C ψ := by
  let f := evalAt ψ
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at ok
  intro x hx
  obtain ⟨w, hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ok))) x
  rw [Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.map_mul, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hw
  refine ⟨(V.map f).mulVec w, (U.map f).mulVec w, ?_, hw.symm⟩
  rw [← hw, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.map_mul, C.dd,
    Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec, zero_add,
    Matrix.mulVec_mulVec, ← Matrix.map_mul, C.edge] at hx
  exact hx

theorem relative : Relative_Stmt := by
  intro B G _ _ _ p hp i hi C χ hc hk
  obtain ⟨base, hb, he⟩ := extend p i χ hc hk
  obtain ⟨U, V, huv⟩ := compress (C.A.map (aug G)) (C.I.map (aug G))
    (by rw [C.idx]; exact hi.index_ne_zero)
  let U' := U.map (Int.castRingHom (AddMonoidAlgebra ℤ G))
  let V' := V.map (Int.castRingHom (AddMonoidAlgebra ℤ G))
  let π := QuotientAddGroup.mk' i.range
  have hidx : (aug G (C.A * U' + C.I * V').det).natAbs = Nat.card (G ⧸ i.range) := by
    have hu : U'.map (aug G) = U := by ext; simp [U']
    have hv : V'.map (aug G) = V := by ext; simp [V']
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _),
      Matrix.map_mul, Matrix.map_mul, hu, hv, huv, C.idx, AddSubgroup.index_eq_card]
  obtain ⟨θ, hθ, hgood⟩ := selectTwist π _ hidx (quotientVanishing C U' V') base hb
  let ψ := base * θ.compAddMonoidHom π
  have hψ : Primary p ψ := primary_mul hb (by
    obtain ⟨e, he'⟩ := hθ
    exact ⟨e, fun x => he' (π x)⟩)
  have hits : HitsCycles C ψ := invertible_hits C ψ U' V' hgood
  refine ⟨ψ, hψ, fun b => ?_, hits, ?_⟩
  · have hz : π (i b) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩
    rw [AddChar.mul_apply, he, AddChar.compAddMonoidHom_apply, hz, AddChar.map_zero_eq_one, mul_one]
  · apply betti_le _ _ _ _ (C.I.map (evalAt ψ)) (C.J.map (evalAt ψ)) _ _ hits
    · rw [← Matrix.map_mul, C.edge]
    · rw [← Matrix.map_mul, C.face, Matrix.map_mul]

theorem subsource : Subsource_Stmt := by
  intro Y B G _ _ _ _ p hp j _ i _ C χ hc hk capture
  obtain ⟨a, ha, he⟩ := extend p j χ hc hk
  have hi : Primary p (a.compAddMonoidHom i) := by
    obtain ⟨e, h⟩ := ha
    exact ⟨e, fun b => h (i b)⟩
  obtain ⟨ψ, hψ, agrees, hits, le⟩ := relative p i C _ hi (fun b h => by
    rw [AddChar.compAddMonoidHom_apply, h, AddChar.map_zero_eq_one])
  refine ⟨ψ, hψ, fun y => ?_, hits, le⟩
  obtain ⟨d, hd, b, hb⟩ := capture y
  have hn : Primary p a⁻¹ := by
    obtain ⟨e, h⟩ := ha
    exact ⟨e, fun x => h (-x)⟩
  obtain ⟨k, h⟩ := primary_mul hψ hn
  have hratio : (ψ * a⁻¹) (j y) = 1 := by
    apply (pow_eq_one_iff_of_coprime (hd.pow_left k)).mp
    refine ⟨h _, ?_⟩
    rw [← AddChar.map_nsmul_eq_pow, ← hb, AddChar.mul_apply, agrees,
      AddChar.compAddMonoidHom_apply]
    exact DFunLike.congr_fun (mul_inv_cancel a) (i b)
  rw [← he]
  calc
    _ = (ψ * a⁻¹ * a) (j y) := by rw [inv_mul_cancel_right]
    _ = _ := by rw [AddChar.mul_apply, hratio, one_mul]

/-! ## Signature ranks and the lens recurrence -/

theorem rankBound : Rank_Stmt := by
  intro b η a R h hb
  obtain ⟨b₂, b₃, c, u, v, h₂, hc, hs, hr⟩ := h
  have hsum : u + v + η = 1 + 2 * b := by omega
  constructor
  · have e : (u : ℚ) + v + η ≤ 1 + 2 * (a : ℚ) := by exact_mod_cast (by omega :
        u + v + η ≤ 1 + 2 * a)
    rw [← le_sub_iff_add_le, abs_le]
    rcases hr with rfl | rfl <;> constructor <;> linarith [(Nat.cast_nonneg (α := ℚ) u),
      (Nat.cast_nonneg (α := ℚ) v)]
  · intro hη ha
    rcases (show u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 by omega) with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      rcases hr with rfl | rfl <;> norm_num [hu, hv]

theorem bouquet : Bouquet_Stmt := by
  intro b c η r R hb hbe hc hcr
  have h := (rankBound hb hbe).1
  have h' := (rankBound hc (le_refl _)).1
  have hr : (c : ℚ) + 1 ≤ r := by exact_mod_cast hcr
  rw [← le_sub_iff_add_le', abs_le]
  constructor <;> linarith

theorem bound : Bound_Stmt := by
  intro B G _ _ _ p hp i hi C χ η R hc _ hk laws
  obtain ⟨ψ, hψ, he, _, hle⟩ := relative p i C χ hc hk
  obtain ⟨hd, hs⟩ := laws ψ hψ he
  rw [hd] at hle
  obtain ⟨ha, hb⟩ := rankBound hs hle
  exact ⟨by linarith, fun h => hb h h⟩

theorem defectFormula : Defect_Stmt := by
  intro n k hk hkn
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hs : ∀ j, 0 < j → j < n → saw n (1 * j) = (j : ℚ) / n - 1 / 2 := by
    intro j hj hjn
    simp [saw, Nat.mod_eq_of_lt hjn, hj.ne']
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      rw [defect, hs 1 (by decide) hkn]
      norm_num [saw]
      field_simp
      ring
    · specialize ih (by omega) (by omega)
      rw [defect, Finset.sum_range_succ, hs (k+1) hk hkn, hs k (by omega) (by omega)]
      rw [defect, hs k (by omega) (by omega)] at ih
      push_cast
      field_simp at ih ⊢
      linarith

/-! ## The cyclic linking pairing and the obstruction -/

private theorem squareKernel {n : ℕ} [NeZero n] (K : AddSubgroup (ZMod n)) (h : Lag K) :
    ∃ m : ℕ, n = m * m ∧ ∀ x ∈ K, (m : ZMod n) * x = 0 := by
  let π := QuotientAddGroup.mk' K
  let m := addOrderOf (π 1)
  have hm (x : ℕ) : (x : ZMod n) ∈ K ↔ m ∣ x := by
    rw [← QuotientAddGroup.eq_zero_iff, addOrderOf_dvd_iff_nsmul_eq_zero]
    change π (x : ZMod n) = 0 ↔ x • π 1 = 0
    rw [← map_nsmul, nsmul_eq_mul, mul_one]
  have hd : m ∣ n := (hm n).mp (by rw [ZMod.natCast_self]; exact K.zero_mem)
  have hmk := (hm m).mpr (dvd_refl _)
  have hperp := (h _).mp hmk
  have hd1 : n ∣ m * m := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_mul]; exact hperp _ hmk)
  have hq : ((n / m : ℕ) : ZMod n) ∈ K := by
    apply (h _).mpr
    intro y hy
    have hd' := (hm y.val).mp (by rwa [ZMod.natCast_zmod_val])
    rw [← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    obtain ⟨t, ht⟩ := hd'
    rw [ht, ← mul_assoc, Nat.div_mul_cancel hd]
    exact dvd_mul_right _ _
  have hd2 : m * m ∣ n := by
    obtain ⟨d, he⟩ := (hm _).mp hq
    exact ⟨d, by rw [mul_assoc, ← he, Nat.mul_div_cancel' hd]⟩
  exact ⟨m, Nat.dvd_antisymm hd1 hd2, hperp⟩

private theorem squareLag {n m : ℕ} [NeZero n] (e : n = m * m) :
    Lag (multiples n m) := by
  intro x
  constructor
  · rintro ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change ((m : ZMod n) * a) * (m * b) = 0
    rw [mul_mul_mul_comm, ← Nat.cast_mul, ← e, ZMod.natCast_self, zero_mul]
  · intro hx
    have hm : (m : ZMod n) ∈ multiples n m := ⟨1, mul_one _⟩
    have hdiv : m * m ∣ m * x.val := by
      rw [← e, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
      exact hx _ hm
    have hpos : 0 < m := Nat.pos_of_ne_zero (fun h => NeZero.ne n (by simp [e, h]))
    obtain ⟨d, hd⟩ := Nat.dvd_of_mul_dvd_mul_left hpos hdiv
    refine ⟨d, ?_⟩
    change (m : ZMod n) * d = x
    rw [← Nat.cast_mul, ← hd, ZMod.natCast_zmod_val]

theorem metabolic : Metabolic_Stmt := by
  intro n hn
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · rintro ⟨K, h⟩
    obtain ⟨m, he, _⟩ := squareKernel K h
    exact ⟨m, he⟩
  · rintro ⟨m, he⟩
    exact ⟨multiples n m, squareLag he⟩

private theorem label_mul {n : ℕ} [NeZero n] (x y : ZMod n) :
    label x y = label 1 (x * y) := by
  have hx : x.val • (1 : ZMod n) = x := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have he : label x = x.val • label (1 : ZMod n) := by
    unfold label
    rw [← map_nsmul, hx]
  rw [he, AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

private theorem label_trivial {n : ℕ} [NeZero n] (x y : ZMod n) :
    label x y = 1 ↔ x * y = 0 := by
  rw [label_mul]
  constructor
  · intro h
    apply AddChar.forall_apply_eq_zero.mp
    intro ψ
    obtain ⟨a, rfl⟩ := AddChar.zmodAddEquiv.surjective ψ
    change label a (x * y) = 1
    rw [label_mul, ← ZMod.natCast_zmod_val a, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow,
      h, one_pow]
  · intro h
    rw [h, AddChar.map_zero_eq_one]

theorem restriction : Restriction_Stmt := by
  intro G _ _ n _ i
  constructor
  · intro h a
    constructor
    · intro ha y hy
      obtain ⟨ψ, he⟩ := (h _).mp ha
      apply (label_trivial a y).mp
      rw [← he, show i y = 0 from hy, AddChar.map_zero_eq_one]
    · intro ha
      apply (h a).mpr
      exact extendFinite i (label a) (fun b hb => (label_trivial _ _).mpr (ha _ hb))
  · intro h a
    constructor
    · intro ha
      exact extendFinite i (label a)
        (fun b hb => (label_trivial _ _).mpr ((h a).mp ha b hb))
    · rintro ⟨ψ, he⟩
      apply (h a).mpr
      intro y hy
      apply (label_trivial _ _).mp
      rw [← he, show i y = 0 from hy, AddChar.map_zero_eq_one]

private theorem labelPrimary {n p a : ℕ} [NeZero n] (h : p * a = n) :
    Primary p (label (a : ZMod n)) := by
  refine ⟨1, fun y => ?_⟩
  rw [pow_one, ← AddChar.map_nsmul_eq_pow, label_trivial, nsmul_eq_mul,
    ← mul_assoc, mul_comm (a : ZMod n), ← Nat.cast_mul, h, ZMod.natCast_self, zero_mul]

private theorem edgeAcyclic {n : ℕ} [NeZero n] {i : ZMod n →+ G}
    (C : Cells i) (hedge : OneEdge C) (a : ZMod n) (ha : a ≠ 0)
    (ψ : AddChar G ℂ) (hψ : ∀ x, ψ (i x) = label a x) : C.incoming ψ = 0 := by
  obtain ⟨j, hj, hj'⟩ := hedge
  let E := C.E.map (evalAt ψ)
  have h₀ : E 0 j ≠ 0 := by
    unfold E
    rw [Matrix.map_apply, C.e, eval_edge, hj, hψ, sub_ne_zero, ne_eq, label_trivial, mul_one]
    exact ha
  have hker : LinearMap.ker E.toLin' = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have he := congrFun (show E.mulVec x = 0 from hx) 0
    change (∑ k, E 0 k * x k) = 0 at he
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk =>
      False.elim (hk (hj' k)))] at he
    have hz := (mul_eq_zero.mp he).resolve_left h₀
    exact (show x = 0 from funext (fun k => (congrArg x (hj' k)).trans hz))
  unfold Cells.incoming beta
  exact Nat.eq_zero_of_le_zero (Submodule.finrank_quotient_le _ |>.trans
    (Submodule.finrank_eq_zero.mpr hker).le)

private theorem cyclicSelection {n : ℕ} [NeZero n] {G : Type} [AddCommGroup G] [Finite G]
    (i : ZMod n →+ G) (C : Cells i) (hedge : OneEdge C) (p : ℕ) [Fact p.Prime]
    (a : ZMod n) (ha : a ≠ 0) (hc : Primary p (label a))
    (hk : ∀ x ∈ i.ker, a * x = 0) :
    ∃ ψ : AddChar G ℂ, Primary p ψ ∧ (∀ x, ψ (i x) = label a x) ∧
      HitsCycles C ψ ∧ C.interior ψ = 0 := by
  obtain ⟨ψ, hψ, he, hits, le⟩ := relative p i C (label a) hc (fun b hb =>
    (label_trivial a b).mpr (hk b hb))
  rw [edgeAcyclic C hedge a ha ψ he] at le
  exact ⟨ψ, hψ, he, hits, Nat.eq_zero_of_le_zero le⟩

theorem sixteen : Sixteen_Stmt := by
  have hR : defect 16 1 8 = 7 := by rw [defectFormula 16 8 (by decide) (by decide)]; norm_num
  have hp : Primary 2 (label (8 : ZMod 16)) := by
    simpa using (labelPrimary (n := 16) (p := 2) (a := 8) rfl)
  refine ⟨squareLag rfl, hR, hp, ?_⟩
  intro G _ _ i C hlag hedge
  have hkill : ∀ x ∈ i.ker, 8 * x = 0 := by
    intro x hx
    have he : x * x = 0 := (hlag x).mp hx _ hx
    exact (show ∀ y : ZMod 16, y * y = 0 → 8 * y = 0 by decide) x he
  obtain ⟨ψ, hψ, he, hits, eq⟩ :=
    cyclicSelection i C hedge 2 8 (by decide) hp hkill
  refine ⟨ψ, hψ, he, hits, eq, fun hs => ?_⟩
  have h := (rankBound hs eq.le).2 rfl rfl
  norm_num [hR] at h

private theorem largeDefect {n a : ℕ} (ha : 3 ≤ a) (hn : 2 * a ≤ n) :
    1 < defect n 1 a := by
  rw [defectFormula n a (by omega) (by omega), lt_sub_iff_add_lt, lt_div_iff₀]
  · have ha' : (3 : ℚ) ≤ a := by exact_mod_cast ha
    have hn' : 2 * (a : ℚ) ≤ n := by exact_mod_cast hn
    nlinarith
  · exact_mod_cast (by omega : 0 < n)

theorem lens : Lens_Stmt := by
  intro G _ _ n hn i C hk hedge law
  obtain ⟨m, hm, hkill⟩ := squareKernel i.ker ((restriction n i).mp hk)
  by_cases hm' : m < 3
  · have h0 := hn.out
    interval_cases m <;> omega
  obtain ⟨p, hp, d, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  let a := m * d
  have hpa : p * a = n := by
    dsimp [a]
    rw [mul_left_comm, ← hd, ← hm]
  have ha : 3 ≤ a := by
    have hd' : d ≠ 0 := fun h => by simp [h] at hd; omega
    exact (show 3 ≤ m by omega).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd'))
  have hna : 2 * a ≤ n := hpa ▸ Nat.mul_le_mul_right a hp.two_le
  have hval : (a : ZMod n).val = a := ZMod.val_natCast_of_lt (by omega)
  have hne : (a : ZMod n) ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hval; omega
  have hk' (x : ZMod n) (hx : x ∈ i.ker) : (a : ZMod n) * x = 0 := by
    dsimp [a]
    rw [Nat.cast_mul, mul_comm _ (d : ZMod n), mul_assoc, hkill _ hx, mul_zero]
  obtain ⟨ψ, _, he, _, hzero⟩ :=
    cyclicSelection i C hedge p a hne (labelPrimary hpa) hk'
  have hr := (rankBound (law a hne ψ he) hzero.le).2 rfl rfl
  rw [hval] at hr
  exact False.elim ((not_lt_of_ge ((le_abs_self _).trans hr.le)) (largeDefect ha hna))

theorem topReduction : TopReduction_Stmt := by
  intro n _ μ h dual cell sig hball
  obtain ⟨W, _, _, ht, hc, hconn, hacyc, ⟨e⟩⟩ := hball
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  obtain ⟨hfin, hk⟩ := dual W hacyc e
  obtain ⟨C, hedge, he⟩ := cell W w e
  apply lens n (MarkedMap e μ) C hk hedge
  intro a ha ψ hψ
  have hne : ψ ≠ 1 := by
    intro hx
    have heq := (hψ 1).symm
    rw [hx, AddChar.one_apply, label_trivial, mul_one] at heq
    exact ha heq
  rw [he ψ hne]
  exact sig W w hacyc e a ha ψ hψ

/-- The geometric L(16,1) corollary, with the three remaining TOP inputs visible. -/
theorem conditionalSixteen (μ : ZMod 16 ≃+ H₁ (Lens 16)) (h : Hur)
    (dual : DualityInput μ) (cell : CellularInput μ h) (sig : SignatureInput μ h) :
    Lag (multiples 16 4) ∧ ¬ Bounds 16 := by
  refine ⟨sixteen.1, fun hb => ?_⟩
  have he := topReduction 16 μ h dual cell sig hb
  omega

/-! ## Realizability tests for the marked double -/

private theorem graphLag (u : ZMod 16) (hu : u * u = 1) : DoubleLag (graph u) := by
  intro x
  change x.2 = u * x.1 ↔ _
  constructor
  · intro hx y hy
    rw [hx, show y.2 = u * y.1 from hy, mul_mul_mul_comm u, hu, one_mul, sub_self]
  · intro h
    have he : x.1 * 1 - x.2 * u = 0 := h (1, u) (mul_one u).symm
    rw [mul_one, sub_eq_zero] at he
    rw [he, mul_left_comm, hu, mul_one]

private theorem sixGap : |difference (1, 7)| = 6 ∧ |difference (1, 9)| = 6 := by
  change |defect 16 1 1 - defect 16 1 7| = 6 ∧ |defect 16 1 1 - defect 16 1 9| = 6
  rw [defectFormula 16 1 (by decide) (by decide), defectFormula 16 7 (by decide) (by decide),
    defectFormula 16 9 (by decide) (by decide)]
  norm_num

private theorem containsUnit (K : AddSubgroup Pair16) (h : DoubleLag K) (ok : passes K) :
    ∃ u : ZMod 16, (1, u) ∈ K := by
  by_contra! hn
  have he : (8, 0) ∈ K := by
    apply (h _).mpr
    intro x hx
    change 8 * x.1 - 0 * x.2 = 0
    rw [zero_mul, sub_zero]
    by_contra h8
    have unit : ∀ a : ZMod 16, 8 * a ≠ 0 → ∃ b : ZMod 16, b * a = 1 := by decide
    obtain ⟨b, hb⟩ := unit x.1 h8
    have hm : (b * x.1, b * x.2) ∈ K := by
      simpa only [nsmul_eq_mul, ZMod.natCast_zmod_val] using (show (b.val • x.1, b.val • x.2) ∈ K from K.nsmul_mem hx b.val)
    rw [hb] at hm
    exact hn _ hm
  have hb := ok _ he
  change |defect 16 1 8 - defect 16 1 0| ≤ 2 at hb
  rw [sixteen.2.1] at hb
  norm_num [defect, saw] at hb

private theorem sym16 (a : ZMod 16) : defect 16 1 (-a).val = defect 16 1 a.val := by
  by_cases h : a = 0
  · rw [h, neg_zero]
  have he : (-a).val + a.val = 16 := (show
    ∀ x : ZMod 16, x ≠ 0 → (-x).val + x.val = 16 by decide) a h
  have ha := a.val_lt
  have hb := (-a).val_lt
  rw [defectFormula 16 (-a).val (by omega) hb, defectFormula 16 a.val (by omega) ha]
  have e : ((-a).val : ℚ) + a.val = 16 := by exact_mod_cast he
  push_cast
  rw [show (16 : ℚ) - (-a).val = a.val by linarith,
    show (16 : ℚ) - a.val = (-a).val by linarith]
  ring

theorem double : Double_Stmt := by
  constructor
  · intro K
    constructor
    · rintro ⟨h, ok⟩
      obtain ⟨u, hu⟩ := containsUnit K h ok
      have he : (1 : ZMod 16) * 1 - u * u = 0 := (h _).mp hu _ hu
      rw [one_mul, sub_eq_zero] at he
      have hK : K = graph u := by
        ext x
        change x ∈ K ↔ x.2 = u * x.1
        constructor
        · intro hx
          have e : x.1 * 1 - x.2 * u = 0 := (h _).mp hx _ hu
          rw [mul_one, sub_eq_zero] at e
          rw [e, mul_left_comm, ← he, mul_one]
        · intro hx
          have hx' : (x.1.val • (1 : ZMod 16), x.1.val • u) ∈ K := K.nsmul_mem hu x.1.val
          rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one, mul_comm x.1,
            ← hx, Prod.mk.eta] at hx'
          exact hx'
      have roots : ∀ t : ZMod 16, 1 = t * t → t = 1 ∨ t = -1 ∨ t = 7 ∨ t = 9 := by decide
      rcases roots u he with rfl | rfl | rfl | rfl
      · exact Or.inl hK
      · exact Or.inr hK
      · have h7 := ok _ hu
        rw [sixGap.1] at h7
        norm_num at h7
      · have h9 := ok _ hu
        rw [sixGap.2] at h9
        norm_num at h9
    · rintro (rfl | rfl)
      · refine ⟨graphLag 1 (by decide), fun x hx => ?_⟩
        rw [difference, show x.2 = 1 * x.1 from hx, one_mul, sub_self, abs_zero]
        norm_num
      · refine ⟨graphLag (-1) (by decide), fun x hx => ?_⟩
        rw [difference, show x.2 = -1 * x.1 from hx, neg_one_mul, sym16, sub_self, abs_zero]
        norm_num
  · refine ⟨graphLag 7 (by decide), fun h => ?_⟩
    have he := h (1, 7) (mul_one (7 : ZMod 16)).symm
    rw [sixGap.1] at he
    norm_num at he

theorem doubleKernel : DoubleKernel_Stmt := by
  intro G _ _ i C h law
  apply (double.1 _).mp
  refine ⟨h, fun x hx => ?_⟩
  by_cases hz : x = 0
  · subst x; simp [difference]
  have hc : Primary 2 (doubleLabel x) := by
    refine ⟨4, fun y => ?_⟩
    rw [← AddChar.map_nsmul_eq_pow, show 2 ^ 4 • y = (0 : Pair16) from
      (show ∀ z : Pair16, (2 ^ 4 : ℕ) • z = (0 : Pair16) by
        intro z
        rw [show (2 ^ 4 : ℕ) = 16 from rfl]
        have hz' (a : ZMod 16) : (16 : ℕ) • a = 0 := by
          rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        exact Prod.ext (hz' z.1) (hz' z.2)) y, AddChar.map_zero_eq_one]
  have hk (y : Pair16) (hy : i y = 0) : doubleLabel x y = 1 := by
    change label 1 (x.1 * y.1 - x.2 * y.2) = 1
    rw [(h _).mp hx y hy, AddChar.map_zero_eq_one]
  obtain ⟨ψ, _, he, _, hle⟩ := relative 2 i C _ hc hk
  obtain ⟨ha, hs⟩ := law x hz ψ he
  have hr := (rankBound hs hle).1
  have hle' : (C.incoming ψ : ℚ) ≤ 1 := by exact_mod_cast ha
  linarith

/-! ## A character of minimal support

Choose its nonzero label at a summand of least order and scale it to one.
If precisely two summands occur, this realizes the minimum defect of the
smaller summand. Strict increase of the minimum excludes cancellation.
This avoids any averaging over powers of the character.
-/

section Family
variable {ι Q : Type} [Fintype ι] [AddCommGroup Q] {p : ℕ} [hp : Fact p.Prime]

private theorem primeChar (G : Type) [AddCommGroup G] [Finite G] (p : ℕ)
    [hp : Fact p.Prime] (hd : p ∣ Nat.card G) : ∃ χ : G →+ ZMod p, χ ≠ 0 := by
  classical
  let _ := Fintype.ofFinite G
  have hd' : p ∣ Nat.card (AddChar G ℂ) := by
    simpa [Nat.card_eq_fintype_card] using hd
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' (G := AddChar G ℂ) p hd'
  have hg' : p • g = 0 := hg ▸ addOrderOf_nsmul_eq_zero g
  let l : ZMod p →+ AddChar G ℂ := AddMonoidHom.mk' (fun x => x.val • g) (by
    intro x y
    rw [← add_smul, ZMod.val_add]
    ext z
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (show g z ^ p = 1 from
      DFunLike.congr_fun hg' z))
  have hl : l 1 = g := by
    have : Fact (1 < p) := ⟨hp.out.one_lt⟩
    change (1 : ZMod p).val • g = g
    rw [ZMod.val_one, one_smul]
  let F : G →+ AddChar (ZMod p) ℂ := AddMonoidHom.mk'
    (fun x => (AddChar.doubleDualEmb (M := ℂ) x).compAddMonoidHom l) (by
      intro x y; ext t; exact (l t).map_add_eq_mul x y)
  refine ⟨AddChar.zmodAddEquiv.symm.toAddMonoidHom.comp F, fun h => ?_⟩
  have hz : g = 0 := by
    ext x
    have ht : AddChar.zmodAddEquiv.symm (F x) = 0 := DFunLike.congr_fun h x
    have hF : F x = 0 := AddChar.zmodAddEquiv.symm.injective (ht.trans (map_zero _).symm)
    rw [← hl]
    exact DFunLike.congr_fun hF (1 : ZMod p)
  rw [hz, addOrderOf_zero] at hg
  exact hp.out.ne_one hg.symm

private theorem active_nonempty (g : ι → Q) (gen : ∀ H : AddSubgroup Q,
    (∀ j, g j ∈ H) → ∀ x, x ∈ H) {χ : Q →+ ZMod p} (hc : χ ≠ 0) :
    (active g χ).Nonempty := by
  by_contra he
  have hk (j : ι) : g j ∈ χ.ker := by
    by_contra hj
    exact he ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  exact hc (AddMonoidHom.ext (fun x => gen χ.ker hk x))

private theorem pick [Finite Q] (g : ι → Q) (gen : ∀ H : AddSubgroup Q,
    (∀ j, g j ∈ H) → ∀ x, x ∈ H) (n : ι → ℕ) (hd : p ∣ Nat.card Q) :
    ∃ (χ : Q →+ ZMod p) (j : ι), j ∈ active g χ ∧ χ (g j) = 1 ∧
      (∀ k ∈ active g χ, n j ≤ n k) ∧ p.Coprime (selected g (active g χ) j).index := by
  classical
  have H : ∃ k : ℕ, ∃ χ : Q →+ ZMod p, χ ≠ 0 ∧ (active g χ).card = k := by
    obtain ⟨χ, hχ⟩ := primeChar Q p hd
    exact ⟨_, χ, hχ, rfl⟩
  obtain ⟨χ, hχ, hmin⟩ := Nat.find_spec H
  obtain ⟨j, hj, hleast⟩ := Finset.exists_min_image (active g χ) n (active_nonempty g gen hχ)
  have hn := (Finset.mem_filter.mp hj).2
  let χ' := (AddMonoidHom.mulLeft (χ (g j))⁻¹).comp χ
  have he : active g χ' = active g χ := by
    ext k
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    change (χ (g j))⁻¹ * χ (g k) ≠ 0 ↔ χ (g k) ≠ 0
    simp [hn]
  refine ⟨χ', j, he.symm ▸ hj, inv_mul_cancel₀ hn, ?_, ?_⟩
  · rw [he]; exact hleast
  rw [he, hp.out.coprime_iff_not_dvd]
  let A := selected g (active g χ) j
  intro hdiv
  obtain ⟨δ, hδ⟩ := primeChar (Q ⧸ A) p hdiv
  let θ := δ.comp (QuotientAddGroup.mk' A)
  have ht : θ ≠ 0 := by
    intro hz
    apply hδ
    apply AddMonoidHom.ext
    intro x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective A x
    exact DFunLike.congr_fun hz q
  have van (k : ι) (h : k ∉ active g χ ∨ k = j) : θ (g k) = 0 := by
    have hm : g k ∈ A := AddSubgroup.subset_closure ⟨k, h, rfl⟩
    change δ ((g k : Q) : Q ⧸ A) = 0
    rw [(QuotientAddGroup.eq_zero_iff _).mpr hm, map_zero]
  have hlt : active g θ ⊂ active g χ := by
    constructor
    · intro k hk
      by_contra hm
      exact (Finset.mem_filter.mp hk).2 (van k (.inl hm))
    · intro hs
      exact (Finset.mem_filter.mp (hs hj)).2 (van j (.inr rfl))
  have hle : Nat.find H ≤ (active g θ).card := Nat.find_min' H ⟨θ, ht, rfl⟩
  exact (not_lt_of_ge (hmin.le.trans hle)) (Finset.card_lt_card hlt)

private theorem primeValue (n : ℕ) (hn : 3 ≤ n) (hd : p ∣ n)
    (a : ZMod p) (ha : a ≠ 0) :
    primeR p n a = 2 * (n / p : ℕ) * (a.val : ℚ) * (p - (a.val : ℚ)) / p - 1 := by
  let d := n / p
  have he : d * p = n := Nat.div_mul_cancel hd
  have hd' : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz, zero_mul] at he; omega)
  have hlt : d * a.val < n := he ▸ Nat.mul_lt_mul_of_pos_left a.val_lt hd'
  have hpos := Nat.mul_pos hd' (ZMod.val_pos.mpr ha)
  rw [primeR, defectFormula _ _ hpos hlt]
  have he' : (n : ℚ) = d * (p : ℚ) := by exact_mod_cast he.symm
  have hq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hq' : (d : ℚ) ≠ 0 := by exact_mod_cast hd'.ne'
  change 2 * ((d * a.val : ℕ) : ℚ) * ((n : ℚ) - ↑(d * a.val)) / n - 1 = _
  push_cast
  rw [he']
  change _ = 2 * (d : ℚ) * a.val * (p - (a.val : ℚ)) / p - 1
  field_simp

private theorem valueOne (n : ℕ) (hn : 3 ≤ n) (hd : p ∣ n) :
    primeR p n 1 = 2 * (n / p : ℕ) * ((p : ℚ) - 1) / p - 1 := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  rw [primeValue n hn hd 1 one_ne_zero, ZMod.val_one, Nat.cast_one, mul_one]

private theorem positiveNotUnit (n : ℕ) (hn : 3 ≤ n) (hn4 : n ≠ 4) (hd : p ∣ n) :
    0 < primeR p n 1 ∧ primeR p n 1 ≠ 1 := by
  rw [valueOne n hn hd]
  let d := n / p
  have he : d * p = n := Nat.div_mul_cancel hd
  have hd' : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz, zero_mul] at he; omega)
  have hp' := hp.out.two_le
  have hq : (p : ℚ) > 0 := by exact_mod_cast hp.out.pos
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp'
  change 0 < 2 * (d : ℚ) * (p - 1) / p - 1 ∧ _
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hq]
    have hprod : 3 ≤ (d : ℚ) * p := by exact_mod_cast (he.symm ▸ hn : 3 ≤ d * p)
    have hdq : (1 : ℚ) ≤ d := by exact_mod_cast hd'
    nlinarith
  · intro h
    change 2 * (d : ℚ) * (p - 1) / p - 1 = 1 at h
    rw [sub_eq_iff_eq_add, div_eq_iff hq.ne'] at h
    by_cases h1 : d = 1
    · rw [h1, Nat.cast_one] at h
      linarith
    have hdq : (2 : ℚ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have peq : (p : ℚ) = 2 := by nlinarith
    have deq : (d : ℚ) = 2 := by rw [peq] at h; linarith
    apply hn4
    have he₁ : d = 2 := by exact_mod_cast deq
    have he₂ : p = 2 := by exact_mod_cast peq
    rw [← he, he₁, he₂]

private theorem leastValue (n : ℕ) (hn : 3 ≤ n) (hd : p ∣ n)
    (a : ZMod p) (ha : a ≠ 0) : primeR p n 1 ≤ primeR p n a := by
  rw [valueOne n hn hd, primeValue n hn hd a ha, sub_le_sub_iff_right,
    mul_assoc (2 * ((n / p : ℕ) : ℚ))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : (1 : ℚ) ≤ a.val := by exact_mod_cast ZMod.val_pos.mpr ha
  have h2 : (a.val : ℚ) + 1 ≤ p := by exact_mod_cast a.val_lt
  nlinarith

private theorem strictlyIncreasing {n m : ℕ} (hn : 3 ≤ n) (hd : p ∣ n) (hd' : p ∣ m)
    (he : n < m) : primeR p n 1 < primeR p m 1 := by
  rw [valueOne n hn hd, valueOne m (by omega) hd', sub_lt_sub_iff_right]
  have hq : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hp' : ((n / p : ℕ) : ℚ) < (m / p : ℕ) := by
    have h : n / p * p < m / p * p := by rwa [Nat.div_mul_cancel hd, Nat.div_mul_cancel hd']
    exact_mod_cast Nat.lt_of_mul_lt_mul_right h
  gcongr

private theorem impossibility (g : ι → Q) (n : ι → ℕ) (s : ι → ℚ)
    (red : Reduced n s) (rel : ∀ j, n j • g j = 0) (χ : Q →+ ZMod p) (j : ι)
    (hj : j ∈ active g χ) (hone : χ (g j) = 1) (hle : ∀ k ∈ active g χ, n j ≤ n k) :
    ¬ SignatureData 0 ((active g χ).card - 1) (total n s g χ) := by
  classical
  intro h
  have hdiv (k : ι) (hk : k ∈ active g χ) : p ∣ n k := by
    have hzero := congrArg χ (rel k)
    rw [map_nsmul, nsmul_eq_mul, map_zero] at hzero
    exact (ZMod.natCast_eq_zero_iff _ _).mp
      ((mul_eq_zero.mp hzero).resolve_right (Finset.mem_filter.mp hk).2)
  have hn := red.1 j
  have hd := hdiv j hj
  obtain ⟨hp', hu⟩ := positiveNotUnit (n j) hn.1 hn.2.1 hd
  obtain ⟨hbound, hsingleton⟩ := rankBound h (le_refl _)
  rw [Nat.cast_zero, mul_zero, add_zero] at hbound
  have hcard : 0 < (active g χ).card := Finset.card_pos.mpr ⟨j, hj⟩
  have hle' : (active g χ).card - 1 ≤ 1 := by
    have hq : (((active g χ).card - 1 : ℕ) : ℚ) ≤ 1 := by
      linarith [abs_nonneg (total n s g χ)]
    exact_mod_cast hq
  by_cases h1 : (active g χ).card = 1
  · have he : active g χ = {j} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj, fun k hk => Finset.card_le_one.mp h1.le k hk j hj⟩
    specialize hsingleton (by omega) rfl
    rw [total, he, Finset.sum_singleton, hone, abs_mul, abs_of_pos hp'] at hsingleton
    rcases hn.2.2 with hs | hs <;> simp [hs, hu] at hsingleton
  have h2 : (active g χ).card = 2 := by omega
  have he : total n s g χ = 0 := by
    rw [h2] at hbound
    norm_num at hbound
    exact hbound
  have hsize : ((active g χ).erase j).card = 1 := by rw [Finset.card_erase_of_mem hj, h2]
  obtain ⟨k, hek⟩ := Finset.card_eq_one.mp hsize
  have hk : k ∈ active g χ := (Finset.mem_erase.mp (show k ∈ (active g χ).erase j by
    rw [hek]; exact Finset.mem_singleton_self k)).2
  have hk' := hdiv k hk
  have hn' := red.1 k
  have hlow := leastValue (n k) hn'.1 hk' (χ (g k)) (Finset.mem_filter.mp hk).2
  rw [total, ← Finset.add_sum_erase _ _ hj, hek, Finset.sum_singleton, hone] at he
  rcases (hle k hk).eq_or_lt with e | e
  · rw [red.2 _ _ e, e] at he
    rw [e] at hp'
    rcases hn'.2.2 with hs | hs <;> rw [hs] at he <;> linarith
  · have hlt := strictlyIncreasing hn.1 hd hk' e
    rcases hn.2.2 with hsj | hsj <;> rcases hn'.2.2 with hsk | hsk <;>
      rw [hsj, hsk] at he <;> linarith

theorem free : Free_Stmt := by
  intro ι Q G _ _ _ _ _ _ g e inj gen n s red rel
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := Q)).ne'
  have hf : Fact p.Prime := ⟨hp⟩
  obtain ⟨χ, j, hj, hχ, hle, hcop⟩ := pick g gen n hd
  let H := selected g (active g χ) j
  refine ⟨p, hf, χ, j, hj, hcop, fun C => ?_⟩
  let c := (label (1 : ZMod p)).compAddMonoidHom χ
  have hc : Primary p c := by
    refine ⟨1, fun x => ?_⟩
    rw [pow_one, ← AddChar.map_nsmul_eq_pow, AddChar.compAddMonoidHom_apply, map_nsmul,
      nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
  have hk (x : Q) (hx : e x = 0) : c x = 1 := by
    rw [inj (hx.trans (map_zero e).symm), AddChar.map_zero_eq_one]
  obtain ⟨ψ, hψ, he, hits, hle'⟩ := subsource p e (e.comp H.subtype) C c hc hk (by
    intro x
    exact ⟨H.index, hcop, ⟨⟨H.index • x, H.nsmul_index_mem x⟩, map_nsmul e _ _⟩⟩)
  refine ⟨ψ, hψ, he, hits, fun hzero => ?_⟩
  have h0 := Nat.eq_zero_of_le_zero (hle'.trans hzero.le)
  rw [h0]
  exact impossibility g n s red rel χ j hj hχ hle

end Family

/-! ## Dominating label on the largest cyclic factor -/

theorem dominance : Dominance_Stmt := by
  intro Y G _ _ _ p hp e n q t hn k B he hq ht _ hbig j i C iso
  let c := label ((q : ZMod n) * (t : ZMod n))
  have hc : Primary p c := by
    refine ⟨e + e, fun x => ?_⟩
    rw [← AddChar.map_nsmul_eq_pow, pow_add, ← he, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one]
  have hk (x : ZMod n) (hx : (i.comp j) x = 0) : c x = 1 := by
    have hxx : x * x = 0 := by
      have h := congrArg ((q : ZMod n) * ·) (iso x hx)
      rw [← mul_assoc, ← mul_assoc, hq, neg_one_mul, neg_mul, mul_zero, neg_eq_zero] at h
      exact h
    have hdiv : p ^ e ∣ x.val := by
      rw [← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (show (2 : ℕ) ≠ 0 by decide),
        pow_two, pow_two, ← he, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul,
        ZMod.natCast_zmod_val]
      exact hxx
    have ht' : n ∣ t * x.val := (dvd_of_eq he).trans (Nat.mul_dvd_mul ht hdiv)
    apply (label_trivial _ _).mpr
    rw [mul_assoc, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul t,
      (ZMod.natCast_eq_zero_iff _ _).mpr ht', mul_zero]
  obtain ⟨a, ha, hres⟩ := extend p (i.comp j) c hc hk
  obtain ⟨ψ, hψ, hbound, hits, le⟩ := relative p i C (a.compAddMonoidHom i) (by
    obtain ⟨d, hd⟩ := ha
    exact ⟨d, fun y => hd (i y)⟩) (by
    intro y hy; rw [AddChar.compAddMonoidHom_apply, hy, AddChar.map_zero_eq_one])
  refine ⟨ψ, hψ, hits, fun x => (hbound (j x)).trans (hres x), ?_⟩
  intro r hr hcount hsig
  have h := (rankBound hsig le).1
  have hcount' : (C.incoming ψ : ℚ) + 1 ≤ k := by exact_mod_cast hcount
  have heq := abs_sub (defect n q t + r) r
  rw [add_sub_cancel_right] at heq
  linarith

theorem examples : Examples_Stmt := by
  refine ⟨by decide, squareLag rfl, ?_, by decide, by decide, by decide, ?_⟩ <;>
    norm_num [defect, Finset.sum_range_succ, saw]

theorem sequence : Sequence_Stmt := by
  intro p q huge
  let budget := fun m : ℕ => (m : ℚ) + 1 + ∑ i ∈ Finset.range (m + 1), cost p q i
  choose step hstep hlarge using fun m => huge m (budget m)
  let f (j : ℕ) := step^[j + 1] 0
  have hsucc (j : ℕ) : f (j+1) = step (f j) := Function.iterate_succ_apply' step (j+1) 0
  have hf : StrictMono f := strictMono_nat_of_lt_succ (fun j => by
    rw [hsucc]; exact hstep _)
  refine ⟨f, hf, fun j => ?_⟩
  let m := step^[j] 0
  have hle : j ≤ m := by
    unfold m
    clear m
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact Nat.succ_le_of_lt (ih.trans_lt (hstep _))
  have hsub : (Finset.range j).image f ⊆ Finset.range (m + 1) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    have hm : Monotone (fun r : ℕ => step^[r] 0) := monotone_nat_of_le_succ (fun r => by
      rw [Function.iterate_succ_apply']; exact (hstep _).le)
    exact hm (Finset.mem_range.mp hk)
  have hcost : ∑ i ∈ Finset.range j, cost p q (f i) ≤
      ∑ i ∈ Finset.range (m+1), cost p q i := by
    rw [← Finset.sum_image (f := cost p q) hf.injective.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨t, ht, ht', ht''⟩ := hlarge m
  have he : f j = step m := Function.iterate_succ_apply' step j 0
  rw [he]
  exact ⟨t, ht, ht', lt_of_le_of_lt
    (add_le_add (add_le_add (Nat.cast_le.mpr hle) (le_refl _)) hcost) ht''⟩

/-! ## A discrete comparison for the two-prime family

Index the four interior terms of each five-step block by j = 1,2,3,4.
Their residues are c + 5·val(x + (uj-c)/5), with c the nonzero residue
at 5 and x = ut in ZMod p. Equality of both defect restrictions forces
equality of the two sums of four shifted residue functions. At the jump
of the first term on the left, some term on the right must jump too.
All four choices contradict u² = −1 and p > 5.
-/

section Five

variable {p : ℕ} [hp : Fact p.Prime]

private def shift (u : ZMod p) (j c : ℕ) := (u * j - c) / 5

private def staircase (u x : ZMod p) (a b c d : ℕ) : ℕ :=
  (x + shift u 1 a).val + (x + shift u 2 b).val +
  (x + shift u 3 c).val + (x + shift u 4 d).val

private theorem fiveUnit (h : 5 < p) : (5 : ZMod p) ≠ 0 := by
  have : ((5 : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h
  simpa using this

private theorem residue (h : 5 < p) (q t j c : ℕ) (u : ZMod p)
    (hq : (q : ZMod p) = u) (hc : (q : ZMod 5) * j = c) (hc5 : c < 5) :
    q * (5*t+j) % (5*p) = 5 * (u * t + shift u j c).val + c := by
  have co : Nat.Coprime 5 p := (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) h)).symm
  have hl := (u * t + shift u j c).val_lt
  have he : q * (5*t+j) ≡ 5 * (u * t + shift u j c).val + c [MOD 5*p] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul co, ← ZMod.natCast_eq_natCast_iff,
      ← ZMod.natCast_eq_natCast_iff]
    constructor
    · push_cast
      rw [show (5 : ZMod 5) = 0 from rfl, zero_mul, zero_add, hc, zero_mul, zero_add]
    · push_cast
      rw [hq, ZMod.natCast_zmod_val, shift]
      have h5 := fiveUnit h
      field_simp
      ring
  exact Eq.trans he (Nat.mod_eq_of_lt (by omega))

private theorem saw_shift (h : 5 < p) (q t j c : ℕ) (u : ZMod p)
    (hq : (q : ZMod p) = u) (hc : (q : ZMod 5) * j = c) (hc0 : 0 < c) (hc5 : c < 5) :
    saw (5*p) (q * (5*t+j)) =
      (5 * ((u * t + shift u j c).val : ℚ) + c) / (5 * (p : ℚ)) - 1 / 2 := by
  rw [saw, residue h q t j c u hq hc hc5, ite_eq_right (by omega)]
  push_cast
  rfl

private theorem sameLabel {a b : ℕ} (he : (a : ZMod p) = b) (t : ℕ) :
    (a * (5*t)) % (5*p) = (b * (5*t)) % (5*p) := by
  rw [mul_left_comm a, mul_left_comm b, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  exact congrArg (5 * ·) (((ZMod.natCast_eq_natCast_iff _ _ _).mp he).mul_right t)

private def block (p q t : ℕ) : ℚ :=
  saw (5*p) (q * (5*t+1)) + saw (5*p) (q * (5*t+2)) +
  saw (5*p) (q * (5*t+3)) + saw (5*p) (q * (5*t+4))

private theorem step (p q t : ℕ) :
    defect (5*p) q (5*(t+1)) = defect (5*p) q (5*t) -
      4 * block p q t - 2 * saw (5*p) (q * (5*t)) - 2 * saw (5*p) (q * (5*(t+1))) := by
  unfold defect block
  rw [show 5*(t+1) = 5*t + 5 by omega, Finset.sum_range_add]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero]
  ring

private theorem blocks (h : 5 < p) (a b : ℕ) (u : ZMod p)
    (ha : (a : ZMod p) = u) (hb : (b : ZMod p) = u)
    (ha5 : (a : ZMod 5) = 2) (hb5 : (b : ZMod 5) = 3)
    (he : ∀ t < p, defect (5*p) a (5*t) = defect (5*p) b (5*t))
    (t : ℕ) (ht : t + 1 < p) :
    staircase u (u * t) 2 4 1 3 = staircase u (u * t) 3 1 4 2 := by
  have hs (j : ℕ) : saw (5*p) (a * (5*j)) = saw (5*p) (b * (5*j)) := by
    rw [saw, saw, sameLabel (ha.trans hb.symm)]
  have e := he (t+1) ht
  rw [step, step p b, he t (by omega), hs, hs (t+1)] at e
  have heq : block p a t = block p b t := by linarith
  unfold block at heq
  rw [saw_shift h a t 1 2 u ha (by rw [ha5]; decide) (by decide) (by decide),
    saw_shift h a t 2 4 u ha (by rw [ha5]; decide) (by decide) (by decide),
    saw_shift h a t 3 1 u ha (by rw [ha5]; decide) (by decide) (by decide),
    saw_shift h a t 4 3 u ha (by rw [ha5]; decide) (by decide) (by decide),
    saw_shift h b t 1 3 u hb (by rw [hb5]; decide) (by decide) (by decide),
    saw_shift h b t 2 1 u hb (by rw [hb5]; decide) (by decide) (by decide),
    saw_shift h b t 3 4 u hb (by rw [hb5]; decide) (by decide) (by decide),
    saw_shift h b t 4 2 u hb (by rw [hb5]; decide) (by decide) (by decide)] at heq
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  norm_num at heq
  field_simp at heq
  apply Nat.cast_injective (R := ℚ)
  unfold staircase
  push_cast
  simp only [ZMod.natCast_val]
  linarith

private theorem stair_sum (u : ZMod p) (a b c d : ℕ) :
    (∑ x : ZMod p, staircase u x a b c d) = 4 * ∑ x : ZMod p, x.val := by
  have e (y : ZMod p) : ∑ x : ZMod p, (x + y).val = ∑ x : ZMod p, x.val :=
    Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ => rfl
  simp only [staircase, Finset.sum_add_distrib, e]
  omega

private theorem stair_equal (u : ZMod p) (hu : u ≠ 0)
    (he : ∀ t : ℕ, t + 1 < p →
      staircase u (u * t) 2 4 1 3 = staircase u (u * t) 3 1 4 2) :
    ∀ x, staircase u x 2 4 1 3 = staircase u x 3 1 4 2 := by
  classical
  have hx (x : ZMod p) (hx' : x ≠ -u) :
      staircase u x 2 4 1 3 = staircase u x 3 1 4 2 := by
    let t := x / u
    have e : u * (t.val : ZMod p) = x := by rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hu]
    have lt : t.val + 1 < p := by
      have ht := t.val_lt
      by_contra! hn
      have et : (t.val : ZMod p) + 1 = 0 := by
        rw [← Nat.cast_succ, show t.val.succ = p by omega, ZMod.natCast_self]
      apply hx'
      rw [← e, eq_neg_of_add_eq_zero_left et, mul_neg, mul_one]
    simpa only [e] using he t.val lt
  intro x
  by_cases hn : x = -u
  · subst x
    have hs := (stair_sum u 2 4 1 3).trans (stair_sum u 3 1 4 2).symm
    have hall : (∑ y ∈ Finset.univ.erase (-u), staircase u y 2 4 1 3) =
        ∑ y ∈ Finset.univ.erase (-u), staircase u y 3 1 4 2 :=
      Finset.sum_congr rfl fun y hy => hx y (Finset.mem_erase.mp hy).1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-u)),
      ← Finset.add_sum_erase _ (fun y => staircase u y 3 1 4 2) (Finset.mem_univ (-u)),
      hall] at hs
    exact Nat.add_right_cancel hs
  exact hx x hn

private theorem wraps (u : ZMod p) (h : ∀ x, staircase u x 2 4 1 3 = staircase u x 3 1 4 2) :
    shift u 1 2 = shift u 1 3 ∨ shift u 1 2 = shift u 2 1 ∨
    shift u 1 2 = shift u 3 4 ∨ shift u 1 2 = shift u 4 2 := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  let y := shift u 1 2
  let x := -y - 1
  have e (a : ZMod p) : (x + 1 + a).val ≤ (x + a).val + 1 := by
    rw [add_right_comm, ← ZMod.val_one p]
    exact ZMod.val_add_le _ _
  have f (a : ZMod p) (ha : y ≠ a) : (x + 1 + a).val = (x + a).val + 1 := by
    have hne : x + a + 1 ≠ 0 := by
      intro h₀
      apply ha
      unfold x at h₀
      linear_combination -h₀
    have ha' := (x+a).val_lt
    have hlt : (x+a).val + (1 : ZMod p).val < p := by
      by_contra! he
      have hz := ZMod.val_add_of_le he
      rw [ZMod.val_one] at he hz
      exact hne ((ZMod.val_eq_zero _).mp (by omega))
    rw [add_right_comm, ZMod.val_add_of_lt hlt, ZMod.val_one]
  by_contra! hn
  have hz : (x + 1 + shift u 1 2).val = 0 := by
    change (-y - 1 + 1 + y).val = 0
    rw [sub_add_cancel, neg_add_cancel, ZMod.val_zero]
  have e₀ := h x
  have e₁ := h (x + 1)
  unfold staircase at e₀ e₁
  rw [hz, f _ hn.1, f _ hn.2.1, f _ hn.2.2.1, f _ hn.2.2.2] at e₁
  have h₂ := e (shift u 2 4)
  have h₃ := e (shift u 3 1)
  have h₄ := e (shift u 4 3)
  omega

theorem five : Five_Stmt := by
  intro p hp a b h he hu ha5 hb5
  let u : ZMod p := a
  have hu0 : u ≠ 0 := by
    intro hz
    change u ^ 2 = -1 at hu
    rw [hz, zero_pow (by decide)] at hu
    exact (neg_ne_zero.mpr one_ne_zero) hu.symm
  by_contra! hno
  have hagree : ∀ t < p, defect (5*p) a (5*t) = defect (5*p) b (5*t) := by
    intro t ht
    by_cases hz : t = 0
    · simp [hz, defect, saw]
    exact hno t (Nat.pos_of_ne_zero hz) ht (sameLabel he t)
  have hall := stair_equal u hu0 (blocks h a b u rfl he.symm ha5 hb5 hagree)
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using this
  have h3 : (3 : ZMod p) ≠ 0 := by
    have : ((3 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using this
  have h5 := fiveUnit h
  change u ^ 2 = -1 at hu
  rcases wraps u hall with e | e | e | e <;>
    unfold shift at e <;> push_cast at e <;> field_simp at e
  · apply one_ne_zero (α := ZMod p)
    linear_combination e
  · have hx : u = -1 := by linear_combination -e
    rw [hx] at hu
    apply h2
    linear_combination hu
  · have hx : u = 1 := by
      apply mul_left_cancel₀ h2
      linear_combination -e
    rw [hx] at hu
    apply h2
    linear_combination hu
  · apply mul_ne_zero h3 hu0
    linear_combination -e

end Five

/-! ## Independent branched signature calculation -/

theorem branched : Branched_Stmt := by
  intro G _ _ i C lag edge
  obtain ⟨ψ, hp, he, _, _, bad⟩ := sixteen.2.2.2 i C lag edge
  refine ⟨ψ, hp, he, fun d F F' R hd branch glue => ?_⟩
  have hb : (F' : ℚ) - F = 7 * (d : ℚ) := by
    exact_mod_cast (show F' - F = 7 * (d : ℤ) by omega)
  have hr : R = 7 := mul_left_cancel₀ (show (d : ℚ) ≠ 0 by exact_mod_cast hd.ne')
    (glue.trans (hb.trans (mul_comm _ _)))
  rw [hr, ← sixteen.2.1]
  exact bad

theorem fiveKernel : FiveKernel_Stmt := by
  intro p hp a b h he hu ha hb G _ _ i j C edge hk line
  obtain ⟨t, ht, htp, _, hne⟩ := five p a b h he hu ha hb
  let x : ZMod (5*p) := (a * (5*t) : ℕ)
  have hx : x ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hd' : p ∣ a*t := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5)
      (by rwa [mul_left_comm] at hd)
    rcases hp.out.dvd_mul.mp hd' with h₁ | h₂
    · rw [(ZMod.natCast_eq_zero_iff _ _).mpr h₁, zero_pow (by decide)] at hu
      exact (neg_ne_zero.mpr one_ne_zero) hu.symm
    · exact Nat.not_dvd_of_pos_of_lt ht htp h₂
  have hc : Primary p (label x) := by
    refine ⟨1, fun y => ?_⟩
    rw [pow_one, ← AddChar.map_nsmul_eq_pow, label_trivial, nsmul_eq_mul, ← mul_assoc]
    have h₀ : x * p = 0 := by
      unfold x
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨a*t, by ring⟩
    rw [h₀, zero_mul]
  have kill (y : ZMod (5*p)) (hy : y ∈ i.ker) : x * y = 0 := by
    unfold x
    rw [show a * (5*t) = (a*t)*5 by ring, Nat.cast_mul, Nat.cast_ofNat, mul_assoc,
      hk y hy, mul_zero]
  obtain ⟨ψ, hψ, agrees, _, hzero⟩ := cyclicSelection i C edge p x hx hc kill
  refine ⟨t, ψ, ht, htp, hψ, agrees, ?_, hzero, ?_⟩
  · have cancel (u v : G) (eq : (5 : ℕ) • u = 5 • v) : ψ u = ψ v := by
      obtain ⟨k, hψ'⟩ := hψ
      have hco := (hp.out.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) h)).pow_left k
      have htr : ψ (u-v) = 1 := by
        apply (pow_eq_one_iff_of_coprime hco).mp
        rw [← AddChar.map_nsmul_eq_pow ψ 5, smul_sub, eq, sub_self, AddChar.map_zero_eq_one]
        exact ⟨hψ' _, rfl⟩
      calc
        ψ u = ψ ((u-v)+v) := by rw [sub_add_cancel]
        _ = _ := by rw [AddChar.map_add_eq_mul, htr, one_mul]
    exact line.imp (cancel _ _) (cancel _ _)
  · intro hs
    have hr := (rankBound hs hzero.le).1
    apply hne
    have he' : |defect (5*p) a (5*t) - defect (5*p) b (5*t)| ≤ 0 := by
      rw [Nat.cast_zero, Nat.cast_one, mul_zero, add_zero] at hr
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp he')

end Frontier.Review07LensCobordism
