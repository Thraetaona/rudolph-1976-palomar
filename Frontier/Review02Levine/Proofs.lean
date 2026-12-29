module

public import Frontier.Review02Levine.Statements

import all Mathlib.NumberTheory.Padics.PadicVal.Defs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
open Finset Function
namespace Frontier.Review02Levine

/-! ## Orthogonality on finite odd groups -/
namespace Data
variable (D : Data)

theorem subL (x y z : D.A) : D.b (x-y) z = D.b x z - D.b y z := by
  rw [eq_sub_iff_add_eq, ← D.add, sub_add_cancel]

@[simp] theorem negL (x y : D.A) : D.b (-x) y = -D.b x y := by
  simpa only [zero_sub, D.zeroL] using D.subL 0 x y

theorem noTwo {x : D.A} (hx : x+x=0) : x=0 := by
  have h := D.odd.of_dvd_nat (addOrderOf_dvd_natCard x)
  have h2 : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rwa [two_smul])
  rw [Nat.dvd_prime Nat.prime_two] at h2
  have h1 := h2.resolve_right (by rintro e; rw [e, Nat.odd_iff] at h; omega)
  simpa [h1] using addOrderOf_nsmul_eq_zero x

theorem period {v : D.A} (hv : ∀ x, D.h (x+v) = D.h x) : v = 0 := by
  have h0 : D.b v v = 0 := by rw [← D.frac, show D.h v = 0 by simpa [D.hz] using hv 0]; simp
  apply D.noTwo
  apply D.nd
  intro x
  have h : D.b (x+v) (x+v) = D.b x x := by rw [← D.frac, hv, D.frac]
  rw [D.add, D.addR, D.addR, h0, add_zero, D.symm x v] at h
  rw [D.add]
  exact add_left_cancel (show D.b x x + (D.b v x + D.b v x) = D.b x x + 0 by
    rw [← add_assoc, h, add_zero])

def orth (S : AddSubgroup D.A) : AddSubgroup D.A where
  carrier := {x | ∀ y ∈ S, D.b x y = 0}
  zero_mem' _ _ := D.zeroL _
  add_mem' hx hy z hz := by rw [D.add, hx z hz, hy z hz, add_zero]
  neg_mem' hx z hz := by rw [D.negL, hx z hz, neg_zero]

theorem omem {S : AddSubgroup D.A} {x : D.A} :
    x ∈ D.orth S ↔ ∀ y ∈ S, D.b x y = 0 := Iff.rfl

def wave (x y : D.A) : ℂ := (AddCircle.toCircle (D.b x y) : ℂ)

theorem wave_add (x y z : D.A) : D.wave (x+y) z = D.wave x z * D.wave y z := by
  simp [wave, D.add, AddCircle.toCircle_add]

theorem wave_one (x y : D.A) : D.wave x y = 1 ↔ D.b x y = 0 := by
  constructor
  · intro e
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_zero]
    exact Circle.coe_injective (e.trans Circle.coe_one.symm)
  · intro e
    simp [wave, e]

theorem wave_sum [Fintype D.A] [DecidableEq D.A] (x : D.A) :
    ∑ y, D.wave x y = if x=0 then (Fintype.card D.A : ℂ) else 0 := by
  classical
  let c : AddChar D.A ℂ :=
    ⟨D.wave x, (D.wave_one ..).mpr (D.zeroR _), fun a b => by
      simp [wave, D.addR, AddCircle.toCircle_add]⟩
  have hc : c=0 ↔ x=0 := by
    constructor
    · exact fun e => D.nd x (fun y => (D.wave_one ..).mp (DFunLike.congr_fun e y))
    · intro e
      exact DFunLike.ext _ _ fun y => (D.wave_one ..).mpr (by rw [e, D.zeroL])
  change ∑ y, c y = _
  simp only [AddChar.sum_eq_ite, hc]

theorem orth_card (S : AddSubgroup D.A) :
    Nat.card (D.orth S) * Nat.card S = Nat.card D.A := by
  classical
  let := Fintype.ofFinite D.A
  have sumS (x : D.A) :
      ∑ y : S, D.wave y x = (if x ∈ D.orth S then (1:ℂ) else 0) * Fintype.card S := by
    let c : AddChar S ℂ := ⟨fun y => D.wave y x, (D.wave_one ..).mpr (D.zeroL x),
      fun y z => D.wave_add y z x⟩
    have hc : c=0 ↔ x ∈ D.orth S := by
      constructor
      · intro e y hy
        rw [D.symm]
        exact (D.wave_one ..).mp (DFunLike.congr_fun e ⟨y,hy⟩)
      · intro hx
        exact DFunLike.ext _ _ fun y => (D.wave_one ..).mpr (by
          rw [D.symm]; exact hx _ y.property)
    change ∑ y, c y = _
    simp only [AddChar.sum_eq_ite, hc, ite_mul, one_mul, zero_mul]
  have h : (∑ x, ∑ y : S, D.wave y x) = (Fintype.card D.A : ℂ) := by
    rw [sum_comm]
    simp_rw [D.wave_sum]
    simp
  simp_rw [sumS] at h
  rw [← sum_mul, sum_boole, ← Fintype.card_subtype] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact_mod_cast h

theorem orth_orth (S : AddSubgroup D.A) : D.orth (D.orth S) = S := by
  symm
  refine AddSubgroup.eq_of_le_of_card_ge (fun x hx y hy => ?_) ?_
  · rw [D.symm]; exact hy _ hx
  · apply le_of_mul_le_mul_right _ (Nat.card_pos (α := D.orth S))
    rw [D.orth_card, mul_comm, D.orth_card]

theorem flip {S U : AddSubgroup D.A} (h : S ≤ U) : D.orth U ≤ D.orth S :=
  fun _ hx y hy => hx y (h hy)

theorem orth_inf (S U : AddSubgroup D.A) :
    D.orth (S ⊓ U) = D.orth S ⊔ D.orth U := by
  refine le_antisymm ?_ (sup_le (D.flip inf_le_left) (D.flip inf_le_right))
  conv_rhs => rw [← D.orth_orth (D.orth S ⊔ D.orth U)]
  apply D.flip
  exact le_inf ((D.flip le_sup_left).trans_eq (D.orth_orth S))
    ((D.flip le_sup_right).trans_eq (D.orth_orth U))

end Data

/-! ## Orientation by the sign of negation on the character table -/

namespace Data
variable (D : Data)

theorem cannotReverse (h3 : Nat.card D.A % 4 = 3)
    (f : Equiv.Perm D.A) (hf : ∀ x y, D.b (f x) (f y) = -D.b x y) : False := by
  classical
  let := Fintype.ofFinite D.A
  let M : Matrix D.A D.A ℂ := Matrix.of D.wave
  let N : Matrix D.A D.A ℂ := Matrix.of fun y z => D.wave (-z) y
  have hm : M * N = (Fintype.card D.A : ℂ) • (1 : Matrix D.A D.A ℂ) := by
    ext x z
    simp only [Matrix.mul_apply, M, N, Matrix.of_apply, ← D.wave_add,
      D.wave_sum, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ← sub_eq_add_neg, sub_eq_zero]
    split_ifs <;> simp
  have det : M.det ≠ 0 := by
    have hn := congrArg Matrix.det hm
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one] at hn
    apply left_ne_zero_of_mul (b := N.det)
    rw [hn, mul_one]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let n := Equiv.neg D.A
  have h2 : n ^ 2 = 1 := by ext; simp [n, sq]
  have hfix : Fintype.card (fixedPoints n) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨0, neg_zero⟩, fun x => Subtype.ext (D.noTwo ?_)⟩
    have hx : -(x : D.A) = x := x.property
    exact neg_eq_iff_add_eq_zero.mp hx
  have hs : Equiv.Perm.sign n = -1 := by
    rw [Equiv.Perm.sign_of_pow_two_eq_one h2, hfix]
    apply Odd.neg_one_pow
    rw [Nat.odd_iff]
    rw [Nat.card_eq_fintype_card] at h3
    omega
  have e : M.submatrix f f = M.submatrix n id := by
    ext x y
    change D.wave (f x) (f y) = D.wave (-x) y
    simp [wave, hf]
  have he := congrArg Matrix.det e
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute, hs] at he
  simp at he
  exact det (by linear_combination he / 2)

end Data

namespace Data
variable {ι : Type} [Fintype ι] (d : ι → Data)
variable [DecidableEq ι]

def put (i : ι) : (d i).A →+ (total d).A where
  toFun x := (Pi.single i x : Vec d)
  map_zero' := by change (Pi.single i (0 : (d i).A) : Vec d) = 0; simp
  map_add' x y := by
    change (Pi.single i (x+y) : Vec d) = Pi.single i x + Pi.single i y
    simp [Pi.single_add]

abbrev get (i : ι) : (total d).A →+ (d i).A := Pi.evalAddMonoidHom (fun i => (d i).A) i

@[simp] theorem put_get (i : ι) (x : (d i).A) : get d i (put d i x) = x :=
  by change (Pi.single i x : Vec d) i = _; simp

@[simp] theorem put_other {i j : ι} (h : j ≠ i) (x : (d i).A) :
    get d j (put d i x) = 0 := by
  change (Pi.single i x : Vec d) j = _
  simp [h]

theorem put_pair (i : ι) (x : (d i).A) (y : (total d).A) :
    (total d).b (put d i x) y = (d i).b x (get d i y) := by
  change ∑ j, (d j).b (get d j (put d i x)) (get d j y) = _
  rw [sum_eq_single i, put_get]
  · exact fun j _ h => by rw [put_other d h, Data.zeroL]
  · simp

end Data

namespace Data
variable (D : Data)

def allowed (U : AddSubgroup D.A) : Prop :=
  U ≤ D.orth U ∧ ∀ u ∈ U, ∀ x ∈ D.orth U, D.h (x + u) = D.h x

def splitOff (S : AddSubgroup D.A) : Prop :=
  S ⊓ D.orth S = ⊥ ∧ ∀ x ∈ S, ∀ y ∈ D.orth S, D.h (x+y) = D.h x + D.h y

def atom : Prop :=
  (∀ U, D.allowed U → U = ⊥) ∧ (∀ S, D.splitOff S → S = ⊥ ∨ S = ⊤)

theorem orth_bot : D.orth ⊥ = ⊤ := by ext x; simp [omem]

theorem orth_top : D.orth ⊤ = ⊥ := by rw [← D.orth_bot, D.orth_orth]

theorem diff_const {A : Type} [AddCommGroup A] [Finite A] (f : A → ℚ) (v : A)
    (h : ∀ x, f (x+v) - f x = f (x+v+v) - f (x+v)) :
    ∀ x, f (x+v) = f x := by
  intro x
  have hr (n : ℕ) : f (x+n • v) = f x + n * (f (x+v) - f x) := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ha hb =>
      rw [Nat.cast_add, Nat.cast_ofNat]
      rw [succ_nsmul, ← add_assoc] at hb
      rw [succ_nsmul, succ_nsmul, ← add_assoc, ← add_assoc]
      push_cast at hb
      linarith [h (x+n • v)]
  have e := hr (addOrderOf v)
  rw [addOrderOf_nsmul_eq_zero, add_zero, left_eq_add, mul_eq_zero] at e
  exact sub_eq_zero.mp (e.resolve_left (by exact_mod_cast (addOrderOf_pos v).ne'))

theorem split_mixed {S : AddSubgroup D.A}
    (h : ∀ x, ∀ s ∈ S, ∀ u ∈ D.orth S,
      D.h (x+s) - D.h x = D.h (x+u+s) - D.h (x+u)) : D.splitOff S := by
  constructor
  · apply eq_bot_iff.mpr
    exact fun v hv => D.period (diff_const D.h v fun x => h x _ hv.1 _ hv.2)
  · intro s hs u hu
    have e := h 0 s hs u hu
    rw [zero_add, D.hz, zero_add, add_comm u s] at e
    linarith

end Data

namespace Data

/-- Use the two isometry classes as an unordered pair. The order only fixes signs. -/
def pos (D : Data) : Set Data :=
  {F | ∃ e : D.A ≃ F.A, ∀ x y, F.b (e x) (e y) = D.b x y}

def neg (D : Data) : Set Data :=
  {F | ∃ e : D.A ≃ F.A, ∀ x y, F.b (e x) (e y) = -D.b x y}

open Classical in
def sign (D : Data) : ℤ :=
  if Nat.card D.A % 4 = 3 then if WellOrderingRel D.pos D.neg then 1 else -1 else 0

variable {D E : Data}

theorem sign_rev (e : D.A ≃ E.A) (he : ∀ x y, E.b (e x) (e y) = -D.b x y) :
    D.sign = -E.sign := by
  classical
  have rev (x y : E.A) : D.b (e.symm x) (e.symm y) = -E.b x y := by
    rw [← neg_eq_iff_eq_neg, ← he, e.apply_symm_apply, e.apply_symm_apply]
  have h₁ : D.pos = E.neg := by
    ext F
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨e.symm.trans f, fun x y => (hf _ _).trans (rev x y)⟩
    · rintro ⟨f,hf⟩
      exact ⟨e.trans f, fun x y => by simp [hf, he]⟩
  have h₂ : D.neg = E.pos := by
    ext F
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨e.symm.trans f, fun x y => by simp [hf, rev]⟩
    · rintro ⟨f,hf⟩
      exact ⟨e.trans f, fun x y => (hf _ _).trans (he x y)⟩
  unfold sign
  rw [← Nat.card_congr e, ← h₁, ← h₂]
  by_cases h : Nat.card D.A % 4 = 3
  · have ne : D.pos ≠ D.neg := by
      intro eq
      have hx : D ∈ D.neg := eq ▸ (show D ∈ D.pos from ⟨Equiv.refl _,fun _ _ => rfl⟩)
      obtain ⟨f,hf⟩ := hx
      exact D.cannotReverse h f hf
    rcases trichotomous_of WellOrderingRel D.pos D.neg with h' | h' | h'
    · simp [h, h', asymm h']
    · contradiction
    · simp [h, h', asymm h']
  · simp [h]

theorem sign_card (D : Data) :
    (Nat.card D.A : ZMod 4) = 1 + 2 * (D.sign : ZMod 4) := by
  classical
  have ho := Nat.odd_iff.mp D.odd
  have hc : (Nat.card D.A : ZMod 4) = ((Nat.card D.A % 4 : ℕ) : ZMod 4) := by
    simp
  rw [hc]
  unfold sign
  split_ifs with h
  · rw [h]; norm_num
  · rw [h]; norm_num; decide
  · rw [show Nat.card D.A % 4 = 1 by omega]; norm_num

end Data

/-! ## Exact cancellation on irreducible families -/

namespace Data

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → Data}

structure Cancel (d : ι → Data) where
  L : AddSubgroup (total d).A
  lag : (total d).lag L
  van : ∀ x ∈ L, ∑ i, (d i).h (get d i x) = 0
  atoms : ∀ i, (d i).atom

namespace Cancel
variable (C : Cancel d)

def proj (i : ι) := C.L.map (get d i)

theorem pure (i : ι) (x : (d i).A) :
    x ∈ (d i).orth (C.proj i) ↔ put d i x ∈ C.L := by
  rw [C.lag, omem]
  constructor
  · intro h y hy
    rw [put_pair]
    exact h _ ⟨y,hy,rfl⟩
  · rintro h _ ⟨y,hy,rfl⟩
    rw [← put_pair]
    exact h y hy

theorem allowed_proj (i : ι) : (d i).allowed ((d i).orth (C.proj i)) := by
  unfold allowed
  rw [orth_orth]
  constructor
  · intro u hu
    exact ⟨_, (C.pure i u).mp hu, put_get ..⟩
  · rintro u hu _ ⟨x,hx,rfl⟩
    have hh := C.van _ (C.L.add_mem hx ((C.pure i u).mp hu))
    have e := sub_eq_zero.mpr (hh.trans (C.van x hx).symm)
    rw [← sum_sub_distrib, sum_eq_single i] at e
    · simpa using sub_eq_zero.mp e
    · exact fun j _ h => by simp [put_other d h]
    · simp

theorem noPure (i : ι) {x : (d i).A} (hx : put d i x ∈ C.L) : x = 0 := by
  have h := (C.pure i x).mpr hx
  rw [(C.atoms i).1 _ (C.allowed_proj i)] at h
  exact h

theorem onto (i : ι) (x : (d i).A) : ∃ y ∈ C.L, get d i y = x := by
  have h : C.proj i = ⊤ := by
    rw [← (d i).orth_orth (C.proj i), (C.atoms i).1 _ (C.allowed_proj i), orth_bot]
  exact (show x ∈ C.proj i by rw [h]; trivial)

def W (i j : ι) := (C.L ⊓ (get d j).ker).map (get d i)

theorem supported (i j : ι) {s : (d i).A} (hs : s ∈ (d i).orth (C.W i j)) :
    ∃ t, put d i s + put d j t ∈ C.L := by
  have he : put d i s ∈ (total d).orth (C.L ⊓ (get d j).ker) := by
    intro y hy
    rw [put_pair]
    exact hs _ ⟨y,hy,rfl⟩
  rw [orth_inf, AddSubgroup.mem_sup] at he
  obtain ⟨x,hx,y,hy,e⟩ := he
  have ey : y = put d j (get d j y) := by
    suffices ∀ k, get d k y = get d k (put d j (get d j y)) from funext this
    intro k
    by_cases h : k = j
    · subst k; simp
    · rw [put_other d h]
      apply (d k).nd
      intro z
      rw [symm, ← put_pair, (total d).symm]
      exact hy _ (show get d j (put d k z) = 0 from put_other d (Ne.symm h) _)
  refine ⟨-get d j y, ?_⟩
  rw [map_neg, ← ey, ← e, add_neg_cancel_right]
  exact (C.lag x).mpr hx

theorem dichotomy {i j : ι} (hne : i ≠ j) : C.W i j = ⊥ ∨ C.W i j = ⊤ := by
  apply (C.atoms i).2
  apply split_mixed
  rintro x _ ⟨w, hw, rfl⟩ u hu
  obtain ⟨v,hv,rfl⟩ := C.onto i x
  obtain ⟨t,ht⟩ := C.supported i j hu
  let z := put d i u + put d j t
  have h0 : get d j w = 0 := hw.2
  have h₁ := C.van _ (C.L.add_mem hv hw.1)
  have h₂ := C.van _ (C.L.add_mem hv ht)
  have h₃ := C.van _ (C.L.add_mem (C.L.add_mem hv ht) hw.1)
  have e := sub_eq_zero.mpr (show
      (∑ k, (d k).h (get d k (v+w))) - (∑ k, (d k).h (get d k v)) =
      (∑ k, (d k).h (get d k (v+z+w))) - (∑ k, (d k).h (get d k (v+z))) by
    rw [h₁, C.van v hv, h₂, h₃])
  simp only [← sum_sub_distrib] at e
  rw [sum_eq_single i] at e
  · simpa [z, put_other d hne] using sub_eq_zero.mp e
  · intro k _ hk
    by_cases hkj : k = j
    · subst k; simp [h0]
    · simp [z, put_other d hk, put_other d hkj]
  · simp

end Cancel
end Data

namespace Data.Cancel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → Data} (C : Cancel d)

theorem kill (i : ι) (v : (d i).A) (S : Finset ι) (hi : i ∈ S)
    (full : ∀ j ∈ S, i ≠ j → C.W i j = ⊤)
    (f : ∀ i, (d i).A → ℚ) (van : ∀ x ∈ C.L, ∑ j ∈ S, f j (get d j x) = 0) :
    ∀ a, f i (a+v) = f i a := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases he : ∃ j ∈ S, i ≠ j
    · obtain ⟨j,hj,hne⟩ := he
      have hv : v ∈ C.W i j := by rw [full j hj hne]; trivial
      obtain ⟨w, hw, ew⟩ := hv
      have hjw : get d j w = 0 := hw.2
      let g := fun (k : ι) (x : (d k).A) => f k (x + get d k w) - f k x
      have hg (x) (hx : x ∈ C.L) : ∑ k ∈ S.erase j, g k (get d k x) = 0 := by
        rw [sum_erase_eq_sub hj]
        simp only [g, ← map_add, sum_sub_distrib, van x hx, van _ (C.L.add_mem hx hw.1)]
        simp [hjw]
      have hd := ih (S.erase j) (erase_ssubset hj) (mem_erase.mpr ⟨hne,hi⟩)
        (fun k hk => full k (mem_of_mem_erase hk)) g hg
      apply diff_const
      intro x
      simpa [g, ew] using (hd x).symm
    · have hs : S = {i} := by
        ext j
        simp only [mem_singleton]
        exact ⟨fun hj => (not_ne_iff.mp (fun h => he ⟨j,hj,h⟩)).symm, fun e => e ▸ hi⟩
      have hz (x) : f i x = 0 := by
        obtain ⟨y,hy,rfl⟩ := C.onto i x
        simpa [hs] using van y hy
      exact fun a => (hz _).trans (hz _).symm

theorem find_pair {i : ι} (hn : Nontrivial (d i).A) :
    ∃ j, i ≠ j ∧ C.W i j = ⊥ := by
  by_contra! h
  obtain ⟨x,hx⟩ := exists_ne (0 : (d i).A)
  apply hx
  apply (d i).period
  exact C.kill i x univ (mem_univ _) (fun j _ e => (C.dichotomy e).resolve_left (h j e))
    (fun j => (d j).h) C.van

theorem partner {i j : ι} (hij : C.W i j = ⊥) (x : (d i).A) :
    ∃ y, put d i x + put d j y ∈ C.L :=
  C.supported i j (by rw [hij, orth_bot]; trivial)

theorem reverse {i j : ι} (hn : Nontrivial (d i).A) (hne : i ≠ j)
    (hij : C.W i j = ⊥) : Nontrivial (d j).A ∧ C.W j i = ⊥ := by
  obtain ⟨x,hx⟩ := exists_ne (0 : (d i).A)
  obtain ⟨y,hy⟩ := C.partner hij x
  have ny : y ≠ 0 := by
    rintro rfl
    exact hx (C.noPure i (by simpa using hy))
  refine ⟨⟨y,0,ny⟩, (C.dichotomy hne.symm).resolve_right ?_⟩
  intro htop
  apply ny
  apply (d j).nd
  intro z
  obtain ⟨u,hu,rfl⟩ := (show z ∈ C.W j i by rw [htop]; trivial)
  have hh := (C.lag _).mp hy _ hu.1
  have hz : get d i u = 0 := hu.2
  simpa [add, put_pair, hz] using hh

theorem unique {i j k : ι} (hn : Nontrivial (d i).A) (hj : i ≠ j) (hk : i ≠ k)
    (hij : C.W i j = ⊥) (hik : C.W i k = ⊥) : j = k := by
  by_contra h
  obtain ⟨x,hx⟩ := exists_ne (0 : (d i).A)
  obtain ⟨y,hy⟩ := C.partner hij x
  apply hx
  apply (d i).nd
  intro v
  obtain ⟨w,hw⟩ := C.partner hik v
  have hh := (C.lag _).mp hy _ hw
  rw [add, put_pair, put_pair] at hh
  simpa [put_other d hk, put_other d hj.symm, put_other d h] using hh

theorem sign_pair {i j : ι} (hn : Nontrivial (d i).A) (hne : i ≠ j)
    (hij : C.W i j = ⊥) : (d i).sign = -(d j).sign := by
  choose f hf using C.partner hij
  choose g hg using C.partner (C.reverse hn hne hij).2
  have left (x) : g (f x) = x := by
    apply sub_eq_zero.mp
    apply C.noPure i
    rw [map_sub]
    have hh := C.L.sub_mem (hg (f x)) (hf x)
    rw [add_comm (put d i x), add_sub_add_left_eq_sub] at hh
    exact hh
  have right (x) : f (g x) = x := by
    apply sub_eq_zero.mp
    apply C.noPure j
    rw [map_sub]
    have hh := C.L.sub_mem (hf (g x)) (hg x)
    rw [add_comm (put d j x), add_sub_add_left_eq_sub] at hh
    exact hh
  apply sign_rev (D := d i) (E := d j) ⟨f,g,left,right⟩
  intro x y
  have hh := (C.lag _).mp (hf x) _ (hf y)
  rw [add, put_pair, put_pair] at hh
  simp [put_other d hne, put_other d hne.symm] at hh
  exact eq_neg_of_add_eq_zero_right hh

theorem balance (C : Cancel d) : ∑ i, (d i).sign = 0 := by
  classical
  let R := fun i j => if Nontrivial (d i).A then i ≠ j ∧ C.W i j = ⊥ else i = j
  have ex (i) : ∃ j, R i j := by
    unfold R
    by_cases h : Nontrivial (d i).A
    · simp only [ite_eq_left h]
      exact C.find_pair h
    · exact ⟨i, by simp [h]⟩
  choose f hf using ex
  have hh (i) : f (f i) = i ∧ (d (f i)).sign = -(d i).sign := by
    have a := hf i
    have b := hf (f i)
    unfold R at a b
    by_cases h : Nontrivial (d i).A
    · rw [ite_eq_left h] at a
      have rev := C.reverse h a.1 a.2
      rw [ite_eq_left rev.1] at b
      exact ⟨C.unique rev.1 b.1 (Ne.symm a.1) b.2 rev.2, C.sign_pair rev.1 (Ne.symm a.1) rev.2⟩
    · rw [ite_eq_right h] at a
      have subs := not_nontrivial_iff_subsingleton.mp h
      rw [← a, ← a]
      simp [sign]
  let e : Equiv.Perm ι := ⟨f,f,fun i => (hh i).1,fun i => (hh i).1⟩
  have eq := Equiv.sum_comp e (fun i => (d i).sign)
  change ∑ i, (d (f i)).sign = _ at eq
  simp_rw [fun i => (hh i).2, sum_neg_distrib] at eq
  omega

end Data.Cancel

/-! ## Reduction and resolution into irreducible families -/

namespace Data

/-- A reduction is a surjective correspondence defined on the annihilator
of its kernel. It preserves the form and the exact rational lift. -/
structure Red (D E : Data) where
  R : D.A → E.A → Prop
  zero : R 0 0
  add : ∀ {x y u v}, R x u → R y v → R (x+y) (u+v)
  neg : ∀ {x u}, R x u → R (-x) (-u)
  onto : ∀ u, ∃ x, R x u
  sat : ∀ x, (∀ y, R y 0 → D.b x y = 0) → ∃ u, R x u
  pair : ∀ {x y u v}, R x u → R y v → D.b x y = E.b u v
  val : ∀ {x u}, R x u → D.h x = E.h u

namespace Red
variable {D E F : Data}

def comp (P : Red D E) (Q : Red E F) : Red D F where
  R x z := ∃ y, P.R x y ∧ Q.R y z
  zero := ⟨0,P.zero,Q.zero⟩
  add := by
    rintro _ _ _ _ ⟨y,h,g⟩ ⟨z,i,j⟩
    exact ⟨_,P.add h i,Q.add g j⟩
  neg := by
    rintro _ _ ⟨y,h,g⟩
    exact ⟨_,P.neg h,Q.neg g⟩
  onto z := by
    obtain ⟨y,hy⟩ := Q.onto z
    obtain ⟨x,hx⟩ := P.onto y
    exact ⟨x,y,hx,hy⟩
  sat x hx := by
    obtain ⟨y,hy⟩ := P.sat x (fun v hv => hx v ⟨0,hv,Q.zero⟩)
    have h (w) (hw : Q.R w 0) : E.b y w = 0 := by
      obtain ⟨v,hv⟩ := P.onto w
      exact (P.pair hy hv).symm.trans (hx v ⟨w,hv,hw⟩)
    obtain ⟨z,hz⟩ := Q.sat y h
    exact ⟨z,y,hy,hz⟩
  pair := by
    rintro _ _ _ _ ⟨y,h,g⟩ ⟨z,i,j⟩
    exact (P.pair h i).trans (Q.pair g j)
  val := by
    rintro _ _ ⟨y,h,g⟩
    exact (P.val h).trans (Q.val g)

variable (P : Red D E)

def dom : AddSubgroup D.A where
  carrier := {x | ∃ y, P.R x y}
  zero_mem' := ⟨_, P.zero⟩
  add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,g⟩; exact ⟨_, P.add h g⟩
  neg_mem' := by rintro _ ⟨_,h⟩; exact ⟨_,P.neg h⟩

theorem rad {x : D.A} (hx : x ∈ D.orth P.dom) : P.R x 0 := by
  obtain ⟨u,hu⟩ := P.sat x (fun y hy => hx y ⟨_,hy⟩)
  have e : u = 0 := by
    apply E.nd
    intro v
    obtain ⟨y,hy⟩ := P.onto v
    exact (P.pair hu hy).symm.trans (hx y ⟨_,hy⟩)
  rwa [e] at hu

theorem descend (P : Red D E) {L : AddSubgroup D.A} (hL : D.lag L) (hv : ∀ x ∈ L, D.h x = 0) :
    ∃ L' : AddSubgroup E.A, E.lag L' ∧ ∀ x ∈ L', E.h x = 0 := by
  let L' : AddSubgroup E.A :=
    { carrier := {u | ∃ x ∈ L, P.R x u}
      zero_mem' := ⟨_,L.zero_mem,P.zero⟩
      add_mem' := by
        rintro _ _ ⟨_,h,g⟩ ⟨_,i,j⟩
        exact ⟨_,L.add_mem h i, P.add g j⟩
      neg_mem' := by rintro _ ⟨_,h,g⟩; exact ⟨_,L.neg_mem h,P.neg g⟩ }
  refine ⟨L', ?_, ?_⟩
  · intro u
    constructor
    · rintro ⟨x,hx,hu⟩ _ ⟨y,hy,hw⟩
      exact (P.pair hu hw).symm.trans ((hL x).mp hx _ hy)
    · intro ha
      obtain ⟨x,hx⟩ := P.onto u
      have hm : x ∈ D.orth (L ⊓ P.dom) := by
        rintro y ⟨hy, v,hv'⟩
        exact (P.pair hx hv').trans (ha v ⟨_,hy,hv'⟩)
      rw [orth_inf, AddSubgroup.mem_sup] at hm
      obtain ⟨y,hy,z,hz,e⟩ := hm
      refine ⟨y,(hL _).mpr hy, ?_⟩
      have h := P.add hx (P.neg (P.rad hz))
      rwa [← e, add_neg_cancel_right, neg_zero, add_zero] at h
  · rintro _ ⟨x,hx,hu⟩
    exact (P.val hu).symm.trans (hv x hx)

variable {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    {d : ι → Data} {f : ∀ i, κ i → Data}

def combine (Q : ∀ i, Red (d i) (total (f i))) :
    Red (total d) (total fun z : Sigma κ => f z.1 z.2) where
  R x y := ∀ i, (Q i).R (get d i x) (fun j => y ⟨i,j⟩)
  zero i := (Q i).zero
  add h k i := (Q i).add (h i) (k i)
  neg h i := (Q i).neg (h i)
  onto y := by
    choose x hx using fun i => (Q i).onto (fun j => y ⟨i,j⟩)
    exact ⟨x,hx⟩
  sat x h := by
    classical
    have ha (i : ι) (u) (hu : (Q i).R u 0) : (d i).b (get d i x) u = 0 := by
      rw [symm, ← put_pair, (total d).symm]
      apply h
      intro k
      by_cases he : k = i
      · subst k; rw [put_get]; exact hu
      · rw [put_other d he]; exact (Q k).zero
    choose y hy using fun i => (Q i).sat _ (ha i)
    exact ⟨fun z => y z.1 z.2,hy⟩
  pair h k := by
    simp only [total, Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => (Q i).pair (h i) (k i)
  val h := by
    simp only [total, Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => (Q i).val (h i)

end Red
end Data

namespace Data
variable {D : Data}

theorem smaller {S : AddSubgroup D.A} (h : S ≠ ⊤) : Nat.card S < Nat.card D.A := by
  by_contra! ha
  apply h
  exact AddSubgroup.eq_of_le_of_card_ge le_top (by simpa using ha)

theorem quotient_exists {U : AddSubgroup D.A} (ha : D.allowed U) (ne : U ≠ ⊥) :
    ∃ E : Data, Nonempty (Red D E) ∧ Nat.card E.A < Nat.card D.A ∧
      (Nat.card D.A : ZMod 4) = Nat.card E.A := by
  let S := D.orth U
  let K := U.comap S.subtype
  let A := S ⧸ K
  let π : S →+ A := QuotientAddGroup.mk' K
  have sur : Surjective π := QuotientAddGroup.mk'_surjective K
  choose s hs using fun y => sur y
  have diff (x : S) : (x : D.A) - s (π x) ∈ U := by
    have e : π (x - s (π x)) = 0 := by rw [map_sub, hs, sub_self]
    exact (show x - s (π x) ∈ K from (QuotientAddGroup.eq_zero_iff _).mp e)
  have hb (x y : S) : D.b (s (π x)) (s (π y)) = D.b x y := by
    have h₁ := y.property _ (diff x)
    have h₂ := (s (π x)).property _ (diff y)
    rw [D.symm, subL, sub_eq_zero] at h₁ h₂
    rw [D.symm] at h₂
    rw [h₁, h₂, D.symm]
  have hh (x : S) : D.h (s (π x)) = D.h x := by
    have h := ha.2 _ (diff x) _ (s (π x)).property
    simpa using h.symm
  have hk : Nat.card K = Nat.card U :=
    Nat.card_congr
      (show K ≃ U from
        ⟨fun x => ⟨x.1,x.2⟩, fun y => ⟨⟨y.1, ha.1 y.2⟩,y.2⟩,
          fun _ => rfl, fun _ => rfl⟩)
  have hc : Nat.card D.A = Nat.card A * Nat.card U ^ 2 := by
    rw [← D.orth_card U, K.card_eq_card_quotient_mul_card_addSubgroup, hk,
      sq, mul_assoc]
  have hd : Nat.card A ∣ Nat.card D.A := ⟨_, hc⟩
  let E : Data :=
    { A := A
      odd := D.odd.of_dvd_nat hd
      b x y := D.b (s x) (s y)
      symm x y := D.symm _ _
      add := by
        intro a b c
        obtain ⟨x,rfl⟩ := sur a
        obtain ⟨y,rfl⟩ := sur b
        obtain ⟨z,rfl⟩ := sur c
        rw [← map_add, hb, hb, hb, AddSubgroup.coe_add, D.add]
      nd := by
        intro x hx
        have h : (s x : D.A) ∈ D.orth (D.orth U) := by
          intro y hy
          have e := hb (s x) ⟨y,hy⟩
          rw [hs] at e
          exact e.symm.trans (hx _)
        rw [orth_orth] at h
        have hz : π (s x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (show s x ∈ K from h)
        exact (hs x).symm.trans hz
      h x := D.h (s x)
      hz := by simpa [D.hz] using hh 0
      frac x := D.frac _ }
  refine ⟨E, ?_, ?_, ?_⟩
  · refine ⟨{ R := fun x y => ∃ hx : x ∈ S, π ⟨x,hx⟩ = y
              zero := ⟨S.zero_mem,map_zero π⟩
              add := ?_
              neg := ?_
              onto := fun y => ⟨_,(s y).property,hs y⟩
              sat := ?_
              pair := ?_
              val := ?_ }⟩
    · rintro x y _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩
      exact ⟨S.add_mem hx hy, map_add π ⟨x,hx⟩ ⟨y,hy⟩⟩
    · rintro x _ ⟨hx,rfl⟩
      exact ⟨S.neg_mem hx,map_neg π ⟨x,hx⟩⟩
    · intro x hx
      have hm : x ∈ S := by
        intro y hy
        exact hx y ⟨ha.1 hy, (QuotientAddGroup.eq_zero_iff _).mpr
          (show (⟨y,ha.1 hy⟩ : S) ∈ K from hy)⟩
      exact ⟨_, hm, rfl⟩
    · rintro x y _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩
      exact (hb ⟨x,hx⟩ ⟨y,hy⟩).symm
    · rintro x _ ⟨hx,rfl⟩
      exact (hh ⟨x,hx⟩).symm
  · have n : S ≠ ⊤ := by
      intro ht
      exact ne (by rw [← D.orth_orth U, show D.orth U = ⊤ from ht, orth_top])
    exact lt_of_le_of_lt (Nat.card_le_card_of_surjective π sur) (smaller n)
  · change (Nat.card D.A : ZMod 4) = (Nat.card A : ZMod 4)
    obtain ⟨n,hn⟩ := D.odd.of_dvd_nat U.card_addSubgroup_dvd_card
    rw [hc, hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat]
    have e : ∀ x : ZMod 4, (2*x+1)^2=1 := by decide
    rw [e, mul_one]

end Data

namespace Data
variable {D : Data} {S : AddSubgroup D.A}

theorem swapSplit (e : D.splitOff S) : D.splitOff (D.orth S) := by
  unfold splitOff
  rw [orth_orth, inf_comm]
  exact ⟨e.1, fun x hx y hy => by rw [add_comm, e.2 y hy x hx, add_comm]⟩

theorem decompose (e : D.splitOff S) (x : D.A) :
    ∃ a : S, ∃ b : D.orth S, x = a.val + b.val := by
  have h : S ⊔ D.orth S = ⊤ := by
    have he := congrArg D.orth e.1
    rwa [orth_inf, orth_orth, orth_bot, sup_comm] at he
  have hx : x ∈ S ⊔ D.orth S := by rw [h]; trivial
  obtain ⟨a,ha,b,hb,he⟩ := AddSubgroup.mem_sup.mp hx
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,he.symm⟩

def restrict (D : Data) (S : AddSubgroup D.A) (e : D.splitOff S) : Data where
  A := S
  odd := D.odd.of_dvd_nat S.card_addSubgroup_dvd_card
  b x y := D.b x y
  symm _ _ := D.symm _ _
  add _ _ _ := D.add ..
  nd := by
    intro x hx
    have h : (x : D.A) ∈ S ⊓ D.orth S := ⟨x.property,fun y hy => hx ⟨y,hy⟩⟩
    rw [e.1] at h
    exact Subtype.ext h
  h x := D.h x
  hz := D.hz
  frac _ := D.frac _

theorem split_pair (a c : S) (b f : D.orth S) :
    D.b (a.val + b.val) (c.val + f.val) = D.b a c + D.b b f := by
  rw [D.add, D.addR, D.addR, D.symm a.val f.val, f.property _ a.property,
    b.property _ c.property, add_zero, zero_add]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → Data} {g : κ → Data}

def joinRed (e : D.splitOff S) (P : Red (D.restrict S e) (total d))
    (Q : Red (D.restrict (D.orth S) (swapSplit e)) (total g)) :
    Red D (total (Sum.elim d g)) where
  R x y := ∃ a : S, ∃ b : D.orth S, x = a.val + b.val ∧
    P.R a (fun i => y (.inl i)) ∧ Q.R b (fun j => y (.inr j))
  zero := ⟨0,0, (zero_add _).symm, P.zero, Q.zero⟩
  add := by
    rintro _ _ _ _ ⟨a,b,rfl,ha,hb⟩ ⟨c,f,rfl,hc,hf⟩
    exact ⟨a+c,b+f, add_add_add_comm .., P.add ha hc, Q.add hb hf⟩
  neg := by
    rintro _ _ ⟨a,b,rfl,ha,hb⟩
    exact ⟨-a,-b,neg_add _ _, P.neg ha,Q.neg hb⟩
  onto := by
    intro y
    obtain ⟨a,ha⟩ := P.onto (fun i => y (.inl i))
    obtain ⟨b,hb⟩ := Q.onto (fun j => y (.inr j))
    exact ⟨_,a,b,rfl,ha,hb⟩
  sat := by
    intro x hx
    obtain ⟨a,b,rfl⟩ := decompose e x
    have h₁ (c : S) (hc : P.R c 0) : D.b a c = 0 := by
      have h := hx _ ⟨c,0,rfl,hc,Q.zero⟩
      rwa [split_pair, AddSubgroup.coe_zero, zeroR, add_zero] at h
    have h₂ (f : D.orth S) (hf : Q.R f 0) : D.b b f = 0 := by
      have h := hx _ ⟨0,f,rfl,P.zero,hf⟩
      rwa [split_pair, AddSubgroup.coe_zero, zeroR, zero_add] at h
    obtain ⟨u,hu⟩ := P.sat a h₁
    obtain ⟨v,hv⟩ := Q.sat b h₂
    let y : Vec (Sum.elim d g) := fun z => Sum.rec (motive := fun k => ((Sum.elim d g) k).A)
      (fun i => u i) (fun j => v j) z
    exact ⟨y,a,b,rfl,hu,hv⟩
  pair := by
    rintro _ _ _ _ ⟨a,b,rfl,ha,hb⟩ ⟨c,f,rfl,hc,hf⟩
    rw [split_pair]
    simp only [total, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (P.pair ha hc) (Q.pair hb hf)
  val := by
    rintro _ _ ⟨a,b,rfl,ha,hb⟩
    rw [e.2 _ a.property _ b.property]
    simp only [total, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (P.val ha) (Q.val hb)

end Data

namespace Data

structure Resolution (D : Data) where
  I : Type
  [ft : Fintype I]
  d : I → Data
  red : Red D (total d)
  atoms : ∀ i, (d i).atom
  par : (Nat.card D.A : ZMod 4) = 1 + 2 * ((∑ i, (d i).sign : ℤ) : ZMod 4)

attribute [instance] Resolution.ft

def oneRed (D : Data) : Red D (total (fun _ : Unit => D)) where
  R x y := x = y ()
  zero := rfl
  add h k := congrArg₂ (· + ·) h k
  neg h := congrArg Neg.neg h
  onto y := ⟨_,rfl⟩
  sat x _ := ⟨fun _ => x,rfl⟩
  pair := by rintro _ _ _ _ rfl rfl; simp [total]
  val := by rintro _ _ rfl; simp [total]

theorem resolve (D : Data) : Nonempty (Resolution D) := by
  classical
  induction D using (measure (fun X : Data => Nat.card X.A)).wf.induction with
  | h D ih =>
    by_cases r : ∀ U, D.allowed U → U = ⊥
    · by_cases s : ∀ S, D.splitOff S → S = ⊥ ∨ S = ⊤
      · refine ⟨{ I := Unit, d := fun _ => D, red := oneRed D,
                  atoms := fun _ => ⟨r,s⟩, par := ?_ }⟩
        simpa using sign_card D
      · push Not at s
        obtain ⟨S,e,ne,lt⟩ := s
        have lt' : D.orth S ≠ ⊤ := by
          intro eq
          exact ne (by rw [← D.orth_orth S, eq, orth_top])
        obtain ⟨p⟩ := ih (D.restrict S e) (smaller lt)
        obtain ⟨q⟩ := ih (D.restrict _ (swapSplit e)) (smaller lt')
        refine ⟨{ I := p.I ⊕ q.I, d := Sum.elim p.d q.d, red := joinRed e p.red q.red,
                  atoms := fun i => by cases i with
                    | inl j => exact p.atoms j
                    | inr k => exact q.atoms k
                  par := ?_ }⟩
        have hp : (Nat.card S : ZMod 4) = _ := p.par
        have hq : (Nat.card (D.orth S) : ZMod 4) = _ := q.par
        rw [← D.orth_card S, Nat.cast_mul, hp, hq, Fintype.sum_sum_type, Int.cast_add]
        have id4 : ∀ a b : ZMod 4, (1+2*b)*(1+2*a)=1+2*(a+b) := by decide
        exact id4 _ _
    · push Not at r
      obtain ⟨U,h,ne⟩ := r
      obtain ⟨E,⟨p⟩,lt,e⟩ := quotient_exists h ne
      obtain ⟨q⟩ := ih E lt
      exact ⟨{ I := q.I, d := q.d, red := p.comp q.red, atoms := q.atoms,
               par := e.trans q.par }⟩

def singleton (D : Data) (h : D.atom) : Resolution D where
  I := Unit
  d _ := D
  red := oneRed D
  atoms _ := h
  par := by simpa using sign_card D

open Classical in
def res (D : Data) := if h : D.atom then singleton D h else Classical.choice (resolve D)

def charge (D : Data) : ℤ := ∑ i, (D.res.d i).sign

theorem atom_charge (D : Data) (h : D.atom) : D.charge = D.sign := by
  classical
  have he : D.res = singleton D h := by unfold res; split <;> simp_all
  unfold charge
  rw [he]
  change (∑ _ : Unit, D.sign) = _
  simp

theorem small_atom (D : Data) (h : ∀ S : AddSubgroup D.A, S = ⊥ ∨ S = ⊤) : D.atom := by
  refine ⟨fun S e => ?_, fun S _ => h S⟩
  rcases h S with hz | rfl
  · exact hz
  · exact le_bot_iff.mp (by simpa only [orth_top] using e.1)

theorem trivial_charge (D : Data) (h : Nat.card D.A = 1) : D.charge = 0 := by
  have hs : D.atom := by
    apply D.small_atom
    intro S
    left
    symm
    refine AddSubgroup.eq_of_le_of_card_ge bot_le ?_
    rw [AddSubgroup.card_bot, ← h]
    exact Nat.card_le_card_of_injective S.subtype Subtype.val_injective
  rw [D.atom_charge hs]
  simp [sign,h]

theorem prime_charge (D : Data) (h : (Nat.card D.A).Prime)
    (h3 : Nat.card D.A % 4 = 3) : D.charge = 1 ∨ D.charge = -1 := by
  have hs : D.atom := by
    apply D.small_atom
    intro S
    rcases h.eq_one_or_self_of_dvd _ S.card_addSubgroup_dvd_card with h' | h'
    · left
      exact (AddSubgroup.eq_of_le_of_card_ge bot_le (by rw [h', AddSubgroup.card_bot])).symm
    · right
      exact AddSubgroup.eq_of_le_of_card_ge le_top (by simp [h'])
  rw [D.atom_charge hs]
  unfold sign
  split_ifs <;> simp_all

theorem sum_zero {ι : Type} [Fintype ι] {d : ι → Data} (h : SliceData d) :
    ∑ i, (d i).charge = 0 := by
  classical
  let κ := fun i => (d i).res.I
  let f := fun i => (d i).res.d
  let g := fun z : Sigma κ => f z.1 z.2
  let P : Red (total d) (total g) := Red.combine (fun i => (d i).res.red)
  obtain ⟨L,hL,hv⟩ := h
  obtain ⟨M,hM,hw⟩ := P.descend (L := L) hL hv
  let C : Cancel g := ⟨M,hM,hw,fun z => (d z.1).res.atoms z.2⟩
  have hh := C.balance
  rw [Fintype.sum_sigma] at hh
  exact hh

end Data

theorem obstruct (D : Data) (h : Nat.card D.A % 4 = 3) (r : ℕ) (hr : 0 < r) :
    ¬ SliceData (fun _ : Fin r => D) := by
  intro hs
  have e : (r : ℤ) * D.charge = 0 := by simpa using Data.sum_zero hs
  have hz := (mul_eq_zero.mp e).resolve_left (by omega)
  have hp : (Nat.card D.A : ZMod 4) = 1 + 2 * (D.charge : ZMod 4) := D.res.par
  have hh : (Nat.card D.A : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod (Nat.card D.A) 4, h]
    rfl
  rw [hz, hh] at hp
  norm_num at hp
  exact (by decide : (3 : ZMod 4) ≠ 1) hp

/-! ## Character extension and the branched disk sequence -/

namespace Data
variable {D : Data}

theorem order_product {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    Nat.card A = Nat.card f.range * Nat.card f.ker := by
  rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

theorem character_extension {H : Type} [AddCommGroup H] (u : D.A →+ H) (x : D.A)
    (hx : x ∈ D.orth u.ker) : ∃ χ : H →+ T, ∀ y, χ (u y) = D.b x y := by
  let f : D.A →+ T := AddMonoidHom.mk' (D.b x) (D.addR x)
  let g : (D.A ⧸ u.ker) →+ T := QuotientAddGroup.lift u.ker f
    (fun y hy => hx y hy)
  let e := QuotientAddGroup.quotientKerEquivRange u
  let l : u.range →+ T := g.comp e.symm.toAddMonoidHom
  obtain ⟨χ,hχ⟩ := (Module.Baer.of_divisible T).extension_property_addMonoidHom
    u.range.subtype Subtype.val_injective l
  refine ⟨χ,fun y => ?_⟩
  have eq := DFunLike.congr_fun hχ (e (QuotientAddGroup.mk y))
  change χ (u y) = g (e.symm (e (QuotientAddGroup.mk y))) at eq
  rw [e.symm_apply_apply] at eq
  exact eq

theorem perp_vanish {S : AddSubgroup D.A} (h : ∀ x ∈ D.orth S, D.h x = 0) :
    D.orth S ≤ S := by
  have hz (x) (hx : x ∈ D.orth S) : D.b x x = 0 := by rw [← D.frac, h x hx]; simp
  intro x hx
  have hm : x+x ∈ D.orth (D.orth S) := by
    intro y hy
    have he := hz _ ((D.orth S).add_mem hx hy)
    rw [D.add, D.addR, D.addR, hz x hx, hz y hy, D.symm y x, zero_add, add_zero] at he
    rw [D.add, he]
  rw [D.orth_orth] at hm
  have ho := D.odd.of_dvd_nat (addOrderOf_dvd_natCard x)
  obtain ⟨n,hn⟩ := ho
  have e := addOrderOf_nsmul_eq_zero x
  rw [hn, succ_nsmul, mul_comm, mul_smul, two_smul] at e
  exact (eq_neg_of_add_eq_zero_right e).symm ▸ S.neg_mem (S.nsmul_mem hm n)

theorem fromSequence {p : ℕ} (e : DiskSequence D p) :
    ∃ L : AddSubgroup D.A, D.lag L ∧ ∀ x ∈ L, D.h x = 0 := by
  obtain ⟨A,B,H,J,ga,gb,gh,gj,fa,fb,fh,fj,i,δ,u,v,_,a,b,ii,iδ,δu,uv,vv,hv⟩ := e
  have hi := order_product i
  rw [i.ker_eq_bot ii, AddSubgroup.card_bot, mul_one, iδ] at hi
  have hd := order_product δ
  rw [δu, ← hi, a] at hd
  have he := order_product v
  rw [AddMonoidHom.range_eq_top.mpr vv, AddSubgroup.card_top, ← uv, mul_comm] at he
  have hu : Nat.card u.range = Nat.card u.ker :=
    Nat.mul_right_cancel Nat.card_pos (he.symm.trans (b.symm.trans hd))
  have hc := order_product u
  rw [hu] at hc
  have hn : Nat.card (D.orth u.ker) = Nat.card u.ker :=
    Nat.mul_right_cancel Nat.card_pos ((D.orth_card u.ker).trans hc)
  have hz (x) (hx : x ∈ D.orth u.ker) : D.h x = 0 := by
    obtain ⟨χ,hχ⟩ := character_extension u x hx
    exact hv x χ hχ
  have h := AddSubgroup.eq_of_le_of_card_ge (perp_vanish hz) hn.ge
  refine ⟨u.ker,fun x => ?_,by rwa [h] at hz⟩
  exact (show x ∈ u.ker ↔ x ∈ D.orth u.ker from by rw [h])

end Data

/-! ## Integral Seifert forms and the double-cover presentation -/

open Matrix

namespace Seifert

theorem det_sum (A B : Seifert) : (A.sum B).det = A.det * B.det := by
  let M := fromBlocks A.V (0 : Matrix A.I B.I ℤ) 0 B.V
  change (M + Mᵀ).det.natAbs = _
  unfold M
  rw [fromBlocks_transpose, fromBlocks_add, transpose_zero, transpose_zero,
    add_zero, add_zero, det_fromBlocks_zero₂₁, Int.natAbs_mul]
  rfl

theorem det_opp (A : Seifert) : A.opp.det = A.det := by
  change (-A.V + (-A.V)ᵀ).det.natAbs = _
  rw [transpose_neg, ← neg_add, det_neg]
  simp [det, Int.natAbs_mul]

theorem det_ne (A : Seifert) : A.det ≠ 0 := by
  let f : ℤ →+* ZMod 2 := Int.castRingHom _
  have h : (A.V + A.Vᵀ).map f = (A.V - A.Vᵀ).map f := by
    ext i j
    simp [CharTwo.sub_eq_add]
  intro hz
  have eq := congrArg Matrix.det h
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← RingHom.map_det, Int.natAbs_eq_zero.mp hz, map_zero] at eq
  exact (A.skew.map f).ne_zero eq.symm

theorem metabolic_square {A : Seifert} (h : A.Metabolic) : ∃ k : ℕ, A.det = k^2 := by
  obtain ⟨n,e,P,hP,hz⟩ := h
  let M := Pᵀ * A.V.submatrix e e * P
  let H := M + Mᵀ
  have h₀ : H.toBlocks₁₁ = 0 := by
    ext i j
    change M (.inl i) (.inl j) + M (.inl j) (.inl i) = 0
    exact (congrArg₂ (· + ·) (congrFun (congrFun hz i) j)
      (congrFun (congrFun hz j) i)).trans (zero_add _)
  have h₁ : H.toBlocks₂₁ = H.toBlocks₁₂ᵀ := by
    ext i j
    exact add_comm _ _
  have hH : H = Pᵀ * ((A.V + A.Vᵀ).submatrix e e) * P := by
    simp [H,M, submatrix_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc, transpose_submatrix]
  have hdet : H.det.natAbs = A.det := by
    have hp : P.det.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hP
    rw [hH, det_mul, det_mul, det_transpose, det_submatrix_equiv_self,
      Int.natAbs_mul, Int.natAbs_mul, hp, one_mul, mul_one]
    rfl
  let s := Equiv.sumComm (Fin n) (Fin n)
  have hs : H.submatrix id s =
      fromBlocks H.toBlocks₁₂ 0 H.toBlocks₂₂ H.toBlocks₁₂ᵀ := by
    rw [← h₀, ← h₁]
    ext i j
    cases i <;> cases j <;> rfl
  have hh := congrArg Matrix.det hs
  rw [det_permute', det_fromBlocks_zero₁₂, det_transpose] at hh
  refine ⟨H.toBlocks₁₂.det.natAbs, ?_⟩
  have he := congrArg Int.natAbs hh
  rw [Int.cast_id, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp (Equiv.Perm.sign s).isUnit,
    one_mul, hdet, Int.natAbs_mul] at he
  exact he.trans (sq _).symm

theorem parity {A B : Seifert} (h : A.Related B) {p : ℕ} (hp : p.Prime) :
    multiplicity p A.det % 2 = multiplicity p B.det % 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := metabolic_square h
  rw [det_sum, det_opp] at hk
  have e := congrArg (multiplicity p) hk
  rw [padicValNat.mul A.det_ne B.det_ne, padicValNat.pow] at e
  omega

theorem det_twist (n : ℤ) : (twist n).det = (4*n+1).natAbs := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![-1,1;0,n]
  change (M + Mᵀ).det.natAbs = _
  have h : (M+Mᵀ).det = -(4*n+1) := by simp [M, det_fin_two, Function.swap, Matrix.vecHead, Matrix.vecTail]; ring
  rw [h, Int.natAbs_neg]

end Seifert

namespace Seifert

theorem isoVector {A : Seifert} [Nonempty A.I] (h : A.Metabolic) :
    ∃ v : A.I → ℤ, v ≠ 0 ∧ ∑ j, (∑ i, v i * A.V i j) * v j = 0 := by
  obtain ⟨n,e,P,hP,hz⟩ := h
  obtain ⟨k⟩ : Nonempty (Fin n) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty A.I)
    cases e.symm x with
    | inl j => exact ⟨j⟩
    | inr j => exact ⟨j⟩
  let v : A.I → ℤ := fun i => P (e.symm i) (.inl k)
  refine ⟨v, ?_, ?_⟩
  · intro hv
    apply hP.ne_zero
    apply det_eq_zero_of_column_eq_zero (.inl k)
    intro i
    simpa [v] using congrFun hv (e i)
  · have hkk := congrFun (congrFun hz k) k
    change (Pᵀ * A.V.submatrix e e * P) (.inl k) (.inl k) = 0 at hkk
    rw [← Equiv.sum_comp e]
    simp only [← Equiv.sum_comp e (fun i => v i * A.V i _), v, Equiv.symm_apply_apply]
    simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply] using hkk

theorem evenSquares (x y : ℕ) {p : ℕ} (hp : p.Prime) (hp4 : p%4=3) :
    Even (multiplicity p (x^2 + y^2)) := by
  by_cases h : x^2 + y^2 = 0
  · rw [h, padicValNat_zero_right]; exact Even.zero
  by_cases h₁ : p ∣ x^2 + y^2
  · exact Nat.padicValNat_def ▸ Nat.eq_sq_add_sq_iff.mp ⟨x,y,rfl⟩ p (Nat.mem_primeFactors.mpr ⟨hp,h₁,h⟩) hp4
  · rw [padicValNat.eq_zero_of_not_dvd h₁]; exact Even.zero

theorem val21 : multiplicity 3 21 = 1 := by
  rw [show 21 = 3*7 by rfl, padicValNat.mul (by decide) (by decide),
    padicValNat.self (by decide), padicValNat.eq_zero_of_not_dvd (by decide), add_zero]

theorem aniso {a b c d : ℤ} (h : a^2+b^2 = 21*(c^2+d^2)) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have he : a.natAbs^2 + b.natAbs^2 = 21*(c.natAbs^2 + d.natAbs^2) := by
    zify
    simpa only [Int.natCast_natAbs,sq_abs]
  by_cases hcd : c.natAbs^2 + d.natAbs^2 = 0
  · rw [hcd, mul_zero] at he
    simp at hcd he
    exact ⟨he.1,he.2,hcd⟩
  have hp : Nat.Prime 3 := by decide
  have ab := evenSquares a.natAbs b.natAbs hp rfl
  have cd := evenSquares c.natAbs d.natAbs hp rfl
  rw [he, padicValNat.mul (by decide) hcd,
    val21] at ab
  obtain ⟨k,hk⟩ := ab
  obtain ⟨l,hl⟩ := cd
  omega

theorem five_twice : ¬ (five.sum five).Metabolic := by
  intro h
  let I := Fin 2 ⊕ Fin 2
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![-1,1;0,5]
  let A := five.sum five
  let _ : Nonempty A.I := ⟨(Sum.inl 0 : I)⟩
  obtain ⟨v,hv,he⟩ := isoVector h
  change ∑ j : I, (∑ i : I, v i * fromBlocks M 0 0 M i j) * v j = 0 at he
  change I → ℤ at v
  simp [I,M,Fintype.sum_sum_type,Fin.sum_univ_two] at he
  have hh := aniso (a := 2*v (.inl 0)-v (.inl 1)) (b := 2*v (.inr 0)-v (.inr 1))
    (c := v (.inl 1)) (d := v (.inr 1)) (by linear_combination -4 * he)
  apply hv
  change (v : I → ℤ) = 0
  funext z
  cases z with
  | inl i => fin_cases i <;> simp <;> omega
  | inr i => fin_cases i <;> simp <;> omega

end Seifert

namespace Seifert

private abbrev FourIndex := (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)

private def graphRows (j : Fin 2) : Fin 4 → FourIndex :=
  ![.inl (.inl j), .inl (.inr j), .inr (.inl j), .inr (.inr j)]

private def shuffle : (Fin 4 ⊕ Fin 4) ≃ FourIndex :=
  Equiv.ofBijective (Sum.elim (graphRows 1) (graphRows 0)) (by
    change Injective (Sum.elim (graphRows 1) (graphRows 0)) ∧
      Surjective (Sum.elim (graphRows 1) (graphRows 0))
    unfold Injective Surjective
    decide)

private def B : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,0,1,2; 0,0,-2,1; 1,-2,1,0; 2,1,0,1]

theorem five_four : ((five.sum five).sum (five.sum five)).Metabolic := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![-1,1;0,5]
  let T := fromBlocks M 0 0 M
  let P : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ := fromBlocks 1 0 B 1
  let N := fromBlocks T 0 0 T
  refine ⟨4, shuffle, P, ?_, ?_⟩
  · simp [P]
  · have hu : N.submatrix shuffle shuffle =
        fromBlocks (5 : Matrix (Fin 4) (Fin 4) ℤ) 0 1 (-1) := by
      ext i j
      cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;> rfl
    have hs : Bᵀ = B := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hq : 5 + B + B * (-1 : Matrix (Fin 4) (Fin 4) ℤ) * B = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [B, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply] <;> rfl
    change (Pᵀ * N.submatrix shuffle shuffle * P).toBlocks₁₁ = 0
    rw [hu]
    simp only [P, fromBlocks_transpose, transpose_one, hs, transpose_zero,
      fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, zero_add, hq]
    rfl

end Seifert

theorem Seifert.cover_size (A : Seifert) : Nat.card A.cover = A.det := by
  let M := A.V + A.Vᵀ
  have h : M.det ≠ 0 := fun e => A.det_ne (Int.natAbs_eq_zero.mpr e)
  let f := M.mulVecLin
  have hin : Injective f := Matrix.mulVec_injective_of_det_ne_zero h
  let e := LinearEquiv.ofInjective f hin
  have hq := Submodule.natAbs_det_equiv (LinearMap.range f) e
  change (LinearMap.det (Matrix.toLin' M)).natAbs = Nat.card A.cover at hq
  rw [LinearMap.det_toLin'] at hq
  exact hq.symm

theorem Presented.size {A : Seifert} {p : ℕ} {D : Data}
    (h : Presented A p D) (hp : p.Prime) :
    Nat.card D.A = p ^ multiplicity p A.det := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite A.cover := Nat.finite_of_card_ne_zero (by rw [A.cover_size]; exact A.det_ne)
  obtain ⟨P,⟨e⟩⟩ := h
  change Nat.card (Multiplicative D.A) = _
  rw [Nat.card_congr e.toEquiv, Sylow.card_eq_multiplicity,
    ← Nat.card_congr (Multiplicative.ofAdd (α := A.cover)), Seifert.cover_size, Nat.factorization_def _ hp]

/-- At a simple prime every datum on a line of the given order fits the presentation. -/
theorem presentedAtSimplePrime {A : Seifert} {D : Data} {p : ℕ} (hp : p.Prime)
    (h : multiplicity p A.det = 1) (hd : Nat.card D.A = p) : Presented A p D := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite A.cover := Nat.finite_of_card_ne_zero (by rw [A.cover_size]; exact A.det_ne)
  let P := Classical.choice (inferInstance : Nonempty (Sylow p (Multiplicative A.cover)))
  have hc : Nat.card P = p := by
    rw [Sylow.card_eq_multiplicity, ← Nat.card_congr (Multiplicative.ofAdd (α := A.cover)),
      Seifert.cover_size, Nat.factorization_def _ hp, h, pow_one]
  exact ⟨P,⟨mulEquivOfPrimeCardEq (G := Multiplicative D.A) hd hc⟩⟩

/-! ## Consequences for the geometric inputs -/

theorem threePower {p m : ℕ} (h : p%4=3) (e : m%2=1) : p^m%4=3 := by
  have hp : (p : ZMod 4) = -1 := by
    rw [← ZMod.natCast_mod p 4, h]
    decide
  have hu := (Nat.odd_iff.mpr e).neg_one_pow (α := ZMod 4)
  have he : ((p^m : ℕ) : ZMod 4) = 3 := by rw [Nat.cast_pow, hp, hu]; decide
  exact (congrArg ZMod.val he).trans (by decide)

theorem matrixObstruct {A : Seifert} {p : ℕ} {D : Data} (hp : p.Prime)
    (hp4 : p%4=3) (ho : multiplicity p A.det % 2 = 1) (h : Presented A p D)
    {r : ℕ} (hr : 0 < r) : ¬ SliceData (fun _ : Fin r => D) :=
  obstruct D (by rw [h.size hp]; exact threePower hp4 ho) r hr

theorem val_five {A : Seifert} (h : A.Related Seifert.five) :
    multiplicity 3 A.det % 2 = 1 := by
  rw [Seifert.parity h (by decide : Nat.Prime 3), Seifert.five,
    Seifert.det_twist, show (4*(5:ℤ)+1).natAbs = 21 by rfl, Seifert.val21]

theorem geomObstruct {t : Mode} {V : Knot → Seifert} {p : ℕ}
    (h : SignatureInput t V p) (hp : p.Prime) (hp4 : p%4=3)
    {K : Knot} (ho : multiplicity p (V K).det % 2 = 1)
    {r : ℕ} (hr : 0 < r) : ¬ Slice t (chain (fun _ : Fin r => K)) := by
  obtain ⟨d,pres,van⟩ := h
  exact fun hs => matrixObstruct hp hp4 ho (pres K) hr (van _ hs)

section Groups

variable {C G : Type} [AddCommGroup C] [AddCommGroup G]
    {g : Seifert → G} {c : Knot → C} {t : Mode} {V : Knot → Seifert}

theorem algRelated (ag : Algebraic g) (A B : Seifert) : g A = g B ↔ A.Related B := by
  rw [Seifert.Related, ← ag.2.2.2, ag.2.1, ag.2.2.1, add_neg_eq_zero]

theorem algFour (ag : Algebraic g) : addOrderOf (g Seifert.five) = 4 := by
  have h₁ := (ag.2.2.2 _).mpr Seifert.five_four
  have h₂ := mt (ag.2.2.2 _).mp Seifert.five_twice
  simp only [ag.2.1] at h₁ h₂
  have h4 : addOrderOf (g Seifert.five) ∣ 4 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, show 4 = 2+2 by rfl, add_smul, two_smul]
    exact h₁
  have h2 : ¬ addOrderOf (g Seifert.five) ∣ 2 := by
    rwa [addOrderOf_dvd_iff_nsmul_eq_zero, two_smul]
  exact (by decide : ∀ n ∈ (4 : ℕ).divisors, ¬ n ∣ 2 → n = 4) _
    (Nat.mem_divisors.mpr ⟨h4, by decide⟩) h2

theorem noTorsionLift (cc : Concordance t c) (ag : Algebraic g)
    (h : SignatureInput t V 3) (φ : C →+ G) (lev : ∀ K, φ (c K) = g (V K))
    {x : C} (hx : φ x = g Seifert.five) : addOrderOf x = 0 := by
  obtain ⟨K,rfl⟩ := cc.1 x
  by_contra hn
  rw [lev] at hx
  have ho := val_five ((algRelated ag _ _).mp hx)
  apply geomObstruct h (by decide) rfl ho (Nat.pos_of_ne_zero hn)
  rw [← cc.2]
  simp

theorem noSection (cc : Concordance t c) (ag : Algebraic g)
    (h : SignatureInput t V 3) (φ : C →+ G) (lev : ∀ K, φ (c K) = g (V K)) :
    ¬ Splits φ := by
  rintro ⟨s,hs⟩
  have e := noTorsionLift cc ag h φ lev (hs _)
  have hd : addOrderOf (s (g Seifert.five)) ∣ addOrderOf (g Seifert.five) :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero])
  rw [e, algFour ag] at hd
  norm_num at hd

end Groups

section Groups
variable {C : Type} [AddCommGroup C] {t : Mode} {c : Knot → C} {V : Knot → Seifert}
  {p : ℕ}

theorem descendCharge (cc : Concordance t c) (d : Knot → Data)
    (h : ∀ {n : ℕ} (K : Fin n → Knot), Slice t (chain K) → SliceData (fun i => d (K i))) :
    ∃ F : C →+ ℤ, ∀ K, F (c K) = (d K).charge := by
  choose r hr using cc.1
  have hz {n : ℕ} (K : Fin n → Knot) (e : ∑ i, c (K i) = 0) :
      ∑ i, (d (K i)).charge = 0 :=
    Data.sum_zero (h K ((cc.2 _).mp e))
  have hneg (K : Knot) : (d K).charge + (d (r (-c K))).charge = 0 := by
    have he := hz ![K,r (-c K)] (by simp [Fin.sum_univ_two,hr])
    simpa [Fin.sum_univ_two] using he
  let f := fun x => (d (r x)).charge
  have hadd (x y) : f (x+y) = f x + f y := by
    have he := hz ![r x,r y,r (-(x+y))] (by simp [Fin.sum_univ_three,hr,← add_assoc])
    have e := hneg (r (x+y))
    rw [hr, neg_add_rev] at e
    simp [Fin.sum_univ_three] at he
    unfold f
    omega
  refine ⟨AddMonoidHom.mk' f hadd, fun K => ?_⟩
  have e := hneg (r (c K))
  rw [hr] at e
  exact add_right_cancel (e.trans (hneg K).symm)

theorem parityCharge (D : Data) (hp4 : p%4=3) {m : ℕ} (h : Nat.card D.A = p ^ m) :
    D.charge % 2 = (m : ℤ)%2 := by
  have hp : (p : ZMod 4) = -1 := by
    rw [← ZMod.natCast_mod p 4,hp4]
    decide
  have e : (Nat.card D.A : ZMod 4) = 1+2*(D.charge : ZMod 4) := D.res.par
  rw [h, Nat.cast_pow, hp] at e
  have hc := ZMod.val_intCast (n := 4) D.charge
  have he := congrArg ZMod.val e
  rw [ZMod.val_add, ZMod.val_mul, show (1 : ZMod 4).val = 1 by rfl,
    show (2 : ZMod 4).val = 2 by rfl] at he
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, show (1 : ZMod 4).val = 1 by rfl] at he
    rw [Nat.even_iff] at hm
    omega
  · rw [hm.neg_one_pow, show (-1 : ZMod 4).val = 3 by rfl] at he
    rw [Nat.odd_iff] at hm
    omega

theorem makeDetector (cc : Concordance t c) (hp : p.Prime) (hp4 : p%4=3)
    (H : SignatureInput t V p) : ∃ F, Detect c V p F := by
  obtain ⟨d,hd,hv⟩ := H
  obtain ⟨F,hF⟩ := descendCharge cc d hv
  refine ⟨F, fun K => ?_⟩
  dsimp only
  rw [hF]
  have e := (hd K).size hp
  refine ⟨parityCharge _ hp4 e, ?_, ?_⟩
  · intro h
    exact (d K).trivial_charge (by rw [e,h,pow_zero])
  · intro h
    apply (d K).prime_charge <;> rw [e,h,pow_one] <;> assumption

end Groups

section Families
variable {I C : Type} [AddCommGroup C] {t : Mode} {c : Knot → C} {V : Knot → Seifert}
  {p : I → ℕ} {J : I → Knot}

theorem projected (cc : Concordance t c) (m : MarkedFamily V p J)
    (hs : ∀ i, SignatureInput t V (p i)) :
    ∃ P : C →+ (I →₀ ℤ),
      (∀ i, P (c (J i)) = Finsupp.single i 1) ∧
      (∀ K i, P (c K) i % 2 = (multiplicity (p i) (V K).det : ℤ) % 2) ∧
      (∀ K, (V K).det = 1 → P (c K) = 0) := by
  classical
  obtain ⟨hi,hp,hone,hoff⟩ := m
  choose f hf using fun i => makeDetector cc (hp i).1 (hp i).2 (hs i)
  let g (x : C) (i : I) := f i (c (J i)) * f i x
  have ev (i) : f i (c (J i)) = 1 ∨ f i (c (J i)) = -1 := (hf i (J i)).2.2 (hone i)
  have fs (x : C) : (Function.support (g x)).Finite := by
    obtain ⟨K,rfl⟩ := cc.1 x
    apply (((V K).det.primeFactors.finite_toSet).preimage hi.injOn).subset
    intro i hx
    change p i ∈ (V K).det.primeFactors
    refine Nat.mem_primeFactors.mpr ⟨(hp i).1,?_,(V K).det_ne⟩
    by_contra hd
    apply hx
    exact mul_eq_zero_of_right _ ((hf i K).2.1 (padicValNat.eq_zero_of_not_dvd hd))
  let P : C →+ (I →₀ ℤ) := AddMonoidHom.mk' (fun x => Finsupp.ofSupportFinite (g x) (fs x))
    (by
      intro x y
      ext i
      change g (x+y) i = g x i + g y i
      simp [g,mul_add])
  refine ⟨P, ?_, ?_, ?_⟩
  · intro j
    ext i
    change g (c (J j)) i = _
    by_cases h : i = j
    · subst j
      rcases ev i with e | e <;> simp [g,e]
    · simp [g,(hf i (J j)).2.1 (hoff i j h),Finsupp.single_eq_of_ne h]
  · intro K i
    change g (c K) i % 2 = _
    have e := (hf i K).1
    unfold g
    rcases ev i with h | h <;> rw [h] <;> simp only [one_mul, neg_mul] <;> omega
  · intro K h
    ext i
    change g (c K) i = 0
    unfold g
    rw [(hf i K).2.1 (by rw [h, padicValNat_one_right]), mul_zero]

theorem retract {P : C →+ (I →₀ ℤ)} {k : I → C}
    (h : ∀ i, P (k i) = Finsupp.single i 1) (a : I →₀ ℤ) :
    P (Finsupp.linearCombination ℤ k a) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single i n =>
    rw [Finsupp.linearCombination_single, map_zsmul, h, Finsupp.smul_single]
    simp

theorem independent_mod_two {P : C →+ (I →₀ ℤ)} {k : I → C}
    (h : ∀ i j, P (k j) i % 2 = Finsupp.single j (1 : ℤ) i % 2)
    (a : I →₀ ℤ) (ha : P (Finsupp.linearCombination ℤ k a) = 0) : a = 0 := by
  classical
  let F := Finsupp.linearCombination ℤ k
  have par (b : I →₀ ℤ) (i : I) : P (F b) i % 2 = b i % 2 := by
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply]
      omega
    | single j n =>
      unfold F
      rw [Finsupp.linearCombination_single, map_zsmul, Finsupp.smul_apply,
        smul_eq_mul, Int.mul_emod, h]
      by_cases hij : i = j
      · subst i; simp
      · simp [Finsupp.single_eq_of_ne hij]
  have van (i : I) (b : I →₀ ℤ) (hb : P (F b) = 0) : b i = 0 := by
    induction b using (measure fun b : I →₀ ℤ => (b i).natAbs).wf.induction with
    | h b ih =>
      by_contra hn
      let u : I →₀ ℤ := b.mapRange (fun z => z / 2) (by decide)
      have e : u + u = b := by
        ext j
        have hh := par b j
        rw [hb, Finsupp.zero_apply] at hh
        change b j / 2 + b j / 2 = b j
        omega
      have hu : P (F u) = 0 := by
        rw [← e, map_add, map_add] at hb
        ext j
        have hv := DFunLike.congr_fun hb j
        rw [Finsupp.add_apply,Finsupp.zero_apply] at hv
        exact show P (F u) j = 0 by omega
      have hi := DFunLike.congr_fun e i
      rw [Finsupp.add_apply] at hi
      have hx := ih u (show (u i).natAbs < (b i).natAbs by omega) hu
      omega
  exact Finsupp.ext fun i => van i a ha

end Families

section Families
variable {I C : Type} [AddCommGroup C] {t : Mode} {c : Knot → C} {V : Knot → Seifert}
  {p q : I → ℕ} {J : I → Knot}

theorem markedOfPairs (hi : Injective p) (hp : ∀ i, (p i).Prime ∧ p i % 4 = 3)
    (hq : ∀ i, (q i).Prime) (hd : ∀ i j, p i ≠ q j)
    (hJ : ∀ i, (V (J i)).det = p i * q i) : MarkedFamily V p J := by
  have ne (i j : I) : ¬ p i ∣ q j := by
    intro h
    exact hd i j (((hq j).eq_one_or_self_of_dvd _ h).resolve_left (hp i).1.ne_one)
  refine ⟨hi,hp,fun i => ?_,fun i j hij => ?_⟩
  · have : Fact (p i).Prime := ⟨(hp i).1⟩
    rw [hJ,padicValNat.mul (hp i).1.ne_zero (hq i).ne_zero, padicValNat.self (hp i).1.one_lt,
      padicValNat.eq_zero_of_not_dvd (ne i i),add_zero]
  · rw [hJ]
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    exact hij (hi (((hp j).1.eq_one_or_self_of_dvd _
      (((hp i).1.dvd_mul.mp h).resolve_right (ne i j))).resolve_left (hp i).1.ne_one))

theorem retractionAndLifts (cc : Concordance t c) (m : MarkedFamily V p J)
    (hs : ∀ i, SignatureInput t V (p i)) :
    ∃ P : C →+ (I →₀ ℤ),
      (∀ a, P (Finsupp.linearCombination ℤ (fun i => c (J i)) a) = a) ∧
      ∀ (Y : I → Knot), (∀ i, (V (Y i)).Related (V (J i))) →
      ∀ a, Negligible c V (Finsupp.linearCombination ℤ (fun i => c (Y i)) a) → a = 0 := by
  classical
  obtain ⟨P,diag,par,hz⟩ := projected cc m hs
  refine ⟨P, retract (k := fun i => c (J i)) diag, ?_⟩
  intro Y hY a ha
  refine independent_mod_two (P := P) (k := fun i => c (Y i)) (fun i j => ?_) a ?_
  · rw [← diag, par, par]
    exact_mod_cast Seifert.parity (hY j) (m.2.1 i).1
  obtain ⟨n,hn,he⟩ := ha
  have le : AddSubgroup.closure {y | ∃ K, c K = y ∧ (V K).det = 1} ≤ P.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨K,rfl,hK⟩
    exact hz K hK
  have hh := AddMonoidHom.mem_ker.mp (le he)
  rw [map_nsmul] at hh
  ext i
  have e := DFunLike.congr_fun hh i
  rw [Finsupp.smul_apply,Finsupp.zero_apply,nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by omega)

end Families

/-! ## Locked contracts -/

theorem finiteLift : FiniteLift_Stmt :=
  ⟨Data.charge, fun D => D.res.par, fun _ h => Data.sum_zero h⟩

theorem noMultiple : NoMultiple_Stmt := obstruct

theorem sequence : Sequence_Stmt := fun _ _ h => Data.fromSequence h

theorem matrixParity : MatrixParity_Stmt := by
  intro A B h
  obtain ⟨k,hk⟩ := Seifert.metabolic_square h
  rw [Seifert.det_sum, Seifert.det_opp] at hk
  exact ⟨⟨k,hk⟩,fun _ hp => Seifert.parity h hp⟩

theorem primaryOrder : PrimaryOrder_Stmt :=
  fun A => ⟨A.cover_size,fun _ _ hp h => h.size hp⟩

theorem twist : Twist_Stmt := by
  refine ⟨?_,Seifert.five_four,Seifert.five_twice⟩
  rw [Seifert.five,Seifert.det_twist]
  rfl

theorem allRepresentatives : AllRepresentatives_Stmt := by
  intro A h
  have h₃ := val_five h
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h₇ : multiplicity 7 A.det % 2 = 1 := by
    rw [Seifert.parity h (by decide : Nat.Prime 7), twist.1, show 21 = 7*3 by rfl,
      padicValNat.mul (by decide) (by decide), padicValNat.self (by decide),
      padicValNat.eq_zero_of_not_dvd (by decide)]
  refine ⟨h₃,h₇,?_⟩
  rintro _ (rfl | rfl) D hD r hr
  · exact matrixObstruct (by decide) rfl h₃ hD hr
  · exact matrixObstruct (by decide) rfl h₇ hD hr

theorem diskBridge : DiskBridge_Stmt := by
  rintro _ _ _ ⟨d,h,k⟩
  refine ⟨d,h,?_⟩
  intro n K s
  obtain ⟨L,hl,hv⟩ := Data.fromSequence (k K s)
  exact ⟨L,hl,hv⟩

theorem unsliceableGivenSignatures : UnsliceableGivenSignatures_Stmt := by
  intro t V p hp hp4 h K ho r hr
  exact geomObstruct h hp hp4 ho hr

theorem detectorGivenSignatures : DetectorGivenSignatures_Stmt := by
  intro t V p C _ c cc hp hp4 h
  exact makeDetector cc hp hp4 h

theorem nonSplittingGivenSignatures : NonSplittingGivenSignatures_Stmt := by
  intro t V C G _ _ c g φ cc ag lev h
  exact ⟨algFour ag,fun _ => noTorsionLift cc ag h φ lev,noSection cc ag h φ lev⟩

theorem summandGivenSignatures : SummandGivenSignatures_Stmt := by
  intro t V C I _ c p q J cc hi hp hq hd hJ hs
  exact retractionAndLifts cc (markedOfPairs hi hp hq hd hJ) hs

end Frontier.Review02Levine
