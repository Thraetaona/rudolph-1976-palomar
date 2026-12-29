module

public import Frontier.Portfolio02Boundary.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.Portfolio02Boundary

noncomputable section

open Frontier.Portfolio02Packets
open Finset Frontier.Review02Levine

theorem arrange : Arrange_Stmt := by
  intro A _ _ X Y _ _ f g h
  have he : ∀ a, Fintype.card {x // f x = a} = Fintype.card {y // g y = a} := by
    intro a
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hm := h a
    rw [sum_boole,sum_boole] at hm
    exact_mod_cast hm
  let e := fun a => Fintype.equivOfCardEq (he a)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

abbrev copies {A : Type} (w : A → ℤ) := Σ a : A, Fin (w a).toNat

theorem sumCopies {A C : Type} [Fintype A] [AddCommGroup C] {w : A → ℤ}
    (hw : ∀ i, 0 ≤ w i) (h : A → C) :
    (∑ i : copies w, h i.1) = ∑ i, w i • h i := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [sum_const,card_univ,Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul ℤ _ _).symm.trans (by rw [Int.toNat_of_nonneg (hw i)])

variable (B : Pairing) {r : ℕ}

theorem rowEntry (x : Fin r → B.A) (a : B.A) :
    row B x a = ∑ j, if x j = a then (1:ℤ) else 0 := by
  simp only [row,Finset.sum_apply,Pi.single_apply]
  simp [eq_comm]

theorem leftCount (L : AddSubgroup (Fin r → B.A)) [Fintype L]
    (w : L → ℤ) (hw : ∀ i, 0 ≤ w i) (a : B.A) :
    (∑ i : copies w × Fin r, if i.1.1.val i.2 = a then (1:ℤ) else 0) =
      tally B L w a := by
  rw [Fintype.sum_prod_type]
  simp only [← rowEntry B]
  rw [sumCopies hw (fun x : L => row B x.val a)]
  change _ = (∑ x : L, w x • row B x.val) a
  simp only [Finset.sum_apply, Pi.smul_apply]

theorem rightCount (z : B.A → ℤ) (hz : ∀ i, 0 ≤ z i) (a : B.A) (n : ℕ) :
    (∑ i : Fin n × copies z, if i.2.1 = a then (1:ℤ) else 0) = (n:ℤ) * z a := by
  rw [Fintype.sum_prod_type]
  dsimp only
  have he := sumCopies hz (fun b => if b = a then (1:ℤ) else 0)
  simp only [he]
  simp

variable {p d : ℕ} {H : Type} [AddCommGroup H] [Finite H]

theorem assemble (u : (Fin r → B.A) →+ H) (hh : Nat.card H = p^d) (hp : p.Prime)
    (L : AddSubgroup (Fin r → B.A)) [Fintype L]
    (hχ : ∀ x : L, ∃ χ : H →+ T, ∀ v, χ (u v) = ∑ j, B.b (x.val j) (v j))
    (k : ℕ) (w : L → ℤ) (z : B.A → ℤ) (h : Packet B p L k w z) :
    BoundaryFamily B p d r u := by
  obtain ⟨hk,hw,hz,ht,hph⟩ := h
  choose χ hc using hχ
  let f := fun i : copies w × Fin r => i.1.1.val i.2
  let g := fun q : Fin (p^k) × copies z => q.2.1
  have eq : ∀ a, (∑ i, if f i = a then (1:ℤ) else 0) =
      ∑ q, if g q = a then (1:ℤ) else 0 := by
    intro a
    unfold f g
    rw [leftCount B L w (fun x => (hw x).1),rightCount B z hz,ht,
      Pi.smul_apply,smul_eq_mul,Nat.cast_pow]
  obtain ⟨e,he⟩ := arrange _ _ _ f g eq
  have hsum : (∑ y : copies z, B.b y.1 y.1) ≠ 0 := by
    rw [sumCopies hz (fun a => B.b a a)]
    exact hph
  have hY : Nonempty (copies z) := by
    by_contra! hn
    exact hsum (by simp)
  have hX : Nonempty (copies w) := by
    obtain ⟨y⟩ := hY
    exact ⟨(e.symm (⟨0,pow_pos hp.pos _⟩,y)).1⟩
  refine ⟨k,copies w,copies z,inferInstance,inferInstance,hk,hX,hY,
    fun x => χ x.1,fun y => y.1,e,?_,?_,hsum⟩
  · intro i y
    have := Fintype.ofFinite H
    rw [← map_nsmul,← hh,Nat.card_eq_fintype_card,card_nsmul_eq_zero,map_zero]
  · intro i v
    rw [hc]
    exact sum_congr rfl fun j _ => congrArg (fun a => B.b a (v j)) (he (i,j)).symm

theorem single (u : (Fin r → B.A) →+ H) (hh : Nat.card H = p^d) (hp : p.Prime)
    (hr : 0 < r) (x : Fin r → B.A) (hn : (∑ j, B.b (x j) (x j)) ≠ 0)
    (χ : H →+ T) (hc : ∀ v, χ (u v) = ∑ j, B.b (x j) (v j)) :
    BoundaryFamily B p d r u := by
  refine ⟨1,Fin (p^1),Fin r,inferInstance,inferInstance,by decide,
    ⟨⟨0,pow_pos hp.pos _⟩⟩,⟨⟨0,hr⟩⟩,fun _ => χ,x,Equiv.refl _,?_,fun _ => hc,hn⟩
  intro i y
  rw [← map_nsmul,← hh]
  have := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card,card_nsmul_eq_zero,map_zero]

/-- Make a representative that is zero on the whole zero locus of
    the self-pairing. No integer vanishing of a geometric invariant
    is used to test isotropy. -/
def normalize (D : Data) : Data := by
  classical
  exact { D with
    h := fun x => if D.b x x = 0 then 0 else D.h x
    hz := by simp
    frac := fun x => by
      by_cases h : D.b x x = 0
      · simp [h]
      · simp [h,D.frac] }

theorem largeImage : LargeImage_Stmt := by
  classical
  intro B p m r d hp h4 hm hB hr H gH fH hH u hsize
  obtain ⟨h,hh⟩ := existsLift B
  let D : Data := {
    A := B.A, odd := B.odd, b := B.b, symm := B.symm, add := B.add, nd := B.nd
    h := fun x => if x = 0 then 0 else h x
    hz := by simp
    frac := fun x => by
      by_cases hx : x = 0
      · subst x
        have hb : B.b 0 0 = 0 := by simpa using (B.add 0 0 0).symm
        simp [hb]
      · simpa only [ite_eq_right hx] using hh x }
  let E := normalize (Data.total (fun _ : Fin r => D))
  let L : AddSubgroup (Fin r → B.A) := E.orth u.ker
  have hc : ∀ x : L, ∃ χ : H →+ T, ∀ v, χ (u v) = ∑ j, B.b (x.val j) (v j) :=
    fun x => Data.character_extension (D := E) u x.val x.property
  by_cases ha : ∀ x : L, (∑ j, B.b (x.val j) (x.val j)) = 0
  · have hv : ∀ x ∈ E.orth u.ker, E.h x = 0 := by
      intro x hx
      have he : (Data.total (fun _ : Fin r => D)).b x x = 0 := ha ⟨x,hx⟩
      exact ite_eq_left he
    have hs : Nat.card L = Nat.card u.range :=
      Nat.mul_right_cancel (Nat.card_pos (α := u.ker)) ((E.orth_card u.ker).trans (Data.order_product u))
    have heq : L = u.ker := AddSubgroup.eq_of_le_of_card_ge
      (Data.perp_vanish (D := E) (S := u.ker) hv) (hs.symm ▸ hsize)
    have hdual : SelfDual B L := by
      intro x
      change x ∈ L ↔ x ∈ E.orth L
      rw [heq]
      exact show x ∈ u.ker ↔ x ∈ L from by rw [heq]
    let _ := Fintype.ofFinite L
    obtain ⟨k,w,z,hp'⟩ := positivePacket B p m hp h4 hm hB r hr L hdual
    exact assemble B u hH hp L hc k w z hp'
  · push Not at ha
    obtain ⟨x,hx⟩ := ha
    obtain ⟨χ,hχ⟩ := hc x
    exact single B u hH hp hr x.val hx χ hχ

theorem diskBoundary : DiskBoundary_Stmt := by
  refine ⟨twist.2,?_⟩
  intro V hv B hB J₀ J₁ H J₂ g₀ g₁ g g₂ f₀ f₁ f f₂ d i δ u v hH a b ii iδ δu uv vv
  have hi := Data.order_product i
  rw [i.ker_eq_bot ii, AddSubgroup.card_bot, mul_one, iδ] at hi
  have hd := Data.order_product δ
  rw [δu, ← hi, a] at hd
  have he := Data.order_product v
  rw [AddMonoidHom.range_eq_top.mpr vv, AddSubgroup.card_top, ← uv, mul_comm] at he
  have hu : Nat.card u.range = Nat.card u.ker :=
    Nat.mul_right_cancel Nat.card_pos (he.symm.trans (b.symm.trans hd))
  exact largeImage B 3 _ 4 d (by decide) (by decide) (val_five hv) hB (by decide)
    H hH u hu.ge

end

end Frontier.Portfolio02Boundary
