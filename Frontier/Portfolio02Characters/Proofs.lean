module

public import Frontier.Portfolio02Characters.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.Portfolio02Characters

noncomputable section

open Frontier.Portfolio02Packets
open Finset Frontier.Review02Levine

open Frontier.Portfolio02Boundary
open FurtherTheory.CassonGordonTau

def fromQ : QZ →+ T := QuotientAddGroup.lift (AddSubgroup.zmultiples (1:ℚ)) reduction (by
  intro q h
  obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  change reduction _ = 0
  rw [map_zsmul,show reduction 1 = 0 from by
    change (((1:ℚ):ℝ):T) = 0
    simp, smul_zero])

theorem fromQ_inj : Function.Injective fromQ := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨q,rfl⟩ : ∃ q : ℚ, (q:QZ) = x := QuotientAddGroup.mk_surjective x
  change (((q:ℚ):ℝ):T) = 0 at hx
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).1 hx
  apply (AddCircle.coe_eq_zero_iff (1:ℚ)).2
  refine ⟨n,?_⟩
  simp only [zsmul_eq_mul,mul_one] at hn ⊢
  exact_mod_cast hn

variable {H : Type} [AddCommGroup H] [Finite H]

theorem killed {G : Type} [AddCommGroup G] [Finite G] (x : G) : Nat.card G • x = 0 := by
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card,card_nsmul_eq_zero]

theorem primary (V : Seifert) (hn : Nat.card H = V.det) :
    ∃ P : AddSubgroup H, Nat.card P = Modulus V ∧ Nat.Coprime (Nat.card P) (Nat.card (H ⧸ P)) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S := Classical.choice (inferInstance : Nonempty (Sylow 3 (Multiplicative H)))
  let P : AddSubgroup H :=
    { carrier := {x | Multiplicative.ofAdd x ∈ S}
      zero_mem' := S.one_mem
      add_mem' := fun hx hy => S.mul_mem hx hy
      neg_mem' := fun hx => S.inv_mem hx }
  let e : P ≃ S :=
    { toFun x := ⟨Multiplicative.ofAdd x.val,x.property⟩
      invFun x := ⟨Multiplicative.toAdd x.val,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : Nat.card P = Modulus V := by
    rw [Nat.card_congr e,Sylow.card_eq_multiplicity,← Nat.card_congr (Multiplicative.ofAdd (α := H)),
      hn,Nat.factorization_def _ Nat.prime_three]
  refine ⟨P,hc,?_⟩
  have ha : (Nat.card H).factorization 3 = multiplicity 3 V.det := by
    rw [hn,Nat.factorization_def _ Nat.prime_three]
  have hq : Nat.card (H ⧸ P) ≠ 0 := Nat.card_pos.ne'
  rw [P.card_eq_card_quotient_mul_card_addSubgroup,Nat.factorization_mul hq Nat.card_pos.ne',
    Finsupp.add_apply,hc,Nat.factorization_pow_self Nat.prime_three] at ha
  have hnd : ¬3 ∣ Nat.card (H ⧸ P) :=
    (((Nat.factorization_eq_zero_iff _ _).1 (Nat.add_right_cancel
      (ha.trans (zero_add _).symm))).resolve_left (not_not.mpr Nat.prime_three)).resolve_right hq
  rw [hc]
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr hnd).pow_left _

theorem killCompl (P : AddSubgroup H) (y : H) : Nat.card (H ⧸ P) • y ∈ P := by
  rw [← QuotientAddGroup.eq_zero_iff]
  change (QuotientAddGroup.mk' P) _ = 0
  rw [map_nsmul,killed]

theorem projectPair (l : H →+ H →+ QZ) (P : AddSubgroup H)
    (h : Nat.Coprime (Nat.card P) (Nat.card (H ⧸ P))) :
    ∃ n : ℤ, (∀ y : H, n • y ∈ P) ∧ ∀ (a : P) (y : H), l a (n • y) = l a y := by
  obtain ⟨s,t,hst⟩ := h.isCoprime
  refine ⟨t * (Nat.card (H ⧸ P) : ℤ),?_,?_⟩
  · intro y
    rw [mul_smul,Nat.cast_smul_eq_nsmul]
    exact P.zsmul_mem (killCompl _ _) t
  intro a y
  have ha : (Nat.card P : ℤ) • l a.val y = 0 := by
    have hm : Nat.card P • a.val = 0 := congrArg Subtype.val (killed a)
    have he := DFunLike.congr_fun (map_nsmul l (Nat.card P) a.val) y
    rw [hm,map_zero,AddMonoidHom.zero_apply,AddMonoidHom.smul_apply] at he
    rw [Nat.cast_smul_eq_nsmul]
    exact he.symm
  rw [map_zsmul]
  have he := congrArg (fun z : ℤ => z • l a.val y) hst
  rw [add_smul,mul_smul,ha,smul_zero,zero_add,one_smul] at he
  exact he

theorem onPrimary (B : Pairing) (e : ℕ) (he : e%2 = 1) (hB : Nat.card B.A = 3^e)
    (L : AddSubgroup (Fin 4 → B.A))
    (his : ∀ v ∈ L, ∀ w ∈ L, ∑ j, B.b (v j) (w j) = 0) :
    ∃ (k : ℕ) (X Y : Type) (_ : Fintype X) (_ : Fintype Y),
      0 < k ∧ Nonempty X ∧ Nonempty Y ∧
      ∃ (a : Y → B.A) (σ : X × Fin 4 ≃ Fin (3^k) × Y),
        (∀ i, ∀ v ∈ L, ∑ j, B.b (a (σ (i,j)).2) (v j) = 0) ∧
        (∑ y, B.b (a y) (a y)) ≠ 0 := by
  classical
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
  let E := Data.total (fun _ : Fin 4 => D)
  let u := QuotientAddGroup.mk' L
  have hu : u.ker = L := by ext x; exact QuotientAddGroup.eq_zero_iff _
  have inc : L ≤ E.orth L := fun _ hv => his _ hv
  have hc : Nat.card (E.orth L) = Nat.card u.range := by
    apply Nat.mul_right_cancel (Nat.card_pos (α := L))
    have h' := Data.order_product u
    rw [hu] at h'
    exact (E.orth_card L).trans h'
  have hs : Nat.card u.ker ≤ Nat.card u.range := by
    rw [hu,← hc]
    exact Nat.card_le_card_of_injective _ (Set.inclusion_injective inc)
  have hpow : Nat.card ((Fin 4 → B.A) ⧸ L) ∣ 3^(e*4) := by
    rw [pow_mul,← hB,show Nat.card B.A ^ 4 = Nat.card (Fin 4 → B.A) from by simp]
    exact L.card_quotient_dvd_card
  obtain ⟨d,-,hd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hpow
  obtain ⟨k,X,Y,fx,fy,hk,nx,ny,χ,a,σ,-,hv,hn⟩ :=
    largeImage B 3 e 4 d (by decide) (by decide) he hB (by decide) _ hd u hs
  refine ⟨k,X,Y,fx,fy,hk,nx,ny,a,σ,?_,hn⟩
  intro i v hm
  rw [← hv i v,show u v = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hm,map_zero]

theorem finiteLabel {H : Type} [AddCommGroup H] (l : H →+ H →+ QZ)
    {s : ℕ} [NeZero s] (x : H) (hx : s • x = 0) :
    ∃ χ : H →+ ZMod s, Represents l χ x := by
  have hv : ∀ y : H, ∃ b, fraction s b = l y x := fun y =>
    exists_fraction_eq s (by rw [← map_nsmul,hx,map_zero])
  choose χ hc using hv
  have ha : ∀ a b : H, χ (a+b) = χ a + χ b := by
    intro a b
    apply fraction_injective s
    rw [hc,map_add,AddMonoidHom.add_apply,map_add,hc,hc]
  exact ⟨AddMonoidHom.mk' χ ha,hc⟩

theorem fullGroup : FullGroup_Stmt := by
  classical
  intro V hv H gh fh hc l sym nd L hL
  obtain ⟨P,hP,hcop⟩ := primary V hc
  obtain ⟨n,hmem,he⟩ := projectPair l P hcop
  let _ := Fintype.ofFinite P
  let B : Pairing := {
    A := P
    odd := by rw [hP]; exact (by decide : Odd (3:ℕ)).pow
    b := fun x y => fromQ (l x y)
    symm := fun x y => congrArg fromQ (sym _ _)
    add := fun x y z => by simp
    nd := by
      intro x hx
      apply Subtype.ext
      apply nd
      intro y
      apply fromQ_inj
      rw [map_zero,← he x]
      exact hx ⟨_,hmem y⟩ }
  let ι : (Fin 4 → B.A) →+ (Fin 4 → H) := AddMonoidHom.mk'
    (fun v j => ((v j : P) : H)) (by intro v w; rfl)
  let R := L.comap ι
  have his : ∀ v ∈ R, ∀ w ∈ R, ∑ j, B.b (v j) (w j) = 0 := by
    intro v ha w hb
    have eq := hL.2.1 (ι v) ha (ι w) hb
    change (∑ j, l (ι v j) (ι w j)) = 0 at eq
    change (∑ j, fromQ (l (ι v j) (ι w j))) = 0
    rw [← map_sum,eq,map_zero]
  obtain ⟨k,X,Y,fx,fy,hk,nx,ny,a,σ,hv',hn⟩ := onPrimary B _ (val_five hv) hP R his
  let x := fun y : Y => (a y : P).val
  have hx : ∀ y, Modulus V • x y = 0 := by
    intro y
    rw [← hP]
    exact congrArg Subtype.val (killed (a y : P))
  choose χ hχ using fun y => finiteLabel l (x y) (hx y)
  refine ⟨k,X,Y,fx,fy,hk,nx,ny,x,χ,σ,hχ,?_,?_⟩
  · intro i v h
    let w : Fin 4 → B.A := fun j => (⟨n • v j,hmem (v j)⟩ : P)
    have hw : w ∈ R := L.zsmul_mem h n
    have h0 := hv' i w hw
    apply fraction_injective (Modulus V)
    rw [map_zero,map_sum]
    apply fromQ_inj
    rw [map_zero,map_sum]
    refine Eq.trans (sum_congr rfl ?_) h0
    intro j _
    let y := (σ (i,j)).2
    change fromQ (fraction (Modulus V) (χ y (v j))) = fromQ (l (x y) (n • v j))
    rw [hχ y (v j),sym (v j)]
    exact congrArg fromQ (he (a y) (v j)).symm
  · intro h
    apply hn
    change (∑ y, fromQ (l (x y) (x y))) = 0
    rw [← map_sum,h,map_zero]

theorem detect : Detect_Stmt := by
  intro V hv H gh fh hc l sym nd L hL c hcop h hh
  obtain ⟨k,X,Y,fx,fy,-,-,-,x,χ,e,hχ,hkill,hn⟩ := fullGroup V hv H hc l sym nd L hL
  by_contra hbad
  push Not at hbad
  have hsum : ∑ y, h (χ y) = 0 := by
    have he : (∑ i : X × Fin 4, h (χ (e i).2)) =
        ∑ y : Fin (3^k) × Y, h (χ y.2) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
    have hz : ∀ i : X, (∑ j, h (χ (e (i,j)).2)) = 0 :=
      fun i => hbad _ (hkill i)
    dsimp only at he
    simp only [hz,sum_const_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℚ))
  let q := ∑ y, l (x y) (x y)
  have hq : c • q = 0 := by
    unfold q
    rw [Finset.smul_sum]
    have eq : ∀ y, c • l (x y) (x y) = π (h (χ y)) := fun y => (hh _ _ (hχ y)).symm
    simp only [eq,← map_sum,hsum,map_zero]
  have hm : (Modulus V : ℤ) • q = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    unfold q
    rw [Finset.smul_sum]
    apply sum_eq_zero
    intro y _
    rw [← hχ y (x y),← map_nsmul,nsmul_eq_mul]
    simp
  obtain ⟨a,b,hab⟩ := (show IsCoprime c ((3:ℤ) ^ multiplicity 3 V.det) from hcop.pow_right)
  have hm' : (3:ℤ) ^ multiplicity 3 V.det • q = 0 := by simpa [Modulus] using hm
  apply hn
  change q = 0
  calc
    q = (1:ℤ) • q := (one_smul _ _).symm
    _ = 0 := by rw [← hab,add_smul,mul_smul,mul_smul,hq,hm',smul_zero,smul_zero,zero_add]

end

end Frontier.Portfolio02Characters
