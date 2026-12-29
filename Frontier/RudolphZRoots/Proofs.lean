module

public import Frontier.RudolphZRoots.Statements
public import Frontier.RudolphYLine.Proofs
public import Frontier.RudolphXTurn.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphZRoots
open Frontier.RudolphTowers Frontier.RudolphTrace Frontier.RudolphWinding
  Frontier.RudolphReduction Frontier.RudolphXPage Frontier.RudolphYLine

theorem selection : Selection_Stmt := by
  intro S hS
  obtain ⟨l,hl,hp,he⟩ := RudolphXTurn.prime S hS
  let : Fact l.Prime := ⟨hp⟩
  have hd : S ∣ l^2 - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ S).mp
    rw [Nat.cast_sub (by nlinarith : 1 ≤ l^2), Nat.cast_pow, Nat.cast_one, he]
    ring
  refine ⟨l, inferInstance, hl, he, ?_, ?_⟩
  · intro h
    have hu : ((2:ℕ) : GaloisField l 2) = 0 := by
      rw [Nat.cast_ofNat, show (2 : GaloisField l 2) = 1+1 by norm_num]
      exact eq_neg_iff_add_eq_zero.mp h
    have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff _ l 2).mp hu)
    omega
  · obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField l 2)ˣ)
    rw [Nat.card_units, GaloisField.card l 2 (by decide)] at hu
    have ho : orderOf (u : GaloisField l 2) = l^2 - 1 := orderOf_units.trans hu
    have hd' : S ∣ orderOf (u : GaloisField l 2) := ho.symm ▸ hd
    have hl2 : 1 < l^2 := by nlinarith
    exact ⟨_, orderOf_pow_orderOf_div (by rw [ho]; omega) hd'⟩

private theorem count (N p a : ℕ) (hp : 0 < p) (he : p * a = N) :
    (multiples N p).card = a := by
  subst N
  have h : multiples (p*a) p = (Finset.range a).image (p * ·) := by
    ext j
    simp only [multiples, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, b, rfl⟩
      exact ⟨b, (Nat.mul_lt_mul_left hp).mp hj, rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hp).mpr hb, dvd_mul_right _ _⟩
  rw [h, Finset.card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left hp e),
    Finset.card_range]

private theorem factor_pos {S N : ℕ} (hS : S ≠ 0) (hd : N ∣ S) : 0 < S / N := by
  have := Nat.div_mul_cancel hd
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.zero_mul] at this
  exact hS this.symm

theorem size {S n p q : ℕ} (hS : S ≠ 0) (hp : 0 < p) (hq : 0 < q)
    (hc : p.Coprime q) (hd : n * (p*q) ∣ S) :
    (exps S n p q).card + n * (p + q) = n + n * (p*q) := by
  let N := n * (p*q)
  have he : multiples N p ∩ multiples N q = multiples N (p*q) := by
    ext j
    simp only [multiples, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,hc.mul_dvd_of_dvd_of_dvd h.1.2 h.2.2⟩, fun h =>
      ⟨⟨h.1, dvd_trans (dvd_mul_right _ _) h.2⟩,⟨h.1,dvd_trans (dvd_mul_left _ _) h.2⟩⟩⟩
  have h := Finset.card_union_add_card_inter (multiples N p) (multiples N q)
  rw [he,count N _ n (Nat.mul_pos hp hq) (by unfold N; ring),
    count N p (n*q) hp (by unfold N; ring),count N q (n*p) hq (by unfold N; ring)] at h
  have hs : multiples N p ∪ multiples N q ⊆ Finset.range N := by
    intro j hj
    rcases Finset.mem_union.mp hj with a|a <;> exact (Finset.mem_filter.mp a).1
  have h' := Finset.card_sdiff_add_card_eq_card hs
  rw [Finset.card_range] at h'
  unfold exps
  dsimp only
  rw [Finset.card_image_of_injective _ (fun _ _ e =>
    Nat.eq_of_mul_eq_mul_left (factor_pos hS hd) e), Nat.mul_add]
  unfold N at *
  omega

private theorem element {S n p q a : ℕ} :
    a ∈ exps S n p q ↔ ∃ j, j < n*(p*q) ∧ ¬p ∣ j ∧ ¬q ∣ j ∧ S/(n*(p*q))*j = a := by
  simp only [exps, Finset.mem_image, Finset.mem_sdiff, Finset.mem_union, multiples,
    Finset.mem_filter, Finset.mem_range]
  grind

theorem complementary {S n p q a : ℕ} (hS : S ≠ 0) (hd : n*(p*q) ∣ S)
    (ha : a ∈ exps S n p q) : a < S ∧ S-a ∈ exps S n p q := by
  obtain ⟨j,hj,hp,hq,rfl⟩ := element.mp ha
  have hj' : j ≠ 0 := fun h => hp (h.symm ▸ dvd_zero p)
  have hv := (Nat.mul_lt_mul_left (factor_pos hS hd)).mpr hj
  rw [Nat.div_mul_cancel hd] at hv
  refine ⟨hv,element.mpr ⟨n*(p*q)-j,by omega,?_,?_,?_⟩⟩
  · rw [Nat.dvd_sub_iff_right hj.le (dvd_trans (dvd_mul_right p q) (dvd_mul_left _ n))]
    exact hp
  · rw [Nat.dvd_sub_iff_right hj.le (dvd_trans (dvd_mul_left q p) (dvd_mul_left _ n))]
    exact hq
  · rw [Nat.mul_sub, Nat.div_mul_cancel hd]

theorem roots : Roots_Stmt := by
  intro m D S hS H l p he z hz
  have ha (a : Ix D) : a.2.val < S ∧ S - a.2.val ∈ D.atoms a.1 := by
    rcases a with ⟨i,x,hx⟩
    change x < S ∧ S - x ∈ D.atoms i
    rw [H.indices] at hx ⊢
    exact complementary hS (H.divides i) hx
  have ho (i : Fin m) : orderOf (z ^ (S / period D i)) = period D i := by
    have hd : period D i ∣ orderOf z := hz.symm ▸ H.divides i
    simpa only [hz] using orderOf_pow_orderOf_div (by rwa [hz]) hd
  refine ⟨⟨H.top,H.level,H.unique,H.size,H.step,?_,?_⟩,?_,?_⟩
  · intro i
    rw [H.indices]
    obtain ⟨hp,hq⟩ := H.size i
    exact size hS (by omega) (by omega) (H.coprime i) (H.divides i)
  · intro i
    rw [H.indices]
    obtain ⟨hp,hq⟩ := H.size i
    have hn := H.level i
    have hN : 1 < D.copies i * (D.p i * D.q i) := by
      have hs : 1 < D.p i * D.q i := by nlinarith
      exact lt_of_lt_of_le hs (Nat.le_mul_of_pos_left _ hn)
    refine ⟨⟨S / period D i,element.mpr ⟨1,hN,?_,?_,Nat.mul_one _⟩,ho i⟩,?_⟩
    · exact fun h => (by omega : D.p i ≠ 1) (Nat.eq_one_of_dvd_one h)
    · exact fun h => (by omega : D.q i ≠ 1) (Nat.eq_one_of_dvd_one h)
    · intro a h
      obtain ⟨j,_,_,_,rfl⟩ := element.mp h
      change orderOf (z ^ (S / period D i * j)) ∣ _
      rw [pow_mul]
      exact dvd_trans (orderOf_pow_dvd _) (dvd_of_eq (ho i))
  · intro a b h
    have prim : IsPrimitiveRoot z S := IsPrimitiveRoot.iff_orderOf.mpr hz
    exact prim.pow_inj (ha a).1 (ha b).1 h
  · let f : Ix D → Ix D := fun a => ⟨a.1, S-a.2.val, (ha a).2⟩
    have inv : Function.Involutive f := by
      intro a
      dsimp only [f]
      simp only [Nat.sub_sub_self (ha a).1.le]
    let rev : Equiv.Perm (Ix D) := ⟨f,f,inv,inv⟩
    have hm (a : Ix D) : z ^ a.2.val * z ^ (rev a).2.val = 1 := by
      change z ^ a.2.val * z ^ (S-a.2.val) = 1
      rw [← pow_add, Nat.add_sub_of_le (ha a).1.le, ← hz, pow_orderOf_eq_one]
    refine ⟨rev,fun _ => rfl,hm,?_⟩
    intro a
    have hl : S ∣ l + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ S).mp
      rw [Nat.cast_add,Nat.cast_one,he,neg_add_cancel]
    have hf : z ^ (l+1) = 1 := by
      obtain ⟨w,hw⟩ := hl
      rw [hw,← hz,pow_mul,pow_orderOf_eq_one,one_pow]
    have hu : z ^ a.2.val * (z ^ a.2.val)^l = 1 := by
      rw [mul_comm, ← pow_succ, ← pow_mul, mul_comm, pow_mul, hf, one_pow]
    rw [frobeniusEquiv_def]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hm a)) (hu.trans (hm a).symm)

theorem obstruction : Obstruction_Stmt := by
  intro S hS
  obtain ⟨l,p,hl,he,h1,z,hz⟩ := selection S hS
  refine ⟨l,p,hl,he,z,hz,?_⟩
  intro m D H
  obtain ⟨c,n,rev,a,b,d⟩ := roots D S hS H l he z hz
  refine ⟨rev,a,b,d,?_⟩
  intro K E Y _ _ _ _ ω r pair δ seq nd fixed stable symp split blocks
  exact detect D _ ω r pair δ (fun a => z ^ a) rev (frobeniusEquiv K l) h1 c seq
    ⟨nd,n,a,b,d,fixed,stable,symp,split,blocks⟩

end Frontier.RudolphZRoots
