module

public import Frontier.RudolphTrace.Statements
public import Frontier.RudolphTowers.Proofs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTrace
open Frontier.RudolphTowers

variable {K : Type} [Field K]

private lemma reduced {z x y : K} (hx : 1 - z*x ≠ 0) (hy : 1 - z*y ≠ 0) :
    jump z x y = 2*z*(x-y) / ((1-z*x)*(1-z*y)) := by
  unfold jump cayley
  field_simp
  ring

private lemma quadratic {s : Fin 3 → K} (inj : Function.Injective s)
    {a b c : K} (h : ∀ r, a + b*s r + c*(s r)^2 = 0) : a = 0 ∧ b = 0 := by
  have line (i j : Fin 3) (ne : i ≠ j) : b + c*(s i + s j) = 0 := by
    apply (mul_eq_zero.mp (show (s i - s j)*(b + c*(s i + s j)) = 0 by
      linear_combination h i - h j)).resolve_left
    exact sub_ne_zero.mpr (inj.ne ne)
  have hc : c = 0 := by
    apply (mul_eq_zero.mp (show c*(s 1 - s 2) = 0 by
      linear_combination line 0 1 (by decide) - line 0 2 (by decide))).resolve_right
    exact sub_ne_zero.mpr (inj.ne (by decide))
  have hb : b = 0 := by simpa [hc] using line 0 1 (by decide)
  exact ⟨by simpa [hc, hb] using h 0, hb⟩

theorem three_samples : ThreeSamples_Stmt := by
  intro L _ _ s x y u v g g' hne hj
  have pol (r : Fin 3) :
      ((x-y)-(u-v)) + ((u-v)*(x+y)-(x-y)*(u+v))*s r +
      ((x-y)*u*v-(u-v)*x*y)*(s r)^2 = 0 := by
    obtain ⟨hz,hx,hy⟩ := g.2 r
    obtain ⟨_,hu,hv⟩ := g'.2 r
    have h := hj r
    rw [reduced hx hy, reduced hu hv, div_eq_div_iff (mul_ne_zero hx hy) (mul_ne_zero hu hv)] at h
    have key : (x-y)*((1-s r*u)*(1-s r*v)) = (u-v)*((1-s r*x)*(1-s r*y)) := by
      apply mul_left_cancel₀ (mul_ne_zero (show (2 : L) ≠ 0 by norm_num) hz)
      simpa only [mul_assoc] using h
    linear_combination key
  obtain ⟨ha,hb⟩ := quadratic g.1 pol
  have e := sub_eq_zero.mp ha
  rw [← e] at hb
  have f := mul_left_cancel₀ (sub_ne_zero.mpr hne) (sub_eq_zero.mp hb)
  constructor
  · apply mul_left_cancel₀ (show (2 : L) ≠ 0 by norm_num)
    linear_combination e + f
  · apply mul_left_cancel₀ (show (2 : L) ≠ 0 by norm_num)
    linear_combination f - e

variable {N : ℕ} {D : Forest N} {S : Samples K}

private lemma own (g : D.Regular) (p : D.Parity) (i : Fin N) :
    ∃ b, (i,b) ∈ D.cut i := by
  obtain ⟨k,hk,only⟩ := g.exclusive i
  by_contra h
  have single : D.fiber i k = {i} := by
    ext b
    simp only [Forest.fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hb,hm⟩
      refine only b ?_ hm
      by_contra hn
      exact h ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb.symm,⟨rfl,le_rfl⟩,hn⟩⟩
    · rintro rfl
      exact ⟨rfl,hk⟩
  have bad := p i k hk
  rw [single, Finset.card_singleton] at bad
  contradiction

private lemma uniqueCut (g : D.Regular) (p : D.Parity) : Function.Injective D.cut := by
  have down (i j : Fin N) (h : D.cut i = D.cut j) : D.Below j i := by
    obtain ⟨b,hb⟩ := own g p i
    rw [h] at hb
    exact (Finset.mem_filter.mp hb).2.2.1
  intro i j h
  exact g.unique i j (down i j h).1 (le_antisymm (down j i h.symm).2 (down i j h).2)

private lemma flip {i j : Fin N} (h : D.rev j = D.cut i) : D.rev i = D.cut j := by
  apply Finset.ext
  rintro ⟨a,b⟩
  have ht : (b,a) ∈ D.cut i ↔ (b,a) ∈ D.rev j := by rw [h]
  simpa only [Forest.rev, Forest.cut, Finset.mem_filter, Finset.mem_univ] using ht

private lemma oneAlong (g : D.Regular) (p : D.Parity) (i : Fin N) : along D i = {i} := by
  ext j
  simp only [along, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => uniqueCut g p h.2, by rintro rfl; exact ⟨dvd_refl _, rfl⟩⟩

private lemma oneAgainst (g : D.Regular) (p : D.Parity) {i j : Fin N}
    (h : j ∈ against D i) : against D i = {j} := by
  ext k
  rw [Finset.mem_singleton]
  constructor
  · intro hk
    exact uniqueCut g p ((flip (Finset.mem_filter.mp hk).2.2).symm.trans
      (flip (Finset.mem_filter.mp h).2.2))
  · rintro rfl
    exact h

private lemma endpoints (g : D.Regular) (v : Valid D S) (i : Fin N) :
    S.phase (D.incoming i) ≠ S.phase (D.outgoing i) :=
  fun h => g.jump i (v.faithful _ _ ⟨i,Or.inl rfl⟩ ⟨i,Or.inr (Or.inl rfl)⟩ h)

private lemma localTerm (g : D.Regular) (S : Samples K) (i : Fin N) (r : Fin 3)
    (f : Angle → Angle) :
    termAt D S (D.copies i) r f i = (D.copies i : K) *
      jump (S.shift (D.copies i) r) (S.phase (f (D.incoming i))) (S.phase (f (D.outgoing i))) := by
  simp only [termAt, Nat.div_self (g.level_pos i), pow_one]

variable [CharZero K]

private lemma partner (g : D.Regular) (p : D.Parity) (v : Valid D S) (t : TraceEqualities D S)
    (i : Fin N) : ∃ j, j ∈ against D i := by
  by_contra h
  have no : against D i = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => h ⟨j,hj⟩
  obtain ⟨b,hb⟩ := own g p i
  have eqn := t i ⟨(i,b),hb⟩ 0
  obtain ⟨hz,hx,hy⟩ := (v.good i).2 0
  rw [oneAlong g p, Finset.sum_singleton, no, Finset.sum_empty, localTerm g] at eqn
  simp only [id_eq] at eqn
  rw [reduced hx hy] at eqn
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (g.level_pos i).ne')
    (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz)
      (sub_ne_zero.mpr (endpoints g v i))) (mul_ne_zero hx hy))) eqn

theorem extract : Extract_Stmt := by
  intro m L _ _ D S g p v t
  suffices point : PointIdentity D from ⟨point, fun i hi => point i hi (D.outgoing i)⟩
  intro i hi a
  obtain ⟨j,hj⟩ := partner g p v t i
  obtain ⟨k,hk⟩ := partner g p v t j
  obtain ⟨hji,hrev⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨hkj,hrev'⟩ := (Finset.mem_filter.mp hk).2
  have ki : k = i := uniqueCut g p ((flip hrev').symm.trans hrev)
  subst k
  have hn : D.copies j = D.copies i := Nat.dvd_antisymm hji hkj
  have hjump (r : Fin 3) :
      jump (S.shift (D.copies i) r) (S.phase (D.incoming i)) (S.phase (D.outgoing i)) =
      jump (S.shift (D.copies i) r) (S.phase (reflect (D.incoming j)))
        (S.phase (reflect (D.outgoing j))) := by
    have eqn := t i hi r
    rw [oneAlong g p, oneAgainst g p hj, Finset.sum_singleton, Finset.sum_singleton,
      localTerm g, ← hn, localTerm g, hn] at eqn
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (g.level_pos i).ne') eqn
  have gv := v.goodRev j
  rw [hn] at gv
  obtain ⟨hx,hy⟩ := three_samples _ _ _ _ _ (v.good i) gv (endpoints g v i) hjump
  have hx' := v.faithful _ _ ⟨i,Or.inl rfl⟩ ⟨j,Or.inr (Or.inr (Or.inl rfl))⟩ hx
  have hy' := v.faithful _ _ ⟨i,Or.inr (Or.inl rfl)⟩ ⟨j,Or.inr (Or.inr (Or.inr rfl))⟩ hy
  have hf : D.forward i = {i} := by
    ext k
    simp only [Forest.forward, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => uniqueCut g p h.2, by rintro rfl; exact ⟨rfl,rfl⟩⟩
  have hr : D.backward i = {j} := by
    ext k
    simp only [Forest.backward, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => uniqueCut g p ((flip h.2).symm.trans hrev'), by rintro rfl; exact ⟨hn,hrev⟩⟩
  rw [hf,hr]
  simp only [Finset.filter_singleton, hx', hy']
  split_ifs <;> simp

theorem cancel : Cancel_Stmt := by
  intro m D h t
  obtain ⟨f,inv,hf⟩ := h
  have image (r : Fin m) : profile D r ⊆ profile D (f r) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,hr,_,hn,hp,hq,_⟩ := hf i
    exact Finset.mem_image.mpr ⟨f i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hr.trans (congrArg f (Finset.mem_filter.mp hi).2)⟩, by rw [hn,hp,hq]⟩
  have same (r : Fin m) : profile D (f r) = profile D r :=
    Finset.Subset.antisymm (by simpa only [inv r] using image (f r)) (image r)
  let w := fun i => if D.root i = i ∧ profile D i = t then
    (if D.positive i then (1 : ℤ) else -1) else 0
  have opposite (i : Fin m) : w (f i) = -w i := by
    obtain ⟨_,hr,hs,_⟩ := hf i
    dsimp only [w]
    simp only [same, hr, inv.injective.eq_iff]
    by_cases hi : D.root i = i
    · rw [hr,hi] at hs
      by_cases he : profile D i = t
      · cases h₁ : D.positive (f i) <;> cases h₂ : D.positive i <;>
          simp [h₁,h₂,hi,he] at hs ⊢
      · simp [he]
    · simp [hi]
  let e : Equiv.Perm (Fin m) := ⟨f,f,inv,inv⟩
  have hs : (∑ i, w (f i)) = ∑ i, w i := Equiv.sum_comp e w
  simp only [opposite,Finset.sum_neg_distrib] at hs
  change ∑ i, w i = 0
  omega

theorem trace_cancellation : TraceCancellation_Stmt := by
  intro m L _ _ D S g p v t
  have h := tower_pairing D g p (extract D S g p v t).2
  exact ⟨h,cancel D h⟩

end Frontier.RudolphTrace
