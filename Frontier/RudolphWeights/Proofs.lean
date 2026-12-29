module

public import Frontier.RudolphWeights.Statements
public import Frontier.RudolphTrace.Proofs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphWeights
open Frontier.RudolphTowers Frontier.RudolphTrace

variable {N : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {D : Forest N} {F : (Fin N → K) →ₗ[K] V}

private lemma isolate (m : Multipliers D F) (a : Fin N) (s : Finset (Fin N))
    (different : ∀ b ∈ s, D.block a ≠ D.block b) :
    ∃ z, F z = 0 ∧ z a = 1 ∧ ∀ b ∈ s, z b = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,m.unit,rfl,by simp⟩
  | @insert b s _ ih =>
    obtain ⟨z,hz,za,zs⟩ := ih (fun i hi => different i (Finset.mem_insert_of_mem hi))
    have ne := different b (Finset.mem_insert_self _ _)
    rw [ne_eq,m.blocks] at ne
    obtain ⟨u,hu⟩ := not_forall.mp ne
    obtain ⟨hu,hab⟩ := not_imp.mp hu
    let v := (u a - u b)⁻¹ • (u - u b • (1 : Fin N → K))
    have hv : F v = 0 := by simp [v,hu,m.unit]
    have va : v a = 1 := by simp [v, inv_mul_cancel₀ (sub_ne_zero.mpr hab)]
    have vb : v b = 0 := by simp [v]
    refine ⟨v*z,m.mul _ _ hv hz,by simp [va,za],?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · simp [vb]
    · simp [zs i hi]

theorem interpolate : Interpolate_Stmt := by
  intro n k W _ _ _ D F m x
  constructor
  · exact fun hx a b h => (m.blocks a b).mp h x hx
  intro hx
  have approx (s : Finset (Fin n)) : ∃ y, F y = 0 ∧ ∀ b ∈ s, y b = x b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,map_zero _,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨y,hy,ys⟩ := ih
      by_cases h : y a = x a
      · refine ⟨y,hy,?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact h
        · exact ys b hb
      have ne (b : Fin n) (hb : b ∈ s) : D.block a ≠ D.block b := by
        intro he
        exact h (((m.blocks a b).mp he y hy).trans ((ys b hb).trans (hx a b he).symm))
      obtain ⟨z,hz,za,zs⟩ := isolate m a s ne
      refine ⟨y + (x a - y a) • z, by simp [hy,hz], ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · simp [za]
      · simp [zs b hb,ys b hb]
  obtain ⟨y,hy,h⟩ := approx Finset.univ
  have eqn : y = x := funext fun b => h b (Finset.mem_univ _)
  exact eqn ▸ hy

private def diff (D : Forest N) (i a b : Fin N) : K :=
  indicator D i a - indicator D i b

private lemma direction (m : Multipliers D F) (i j : Fin N) (c : K) :
    label D F j = c • label D F i ↔
    ∀ a b, D.block a = D.block b → diff D j a b = c * diff D i a b := by
  unfold label
  rw [← map_smul, ← sub_eq_zero, ← map_sub, interpolate D F m]
  simp only [diff,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub]
  constructor <;> intro he a b hb <;> linear_combination he a b hb

private lemma plus (h : (1 : K) ≠ -1) (i a b : Fin N) (hb : D.block a = D.block b) :
    (a,b) ∈ D.cut i ↔ diff D i a b = (1 : K) := by
  simp only [Forest.cut, Finset.mem_filter, Finset.mem_univ, true_and, hb, diff, indicator]
  split_ifs with ha hc hc
  · rw [sub_self]
    exact ⟨fun t => (t.2 hc).elim,fun he => (zero_ne_one he).elim⟩
  · exact ⟨fun _ => sub_zero _,fun _ => ⟨ha,hc⟩⟩
  · rw [zero_sub]
    exact ⟨fun t => (ha t.1).elim,fun he => (h he.symm).elim⟩
  · rw [sub_self]
    exact ⟨fun t => (ha t.1).elim,fun he => (zero_ne_one he).elim⟩

private lemma swap (D : Forest N) (i a b : Fin N) :
    diff D i b a = -(diff D i a b : K) := by simp [diff]

private lemma choices (D : Forest N) (i a b : Fin N) :
    diff D i a b = (0 : K) ∨ diff D i a b = (1 : K) ∨ diff D i a b = (-1 : K) := by
  unfold diff indicator
  split_ifs <;> simp

private lemma determine {x y : K}
    (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1)
    (hp : x = 1 ↔ y = 1) (hm : -x = 1 ↔ -y = 1) : x = y := by
  rw [neg_eq_iff_eq_neg,neg_eq_iff_eq_neg] at hm
  rcases hx with hx|hx|hx
  · rcases hy with hy|hy|hy
    · exact hx.trans hy.symm
    · exact (hp.mpr hy).trans hy.symm
    · exact (hm.mpr hy).trans hy.symm
  · exact hx.trans (hp.mp hx).symm
  · exact hx.trans (hm.mp hx).symm

private lemma nonempty (m : Multipliers D F) (i : Fin N) :
    label D F i ≠ 0 ↔ (D.cut i).Nonempty := by
  constructor
  · intro ne
    by_contra h
    apply ne
    apply (interpolate D F m _).mpr
    intro a b hb
    have he : D.Below i a ↔ D.Below i b := by
      constructor
      · intro ha
        by_contra hn
        exact h ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,ha,hn⟩⟩
      · intro hc
        by_contra hn
        exact h ⟨(b,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb.symm,hc,hn⟩⟩
    simp [indicator,he]
  · rintro ⟨⟨a,b⟩,hab⟩ hz
    obtain ⟨hb,ha,hc⟩ := (Finset.mem_filter.mp hab).2
    have bad := (m.blocks a b).mp hb (indicator D i) hz
    simp only [indicator,ite_eq_left ha,ite_eq_right hc] at bad
    exact one_ne_zero bad

private lemma recover (D : Forest N) (h : (1 : K) ≠ -1) (i j a b : Fin N)
    (hb : D.block a = D.block b)
    (hp : (a,b) ∈ D.cut j ↔ (a,b) ∈ D.cut i)
    (hm : (b,a) ∈ D.cut j ↔ (b,a) ∈ D.cut i) : diff D j a b = (diff D i a b : K) := by
  rw [plus h j a b hb,plus h i a b hb] at hp
  rw [plus h j b a hb.symm,plus h i b a hb.symm,swap,swap D i] at hm
  exact determine (choices D j a b) (choices D i a b) hp hm

theorem lines : Lines_Stmt := by
  intro n k W _ _ _ D F h m i
  refine ⟨nonempty m i,?_,?_⟩
  · intro j
    have trans (a b : Fin n) : (a,b) ∈ D.rev j ↔ (b,a) ∈ D.cut j := by
      simp [Forest.rev,Forest.cut]
    constructor
    · have e := direction m i j 1
      simp only [one_smul,one_mul] at e
      rw [e]
      constructor
      · intro he
        apply Finset.ext
        rintro ⟨a,b⟩
        by_cases hb : D.block a = D.block b
        · rw [plus h j a b hb,plus h i a b hb,he a b hb]
        · simp [Forest.cut,hb]
      · intro hc a b hb
        exact recover D h i j a b hb (by rw [hc]) (by rw [hc])
    · have e := direction m i j (-1)
      simp only [neg_smul,one_smul,neg_one_mul] at e
      rw [e]
      constructor
      · intro he
        apply Finset.ext
        rintro ⟨a,b⟩
        rw [trans]
        by_cases hb : D.block a = D.block b
        · rw [plus h j b a hb.symm,plus h i a b hb,he b a hb.symm,swap,neg_neg]
        · simp [Forest.cut,hb,Ne.symm hb]
      · intro hc a b hb
        have eqn (u v : Fin n) : (v,u) ∈ D.cut j ↔ (u,v) ∈ D.cut i := by
          rw [← trans,hc]
        have hp := eqn b a
        have hm := eqn a b
        rw [plus h j a b hb,plus h i b a hb.symm,swap D i] at hp
        rw [plus h j b a hb.symm,plus h i a b hb,swap D j,← neg_neg (diff D i a b : k)] at hm
        rw [← swap]
        apply determine (choices D j a b) (choices D i b a)
        · rw [swap D i]
          exact hp
        · rw [swap D i]
          exact hm
  · intro j c hi hc he
    obtain ⟨⟨a,b⟩,hab⟩ := (nonempty m i).mp hi
    have hb : D.block a = D.block b := (Finset.mem_filter.mp hab).2.1
    have eqn := (direction m i j c).mp he a b hb
    rw [(plus h i a b hb).mp hab,mul_one] at eqn
    have ht := choices (K := k) D j a b
    rw [eqn] at ht
    exact ht.resolve_left hc

theorem label_cancellation : LabelCancellation_Stmt := by
  intro n k W L _ _ _ _ _ _ D F S h m g p v t
  apply trace_cancellation D S g p v
  intro i hi r
  have ht := t i ((lines D F h m i).1.mpr hi) r
  simpa only [along,against,(fun j => ((lines D F h m i).2.1 j).1),
    (fun j => ((lines D F h m i).2.1 j).2)] using ht

end Frontier.RudolphWeights
