module

public import Frontier.RudolphWinding.Statements
public import Frontier.RudolphWeights.Proofs
public import Mathlib.Tactic.Ring

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphWinding
open Frontier.RudolphTowers Frontier.RudolphTrace Frontier.RudolphWeights
open Module

variable {N : ℕ} {D : Forest N} {ord : ℕ → ℕ}

private lemma positive (h : Cable D ord) (i : Fin N) : 0 < period D i := by
  obtain ⟨hp,hq⟩ := h.size i
  exact Nat.mul_pos (h.level i) (Nat.mul_pos (by omega) (by omega))

private lemma decrease (h : Cable D ord) (i j : Fin N) (hb : D.Below i j) (ne : i ≠ j) :
    period D j < period D i := by
  induction j using (measure D.copies).wf.induction with
  | h j ih =>
    rcases h.step j with ⟨hj,_⟩|⟨a,_,hj,lt,_,prior⟩
    · have one : D.copies j = 1 := congrArg D.copies hj |>.trans (h.top j).1
      have le := hb.2
      have pos := h.level i
      exact (ne (h.unique i j hb.1.symm (by omega))).elim
    have ha := (h.size a).1
    have up : D.copies a < D.copies j := by
      rw [hj]
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < D.p a by omega) (h.level a)
    have less : period D j < period D a := by
      unfold period
      rw [hj,Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left
        (lt_of_lt_of_le lt (Nat.le_mul_of_pos_left _ (by omega))) (h.level a)
    by_cases eq : i = a
    · exact eq.symm ▸ less
    exact less.trans (ih a up (prior i hb ne) eq)

private lemma rectangle (n p q : ℕ) (hp : 2 ≤ p) (hq : p < q) :
    n*((p-1)*(q-1)) + n*(p+q) = n + n*(p*q) := by
  cases p with
  | zero => omega
  | succ p =>
    cases q with
    | zero => omega
    | succ q =>
      simp only [Nat.succ_sub_one]
      ring

theorem regular : Regular_Stmt := by
  intro m D ord h
  refine ⟨fun i => (h.top i).1,fun i => (h.top i).2,h.level,h.unique,h.size,?_,?_,?_⟩
  · intro j eqn
    have eq := congrArg Prod.fst eqn
    rcases h.step j with ⟨_,hj⟩|⟨i,_,_,_,hj,_⟩
    · rw [hj] at eq
      simp only [Forest.outgoing] at eq
      split at eq <;> contradiction
    · have hp := (h.size i).1
      rw [hj] at eq
      simp only [Forest.outgoing] at eq
      split at eq <;> omega
  · intro i
    exact Nat.add_right_cancel ((h.euler i).trans
      (rectangle _ _ _ (h.size i).1 (h.size i).2).symm)
  · intro i
    obtain ⟨a,ha,ordA⟩ := (h.orders i).1
    refine ⟨a,ha,?_⟩
    intro j hb hj
    by_contra ne
    have le := Nat.le_of_dvd (positive h j) ((h.orders j).2 a hj)
    rw [ordA] at le
    exact (decrease h i j hb (Ne.symm ne)).not_ge le

theorem rank : Rank_Stmt := by
  intro k B _ _ _ _ _ ω P φ e f nd lag s
  have eqv (x : B) : x ∈ P.map e ↔ φ x ∈ P.map f := by
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨φ u,(s.preserves u).mpr hu,(s.swaps u).symm⟩
    · rintro ⟨u,hu,he⟩
      obtain ⟨y,rfl⟩ := φ.surjective u
      exact ⟨y,(s.preserves y).mp hu,φ.injective ((s.swaps y).trans he)⟩
  have ranks : finrank k (P.map e) = finrank k (P.map f) := by
    have card : Nat.card (P.map e) = Nat.card (P.map f) :=
      Nat.card_congr (φ.subtypeEquiv eqv)
    rw [Module.natCard_eq_pow_finrank (K := k) (V := P.map e),
      Module.natCard_eq_pow_finrank (K := k) (V := P.map f)] at card
    exact Nat.pow_right_injective (show 1 < Nat.card k from Finite.one_lt_card) card
  have ann : ω.orthogonal (P.map e) = P.comap f := by
    ext y
    constructor
    · intro hy
      change f y ∈ P
      rw [← lag]
      intro x hx
      rw [← s.adjoint]
      exact hy _ ⟨x,hx,rfl⟩
    · intro hy z hz
      obtain ⟨x,hx,rfl⟩ := hz
      rw [s.adjoint]
      have hfy : f y ∈ ω.orthogonal P := lag.symm ▸ (show f y ∈ P from hy)
      exact hfy _ hx
  have split : P.comap f = LinearMap.ker f ⊔ P.map f := by
    apply le_antisymm
    · intro y hy
      exact Submodule.mem_sup.mpr ⟨y-f y, by rw [LinearMap.mem_ker,map_sub,s.projects,sub_self],
        f y, ⟨f y,hy,s.projects y⟩,sub_add_cancel _ _⟩
    · apply sup_le
      · intro x hx
        change f x ∈ P
        rw [LinearMap.mem_ker.mp hx]
        exact P.zero_mem
      · rintro _ ⟨x,hx,rfl⟩
        change f (f x) ∈ P
        rw [s.projects]
        exact s.stable x hx
  have disj : LinearMap.ker f ⊓ P.map f = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x,_,rfl⟩ := hy.2
    have h := LinearMap.mem_ker.mp hy.1
    rw [s.projects] at h
    exact h
  have a := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker f) (P.map f)
  rw [disj,finrank_bot,add_zero,← split,← ann,LinearMap.BilinForm.finrank_orthogonal nd] at a
  have b := f.finrank_range_add_finrank_ker
  have le := (P.map e).finrank_le
  omega

theorem parity : Parity_Stmt := by
  intro m k B _ _ _ _ _ D ω P φ nd lag spectrum i a ha
  obtain ⟨e,f,s,eqn⟩ := spectrum i a ha
  rw [← eqn, rank ω P φ e f nd lag s]
  omega

theorem finish : Finish_Stmt := by
  intro m k B R W L _ _ _ _ _ _ _ _ _ _ _ D ord ω P φ F S c nd lag sp h mlt val t
  exact label_cancellation D F S h mlt (regular D ord c) (parity D ω P φ nd lag sp) val t

end Frontier.RudolphWinding
