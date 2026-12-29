module

public import Frontier.RudolphYLine.Statements
public import Frontier.RudolphXHodge.Proofs
public import Frontier.RudolphXPage.Proofs
public import Frontier.RudolphXTurn.Proofs
public import Frontier.RudolphCaps.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphYLine
open Frontier.RudolphTowers Frontier.RudolphTrace Frontier.RudolphCaps
  Frontier.RudolphWeights Frontier.RudolphWinding Frontier.RudolphReduction
  Frontier.RudolphXPage Frontier.RudolphXHodge Frontier.RudolphXTurn
open scoped Classical

variable {n : ℕ} {D : Forest n} {ord : ℕ → ℕ} {k V : Type} [Field k] [AddCommGroup V]
  [Module k V] {F : (Fin n → k) →ₗ[k] V}

private lemma other (p : D.Parity) (i : Fin n) (a : ℕ) (ha : a ∈ D.atoms i) :
    ∃ j, j ≠ i ∧ D.block j = D.block i ∧ a ∈ D.atoms j := by
  by_contra bad
  have e : D.fiber i a = {i} := by
    ext j
    simp only [Forest.fiber,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro h
      by_contra ne
      exact bad ⟨j,ne,h⟩
    · rintro rfl
      exact ⟨rfl,ha⟩
  have impossible := p i a ha
  rw [e,Finset.card_singleton] at impossible
  contradiction

private lemma witness (g : D.Regular) (p : D.Parity) (i : Fin n) :
    ∃ j, (i,j) ∈ D.cut i := by
  obtain ⟨a,ha,alone⟩ := g.exclusive i
  obtain ⟨j,ne,hb,hj⟩ := other p i a ha
  exact ⟨j,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hb.symm,⟨rfl,le_rfl⟩,fun e => ne (alone j e hj)⟩⟩

private lemma cuts (g : D.Regular) (p : D.Parity) : Function.Injective D.cut := by
  have one (i j : Fin n) (e : D.cut i = D.cut j) : D.Below j i := by
    obtain ⟨b,hb⟩ := witness g p i
    rw [e] at hb
    exact (Finset.mem_filter.mp hb).2.2.1
  intro i j eq
  exact g.unique i j (one i j eq).1 (le_antisymm (one j i eq.symm).2 (one i j eq).2)

private lemma across {i j a b : Fin n} (e : D.rev j = D.cut i)
    (colors : D.block a = D.block b) (u : D.Below i a) (v : ¬D.Below i b) :
    D.Below j b := by
  have mem : (a,b) ∈ D.cut i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,colors,u,v⟩
  rw [← e] at mem
  exact (Finset.mem_filter.mp mem).2.2.1

theorem pair : Pair_Stmt := by
  intro m D ord cable p partners
  have g := regular D ord cable
  choose f hr hn hs using partners
  have le (i j : Fin m) (h : D.block i = D.block j) : D.copies i ≤ D.copies j := by
    by_contra bad
    have down := across (hr i) h (show D.Below i i from ⟨rfl,le_rfl⟩) (fun t => bad t.2)
    exact bad ((hn i) ▸ down.2)
  have only (i j : Fin m) (h : D.block i = D.block j) (ne : j ≠ i) : j = f i := by
    have eq := le_antisymm (le j i h.symm) (le i j h)
    have down := across (hr i) h (show D.Below i i from ⟨rfl,le_rfl⟩)
      (fun t => ne (g.unique j i t.1 eq))
    exact g.unique j (f i) down.1 (eq.trans (hn i).symm)
  have color (i : Fin m) : D.block (f i) = D.block i := by
    obtain ⟨a,ha,_⟩ := g.exclusive i
    obtain ⟨j,ne,h,_⟩ := other p i a ha
    rw [← only i j h.symm ne]
    exact h
  have diff (i : Fin m) : D.root (f i) ≠ D.root i := fun e => hs i (congrArg D.positive e)
  have ne (i : Fin m) : f i ≠ i := fun e => diff i (congrArg D.root e)
  have inv : Function.Involutive f := fun i => (only (f i) i (color i) (ne i).symm).symm
  have incl (i : Fin m) : D.atoms i ⊆ D.atoms (f i) := by
    intro a ha
    obtain ⟨j,hj,c,b⟩ := other p i a ha
    rwa [← only i j c.symm hj]
  have bound (i : Fin m) : period D i ≤ period D (f i) := by
    obtain ⟨a,ha,ea⟩ := (cable.orders i).1
    have dvd := (cable.orders (f i)).2 a (incl i ha)
    rw [ea] at dvd
    have pos := g.level_pos (f i)
    have sizes := g.bounds (f i)
    exact Nat.le_of_dvd (Nat.mul_pos pos (Nat.mul_pos (by omega) (by omega))) dvd
  refine ⟨f,inv,?_⟩
  intro i
  have roots : D.root (f i) = f (D.root i) := by
    have self : D.Below (D.root i) i :=
      ⟨(g.root_idem i).symm,by rw [g.root_one]; exact g.level_pos i⟩
    have outside : ¬D.Below (D.root i) (f i) := fun e => diff i (e.1.trans (g.root_idem i))
    have a := across (hr (D.root i)) (color i).symm self outside
    exact g.unique _ _ ((g.root_idem (f i)).trans a.1) (by rw [g.root_one,hn,g.root_one])
  have maxEq : period D (f i) = period D i :=
    le_antisymm (by simpa only [inv i] using bound (f i)) (bound i)
  unfold period at maxEq
  rw [hn] at maxEq
  have size : D.atoms (f i) = D.atoms i :=
    Finset.Subset.antisymm (by simpa only [inv i] using incl (f i)) (incl i)
  have card := congrArg Finset.card size
  rw [g.degree,g.degree,hn] at card
  obtain ⟨hp,hq⟩ := product_and_degree _ _ _ _ (g.bounds (f i)).1
    (g.bounds (f i)).2 (g.bounds i).1 (g.bounds i).2
    (Nat.eq_of_mul_eq_mul_left (g.level_pos i) maxEq)
    (Nat.eq_of_mul_eq_mul_left (g.level_pos i) card)
  refine ⟨ne i,roots,hs i,hn i,hp,hq,color i,?_⟩
  intro j hj
  exact or_iff_not_imp_left.mpr (only i j hj.symm)

private lemma uniform (c : Cable D ord) (hk : (1:k) ≠ -1)
    (m : Multipliers D F) (p : D.Parity) (bad : ¬ D.Paired) :
    ∃ i, least D F i ∧ ∀ j ∈ returning D F i,
      D.positive (D.root j) = D.positive (D.root i) := by
  have g := regular D ord c
  have L := lines D F hk m
  have nz (i : Fin n) : label D F i ≠ 0 := by
    obtain ⟨b,hb⟩ := witness g p i
    exact (L i).1.mpr ⟨_,hb⟩
  have inj : Function.Injective (label D F) := by
    intro a b h
    exact cuts g p (((L b).2.1 a).1.mp h)
  have neg (i j : Fin n) (on : onLine D F i j) (ne : j ≠ i) :
      label D F j = -label D F i := by
    obtain ⟨x,hx,e⟩ := on
    rcases (L i).2.2 j x (nz i) hx e with rfl|rfl
    · rw [one_smul] at e
      exact (ne (inj e)).elim
    simpa using e
  let ok := fun i => ∃ j, D.rev j = D.cut i ∧ D.copies j = D.copies i ∧
      D.positive (D.root j) ≠ D.positive (D.root i)
  have ex : (Finset.univ.filter fun i => ¬ok i).Nonempty := by
    by_contra h
    apply bad (pair D ord c p ?_)
    intro i
    by_contra e
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  obtain ⟨i,hi,small⟩ := Finset.exists_min_image _ D.copies ex
  have low (j : Fin n) (on : onLine D F i j) : D.copies i ≤ D.copies j := by
    by_contra h
    have rev := neg i j on (fun e => h (le_of_eq (congrArg D.copies e.symm)))
    have none : ¬ok j := by
      rintro ⟨a,ha,hc,_⟩
      have e := ((L j).2.1 a).2.mpr ha
      rw [rev,neg_neg] at e
      exact h (le_of_eq ((congrArg D.copies (inj e)).symm.trans hc))
    exact h (small j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,none⟩))
  refine ⟨i,⟨nz i,low⟩,?_⟩
  intro j hj
  obtain ⟨on,dvd⟩ := (Finset.mem_filter.mp hj).2
  by_contra different
  have rev := neg i j on (fun e => different (congrArg (fun x => D.positive (D.root x)) e))
  exact (Finset.mem_filter.mp hi).2
    ⟨j,((L i).2.1 j).2.mp rev,le_antisymm (Nat.le_of_dvd (g.level_pos i) dvd) (low j on),different⟩

private lemma obstruction (c : Cable D ord) (i : Fin n)
    (same : ∀ j ∈ returning D F i, D.positive (D.root j) = D.positive (D.root i)) :
    discrepancy D F i := by
  intro ℓ hℓ R A W _ _ _ _ _ _ _ s T O hs X B Y H _ _ _ _ _ _ _ _ _ _ ω J U nd hj cutData
  rw [signed_cut ω J U nd hj cutData]
  let m : ℝ := (Nat.card (Fixed T) : ℝ) * Nat.card W
  have pos : 0 < m := by
    let _ : Nonempty (Fixed T) := ⟨⟨0,map_zero T⟩⟩
    exact mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  have count (j : Fin n) (u : Fin (D.copies j)) (b : Bool) : number (O j u b) = m := by
    let a := O j u b
    have eq := (fixed_centers T a.a a.f s hs a.period).2.2
    change (Nat.card (Fixed (centers T a.a a.f)) : ℝ) = _
    rw [eq,Nat.cast_mul]
  have self : i ∈ returning D F i := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,⟨1,one_ne_zero,(one_smul _ _).symm⟩,dvd_refl _⟩
  have signs (j : Fin n) (h : j ∈ returning D F i) :
      if D.positive (D.root i) then 0 < localValue D j (displacement D F i j ℓ)
      else localValue D j (displacement D F i j ℓ) < 0 := by
    rw [← same j h]
    apply (local_sign D ord c j ℓ hℓ _ ?_).2
    unfold displacement
    split <;> simp
  unfold contributions
  simp only [count,← mul_sub]
  by_cases hi : D.positive (D.root i) = true
  · apply ne_of_lt
    apply Finset.sum_pos _ ⟨i,self⟩
    intro j h
    have a := signs j h
    rw [ite_eq_left hi] at a
    apply Finset.sum_pos _ ⟨⟨0,c.level j⟩,Finset.mem_univ _⟩
    exact fun _ _ => mul_pos pos a
  · apply Ne.symm
    apply ne_of_lt
    apply Finset.sum_neg _ ⟨i,self⟩
    intro j h
    have a := signs j h
    rw [ite_eq_right hi] at a
    apply Finset.sum_neg _ ⟨⟨0,c.level j⟩,Finset.mem_univ _⟩
    exact fun _ _ => mul_neg_of_pos_of_neg pos a

theorem detect : Detect_Stmt := by
  intro m K E Y _ _ _ _ _ _ D ord ω r pairMap δ ρ rev σ hk c dual page
  by_cases yes : D.Paired
  · exact Or.inl ⟨yes,cancel D yes⟩
  obtain ⟨mult,_,p⟩ := geometry D ω r pairMap δ ρ rev σ dual page
  obtain ⟨i,l,same⟩ := uniform c hk mult p yes
  exact Or.inr ⟨i,l,obstruction c i same⟩

end Frontier.RudolphYLine
