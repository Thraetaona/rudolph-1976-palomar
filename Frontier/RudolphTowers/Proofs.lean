module

public import Frontier.RudolphTowers.Statements
public import Mathlib.Tactic.Ring

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTowers

theorem product_and_degree : ProductAndDegree_Stmt := by
  intro a b c d ha hab hc hcd prod degree
  have eqn (x y : ℕ) (hx : 2 ≤ x) (hy : x < y) :
      (x-1)*(y-1) + x + y = x*y + 1 := by
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        simp only [Nat.succ_sub_one]
        ring
  have hs : a+b = c+d := by
    have l := eqn a b ha hab
    have r := eqn c d hc hcd
    omega
  have aux (u v s t : ℕ) (hst : s < t) (le : u ≤ s)
      (htot : u+v = s+t) (he : u*v = s*t) : u = s := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le le
    have hv : v = t + k := by omega
    rw [hv, hk, Nat.mul_add, Nat.add_mul, Nat.mul_comm k t] at he
    by_contra h
    have hlt := Nat.mul_lt_mul_of_pos_right (show u < t by omega) (show 0 < k by omega)
    omega
  have hac : a = c := by
    rcases le_total a c with h | h
    · exact aux a b c d hcd h hs prod
    · exact (aux c d a b hab h hs.symm prod.symm).symm
  exact ⟨hac, by omega⟩

namespace Forest
variable {N : ℕ} {D : Forest N}

private lemma in_cut (D : Forest N) (i a b : Fin N) :
    (a,b) ∈ D.cut i ↔ D.block a = D.block b ∧ D.Below i a ∧ ¬D.Below i b := by
  simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma in_rev (D : Forest N) (i a b : Fin N) :
    (a,b) ∈ D.rev i ↔ D.block b = D.block a ∧ D.Below i b ∧ ¬D.Below i a := by
  simp only [rev, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma another (p : D.Parity) (i : Fin N) (k : ℕ) (hk : k ∈ D.atoms i) :
    ∃ j, j ≠ i ∧ D.block j = D.block i ∧ k ∈ D.atoms j := by
  by_contra h
  have hs : D.fiber i k = {i} := by
    apply Finset.ext
    intro j
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra ne
      exact h ⟨j, ne, hj⟩
    · rintro rfl
      exact ⟨rfl, hk⟩
  have hp := p i k hk
  rw [hs, Finset.card_singleton] at hp
  contradiction

private lemma witness (g : D.Regular) (p : D.Parity) (i : Fin N) :
    ∃ j, (i,j) ∈ D.cut i := by
  obtain ⟨k,hk,only⟩ := g.exclusive i
  obtain ⟨j,hji,hb,hj⟩ := another p i k hk
  exact ⟨j, (in_cut D i i j).mpr ⟨hb.symm, ⟨rfl,le_rfl⟩, fun s => hji (only j s hj)⟩⟩

private lemma reverse_exists (g : D.Regular) (p : D.Parity) (t : D.Balance) (i : Fin N) :
    ∃ j, D.copies j = D.copies i ∧ D.rev j = D.cut i ∧
      reflect (D.outgoing j) = D.outgoing i := by
  obtain ⟨b,hb⟩ := witness g p i
  have only (j : Fin N) (hj : j ∈ D.forward i) : j = i := by
    obtain ⟨hn,hc⟩ := (Finset.mem_filter.mp hj).2
    have hh := (in_cut D j i b).mp (hc.symm ▸ hb : (i,b) ∈ D.cut j)
    exact g.unique j i hh.2.1.1.symm hn
  have noStart : ((D.forward i).filter fun j => D.incoming j = D.outgoing i) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hj,ha⟩ := Finset.mem_filter.mp hj
    have := only j hj
    subst j
    exact g.jump i ha
  have hasEnd : 0 < ((D.forward i).filter fun j => D.outgoing j = D.outgoing i).card := by
    apply Finset.card_pos.mpr
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl⟩,rfl⟩⟩
  have eqn := t i ⟨(i,b),hb⟩
  unfold Coefficient at eqn
  rw [noStart, Finset.card_empty] at eqn
  have pos : 0 < ((D.backward i).filter fun j => reflect (D.outgoing j) = D.outgoing i).card := by
    omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
  obtain ⟨mem,hf⟩ := Finset.mem_filter.mp hj
  exact ⟨j,(Finset.mem_filter.mp mem).2.1,(Finset.mem_filter.mp mem).2.2,hf⟩

private lemma transport {i j a b : Fin N} (h : D.rev j = D.cut i)
    (hb : D.block a = D.block b) (ha : D.Below i a) (hn : ¬D.Below i b) : D.Below j b := by
  have hmem := (in_cut D i a b).mpr ⟨hb,ha,hn⟩
  rw [← h] at hmem
  exact ((in_rev D j a b).mp hmem).2.1

/-- A block cannot meet two levels. The higher cut would have to put the
shallower node below an equally deep occurrence on the other side. -/
private lemma block_level (mate : Fin N → Fin N)
    (hm : ∀ i, D.copies (mate i) = D.copies i ∧ D.rev (mate i) = D.cut i ∧
      reflect (D.outgoing (mate i)) = D.outgoing i)
    {i j : Fin N} (h : D.block i = D.block j) : D.copies i ≤ D.copies j := by
  by_contra hn
  have hx := transport (hm i).2.1 h (show D.Below i i from ⟨rfl,le_rfl⟩) (fun e => hn e.2)
  exact hn ((hm i).1 ▸ hx.2)

private lemma block_two (g : D.Regular) (mate : Fin N → Fin N)
    (hm : ∀ i, D.copies (mate i) = D.copies i ∧ D.rev (mate i) = D.cut i ∧
      reflect (D.outgoing (mate i)) = D.outgoing i)
    {i j : Fin N} (h : D.block i = D.block j) (ne : j ≠ i) : j = mate i := by
  have hn : D.copies j = D.copies i :=
    le_antisymm (block_level mate hm h.symm) (block_level mate hm h)
  have hno : ¬D.Below i j := fun e => ne (g.unique j i e.1 hn)
  have hx := transport (hm i).2.1 h (show D.Below i i from ⟨rfl,le_rfl⟩) hno
  exact g.unique j (mate i) hx.1 (hn.trans (hm i).1.symm)

end Forest

open Forest

theorem tower_pairing : TowerPairing_Stmt := by
  intro N D g p t
  let mate := fun i => Classical.choose (reverse_exists g p t i)
  have hm : ∀ i, D.copies (mate i) = D.copies i ∧ D.rev (mate i) = D.cut i ∧
      reflect (D.outgoing (mate i)) = D.outgoing i :=
    fun i => Classical.choose_spec (reverse_exists g p t i)
  have opp (i : Fin N) : D.positive (D.root (mate i)) ≠ D.positive (D.root i) := by
    have h := congrArg Prod.fst (hm i).2.2
    simp only [reflect, outgoing] at h
    intro he
    rw [he] at h
    by_cases k : D.positive (D.root i) = true <;> simp [k] at h
  have diff (i : Fin N) : D.root (mate i) ≠ D.root i :=
    fun h => opp i (congrArg D.positive h)
  have ne (i : Fin N) : mate i ≠ i := fun h => diff i (congrArg D.root h)
  have color (i : Fin N) : D.block (mate i) = D.block i := by
    obtain ⟨k,hk,_⟩ := g.exclusive i
    obtain ⟨j,hji,hb,_⟩ := another p i k hk
    exact (congrArg D.block (block_two g mate hm hb.symm hji)).symm.trans hb
  have inv : Function.Involutive mate := fun i =>
    (block_two g mate hm (color i) (Ne.symm (ne i))).symm
  have spec (i : Fin N) : D.atoms i ⊆ D.atoms (mate i) := by
    intro k hk
    obtain ⟨j, hj, hb, mem⟩ := another p i k hk
    rw [← block_two g mate hm hb.symm hj]
    exact mem
  refine ⟨mate, inv, ?_⟩
  intro i
  have locked : D.root (mate i) = mate (D.root i) := by
    have self : D.Below (D.root i) i :=
      ⟨(g.root_idem i).symm, by rw [g.root_one]; exact g.level_pos i⟩
    have other : ¬D.Below (D.root i) (mate i) :=
      fun h => diff i (h.1.trans (g.root_idem i))
    have hx := transport (hm (D.root i)).2.1 (color i).symm self other
    apply g.unique
    · exact (g.root_idem (mate i)).trans hx.1
    · rw [g.root_one, (hm (D.root i)).1, g.root_one]
  have atoms : D.atoms (mate i) = D.atoms i := by
    have hs := spec (mate i)
    rw [inv i] at hs
    exact Finset.Subset.antisymm hs (spec i)
  have size := congrArg Finset.card atoms
  rw [g.degree, g.degree, (hm i).1] at size
  have deg := Nat.eq_of_mul_eq_mul_left (g.level_pos i) size
  have prod : D.p (mate i) * D.q (mate i) = D.p i * D.q i := congrArg Prod.snd (hm i).2.2
  obtain ⟨hp,hq⟩ := product_and_degree _ _ _ _ (g.bounds (mate i)).1
    (g.bounds (mate i)).2 (g.bounds i).1 (g.bounds i).2 prod deg
  refine ⟨ne i,locked,opp i,(hm i).1,hp,hq,color i,?_⟩
  intro j hj
  by_cases hji : j = i
  · exact Or.inl hji
  · exact Or.inr (block_two g mate hm hj.symm hji)

end Frontier.RudolphTowers
