module

public import Frontier.RudolphHandles5Tree.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Tree

open Frontier.RudolphZHolonomy Frontier.RudolphSeamOrbit
variable {N S g : ℕ} {D : Forest N} {Q : Type} [AddGroup Q]
  {node : Fin g → Fin N} {φ : Fin g × Bool → Q} {t : ∀ i, Fin (D.copies i) → Q}

theorem mass {α : Type} [Fintype α] [DecidableEq α] (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ i, L.count i * f i := by
  rw [Finset.sum_list_map_count]
  simp only [smul_eq_mul]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ h
  rw [List.count_eq_zero.mpr (fun z => h (List.mem_toFinset.mpr z)),zero_mul]

theorem length {α : Type} [Fintype α] [DecidableEq α] (L : List α) :
    L.length = ∑ i, L.count i := by
  rw [← List.sum_toFinset_count_eq_length]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ h
  exact List.count_eq_zero.mpr (fun z => h (List.mem_toFinset.mpr z))

theorem join (φ : Fin g × Bool → Q) (a b : List (Fin g)) :
    word (records φ (a ++ b)) = word (records φ a) + word (records φ b) := by
  induction a with
  | nil => simp [records,word]
  | cons x a ih =>
    simp only [List.cons_append,records,List.map_cons,word] at *
    rw [ih,add_assoc]

theorem spread {α : Type} (φ : Fin g × Bool → Q) (p : α → List (Fin g)) (L : List α) :
    word (records φ (L.flatMap p)) = (L.map fun i => word (records φ (p i))).sum := by
  induction L with
  | nil => simp [records,word]
  | cons x l ih => rw [List.flatMap_cons,join,ih,List.map_cons,List.sum_cons]

theorem tally {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (v : Fin g) (p : β → List (Fin g)) (a : α → List β)
    (assign : ∀ w, (∑ x, (a x).count w) = 1) :
    (∑ c, ((a c).flatMap p).count v) = ∑ d, (p d).count v := by
  simp only [List.count_flatMap,mass,Function.comp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_mul,assign,one_mul]

theorem countBranch {i j : Fin N} (roots : D.root j = D.root i) (lt : D.copies i < D.copies j)
    (prev : ∀ l, D.Below l j → l ≠ j → D.Below l i) (num : Numeric D S) (k : Fin N) :
    (if k = i then 1 else 0 : ℕ) + (if D.Below j k then 1 else 0) =
      if D.Below i k then 1 else 0 := by
  by_cases e : k = i
  · subst k
    rw [ite_eq_left rfl,ite_eq_right (show ¬ D.Below j i from fun h => not_le.mpr lt h.2),
      ite_eq_left (show D.Below i i from ⟨rfl,le_rfl⟩),add_zero]
  rw [ite_eq_right e,zero_add]
  have equiv : D.Below j k ↔ D.Below i k := by
    refine ⟨fun h => ⟨h.1.trans roots,lt.le.trans h.2⟩,fun h => ?_⟩
    refine ⟨h.1.trans roots.symm,?_⟩
    by_contra! sm
    have le := (prev k ⟨roots.trans h.1.symm,sm.le⟩ (fun eq => by subst k;omega)).2
    exact e (num.unique k i h.1 (le_antisymm le h.2))
  simp only [equiv]

set_option maxHeartbeats 1200000 in
theorem expand : Expand_Stmt := by
  intro N S g D Q _ node φ t p num nz own eq
  have bound (i) : D.copies i ≤ S := Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
    (dvd_trans (dvd_mul_right _ _) (num.divides i))
  have all (i : Fin N) : ∃ L : Fin (D.copies i) → List (Fin g),
      (∀ v, (∑ c, (L c).count v) = if D.Below i (node v) then 1 else 0) ∧
      ∀ c, word (records φ (L c)) = t i c := by
    induction i using (measure (fun i => S - D.copies i)).wf.induction with
    | h i ih =>
      rcases eq i with ⟨tip,here⟩|⟨j,roots,lt,prev,holes,assign,row⟩
      · refine ⟨p i,?_,here⟩
        intro v
        rw [own]
        have same : D.Below i (node v) ↔ node v = i :=
          ⟨tip _,fun h => by rw [h]; exact ⟨rfl,le_rfl⟩⟩
        simp only [same]
      obtain ⟨l,cnt,ex⟩ := ih j (by
        change S - D.copies j < S - D.copies i
        have := bound j
        omega)
      refine ⟨fun c => p i c ++ (holes c).flatMap l,?_,?_⟩
      · intro v
        simp only [List.count_append,Finset.sum_add_distrib,own i v,tally v l holes assign,cnt]
        exact countBranch roots lt prev num (node v)
      intro c
      rw [join,spread]
      simp only [ex]
      exact row c
  choose z hz using all
  exact ⟨z,fun i => (hz i).1,fun i => (hz i).2⟩

theorem bound : Bound_Stmt := by
  intro N g D node p own bg
  have sum : (∑ i, ∑ c, (p i c).length) = g := by
    simp only [length]
    have e (i) : (∑ c, ∑ v, (p i c).count v) = ∑ v, if node v = i then 1 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => own i v
    simp only [e]
    rw [Finset.sum_comm]
    simp
  rw [← sum,Finset.mul_sum,Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum fun c _ => bg i c).trans
  simp [Box]

end Frontier.RudolphHandles5Tree
end
