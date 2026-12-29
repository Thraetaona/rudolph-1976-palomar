module

public import Frontier.RudolphHandles5Order.Statements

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

namespace Frontier.RudolphHandles5Order

open Frontier.RudolphZHolonomy Frontier.RudolphSeamOrbit
variable {N S g : ℕ} {D : Forest N} {Q : Type} [AddGroup Q]
  {node : Fin g → Fin N} {φ : Fin g × Bool → Q} {t : ∀ i, Fin (D.copies i) → Q}

open Frontier.RudolphHandles5Tree

lemma permutation (L : List (Fin g)) (cnt : ∀ i, L.count i = 1) :
    ∃ e : Equiv.Perm (Fin g), List.ofFn e = L := by
  have nodup := List.nodup_iff_count_le_one.mpr (fun i => (cnt i).le)
  have size : L.length = g := by
    rw [RudolphHandles5Tree.length]
    simp [cnt]
  have onto : Function.Surjective L.get := fun i =>
    List.mem_iff_get.mp (List.count_pos_iff.mp (by rw [cnt];exact zero_lt_one))
  let e := (finCongr size.symm).trans (Equiv.ofBijective L.get
    ⟨fun _ _ => nodup.get_inj_iff.mp,onto⟩)
  exact ⟨e,(List.ofFn_congr size L.get).symm.trans (List.ofFn_get L)⟩

theorem order : Order_Stmt := by
  rintro N S g D Q _ node φ t p num ⟨cnt,wd⟩ ⟨roots,o,r,cap⟩
  let L := roots.flatMap fun i => p i (o i)
  have root (v : Fin g) (i : Fin N) :
      roots.count i * (p i (o i)).count v = if i = D.root (node v) then 1 else 0 := by
    rw [r]
    by_cases eq : D.root i = i
    · have one : D.copies i = 1 := by
        have h := (num.top i).1
        rwa [eq] at h
      have val := cnt i v
      rw [Fintype.sum_eq_single (o i) (fun x ne =>
        False.elim (ne (Fin.ext (by have := x.isLt;have := (o i).isLt;omega))))] at val
      rw [ite_eq_left eq,one_mul,val]
      have iff : D.Below i (node v) ↔ i = D.root (node v) :=
        ⟨fun h => eq.symm.trans h.1.symm,fun h => ⟨h.symm.trans eq.symm,
          by rw [one]; exact num.level _⟩⟩
      simp only [iff]
    have ne : i ≠ D.root (node v) := by
      intro h
      exact eq (h ▸ (num.top (node v)).2)
    rw [ite_eq_right eq,zero_mul,ite_eq_right ne]
  have all (v) : L.count v = 1 := by
    unfold L
    rw [List.count_flatMap,mass]
    simp [root]
  obtain ⟨e,he⟩ := permutation L all
  refine ⟨e,?_⟩
  rw [he]
  unfold L
  rw [spread]
  simp only [wd]
  exact cap

theorem reorderBlocks : Reorder_Stmt := by
  rintro N g D Q _ node φ t p ⟨cnt,wd⟩ e
  constructor
  · intro i v
    have h (c) : ((p i c).map e.symm).count v = (p i c).count (e v) := by
      simpa only [Equiv.symm_apply_apply] using
        List.count_map_of_injective (p i c) e.symm e.symm.injective (e v)
    simp only [h,Function.comp_apply,cnt]
  intro i c
  rw [← wd i c]
  simp [records,reorder,Function.comp_def]

end Frontier.RudolphHandles5Order
end
