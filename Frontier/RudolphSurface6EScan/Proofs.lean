module

public import Frontier.RudolphSurface6EScan.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6EScan

open Frontier.RudolphSurface6AWord Frontier.RudolphSurface6BArea
  Frontier.RudolphHandleCups Frontier.RudolphPageH1 Frontier.RudolphSurface6CPaths
  Frontier.RudolphHandlePeriods Frontier.RudolphTowers Frontier.RudolphSurface6DTable
variable {N : ℕ} {D : Forest N} {Y k Q : Type} [TopologicalSpace Y] [Field k]
  [AddGroup Q] {x : Y}

local notation "rd" => Frontier.RudolphSurface6AWord.read

variable {u v : Q →+ k} {m : Q → Ink} {L : List (Dart Q)}

theorem first (d : Dart Q) (h : Follows u v m (d :: L)) :
    let t : Lift u v := rd (fun x => ⟨x,0⟩) d
    t.cost = 0 ∧ u t.path = (rd m d).1 ∧ v t.path = (rd m d).2 := by
  obtain ⟨a,b,hp⟩ := h _ List.mem_cons_self
  rcases d with ⟨x,s⟩
  simp only at a b hp
  cases s
  · rcases hp with l|r
    · simp [Frontier.RudolphSurface6AWord.read,a,b,l]
    · simp [Frontier.RudolphSurface6AWord.read,a,b,r]
  · exact ⟨rfl,a,b⟩

theorem amount (h : Follows u v m L) :
    let t := walk (fun x => (⟨x,0⟩ : Lift u v)) L
    t.cost = (bill (scan m L) : k) ∧ v t.path = (((scan m L).map Prod.snd).sum : ℤ) := by
  induction L with
  | nil =>
    change (0:k) = ((0:ℤ):k) ∧ v 0 = ((0:ℤ):k)
    simp
  | cons d L ih =>
    obtain ⟨z,a,b⟩ := first d h
    obtain ⟨c,r⟩ := ih (fun x hx => h x (List.mem_cons_of_mem d hx))
    have split : walk (fun x => (⟨x,0⟩ : Lift u v)) (d::L) =
        rd (fun x => (⟨x,0⟩ : Lift u v)) d + walk (fun x => (⟨x,0⟩ : Lift u v)) L := by
      simp [walk]
    simp only [split,addCost,addPath,map_add,z,a,b,c,r]
    have se : scan m (d::L) = if rd m d = 0 then scan m L else rd m d :: scan m L := by
      simp [scan,List.filter_cons]
    rw [se]
    split
    · next h => simp [h]
    · simp [bill]

theorem score : Score_Stmt := by
  intro Q k _ _ u v m L h
  exact (amount h).1

theorem crossingBill (a b : ℤ) :
    bill [(a,0),(0,b),(-a,0),(0,-b)] = a*b := by simp [bill]

theorem crossing : Crossing_Stmt := by
  rintro N D Y k _ _ x L m u v ⟨j,d,a,b,ha,hb,hit,miss⟩ follows
  unfold Costs
  simp only [fun i c => score (follows i c)]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single d]
    · rw [hit,crossingBill,Int.cast_mul]
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp
    · intro e _ ne
      rw [miss j e (fun h => ne (Fin.ext (Prod.mk.inj h).2)),bill,Int.cast_zero]
    · simp
  · intro i _ ne
    apply Finset.sum_eq_zero
    intro c _
    rw [miss i c (fun h => ne (Prod.mk.inj h).1),bill,Int.cast_zero]
  · simp

end Frontier.RudolphSurface6EScan
end

